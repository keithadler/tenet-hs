{-
Copyright (c) 2026 Keith Adler and the tenet-hs contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keith Adler
-}
-- | A lossy table. Each hash selects a run of 'ways' neighbouring slots; inserting takes the first free one and
-- overwrites the run's first slot only when all are taken.
-- Every use in this checker (the infer, whnf and unfold caches, the sets of equalities already decided, the
-- memo tables of substitution and of equality) only ever skips work, so forgetting an entry costs time and never
-- changes an answer. In exchange there are no chains to walk (only a few slots to probe), nothing to allocate per insert beyond the value
-- itself, and memory is bounded: the table grows only up to a cap, where a chained table keeps every entry for
-- the life of the checker (10.9 GB on one of the arena's performance tests).
module Tenet.HTable (HTable, newHTable, lookupBy, insertH) where

import Control.Monad (forM_, when)
import Data.Array.Base (unsafeRead, unsafeWrite)
import Data.Array.IO (IOArray, IOUArray, getBounds, newArray)
import Data.Bits (shiftR, xor, (.&.), (.|.))
import Data.IORef

data HTable v = HTable
  { htKeys :: !(IORef (IOUArray Int Int))   -- ^ stored hash with the low bit set; 0 marks an empty slot
  , htVals :: !(IORef (IOArray Int v))
  , htInserts :: !(IORef Int)
  }

-- | Spread a hash over all its bits before masking: the callers' hashes are cheap combinations whose low bits
-- are poorly distributed.
spread :: Int -> Int
spread h0 =
  let h1 = (h0 `xor` (h0 `shiftR` 32)) * 0x7fb5d329728ea185
      h2 = (h1 `xor` (h1 `shiftR` 29)) * 0x81dadef4bc2dd44d
  in h2 `xor` (h2 `shiftR` 32)
{-# INLINE spread #-}

initialSize, maxSize :: Int
initialSize = 32
maxSize = 65536

newHTable :: IO (HTable v)
newHTable = do
  ks <- newArray (0, initialSize - 1) 0
  vs <- newArray (0, initialSize - 1) emptySlot
  HTable <$> newIORef ks <*> newIORef vs <*> newIORef 0

emptySlot :: a
emptySlot = error "HTable: read an empty slot"

-- | How many neighbouring slots a hash may use. A strictly direct-mapped table loses an entry on every collision,
-- and on the arena's @perf/loop-unfolded-once-bad@ the lost equalities and normal forms were recomputed over and
-- over: about six times the reductions, and six times the time, of four slots at the same memory.
ways :: Int
ways = 4

lookupBy :: HTable v -> Int -> (v -> Bool) -> IO (Maybe v)
lookupBy t h p = do
  ks <- readIORef (htKeys t)
  (_, hi) <- getBounds ks
  let hk = h .|. 1
      i0 = spread hk .&. hi
      go w
        | w >= ways = pure Nothing
        | otherwise = do
            let i = (i0 + w) .&. hi
            k <- unsafeRead ks i
            if k == 0 then pure Nothing
            else if k /= hk then go (w + 1)
            else do
              vs <- readIORef (htVals t)
              v <- unsafeRead vs i
              if p v then pure (Just v) else go (w + 1)
  go 0
{-# INLINE lookupBy #-}

-- | Put a value in the first free slot of its hash's run, or over the run's first slot when all are taken. Slots
-- are never emptied, so a run has no gaps and a lookup may stop at the first empty slot.
place :: IOUArray Int Int -> IOArray Int v -> Int -> Int -> v -> IO ()
place ks vs hi hk v = go 0
  where
    i0 = spread hk .&. hi
    go w
      | w >= ways = unsafeWrite ks i0 hk >> unsafeWrite vs i0 v
      | otherwise = do
          let i = (i0 + w) .&. hi
          k <- unsafeRead ks i
          if k == 0 then unsafeWrite ks i hk >> unsafeWrite vs i v else go (w + 1)

insertH :: HTable v -> Int -> v -> IO ()
insertH t h v = do
  ks <- readIORef (htKeys t)
  (_, hi) <- getBounds ks
  vs <- readIORef (htVals t)
  place ks vs hi (h .|. 1) v
  n <- readIORef (htInserts t)
  writeIORef (htInserts t) (n + 1)
  -- grow while the table is being used hard and is below its cap; entries with no free slot after rehashing are lost
  let size = hi + 1
  when (n + 1 > 2 * size && size < maxSize) $ do
    let size' = size * 4
    ks' <- newArray (0, size' - 1) 0
    vs' <- newArray (0, size' - 1) emptySlot
    forM_ [0 .. size - 1] $ \j -> do
      k <- unsafeRead ks j
      when (k /= 0) $ unsafeRead vs j >>= place ks' vs' (size' - 1) k
    writeIORef (htKeys t) ks'
    writeIORef (htVals t) vs'
    writeIORef (htInserts t) 0

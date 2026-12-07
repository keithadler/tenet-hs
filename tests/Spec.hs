{-
Copyright (c) 2026 Keith Adler and the tenet-hs contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keith Adler
-}
module Main (main) where

import Control.Monad
import qualified Data.ByteString as B
import Data.IORef
import Data.List (sort)
import qualified Data.Text as T
import qualified Data.Text.Encoding as T
import System.Directory (getTemporaryDirectory, listDirectory, removeFile)
import System.Exit
import System.FilePath ((</>), takeExtension)
import Tenet.Check
import Tenet.Export (formatTooNew)
import Tenet.Env (kernelHasEta437, kernelHasNoNativeReduction)
import Tenet.Expr
import Tenet.ExprOps
import Tenet.Json
import Tenet.Level
import Tenet.Name

fixtures :: FilePath
fixtures = "tests/fixtures"

main :: IO ()
main = do
  failures <- newIORef (0 :: Int)
  total <- newIORef (0 :: Int)
  let test name ok = do
        modifyIORef' total (+ 1)
        unless ok $ do
          modifyIORef' failures (+ 1)
          putStrLn ("FAIL: " ++ name)

  -- levels
  let u = LParam (nameStr "u")
      v = LParam (nameStr "v")
  test "max is commutative" (isEquiv (LMax u v) (LMax v u))
  test "imax u (succ v) = max u (succ v)" (isEquiv (LIMax u (LSucc v)) (LMax u (LSucc v)))
  test "imax u v is not max u v" (not (isEquiv (LIMax u v) (LMax u v)))
  test "imax u 0 = 0" (isEquiv (LIMax u LZero) LZero)
  test "succ u >= u" (isGeq (LSucc u) u)
  test "u >= succ u is false" (not (isGeq u (LSucc u)))
  test "max u v >= u" (isGeq (LMax u v) u)
  test "1 + max u v = max (1+u) (1+v)" (isEquiv (LSucc (LMax u v)) (LMax (LSucc u) (LSucc v)))
  test "Prop normalizes to zero" (normalizesToZero (LIMax u LZero))
  test "succ u is not zero" (isNotZero (LSucc u) && not (isNotZero u))

  -- substitution
  let x = FVar 100
      y = FVar 101
      body = App (App (Const (nameStr "f") []) x) y
      closed = abstractFVars body [100, 101]
  test "abstract numbers outermost first" (closed == App (App (Const (nameStr "f") []) (BVar 1)) (BVar 0))
  test "instantiateRev undoes abstract" (instantiateRev closed [x, y] == body)
  test "instantiate1 replaces bvar 0" (instantiate1 (BVar 0) x == x)
  test "lowering past a binder" (instantiate1 (Lam (nameStr "z") BDefault (Sort LZero) (BVar 1)) x
                                  == Lam (nameStr "z") BDefault (Sort LZero) x)
  let lam2 = Lam (nameStr "a") BDefault (Sort LZero) (Lam (nameStr "b") BDefault (Sort LZero) (App (BVar 1) (BVar 0)))
  test "beta consumes two binders" (headBetaReduce (mkApp lam2 [x, y]) == App x y)
  test "binder names are ignored by equality" (Lam (nameStr "p") BDefault (Sort LZero) (BVar 0) == Lam (nameStr "q") BImplicit (Sort LZero) (BVar 0))
  test "let bodies are compared" (Let (nameStr "a") (Sort LZero) x (BVar 0) /= Let (nameStr "a") (Sort LZero) y (BVar 0))

  -- accepted fixtures
  forM_ ["Nat.add_succ.ndjson", "Nat.add_succ.v3.0.ndjson"] $ \f -> do
    r <- checkFile defaultCheckOptions { coSilent = True } (fixtures </> f)
    test (f ++ " is accepted") (null (rFailures r) && rFormatError r == Nothing && rChecked r > 0)

  -- an export with nothing to vouch for is never accepted
  tmp <- getTemporaryDirectory
  let emptyPath = tmp </> "tenet-hs-empty.ndjson"
      noMetaPath = tmp </> "tenet-hs-nometa.ndjson"
  B.writeFile emptyPath B.empty
  real <- B.readFile (fixtures </> "Nat.add_succ.ndjson")
  B.writeFile noMetaPath (B.drop 1 (B.dropWhile (/= 10) real))
  forM_ [("an empty file", emptyPath), ("a file without a metadata record", noMetaPath)] $ \(what, path) -> do
    r <- checkFile defaultCheckOptions { coSilent = True } path
    test (what ++ " is a format error, not OK") (rFormatError r /= Nothing)
  removeFile emptyPath
  removeFile noMetaPath

  -- Lean 4.35 removed in-kernel native reduction: declined for 4.34 and earlier (or an unknown Lean), rejected after
  forM_ [ ("4.35.0", True), ("v4.35.0", True), ("4.35.0-rc1", True), ("4.35.0-rc4", True), ("4.36.0-rc1", True), ("5.0.0", True)
        , ("4.34.1", False), ("4.34.0", False), ("4.33.1", False), ("4.12.0", False), ("4.36.0-nightly-2026-10-01", False)
        , ("n/a", False), ("", False), ("garbage", False) ] $ \(v, removed) ->
    test ("Lean " ++ show v ++ (if removed then " has no native reduction" else " is declined or unknown")) (kernelHasNoNativeReduction v == removed)
  compiledCode <- B.readFile (fixtures </> "invalid" </> "compiled-code.ndjson")
  forM_ [("n/a", True), ("4.34.1", True), ("4.33.1", True), ("4.35.0", False), ("4.35.0-rc4", False), ("4.36.0-rc1", False)] $ \(v, declined) -> do
    let rewritten = T.encodeUtf8 (T.replace "\"version\":\"n/a\"" (T.pack ("\"version\":\"" ++ v ++ "\"")) (T.decodeUtf8 compiledCode))
        path = tmp </> "tenet-hs-native.ndjson"
    B.writeFile path rewritten
    r <- checkFile defaultCheckOptions { coSilent = True } path
    removeFile path
    test ("compiled-code.ndjson claiming Lean " ++ v ++ " fails exactly 'bad'") (map (showName . fName) (rFailures r) == ["bad"])
    test ("compiled-code.ndjson claiming Lean " ++ v ++ (if declined then " is declined" else " is rejected")) (map fDeclined (rFailures r) == [declined])

  -- Format 3.2 adds inductive flags the kernel must check (lean4#16595); ignoring them would be a wrong answer
  forM_ [("3", False), ("3.0.0", False), ("3.1.0", False), ("3.1", False), ("?", False)
        , ("3.2.0", True), ("3.2", True), ("3.10.0", True), ("3.x", True), ("3.-1", True), ("4.0.0", True)] $ \(v, new) ->
    test ("format " ++ v ++ (if new then " is declined" else " is read")) (formatTooNew v == new)
  do
    r <- checkLines defaultCheckOptions { coSilent = True }
           ["{\"meta\":{\"exporter\":{\"name\":\"x\",\"version\":\"1\"},\"lean\":{\"githash\":\"\",\"version\":\"\"},\"format\":{\"version\":\"3.2.0\"}}}", "not read"]
    test "a 3.2 export is declined, unread" (rUnsupported r /= Nothing && rFormatError r == Nothing && rChecked r == 0)

  -- Lean 4.37 changed three definitional-equality rules (lean4#15103, #15371, #15373); the export's version picks the rule set
  forM_ [ ("4.37.0", True), ("v4.37.0", True), ("4.37.0-rc1", True), ("4.37.1", True), ("4.38.0-rc1", True), ("5.0.0", True)
        , ("4.38.0-nightly-2026-12-01", True), ("4.37.0-nightly-2026-10-21", True), ("4.37.0-nightly-2026-11-01", True)
        , ("4.37.0-nightly-2026-10-20", False), ("4.37.0-nightly-2026-10-14", False), ("4.37.0-nightly", False)
        , ("4.36.0", False), ("4.36.0-rc2", False), ("4.35.0", False), ("4.12.0", False)
        , ("n/a", False), ("", False), ("garbage", False) ] $ \(v, has) ->
    test ("Lean " ++ show v ++ (if has then " has the 4.37 rules" else " has the earlier rules")) (kernelHasEta437 v == has)
  let checkAs file from to = do
        bytes <- B.readFile (fixtures </> file)
        let old = T.pack ("\"version\":\"" ++ from ++ "\"")
            text = T.decodeUtf8 bytes
            path = tmp </> "tenet-hs-eta437.ndjson"
        test (file ++ " says it was written by Lean " ++ from) (old `T.isInfixOf` text)
        B.writeFile path (T.encodeUtf8 (T.replace old (T.pack ("\"version\":\"" ++ to ++ "\"")) text))
        r <- checkFile defaultCheckOptions { coSilent = True } path
        removeFile path
        pure (rFormatError r, sort (map (showName . fName) (rFailures r)))
  -- accepted by Lean 4.37, rejected by 4.36: eta for the major of And.rec, eta against a partial constructor
  forM_ ["4.37.0-rc1", "4.37.0", "4.38.0"] $ \v -> do
    r <- checkAs "eta437.ndjson" "4.37.0-rc1" v
    test ("eta437.ndjson as Lean " ++ v ++ " is accepted") (r == (Nothing, []))
  forM_ ["4.36.0", "4.35.0", "n/a"] $ \v -> do
    r <- checkAs "eta437.ndjson" "4.37.0-rc1" v
    test ("eta437.ndjson as Lean " ++ v ++ " fails exactly andMajor and partialCtor") (r == (Nothing, ["Eta437.andMajor", "Eta437.partialCtor"]))
  -- accepted by Lean 4.36, rejected by 4.37: a recursor whose major premise is a proof that has to be reduced
  forM_ ["4.36.0", "4.35.0", "n/a"] $ \v -> do
    r <- checkAs "acc436.ndjson" "4.36.0" v
    test ("acc436.ndjson as Lean " ++ v ++ " is accepted") (r == (Nothing, []))
  forM_ ["4.37.0-rc1", "4.37.0"] $ \v -> do
    r <- checkAs "acc436.ndjson" "4.36.0" v
    test ("acc436.ndjson as Lean " ++ v ++ " fails exactly accReduces") (r == (Nothing, ["Acc436.accReduces"]))
  -- the must-reject case is rejected under either rule set
  rOld <- checkAs ("invalid" </> "partial-constructor-eta.ndjson") "4.37.0-rc1" "4.36.0"
  test "partial-constructor-eta.ndjson as Lean 4.36.0 still rejects boxEta" ("Eta437.boxEta" `elem` snd rOld)

  -- a count that does not fit a machine integer is a format error, not a smaller count
  test "2^64 is not read as 0" (either (const True) (const False) (parseJson "18446744073709551616" >>= asInt))
  test "2^32 is read exactly" ((parseJson "4294967296" >>= asInt) == Right 4294967296)

  -- the negative corpus
  manifestBytes <- B.readFile (fixtures </> "invalid" </> "manifest.json")
  cases <- case parseJson manifestBytes >>= field "cases" >>= asArray of
    Left e -> putStrLn ("cannot read manifest: " ++ e) >> exitFailure
    Right cs -> pure cs
  listed <- forM cases $ \c -> do
    let get k = either (const "") T.unpack (field k c >>= asString)
        file = get "file"
        rejects = get "rejects"
        defenseOff = case fieldMaybe "defenseOff" c of Just (JStr s) -> Just (T.unpack s); _ -> Nothing
        path = fixtures </> "invalid" </> file
    r <- checkFile defaultCheckOptions { coSilent = True } path
    test (file ++ " parses to the end") (rFormatError r == Nothing)
    let cascade = case fieldMaybe "cascade" c of
          Just (JArr xs) -> [T.unpack s' | JStr s' <- xs]
          _ -> []
    test (file ++ " rejects exactly " ++ rejects ++ concatMap (", and " ++) cascade)
      (sort (map (showName . fName) (rFailures r)) == sort (rejects : cascade))
    case defenseOff of
      Nothing -> pure ()
      Just d -> do
        test (file ++ " names a defense this checker has") (d == "TENET_NO_PRIMITIVE_CHECK")
        r2 <- checkFile defaultCheckOptions { coSilent = True, coPrimitiveCheck = False } path
        test (file ++ " is accepted in full with its defense off") (null (rFailures r2) && rFormatError r2 == Nothing)
    pure file
  onDisk <- filter ((== ".ndjson") . takeExtension) <$> listDirectory (fixtures </> "invalid")
  test "every file in invalid/ has a manifest entry, and the reverse" (sort onDisk == sort listed)

  -- forged Nat in Prop and forged Nat.beq over collapsed Bool
  do
    let hdr = "{\"meta\":{\"exporter\":{\"name\":\"x\",\"version\":\"0\"},\"lean\":{\"githash\":\"\",\"version\":\"n/a\"},\"format\":{\"version\":\"3.1.0\"}}}"
    rNatProp <- checkLines defaultCheckOptions { coSilent = True }
      [ hdr
      , "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Nat\"}}"
      , "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"zero\"}}"
      , "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"succ\"}}"
      , "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"x\"}}"
      , "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"bad\"}}"
      , "{\"ie\":0,\"sort\":0}"
      , "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}"
      , "{\"ie\":2,\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":4,\"type\":1}}"
      , "{\"ie\":3,\"natVal\":\"3\"}"
      , "{\"inductive\":{\"ctors\":[{\"cidx\":0,\"induct\":1,\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"numFields\":0,\"numParams\":0,\"type\":1},{\"cidx\":1,\"induct\":1,\"isUnsafe\":false,\"levelParams\":[],\"name\":3,\"numFields\":1,\"numParams\":0,\"type\":2}],\"recs\":[],\"types\":[{\"all\":[1],\"ctors\":[2,3],\"isRec\":true,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":0}]}}"
      , "{\"def\":{\"all\":[5],\"hints\":{\"regular\":1},\"levelParams\":[],\"name\":5,\"safety\":\"safe\",\"type\":1,\"value\":3}}"
      ]
    test "Nat living in Prop is rejected as a literal type" (map (showName . fName) (rFailures rNatProp) == ["bad"])

  n <- readIORef total
  f <- readIORef failures
  putStrLn (show (n - f) ++ " of " ++ show n ++ " tests passed")
  when (f > 0) exitFailure

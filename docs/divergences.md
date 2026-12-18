# Divergences

tenet-hs aims to decide exactly what Lean's kernel decides. Anywhere it does not, and the difference is not
listed here, it is a bug and should be reported. The practice, and the name of this file, is borrowed from
[lean4lean](https://github.com/digama0/lean4lean/blob/master/divergences.md) and from
[Tenet](https://github.com/keithadler/tenet/blob/main/docs/divergences.md), whose list this one starts from.

Two lists follow: where tenet-hs decides differently from **Lean**, and where it differs from **Tenet**, its
sibling. They are different questions. Disagreeing with Tenet on an input is how a bug in either gets found, so
the second list is short on purpose and every entry in it is a gap, not a choice.

## Against Lean's kernel

| | Divergence | Kind |
| --- | --- | --- |
| 1 | An accelerated primitive is checked before it is trusted | **Threat model** |
| 2 | A literal's type is checked against the environment | **Threat model** |
| 3 | The `_nested` namespace is reserved | **Threat model** |
| 4 | `Lean.reduceBool` and `Lean.reduceNat` are declined for exports from Lean 4.34 and earlier | **Threat model** |
| 5 | Failure caching, then a faithful re-check | **Optimization, observationally neutral** |
| 6 | A bound on work | **Resource** |
| 7 | The string constructor is read from the environment | **Compatibility** |
| 8 | No acceleration for `Nat.log2` | **Missing optimization, never a wrong answer** |
| 9 | The rule set follows the Lean version the export names | **Compatibility** |
| 10 | A loose bound variable in an inductive declaration is refused for every Lean version; an out-of-range integer is a format error | **Stricter, on malformed input only** |
| 11 | A binder annotation is checked before it is stripped | **Threat model** |

**Threat model (1 to 4, and 11).** Not disagreements about what is true. Lean ships its own prelude and does not support
replacing it, so deciding from the name that `Nat.add` is addition, or that a numeral is a `Nat`, is sound *for
Lean*. tenet-hs reads a file somebody else produced, which is its entire purpose, so the same shortcuts are
holes. In each case it ends up closer to the type theory than Lean is, by doing work Lean can correctly skip.
None of these can arise on an honest export.

### An accelerated primitive is checked before it is trusted

**Where:** `checkPrimitive`, consulted by `reduceNat`, in `Tenet.TypeChecker`.

**What Lean does:** computes `Nat.add 2 2` by adding two machine integers rather than unfolding the declaration,
and decides to from the name alone. Nothing checks that the constant called `Nat.add` is addition.

**What tenet-hs does:** takes the shortcut only for a constant whose behavior it has checked. `Nat.succ` is
checked to be the constructor with the right type. `pred`, `add`, `sub`, `mul`, `pow`, `beq` and `ble` are
checked against their defining equations over free variables (`add x 0 ≡ x`, `add x (succ y) ≡ succ (add x y)`, and so on). `div`, `mod`, `gcd`, the bitwise
operations and the shifts are recursions with no clause form, so they are exercised at sampled values instead (by
unfolding, with every shortcut off),
which detects a substituted implementation and does not prove agreement everywhere. A constant that fails is
unfolded rather than rejected, so an unusual but honest prelude is checked slowly instead of refused.

**Evidence it matters:** `tests/fixtures/invalid/primitive-body.ndjson` declares `Nat.add` as `fun a b => a`.
With the check the file is rejected at the one declaration that relies on `Nat.add 2 2` being 4; with
`--no-primitive-check` it is accepted in full, which is what shows the rejection is the defense and not a broken
file.

### A binder annotation is checked before it is stripped

**Where:** `consumeAnnotations`, used by `mkLocal`, in `Tenet.Inductive`.

**What Lean does:** strips `optParam`, `autoParam`, `outParam` and `semiOutParam` from binder types by name while
checking an inductive type.

**What tenet-hs does:** strips one only when the result is definitionally equal to what was written.

**Evidence it matters:** `tests/fixtures/invalid/autoparam-large-elimination.ndjson` declares its own `autoParam` and
proves `False` with no axioms. Lean's kernel accepts it (lean4#15704, closed upstream on the ground that the official
prelude is assumed), and tenet-hs 0.1.4 did.

### A literal's type is checked against the environment

**Where:** `inferLit`, `checkPrimitive` for `PNatLiteralType` and `PStringLiteralType`.

**What Lean does:** a numeric literal has type `Nat`, asserted by its representation.

**What tenet-hs does:** also requires `Nat` to be the two-constructor inductive the literal means. Otherwise a
file that declares its own `Nat` as a proposition makes `3` a proof of it, and if that proposition is `False` the
file has proved `False` with no axioms. `tests/fixtures/invalid/literal-type.ndjson` is exactly that file.

### The `_nested` namespace is reserved

**Where:** `addCoreDecl` in `Tenet.Add`.

Nested-inductive elimination generates auxiliary types into `_nested.*`. Lean reserves the namespace against
ordinary declarations; tenet-hs checks for it explicitly, since a file can otherwise squat on a name the kernel
is about to derive. The kernel's own auxiliaries are installed with `addCore`, so this costs a legitimate file
nothing.

### `Lean.reduceBool` and `Lean.reduceNat` are declined

**From Lean 4.35 this is no longer a divergence.** Lean 4.35 removed in-kernel native reduction (`reduce_native` is gone from its
`type_checker.cpp` from 4.35.0-rc1), so for an export whose metadata names Lean 4.35 or later these two constants are ordinary and
a proof that needs them is rejected as a type mismatch, as in Lean. The rest of this section is about 4.34 and earlier, and about
an export whose Lean version is missing, unparsable or a nightly, where the checker keeps declining.

**Where:** `reduceNative`; the exit code is in `app/Main.hs`.

**What Lean does:** runs compiled code to evaluate the argument.

**What tenet-hs does:** refuses. A checker that ran the output of compiled code would be trusting a compiler and
a runtime, which is the thing an independent checker exists to avoid. The declaration is reported as
**declined**, and the process exits **4**, not as rejected. A decline is not a claim the proof is invalid; it is a
claim that this checker will not vouch for it. The Lean Kernel Arena has the same distinction (its exit code 2).

### Failure caching, then a faithful re-check

Caching *failed* definitional-equality results can only make the checker stricter, since definitional equality is
not transitive. So the first attempt at a declaration caches failures, and a declaration rejected that way is
re-checked with the cache off. The verdict reported is the reference algorithm's. Nothing is observable except
speed.

### A bound on work

`--max-unfolds N` (default 100,000,000) bounds the definition unfoldings per checker. The theory has no notion
of running out of work; an external checker needs one, because `unsafe def f : Nat := f` would otherwise make
normalization spin forever. Exceeding it rejects the declaration with a deterministic-timeout message. Stack
depth is bounded by the runtime (`-K2g`). A declaration that exhausts the stack is reported as undecided
(`unsupported: expression too deep…`, so it counts as a decline and not a rejection) and the rest of the export is
still checked. Tenet reports the same declaration as a failure. Before 0.1.2 the overflow was uncaught and ended the
whole run with exit code 2.

### The string constructor is read from the environment

Lean hardcodes the constant a string literal expands through, and it changed with `String`'s representation:
`String.mk` up to about Lean 4.20, `String.ofList` since. tenet-hs reads whichever exists, so one build checks
exports from either toolchain. It can only affect what a literal reduces to, never what is accepted without one.

### The rule set follows the Lean version the export names

**Where:** `kernelHasEta437` and `useRulesOf` in `Tenet.Env`; the rules are in `isDefEqCore`, `tryReduceRec`,
`toCtorWhenStructure` and `tryEtaStructCore`.

Lean 4.37.0-rc1 changed three definitional-equality rules (lean4#15103, lean4#15371, lean4#15373): proof
irrelevance is tried before the first weak head normalization; a recursor's major premise is not reduced when it is a
proof, and is eta-expanded when it belongs to a structure whose recursor eliminates into every sort, such as `And`;
and structure eta applies against a partially applied constructor. Two of these accept more than 4.36 did. The
middle one also accepts less: `Acc.rec` applied to a closed proof that only becomes `Acc.intro` after unfolding
reduced in 4.36 and is stuck in 4.37.

A Lean binary has one kernel. tenet-hs reads files written by many, so it uses the 4.37 rules when the metadata
names Lean 4.37 or later (a 4.37 nightly from 2026-10-21 on) and the earlier rules otherwise, including when the
version is missing or unparsable. The fixtures `eta437.ndjson` and `acc436.ndjson` pin both directions: each is
accepted under the version that wrote it and rejected, at the declarations Lean's own kernel of the other version
rejects, when its metadata claims the other. The version string is not authenticated, so a file can pick its rule
set. Either rule set is one that a released Lean kernel implements.

Lean 4.37 briefly also widened the unit-like rule (lean4#15372) and reverted it before 4.37.0-rc1 (lean4#16443).
tenet-hs never had it. A 4.37 nightly from the days it was in can therefore be rejected here where that nightly's
own kernel accepted.

### A loose bound variable in an inductive declaration is refused for every Lean version

**Where:** `checkNoLooseBVars` in `Tenet.Inductive`.

Lean 4.36 and earlier did not always notice a loose bound variable in a constructor's type (lean4#16489); 4.37
refuses it up front (lean4#16512, which calls the bug benign). tenet-hs refuses it whatever the export's version.
No exporter writes such a term, so this cannot change the verdict on a real library.

Related, also on malformed input only: an integer in the export that does not fit a 64-bit `Int`, such as a
projection index of 2^64, makes the whole file a format error, where Lean's kernel rejects only the declarations that
use it. Before, tenet-hs wrapped it, so 2^64 was read as 0 and could be accepted where Lean rejects.

### No acceleration for `Nat.log2`

Like Tenet, tenet-hs does not shortcut `Nat.log2` on literals. The definition unfolds instead, so a term that
depends on a large `log2` is slower here, and never wrong.

## Against Tenet

| | Gap | Effect |
| --- | --- | --- |
| 1 | Reads lean4export NDJSON only; no `.olean` reader | cannot check a module straight from a build directory |
| 2 | Single-threaded | `Init` takes about a minute; Mathlib would take hours |
| 3 | No `TENET_COMPLETE_LEVELS` option | level equality is Lean's, which is the default in Tenet as well |
| 4 | No `--low-memory` or heap sizing | the runtime defaults apply |
| 5 | Slower on the arena's `perf/` tests | two to five times; see [design](design.md#what-was-measured) |

None of these changes a verdict. The first two are the largest practical differences and the next things to
build.

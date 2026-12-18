# tenet-hs

**An independent Lean 4 kernel in Haskell, and a checker for Lean exports.**

[![CI](https://github.com/keithadler/tenet-hs/actions/workflows/ci.yml/badge.svg)](https://github.com/keithadler/tenet-hs/actions/workflows/ci.yml)
[![Release](https://img.shields.io/github/v/release/keithadler/tenet-hs)](https://github.com/keithadler/tenet-hs/releases/latest)
[![License](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)

tenet-hs re-implements the trusted core of the [Lean 4](https://lean-lang.org) theorem prover in
Haskell: expressions, universe levels, environments, type inference, definitional equality,
inductive types (mutual and nested), quotients, and native `Nat` and `String` literals. Given an
NDJSON export from [lean4export](https://github.com/leanprover/lean4export), it re-checks every
declaration from scratch and reports the first thing it cannot accept.

It is written from the type theory and the reference kernel's behavior, not translated from it,
and it shares no code with Lean or with [Tenet](https://github.com/keithadler/tenet), its sibling
on .NET. It needs nothing beyond the libraries that ship with GHC.

```
$ tenet-hs check Init.ndjson --summary
OK: 57919 checked, 0 failed, 59349 constants, 48.1s
```

The current version is 0.1.7 (17 December 2026). The [changelog](CHANGELOG.md) says what each version changed.

## Why another kernel

This is not a flag-planting exercise. tenet-hs is a sibling of Tenet, and I will maintain the two
together, along with the rest of the family. I feel strongly that the more independent kernels
there are, the better: a proof that survives several implementations, in different languages, by
different hands, is a proof you can trust more, and every new implementation is another chance to
find a bug in the reference kernel, in the others, or in the specification they are all trying to
match.

Be precise about what independence means here. The code shares nothing with Lean or Tenet. The
algorithm is not independent: the goal is to match the reference kernel's behavior, so its
structure is followed on purpose. A flaw in the kernel's *design* is one tenet-hs would likely
reproduce rather than catch. What each additional implementation does buy is protection against
*implementation* bugs, and a cheap way to find them: two kernels that disagree on a declaration
have found something. This one already has.

## The evidence

A kernel whose check returns `True` also reports zero failures on all of `Init`, in less time. So
nothing here is evidence until it sits next to a run that *should* fail.

| | |
| --- | --- |
| **Accepts** all of `Init` (Lean 4.35.0-rc4) | 57,919 declarations, 0 failed, 48 s on one core, 0.84 GB |
| **Accepts** all of Mathlib | 739,167 constants, 0 failed, 47.5 min of CPU with a 12.5 GB peak (0.1.7, built and run as the arena does, on a GitHub runner) |
| **Rejects** it when every theorem is given another theorem's proof | 41,378 rejected, **the identical 41,378 that Tenet rejects**; on the Mathlib slice, the identical 275,042 |
| **Rejects** its [negative corpus](tests/fixtures/invalid) | 14 of 14, each at the one declaration it names, each defended case accepted in full with its defense off |
| **Agrees** with Tenet on randomly damaged files | 350 variants, 3,023 rejections, 0 disagreements |
| **Passes** the [Lean Kernel Arena](docs/arena.md)'s tests | 0.1.7: 236 correct and 0 wrong on the arena's published suite, run by CI on every push (two long `perf` tests are left out there). The bump to 0.1.7 is [lean-kernel-arena#488](https://github.com/leanprover/lean-kernel-arena/pull/488) |
| **Re-derives** every recursor | compared field for field with the exporter's, for every inductive in `Init`, nested and mutual included |

The fuzzer's first full run found **9 disagreements in 120 variants**, all one bug in how a rejected
inductive was handled. It is fixed, and the story is in [testing](docs/testing.md#the-fuzzer).
[Status](docs/status.md) has every command and every number, and what has *not* been done.

## Using it

Built and tested with GHC 9.14.1 and cabal 3.18. There are no dependencies beyond the libraries that
ship with GHC.

```bash
cabal build exe:tenet-hs
cabal run tenet-hs -- check path/to/Export.ndjson
```

Generate an export with lean4export:

```bash
git clone https://github.com/leanprover/lean4export && cd lean4export && lake build
lake env .lake/build/bin/lean4export Init > Init.ndjson
```

| Option | |
| --- | --- |
| `--fail-fast` | stop at the first rejected declaration |
| `--quiet`, `--summary` | print only the names of failures, or only the last line |
| `--only A,B` | check just these declarations and add everything else unchecked |
| `--rules` | print how often each kernel rule fired, and which never did |
| `--no-compare` | do not compare the exporter's inductive claims with what was derived |
| `--no-primitive-check` | take the `Nat`/`String` shortcuts on the name alone, as Lean's kernel does |
| `--max-unfolds N` | deterministic work bound per declaration |

Exit codes: **0** every declaration accepted, **1** something rejected, **2** the export is malformed,
**4** declined (the file needs compiled code, which an external checker will not trust, or is in an export format newer than 3.1).

```bash
cabal test
```

## What it defends against

An export is somebody else's file, so the checker does not take the reference kernel's trust for
granted.

- **Primitives.** `Nat.add 2 2` reduces by adding two integers only if `Nat.add` satisfies its
  defining equations over free variables. A file that declares `Nat.add` as `fun a b => a` gets the
  ordinary, slower, correct treatment. `Nat.div`, `mod`, `gcd`, the bitwise operations and the shifts have no
  such equations, so they are tested at sample values by unfolding, with every shortcut off. Before 0.1.7 that
  test used the shortcut it was testing and passed any body; Mr-Nobody-Anonymous found it reading the source
  ([#1](https://github.com/keithadler/tenet-hs/issues/1)).
- **Literals.** A numeric literal means a number only if `Nat` is the two-constructor inductive
  type. Otherwise `3` would be a proof of whatever the file calls `Nat`.
- **Self-reference.** A declaration is added only after it is checked, so a theorem cannot be proved
  by itself.
- **Compiled code.** `Lean.reduceBool` and `Lean.reduceNat` need running compiled code; the
  declaration is *declined*, not reported as invalid, and not trusted.
- **Reserved namespace.** `_nested` belongs to the kernel's nested-inductive elimination.
- **Recursors.** The exporter's recursors are never trusted. They are re-derived and compared.

Where it decides anything differently from Lean, [divergences](docs/divergences.md) says so.

## Other checkers

Independent checking of Lean proofs is an established practice with several existing tools.
tenet-hs is another entry, not a first.

| | What it is | Catches a bug in Lean's kernel? |
| --- | --- | --- |
| [lean4checker](https://github.com/leanprover/lean4checker) | Official. Replays a module's environment through **Lean's own kernel** | No: it shares the kernel it is checking |
| [con-leche](https://github.com/leanprover/con-leche) | An external checker written in Lean, **proven in Lean not to accept a proof of `False`** | Yes, and it is the strongest guarantee of any of these |
| [con-ron](https://github.com/leanprover/con-ron) | A Rust port of con-leche, proven equivalent to it with [Aeneas](https://aeneasverif.github.io) | A different compiler and runtime, but proven identical in behavior, so not design diversity |
| [lean4lean](https://github.com/digama0/lean4lean) | A Lean 4 kernel written in Lean 4, aimed at being verified against the type theory | Yes, and it is the most rigorous of these |
| [nanoda](https://github.com/ammkrn/nanoda_lib) | An independent kernel in Rust; the checker [Comparator](https://github.com/leanprover/comparator) drives it | Yes |
| [trepplein](https://github.com/gebner/trepplein) | An independent kernel in Scala | Yes |
| [Tenet](https://github.com/keithadler/tenet) | An independent kernel in C# on .NET | Yes |
| tenet-hs | An independent kernel in Haskell | Yes |

What tenet-hs adds is a third language, a build with no dependencies and no packages to download, and a
differential check against its sibling that has already found a real bug. What it does
not have is Tenet's reader for compiled `.olean` files or its speed: it is two to five times slower on the
arena's performance tests, and [design](docs/design.md#what-was-measured) says why, with the profiles.

## Documentation

| | |
| --- | --- |
| [Design](docs/design.md) | how it is built, and what profiling taught, including the dead ends |
| [Specification](docs/specification.md) | every typing, reduction and equality rule, next to the function that implements it |
| [Divergences](docs/divergences.md) | everywhere it differs from Lean's kernel, and from Tenet |
| [Format](docs/format.md) | the export format it reads |
| [Testing](docs/testing.md) | the seven kinds of test, and how to run each |
| [Status](docs/status.md) | what has been run, with the commands, and what has not |
| [Arena](docs/arena.md) | the Lean Kernel Arena submission |

## Limitations

- It reads lean4export NDJSON only. There is no `.olean` reader.
- It is single-threaded and slow. `Init` takes about a minute, and all of Mathlib takes about 48 minutes on a GitHub
  runner, where the fastest checkers on the arena's board take a minute or two. Mathlib is checked on GitHub's runners
  with `.github/workflows/arena-library.yml`, not locally.
- [Issue 1](https://github.com/keithadler/tenet-hs/issues/1) lists smaller gaps in how literals are checked that are
  still open.
- It is slower than Tenet on the arena's performance tests: two to five times.
- Like Tenet it does not accelerate `Nat.log2`, which only makes it slower on terms that use it.
- Built and tested with one GHC version.

## License

Apache License 2.0, the same license as Lean. See [LICENSE](LICENSE).

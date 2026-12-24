# Reproducing the formal results

The manuscript uses two versions of Lean because the imported $abc$ proof was written for Lean 4.34.1. Both projects have a pinned toolchain, Lake manifest and Mathlib revision. Use elan, Git and Python 3.10 or newer. The builds need network access for dependencies and several gigabytes of free disk space. The main project can be checked independently.

## Build record for 24 December 2026

| Entry module | Lean | Lake result | Distinct axiom reports |
| --- | --- | --- | --- |
| OddPerfect.Paper.PaperAudit | 4.37.1 | 6,764 jobs completed | 454 |
| V79Unconditional.Main | 4.34.1 | 9,495 jobs completed | 3 in the final namespace |

Both entry-module replay commands below returned exit code 0. The first project contains 48 local Lean modules. The second project uses the identical multiplier source with the upstream theorem. The job counts include dependencies. Both sets of reports contain only the standard axioms listed below. The three final declarations have a [short transcript](abc-output.txt).

For this run, dependencies were staged from source archives at the pinned revisions and the Mathlib cache. Lake reported local changes in the archive-based dependency directories. The builds also issued lint and exponent evaluation warnings. The instructions below use normal Git checkouts. The preparation script has been tested with the local upstream sources, including verification of all file hashes.

## Main project

From the repository root run

```sh
(cd lean && lake exe cache get)
make check
```

This builds `OddPerfect.Paper.PaperAudit` with Lean 4.37.1, invokes `lake env leanchecker OddPerfect.Paper.PaperAudit` and compares the printed declarations with [lean-axioms.tsv](lean-axioms.tsv). The script also checks the counts of the two certificate trees in Appendix B. Their mathematical soundness is proved in Lean. Counting constructors alone does not establish it.

For a smaller Mathlib cache download the following command can replace the first line.

```sh
(cd lean && lake exe cache get Mathlib.Tactic Mathlib.NumberTheory.ArithmeticFunction.Misc Mathlib.RingTheory.Polynomial.Cyclotomic.Basic Mathlib.Analysis.SpecialFunctions.Pow.Real)
```

## Specializing the effective abc theorem

```sh
python3 abc/prepare.py
(cd abc && lake exe cache get)
make check-abc
```

The preparation script reads the [upstream file hashes](../abc/upstream.sha256). It uses a sparse checkout of [openai/math at 25d68c071b48](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC/Effective), verifies the 570 files and stages them under `abc/OAI`. An existing checkout or unpacked archive can instead be supplied as the argument to `abc/prepare.py`. Give the directory containing `lean/OAI`. The script also copies the [multiplier proof](../lean/OddPerfect/Paper/MultiplierTransferOddPerfectV79.lean) into the second project. Generated copies stay outside version control.

This builds `V79Unconditional.Main` with Lean 4.34.1, runs `lake env leanchecker V79Unconditional.Main` and compares the three declarations in [abc-axioms.tsv](abc-axioms.tsv). In particular `V79Unconditional.odd_perfect_five_sixteenths_unconditional` has no free $abc$ hypothesis. Its [proof](../abc/V79Unconditional/Main.lean) applies the imported inequality at $1/1000$ to discharge the hypothesis of the multiplier theorem.

## What the reports cover

Each row gives one distinct declaration named by a `#print axioms` command and the axioms Lean reported. Repeated output from the same declaration appears once. The allowed set is `propext`, `Classical.choice` and `Quot.sound`. Hypotheses of an implication remain part of its type and need not appear in this list.

The builds compile the imported project files. The separate replay commands above target the named entry modules with their imports available. They do not perform a fresh replay of all of Mathlib. The reports do not certify the prose arguments, the uniformity assumptions in the analytic applications or the open conjectures. See [Appendix A](../paper/sections/appA_lean.tex).

To inspect a saved build log without recompiling, run `python3 verification/check.py lean --log PATH` or use `abc` in place of `lean`. This mode only checks the logged axiom reports and local sources. It skips kernel replay.

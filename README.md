# Prime divisors and reciprocal divisibility in odd perfect numbers

**Jacob Alan Sussman** · Research manuscript · 24 December 2026

[Read the paper](PrimeDivisors.pdf) · [Open problems](paper/sections/sec11_open.tex) · [Proof guide](paper/sections/appA_lean.tex) · [Reproduce the checks](verification/README.md)

If an odd integer $N$ is perfect, every odd prime factor of $\sigma(p^a) = 1+p+\cdots+p^a$ for $p^a\parallel N$ must divide $N$, and each prime $q\mid N$ must occur with total multiplicity $v_q(N)$ across the other prime-power rows. This manuscript uses these local-global constraints to bound individual prime divisors, the directed divisibility graph between primes, and the allowed exponent patterns. General finiteness and nonexistence remain open.

## Main results

- **Section 3.** Every prime divisor satisfies $P^{16}\le K N^5$ for an absolute constant $K$. The proof uses an explicit $abc$ inequality; the [companion Lean project](abc/V79Unconditional/Main.lean) imports that theorem and specializes it at $\delta = 1/1000$.
- **Section 5.** The prime support satisfies $\omega(N)\le 5c-3+3r$, where $c$ is the cycle rank of the underlying simple graph and $r$ counts reciprocal pairs. Proposition 5.4 states the additional hypotheses needed to reach $\omega(N)\le 34c-20$.
- **Section 6.** When all regular exponents belong to $\{2,4\}$, at least four regular divisor sums must be composite; when they belong to $\{2,4,6\}$, at least three must be composite. The Euler exponent is unrestricted.
- **Sections 7–10.** Algebraic curves, subgroup exponential sums, and fixed-divisor sieve bounds provide tools to test restricted families, with each conditional height or distribution hypothesis stated explicitly.

## Where to contribute

Start with Section 11 on pages 34–37. Each conjecture is open, and the propositions immediately following them prove the conditional implications.

| Question | What a proof would give |
| --- | --- |
| 11.1. Can the square $A$ in the reduced fraction $I(m)=2A/D$ fall below the smallest regular component under (41)? | Ruling out this case would exclude all odd perfect numbers. |
| 11.4. Is the sum of higher regular exponents bounded on the specified exceptional set? | Finiteness of odd perfect numbers, with an effective upper bound if the exponent bound is explicit. |
| 11.6. Can one bound $m/\operatorname{rad}(m)$ in terms of the reduced denominator $D$? | The cubic bound with constant $10^{82}$ would rule out all odd perfect numbers (via $N < 10^{1486} < 10^{1500}$). Any fixed polynomial bound would imply finiteness. |

Open Problems 11.8–11.11 isolate concrete subproblems in Diophantine geometry, graph theory, finite computation, and analytic number theory, and specify what additional step would remain afterward.

Run `python3 examples/deletion.py 29645` to inspect Example 11.3 using exact integer arithmetic and trial division. A counterexample to one of the conjectured inequalities is informative even if it does not yield an odd perfect number; for a candidate regular component $x=A$ coprime to $m$, Appendix D gives the exact completion test $D=\sigma(x)$.

When reporting a proposed correction, please specify the numbered statement and the first step that fails; for a computation, include the exact input, command, and full output. Any new Lean proof should include its theorem statement and `#print axioms` output.

## Files and builds

- [LaTeX source](paper/main.tex) and [bibliography](paper/references.bib). Run `make paper` from the repository root with pdfLaTeX, BibTeX, and the packages listed in the preamble.
- [Main Lean project](lean/OddPerfect/Paper/PaperAudit.lean), together with a [linked index of all 48 modules](PrimeDivisors.pdf#page=39) and [additional counting lemmas](lean/OddPerfect/Paper/Manuscript.lean).
- [Specialization of the imported abc theorem](abc/V79Unconditional/Main.lean), whose upstream proof is fetched separately at a pinned commit.
- [Build instructions and verification scope](verification/README.md), distinguishing what the Lean checks certify from the mathematical arguments in the text.

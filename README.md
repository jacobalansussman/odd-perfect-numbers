# Prime divisors and reciprocal divisibility in odd perfect numbers

**Jacob Alan Sussman** · Research manuscript · 24 December 2026

[Read the paper](PrimeDivisors.pdf) · [Open problems](paper/sections/sec11_open.tex) · [Proof guide](paper/sections/appA_lean.tex) · [Reproduce the checks](verification/README.md)

If an odd number $N$ is perfect, each odd prime factor of $1+p+\cdots+p^a$ for $p^a\parallel N$ must divide $N$. Each prime $q$ must also occur exactly $v_q(N)$ times across these sums, counting multiplicity. The paper uses these constraints to study individual prime divisors, the graph of divisibility between primes and the possible exponents. General finiteness and nonexistence remain open.

## Main results

- **Section 3.** Every prime divisor satisfies $P^{16}\le K N^5$ for an absolute constant $K$. The proof uses an explicit $abc$ inequality. The [separate Lean project](abc/V79Unconditional/Main.lean) imports that proof and specializes it at $1/1000$.
- **Section 5.** The support satisfies $\omega(N)\le 5c-3+3r$, where $c$ is the cycle rank of the underlying simple graph and $r$ counts reciprocal pairs. Proposition 5.4 states the extra conditions needed for $34c-20$.
- **Section 6.** With regular exponents in $\{2,4\}$ at least four regular divisor sums must be composite. With exponents in $\{2,4,6\}$ at least three must be composite. The Euler exponent is unrestricted.
- **Sections 7–10.** Fixed curves, subgroup counts and sieve estimates give ways to test proposed families. The text states where a uniform height or distribution estimate is still needed.

## Where to contribute

Start with Section 11 on pages 32–35. Each conjecture is open. The propositions immediately following them prove the implications.

| Question | What a proof would give |
| --- | --- |
| 11.1. Can the square $A$ in the reduced fraction $I(m)=2A/D$ fall below the smallest regular component under (41)? | Excluding that possibility would rule out all odd perfect numbers. |
| 11.4. Is the sum of higher regular exponents bounded on the specified exceptional set? | Finiteness, with a computable size bound if the exponent bound is explicit. |
| 11.6. Can one bound $m/\operatorname{rad}(m)$ in terms of the reduced denominator $D$? | The cubic bound would give nonexistence even with $10^{82}$ in place of $10^{45}$. Any fixed polynomial bound gives finiteness. |

Problems 11.8–11.11 give more focused tasks in Diophantine geometry, graph theory, finite computation and analytic number theory. Each states what would still be needed afterwards.

Try `python3 examples/deletion.py 29645` for Example 11.3. It uses integer arithmetic and trial division. A failure of a conjectured inequality can be useful even when it does not give a perfect number. For a candidate regular component $x=A$ coprime to $m$, Appendix D gives the additional test $D=\sigma(x)$.

For a proposed correction, please give the numbered statement and the first step that fails. For a computation, include the exact input, the command and enough output to reproduce the example. A new Lean proof should include its theorem statement and the output of `#print axioms`.

## Files and builds

- [LaTeX source](paper/main.tex) and [bibliography](paper/references.bib). Run `make paper` from the project root with pdfLaTeX, BibTeX and the packages listed in the preamble.
- [Main Lean project](lean/OddPerfect/Paper/PaperAudit.lean) with a [linked index of all 48 modules](PrimeDivisors.pdf#page=37) and [additional counting lemmas](lean/OddPerfect/Paper/Manuscript.lean).
- [Specialization of the imported abc theorem](abc/V79Unconditional/Main.lean). The upstream proof is fetched separately at a pinned revision.
- [Build instructions and verification scope](verification/README.md). These distinguish the formal theorems from their mathematical applications in the text.

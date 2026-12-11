# Exceptional heights in a divisor identity

MathOverflow 516332 asks whether the number of positive divisors of \(n^2+m^2\) is twice the number of nonnegative integer solutions to \(n^2-4y(y+m)=x^2\), when \(n>\lfloor m^2/2\rfloor\) and every prime divisor of \(m\) is \(1\bmod4\). The question is true. In that range it suffices for \(m\) to be a positive odd integer and for \(m,n\) to share no prime \(3\bmod4\). [MathOverflow question](https://mathoverflow.net/questions/516332/number-of-divisors-of-n2-m2-from-number-of-solutions-to-n2-4yym-x2) · [Proof of the original range](proof.md)

The development quantifies failures below that range. The exact discrepancy adds a term for each omitted odd coordinate and a correction at square norms. Above a cutoff \(k\), the omitted representations fall into finitely many quadratic families. A determinant bound on intersections controls the difference between the sum of family sizes and the number of distinct failure heights. The research note gives a sharper modular overlap bound, and derives the leading term with error \(O_{\lambda,\varepsilon}(m^\varepsilon)\) for heights \(n\ge\lceil\lambda m^2\rceil\). [Exceptional heights and proof](exceptional-heights.md)

`Challenge.lean` states the two original-range results, the exact discrepancy and the finite estimate for distinct failure heights. `Solution.lean` proves all four using `DivisorCount.lean`, `SmallCoordinate.lean` and `Conic.lean`. Lean also checks the cross-multiplied modular uniqueness lemma. The note proves the remaining analytic and congruence-counting steps of the asymptotic.

With Lean 4.35.0 and the pinned Mathlib cache available, build and replay the modules.

~~~sh
lake build
lake env leanchecker Conic
lake env leanchecker SmallCoordinate
lake env leanchecker DivisorCount
lake env leanchecker Solution
~~~

The Challenge declarations provide the statement inputs to Comparator. Ranbaixin maintains the project. OpenAI Codex from the GPT-6 family developed the mathematical derivation, Lean formalization, and verification. The structured metadata records sources, roles, and scope. [Formalization metadata](formalization.yaml)

# Divisor counts and a shifted square representation

For \(m>0\) and \(n>\lfloor m^2/2\rfloor\), let \(b(n,m)\) be the number of pairs of nonnegative integers satisfying \(n^2-4y(y+m)=x^2\). We prove \(\tau(n^2+m^2)=2b(n,m)\) when \(m\) is odd and no prime \(3\bmod4\) divides both \(n\) and \(m\). This includes the original conjecture, which assumes every prime factor of \(m\) is \(1\bmod4\). [MathOverflow 516332](https://mathoverflow.net/questions/516332/number-of-divisors-of-n2-m2-from-number-of-solutions-to-n2-4yym-x2)

Completing the square sends a solution \((x,y)\) to \((x,2y+m)\). The cutoff places \(n^2+m^2\) between consecutive squares, controls the coordinates, and excludes the axes. The proof counts Gaussian-integer fibers by splitting odd primes and using multiplication by \(1+i\) for the even norm. Sign changes and coordinate interchange recover the exact count in both parity cases. The public reply suggested completing the square and Gaussian factorization. The exact count and the proof of the cutoff are given here. [Source reply](https://mathoverflow.net/questions/516332/number-of-divisors-of-n2-m2-from-number-of-solutions-to-n2-4yym-x2/516333)

`Challenge.lean` states the original conjecture and the extension over all nonnegative integer pairs. `Solution.lean` proves those assertions using `DivisorCount.lean`. The accompanying Chinese mathematical note also discusses the exact formula for arbitrary odd \(m\) and the boundary at \(n=\lfloor m^2/2\rfloor\). [Mathematical note](proof.md)

With Lean 4.35.0 and the pinned Mathlib cache available, build and independently replay the proof modules as follows.

~~~sh
lake build
lake env leanchecker DivisorCount
lake env leanchecker Solution
~~~

The Challenge declarations are the statement inputs to Comparator. The Solution contains complete kernel-checked proofs of both declarations.

Ranbaixin maintains this project. Codex from the OpenAI GPT-6 family carried out the mathematical derivation, Lean formalization, and replay. The metadata records source credits, scope, and review status. [Formalization metadata](formalization.yaml)

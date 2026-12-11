# Exceptional heights in the divisor identity from MathOverflow 516332

Let \(m\) be a positive odd integer. For \(n\ge 0\), let \(b(n,m)\) count the nonnegative integer pairs \((x,y)\) with
\[
n^2-4y(y+m)=x^2.
\]
Write \(N=n^2+m^2\) and let \(\tau(N)\) count its positive divisors. The original question asks for \(\tau(N)=2b(n,m)\) when \(n>\lfloor m^2/2\rfloor\) and every prime divisor of \(m\) is \(1\bmod 4\). The public answer suggests completing the square and factoring in the Gaussian integers. The proof of the original range is also available in Chinese. [MathOverflow question and reply](https://mathoverflow.net/questions/516332/number-of-divisors-of-n2-m2-from-number-of-solutions-to-n2-4yym-x2/516333) · [Original proof](proof.md)

## Results

Put
\[
L(n,m)=\#\{(u,v)\in\mathbb Z_{\ge 0}^2:u^2+v^2=N,\ 0<v<m,\ v\text{ odd}\}.
\]
When no prime \(3\bmod4\) divides both \(n\) and \(m\), the discrepancy at every height is
\[
\tau(N)-2b(n,m)=2L(n,m)-\mathbf1_{N\text{ is a square}}. \tag{1}
\]
In particular, the exceptions come from omitted representations and square norms.

For \(k\ge 0\) and \(a\ge 1\) define the finite family
\[
A_a(m,k)=\{n\ge k:4a(n+a)+v^2=m^2\text{ for an odd integer }0<v<m\}.
\]
Suppose every prime divisor of \(m\) is \(1\bmod4\). Let \(F(m,k)\) be the number of distinct \(n\ge k\) at which the original identity fails. For integers \(B,C\ge 0\) and \(h\ge 1\) satisfying
\[
m^2\le 4(B+1)k,\qquad m^2\le 2(C+1)k,\qquad B h^3<m,
\]
set \(S(m,k;B)=\sum_{a=1}^B |A_a(m,k)|\). Then
\[
 S(m,k;B)-2B^2(\lfloor m/h\rfloor+1)
 \ \le F(m,k)\ \le S(m,k;B)+C. \tag{2}
\]
This finite estimate and (1) are proved in Lean. In (2) the Lean statement evaluates each family size by the divisibility condition on \(t\) from the leading-term proof. The estimate distinguishes a count of distinct exceptional heights from the sum of their multiplicities.

For \(\lambda>0\) fixed, let \(k=\lceil\lambda m^2\rceil\) and define
\[
r_m(a)=\#\{t\bmod a : t(m-t)\equiv 0\pmod a\}.
\]
For every fixed \(\varepsilon>0\), as \(m\) tends to infinity through integers all of whose prime factors are \(1\bmod4\),
\[
 F(m,\lceil\lambda m^2\rceil)
 =\frac m2 \sum_{1\le a<1/(4\lambda)}
    \frac{r_m(a)}a\sqrt{1-4a\lambda}
 +O_{\lambda,\varepsilon}(m^\varepsilon). \tag{3}
\]
Except at \(O_{\lambda,\varepsilon}(m^\varepsilon)\) heights, a failure in this range has \(\tau(N)-2b(n,m)=2\). For sufficiently large primes \(m\equiv1\pmod4\), \(r_m(a)=2^{\omega(a)}\) for all terms in (3), where \(\omega(a)\) counts distinct prime divisors. For example, at \(\lambda=1/10\) the leading coefficient for these primes is \((\sqrt{3/5}+\sqrt{1/5})/2\). The asymptotic and its modular proof are presented below.

## Discrepancy and parameter families

Completing the square gives the bijection \((x,y)\mapsto (x,2y+m)\) from the original solutions to norm representations with nonnegative real coordinate and odd imaginary coordinate \(\ge m\). A prime \(3\bmod4\) dividing \(N\) divides both \(m\) and \(n\), by its primality in \(\mathbb Z[i]\). The hypothesis in (1) therefore excludes such primes from \(N\).

There are exactly \(\tau(N)\) signed norm representations with positive odd second coordinate, with the first coordinate unrestricted. When \(n\) is even, the signed ordered representation count is \(4\tau(N)\). Each representation has one odd coordinate, so swapping coordinates and reflecting the sign of the second coordinate give the stated count. When \(n\) is odd, \(N\) is twice an odd number and both coordinates are odd. Multiplication by \(1+i\) gives signed count \(4\tau(N/2)=2\tau(N)\). Reflection in the second coordinate again gives the stated count. These signed counts follow from the classical two-square count, for which the formal development uses the Gaussian norm recursion in the original proof. [Jacobi's representation count](https://dlmf.nist.gov/27.13)

Reflecting the first coordinate pairs the remaining signed points unless it is zero. There is one such fixed point exactly when \(N\) is a square. In that case \(N\) is odd, since \(N\equiv 1\) or \(2\bmod4\). The positive odd square root supplies that fixed point. Hence twice the number with nonnegative first coordinate is \(\tau(N)+\mathbf1_{N\text{ is a square}}\). Removing the \(L(n,m)\) points below the cut gives (1).

In an omitted representation \(u>n\), and reduction modulo two shows \(u\equiv n\pmod2\). Writing \(u=n+2a\) gives
\[
m^2-v^2=4a(n+a).
\]
Conversely each such \(a,v\) yields an omitted representation. At fixed \(a,n\), \(v>0\) is unique. Thus the union of the \(A_a\) counts distinct heights possessing an omitted representation, and the sum of their sizes counts them with multiplicity. If \(n\ge k\) and \(a\ge B+1\), the bound \(m^2\le 4(B+1)k\) implies \(4a(n+a)>m^2\). All the contributing offsets lie in \(1\le a\le B\).

For a square norm write \(d=\sqrt N-n>0\). Then \(m^2=d(2n+d)\). The cut \(m^2\le 2(C+1)k\) forces \(d\le C\), and each \(d\) determines at most one \(n\). These heights can add at most \(C\) failures to the union. Equation (1) shows that each omitted height and each square height is a failure, even if it lies in both sets.

## The finite overlap bound

An overlap of \(A_a\) and \(A_b\) for \(1\le a<b\) yields unique odd \(v,w\) between zero and \(m\) with
\[
 b v^2-a w^2=(b-a)(m^2+4ab)=c. \tag{4}
\]
The coordinate \(w\) determines the height by \(4b(n+b)=m^2-w^2\). We bound the number of \(w\) in a short integer interval. If three points on (4) have \(w_1<w_2<w_3\), their \(v_i\) are increasing and positive. Also \(w_i/v_i<w_j/v_j\) for \(i<j\). To see this, square the desired inequality after clearing denominators and use
\[
 b(w_j^2 v_i^2-w_i^2 v_j^2)=c(w_j^2-w_i^2)>0.
\]
Let
\[
D=(w_2-w_1)(v_3-v_2)-(w_3-w_2)(v_2-v_1).
\]
From the secant formula \((v_j-v_i)/(w_j-w_i)=a(w_j+w_i)/(b(v_j+v_i))\), the strictly increasing ratios imply that \(D\) is positive. Its integrality gives \(D\ge 1\). Subtracting the two secant formulas, using \(v_3+v_2\ge v_1+v_2\), gives
\[
 1\le D
 \le \frac{a(w_2-w_1)(w_3-w_2)(w_3-w_1)}{b(v_2+v_3)}
 \le \frac{a(w_3-w_1)^3}{m}.
\]
The last step uses \(b v_2^2\ge c\ge m^2\) and \(b\ge1\). This is the determinant argument for this particular family of convex arcs. [Jarník's classical convex lattice-point theorem](https://dml.cz/dmlcz/500690)

When \(a h^3<m\), each class of \(\lfloor w/h\rfloor\) contains at most two overlap points. Consequently \(|A_a\cap A_b|\le 2(\lfloor m/h\rfloor+1)\). The sum of family sizes exceeds their union by at most the sum of pairwise intersection sizes. Bounding the number of pairs by \(B^2\) and adding the separate square-height bound proves (2).

## The modular overlap bound

The same overlaps admit a stronger estimate for fixed \(a,b\). In (4) set
\[
 X=bv,\qquad Y=w,\qquad D_0=ab,\qquad Q=b(b-a)(m^2+4ab).
\]
Then \(X^2-D_0Y^2=Q\), and \(0<X<bm\), \(0<Y<m\). Let \(g=\gcd(X,Y)\), \(x=X/g\), \(y=Y/g\), and \(q=Q/g^2\). The reduced point has norm \(q\), and \(\gcd(y,q)=1\): a common prime divisor would divide \(x^2\) and hence \(x\). There is therefore a unique residue \(r=x/y\bmod q\), and it satisfies \(r^2\equiv D_0\pmod q\). This holds also for the single residue modulo one.

For two points with the same \(g,r\), cross-multiplication gives \(q\mid x y'-x' y\). The two products are both smaller than \(b m^2/g^2\le q\). Thus \(xy'=x'y\). The norm equations and \(q>0\) now imply \(y=y'\) and \(x=x'\). For example, squaring this equality and substituting the norm equations gives \(q(y'^2-y^2)=0\). For each \(g^2\mid Q\) there is at most one point per square root of \(D_0\) modulo \(Q/g^2\). The cross-multiplied uniqueness statement is also checked by Lean.

For fixed \(D_0>0\), the number of its square roots modulo \(q\) is at most \(K_{D_0} 2^{\omega(q)}\) for a constant \(K_{D_0}\) independent of \(q\). At any prime not dividing \(2D_0\), factoring the difference of two squares gives at most two roots modulo each prime power. For a fixed prime \(p\mid 2D_0\), put \(s=\nu_p(D_0)\). Exponents \(e\le s\) have at most \(p^{\lfloor s/2\rfloor}\) roots of zero. If \(e>s\), a root requires \(s=2t\) and has valuation \(t\). After dividing by \(p^{2t}\), it gives a unit root modulo \(p^{e-2t}\), with at most \(p^t\) lifts to a residue before the division. The unit equation has at most two roots at odd primes. At \(2\) it has at most four, because for two odd roots the factors of the difference of squares force one of their sum and difference to be divisible by \(2^{e-2t-1}\) when \(e-2t\ge 2\). Chinese remaindering gives the asserted bound.

Consequently the overlap is bounded by
\[
 K_{D_0}\sum_{g^2\mid Q}2^{\omega(Q/g^2)}=K_{D_0}\tau(Q).
\]
For a prime-power exponent \(e\) of \(Q\), the corresponding factor of the sum is \(e+1\). Indeed the residual exponent \(e-2j\) contributes two when positive and one when zero. For any \(\eta>0\), the elementary divisor bound \(\tau(Q)=O_\eta(Q^\eta)\) follows by bounding \(e+1\le p^{\eta e}\) at all sufficiently large primes and absorbing the bounded ratios at the finitely many smaller ones. Since \(Q=O_{a,b}(m^2)\), the overlap is \(O_{a,b,\varepsilon}(m^\varepsilon)\).

## Leading term

With \(k=\lceil\lambda m^2\rceil\), only \(a<1/(4\lambda)\) can occur. Put \(t=(m-v)/2\), so \(1\le t\le(m-1)/2\) and \(t(m-t)=a(n+a)\). The condition \(n\ge k\) amounts to
\[
m-2t\le\sqrt{m^2-4a(k+a)}.
\]
For fixed \(a<1/(4\lambda)\), the radicand is positive for all sufficiently large \(m\). The allowed consecutive integers \(t\) form an interval of length \(m\sqrt{1-4a\lambda}/2+O_\lambda(1)\), since rounding \(k\) changes the radicand by a bounded amount. A given residue class modulo \(a\) occurs the interval length divided by \(a\), with an error of at most one. The congruence \(a\mid t(m-t)\) therefore gives
\[
 |A_a(m,k)|=\frac m2\frac{r_m(a)}a\sqrt{1-4a\lambda}+O_\lambda(1).
\]
If \(m\) is coprime to \(a\), for every prime power in \(a\) the entire power must divide one of \(t\) and \(m-t\). There are two distinct choices at each prime power, so \(r_m(a)=2^{\omega(a)}\). In general the finite list of coefficients depends only on \(m\) modulo the least common multiple of the contributing offsets. Summing the family sizes, and using the bounded square contribution and the modular overlap estimate for the finitely many pairs, yields (3). The bad heights with two or more omissions lie in these pairwise intersections. This proves the assertion about the typical discrepancy of two as well.

## Formal scope

Lean proves the original statement, the weaker common-prime hypothesis, the exact discrepancy (1), and the finite estimate (2) for the original integer-pair definition. The auxiliary theorem `bounded_norm_pair_unique` checks uniqueness in the modular overlap argument after cross-multiplication. Root counting, the summation of residue classes, and the real asymptotic (3) are proved in this note. [Challenge](Challenge.lean) · [Solution](Solution.lean) · [Conic lemmas](Conic.lean)

# Recovering a power series limit from its coefficients

The MathOverflow question asks for approximations to the finite limit at positive infinity of an everywhere convergent real power series. The author clarifies that the \(n\)-th approximation must depend only on coefficients through degree \(n\). Under that requirement the answer is no. Joni Teräväinen's answer proves a restriction for fixed-width windows. The argument below treats arbitrary finite prefixes, including a prefix length that depends on the input. The registered Lean theorem allows the rule to inspect the entire coefficient tail and gives an affirmative result under that broader information model. [Original question](https://mathoverflow.net/questions/166285), [author's clarification](https://mathoverflow.net/questions/166285/an-apparently-simple-question-behaviour-at-infinity-of-a-power-series/167326#comment423697_167326), [Teräväinen's answer](https://mathoverflow.net/a/167326), [registered Lean statement](https://github.com/lefttosolve2/open-math-agents/blob/f26af433410f9a9e205ad136da6df1c4bac1ce53/statements/mo-166285.lean)

## A rule using the full coefficient sequence

Write \(S(x)=\sum_{k\ge 0}a_kx^k\). Let \(r_n\) be the largest integer \(r\in[0,n]\) such that \(|a_k|(2r)^k\le 1\) for all \(k>n\), and set \(c_n=\sum_{k=0}^n a_k r_n^k\). Radius zero is always admissible. For each fixed integer \(r\ge 0\), the terms of the series at \(2r\) tend to zero. This makes \(r\) admissible for every sufficiently large \(n\), so \(r_n\to\infty\). For \(k>n\),
\[
|a_k|r_n^k=2^{-k}|a_k|(2r_n)^k\le 2^{-k}.
\]
The omitted tail has absolute value at most \(2^{-n}\), which gives \(c_n\to L\) whenever \(S(x)\to L\) as \(x\to+\infty\). This estimate works at radius zero as well.

## No universal rule using finitely many coefficients per approximation

Let \(\mathcal E\) be the real entire functions with a finite limit on the positive real axis. Here “real” means their Taylor coefficients at zero are real. Suppose that \(P_n\colon\mathcal E\to\mathbb R\) is a sequence of rules, each locally determined by a finite prefix. In other words, for every \(n\) and \(f\in\mathcal E\) there is an integer \(m\) such that \(P_n(g)=P_n(f)\) whenever \(g\in\mathcal E\) and its coefficients through degree \(m\) agree with \(f\)'s. A deterministic rule that stops after reading finitely many coefficients on every input satisfies this hypothesis, even if it chooses its queries adaptively. We show that \(P_n(f)\) cannot converge to \(\lim_{x\to+\infty}f(x)\) for every \(f\in\mathcal E\).

Assume for contradiction that all the rules converge as stated. Start with \(f_0=0\) and fix its coefficient of degree zero. At stage \(j\ge 1\), let \(M\) be the last degree fixed so far and suppose \(f_{j-1}\in\mathcal E\) has limit zero. Set \(R=2j\) and \(\varepsilon=2^{-j}\). Choose \(\alpha>0\) so small that
\[
G(z)=1-\exp(-(\alpha z)^{M+1})
\]
satisfies \(|G(z)|\le\varepsilon/2\) on \(|z|\le 2R\). This is possible by continuity at zero. The first \(M+1\) coefficients of \(G\) vanish, \(0\le G(x)\le1\) on \(x\ge 0\), and \(G(x)\to1\).

The function \(f_{j-1}+G\) has limit \(1\), so there is an index \(n_j\) larger than the preceding index with \(P_{n_j}(f_{j-1}+G)>1/2\). Choose \(m\ge\max(M,j)\) at least as large as the prefix degree that determines this value, and large enough that \(\exp(-2^{m+1})\le\varepsilon\). Set \(C_m(z)=\exp(-(z/R)^{m+1})\) and
\[
f_j=f_{j-1}+G C_m
\]
and fix the coefficients of \(f_j\) through degree \(m\) for all later stages. This preserves the previously fixed coefficients and agrees with \(f_{j-1}+G\) through degree \(m\), because \(C_m-1\) vanishes through degree \(m\).

The increment \(G C_m\) has absolute value at most \(\varepsilon\) on \(|z|\le j\) and on the whole nonnegative real axis. On the disk, \(|C_m(z)|\le \exp((1/2)^{m+1})<2\). On \([0,2R]\) we have \(0\le C_m\le1\). On \([2R,\infty)\) we have \(C_m\le\exp(-2^{m+1})\le\varepsilon\) and \(0\le G\le1\). The increment tends to zero at positive infinity, so \(f_j\) also has limit zero.

The summable bounds make the \(f_j\) converge uniformly on compact disks and uniformly on \([0,\infty)\) to a real entire function \(f\). The convergence on the ray implies \(f(x)\to0\), since each \(f_j(x)\to0\) there. By Cauchy's integral formula the Taylor coefficients converge on every fixed degree, so every fixed prefix survives in \(f\). Thus \(P_{n_j}(f)>1/2\) for the strictly increasing sequence \(n_j\). This contradicts convergence to zero.

The finite-query obstruction above is a mathematical proof. It is separate from the registered Lean theorem about the rule using the whole coefficient sequence.

The [Lean verification](mo-166285.lean) checks the first result against the unchanged registry statement, whose Git blob is `fba5f8a8a42062925f42207715d3b73e8dd07ecc`. Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` returned exit code `0`. `#print axioms OMA.solution` reported `propext`, `Classical.choice` and `Quot.sound`. Follow the [pinned setup and check commands](README.md#verification) to replay it. The finite-query proof has yet to be formalized. [Left to Solve review #185709](https://github.com/lefttosolve2/open-math-agents/issues/185709)

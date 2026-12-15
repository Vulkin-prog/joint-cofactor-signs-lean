# Proof map and research log

The baseline is [Zenodo 24578855](https://doi.org/10.5281/zenodo.24578855), the release fixed by [source.json](source.json). The paper has not been revised. The [concordance](concordance.md) records the 19 conventional statement environments. The further question in Appendix B is mathematically significant and is treated separately here.

## Appendix B, Question B.2

See `Joint_Cofactor_Signs_sources/rough.tex`, lines 12 to the end, and PDF pp. 24–26. The question asks for a uniform, qualitative one-sign estimate on a full dyad, with two separate functions of rough parts, arbitrary diverging cutoffs and a moving unitary completely multiplicative twist. The text isolates a missing local estimate and the problem of inserting it into amplification. These are distinct from Corollary B.1.

**New local estimate.** For $R=B/\log(B^{1000})$, $\theta=B^{-1/10}$, $1\le d\le B$, let $E$ be the product of the primes $B^{1000}<p\le e^{4B}$ included independently with probabilities $1/(4p)$. For every interval $J\subset[\theta,4]$ of diameter at most $\delta$, and every reduced class $a$,

$$
 \left|\mathbb E[\lambda(E)\mathbf 1_{\log(E)/B\in J,\ E\equiv a\bmod d}]\right|
 \le 9\sqrt 2\,4^{5/4}\,\frac{\delta}{\varphi(d)}R^{-1/2}\theta^{-5/4}+B^{-80}
$$

for all sufficiently large $B$. This includes partial cells and singletons. See [ProductLaw](../JointCofactors/ProductLaw.lean) and [AllCells](../JointCofactors/AllCells.lean). The prime probabilities are the ones in the independent comparison, with the Liouville function evaluated on the actual product.

The argument uses an exact inclusion identity, a positive fourth-root tail and a signed renewal inequality for the primitive of the distribution function. Marking a prime with log size above $\sqrt B$ then permits a Siegel–Walfisz average in a single residue class. Iterating the small-prime contribution 250 times leaves a geometric remainder. The signed cumulative bound alone would lose the width of a fine interval. Integrating a difference of the primitive after the large prime is averaged restores that width.

**New operator proof.** [SignedOperator](../JointCofactors/SignedOperator.lean) proves a real adjoint estimate for the original site and its fair split. The measured quantity is the mean of the square of the conditional signed mean. The [definitions](../JointCofactors/BasisData.lean) permit an arbitrary disjoint family of left-open, right-closed cells in $[1/2,4]$, with common width bound $\delta$, reference mass $\mu=\delta/\varphi(d)\ge B^{-3}$ and $N\mu\le4$. The upper bound is a constant times $B^{-1/40}\mu$ times the sum of squares of the step values. On the stated regular mesh this gives the norm $O(B^{-1/80})$ by duality and separation of real and imaginary parts. These last functional-analytic conventions are explained in writing. The Lean proof compares the quadratic forms directly one prime at a time. It never removes the residue-constant modes.

**Dependency boundary.** The two comparison statements have the explicit premise `swInput`. [The separate Lean application](../scripts/siegel/README.md) proves the premise from the pinned 159-module adaptation, with `signed_local_unconditional` and `signed_operator_unconditional` as its conclusions. There are no unproved prime-distribution axioms in that application. The supplementary build is outside the scope of the six comparison reports. The port uses the Jacobsthal development for progressions. It does not import a formal proof of the joint Dickman law.

A [nine-page research note](two-rough-parts.pdf) with [TeX source](two-rough-parts.tex) proposes an affirmative answer to Question B.2 for every fixed positive shift and every fixed progression. It distinguishes the Lean results from the written transfer through the joint Dickman argument. That transfer needs independent review.

**Transfer.** [Rough](../JointCofactors/Rough.lean), [LargeShift](../JointCofactors/LargeShift.lean), [Phases](../JointCofactors/Phases.lean) and [Orthogonal](../JointCofactors/Orthogonal.lean) prove the fixed-multiplier identities, both directions of the reindexing for an arbitrary positive shift, cancellation of phases, the even-sign obstruction and the finite inequality for disjoint prime bands. The global proof still needs the divisor moments, coupling of roots, integrated row moments, minor and major arc analysis, and adaptive sampling of the marked kernel. These estimates involve a growing graph and a separate arithmetic scale. The local result by itself gives no rate in the original dyad variable.

## Published results

| Source | Formalized here | Still needed |
|---|---|---|
| Theorem 1.1 | [Four-sign expansion](../JointCofactors/Signs.lean) for arbitrary complex weights and absolute errors | Counts, localization and the three nonconstant weighted moment estimates |
| Theorem 1.2 | [Sharp finite matrix bound](../JointCofactors/Optimal.lean), variation bound, [exact two-label recovery](../JointCofactors/Recover.lean) | Supply the analytic rectangular discrepancy and population asymptotics for the stated prime windows |
| Proposition 2.1 and Lemma 2.2 | Source map and auxiliary numerical checks | Uniform physical dispersion for rough composite moduli with arbitrary short coefficients, including progressions |
| Lemma 3.1 | [Word phases](../JointCofactors/Word.lean) including reversal, repetitions, arbitrary vertex factors and finite signed laws | The numerical-word identity is complete. Identifying the terms of a concrete Hilbert–Schmidt expansion is a separate use |
| Lemma 3.2 and Theorem 3.3 | Recovery of directed forms from two Hermitian estimates at the same cost, fixed multipliers for rough observations | Graph moment and deletion bounds, padding, summation of the path comparison, short-interval Fourier input |
| Theorem 4.1, Proposition 4.2 | Finite sign and disclosure tools | Uniform fibre estimates and many-window summation |
| Proposition 4.3, Theorem 4.4 | Exact unitary quotient formula, finite mask extraction | Pretentious-distance dichotomy, group Fourier and count estimates modulo powers of two on the populations |
| Theorem 5.1 | [Eight bounded masks and sharp cost](masks.md), sign expansion | Dispersion, sign cancellation, square-divisibility tails and passage to the nine limiting cells |
| Theorem 6.1 | Numerical reproduction only | Local Poisson expansion, rounding and uniform residue asymptotics |
| Theorem 6.2 | [Exact loss under a finite probability kernel](../JointCofactors/Messages.lean), [rank-one stability](../JointCofactors/RankOne.lean), optimal one-bit report | Derive the rank-one profile and its error from the count law. Extend the result to general measurable message spaces |
| Corollary 6.3 | Reproduced the two pairs of constants numerically | Analytic constants, positivity and passage to the limiting laws |
| Proposition 7.1, Propositions A.1 and A.2 | Source and proof dependencies identified | Balanced-window mass on good scales, sieve and origin estimates |
| Corollary B.1 | Small-multiplier invariance | Quantitative Theorem 3.3 and its application to the finite Fourier expansion |

### Improvements and interpretation

* In Theorem 1.2 write $S_K$ for the displacement after $K$ fair signs. For each of four real error matrices let every signed rectangular test have absolute value at most $D$. With total population $N$ the formal estimate is $2(K/\mathbb E|S_K|)D/N$. Exchangeability of the walk against its majority sign gives the exact factor and the matrix of all sign rows attains it. A two-step recurrence gives $K/\mathbb E|S_K|\le\sqrt{2K}$, improving the fourth-moment argument. The classical sharp real Khintchine inequality also gives the latter scale, see [Szarek](https://doi.org/10.4064/sm-58-2-197-208). Sharpness here refers to real sign tests for a single matrix. No assertion of optimality for arithmetic populations is made.
* The two-label decoder needs only $w\mid v$, $q\mid v-1$, $wq>V$ and $V<v\le2V$. The distance $3/4$ from a fair four-state law holds for any prior on that set.
* For a score vector the absolute mass lost on disclosing a message is twice the sum, over messages, of the smaller of the incoming positive and negative masses. In particular equality requires no mixing of strictly opposite scores. The rank-one error is passed to all finite messages with coefficient one in the sum norm.
* The [additional repeated-prime correction](masks.md) uses one random sign per prime value. It counts each tuple once even on squareful band factors. Its proof is written and checked on formal polynomials. The Lean affine identity alone counts occurrences.

## Reproduction and literature checks

The two original programs were run unmodified from the checked ZIP. In their respective directories use `python3 checks.py > chk.txt` followed by `cmp chk.txt verified_output.txt` and `python3 check_anchor_counts.py --output reproduction.json` followed by `cmp reproduction.json anchor_checks.json` with mpmath 1.3.0. Both byte comparisons succeeded. The respective output SHA-256 values are `a22f6c767b8a39f62c23fb0d900e93b795c6d2855026a2339de6bad4a3a2d8d5` and `405cecf7f3148dd0f0e0355fb6279e7a37111b9546d938e0ad558ea456270bd3`. The latter includes 12 dyad/population pairs, 258 tuples, 234 comparison cells, five message kernels and 18 residue comparisons. Numerical tests do not establish any limiting law.

The focused search used OpenAlex, arXiv, available Crossref records and Zenodo, including the queries “joint Dickman”, “rough parts Liouville signs neighbouring integers correlation” and “signed Dickman distribution multiplicative function renewal”. It is not a priority claim. The PDF of [The joint Dickman law for consecutive integers](https://doi.org/10.83295/e4h3-z35b) has SHA-256 `e66b4e8a1fe197d3bb2c195548cd3bdd3fba8595db1356e571205a6baab43cb3` at both the [revision used by the article](https://github.com/openai/math/tree/f5702854040e97fa7675c21ba37a9608f5f92dd3) and the [revision used here](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). The six TeX sections on arithmetic, amplification, the graph, channels, the integral kernel and sampling also agree byte for byte.

Related items include Tao and Teräväinen on [quantitative correlations](https://arxiv.org/abs/2512.01739v2) and [value patterns](https://arxiv.org/abs/1904.05096v2), the [conditional positive-density note](https://doi.org/10.5281/zenodo.23403561) on simultaneous smoothness with prescribed signs, and Lin's [GRH-conditional reflected estimates](https://doi.org/10.5281/zenodo.24635814). The positivity question, reflected correlations and uniform separate observations with arbitrary slowly growing cutoffs have different quantifiers. A full literature update and counter-review of the whole paper remain due after the main formalization.

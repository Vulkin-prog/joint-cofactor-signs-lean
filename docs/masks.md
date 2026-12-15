# Two bands of combined degree at most three

In Section 5 the lists $L,R$ contain the prime factors in the two bands, with multiplicity. Each entry has a mark $z_p$ of modulus at most one. The bands are disjoint. The printed argument for Theorem 5.1 discards origins divisible by a square of a band prime and uses two fourth-root filters followed by a third filter restoring the degree. Here is a shorter calculation. It also gives an optional exact treatment of repeated primes.

## Eight bounded multiplicative masks

Write $M_{s,t}(L)=\prod_{p\in L}(s+t z_p)$ and $O_s=(M_{s,2/3}-M_{s,-2/3})/2$. Every such prime value lies in the closed unit disc for $s=\pm 1/3$. Put value one on primes outside the bands. For $|L|+|R|\le3$,

$$
 \Big(\sum_{p\in L}z_p\Big)\Big(\sum_{p\in R}z_p\Big)
 =\frac92 O_{1/3}(L)O_{1/3}(R)-\frac94 O_{-1/3}(L)O_{-1/3}(R).
$$

The two nonempty lists have lengths $(1,1),(1,2)$ or $(2,1)$. For lengths $0,1,2$ the odd parts are $0,2z/3,2s(z+z')/3$. This is [mixed_extraction](../JointCofactors/Extraction.lean). The sum of the absolute coefficients is $27/4$.

This cost is sharp among uniform affine masks, even with separate parameters in each band. Indeed for a combination with coefficients $c_i$ and prime maps $s_i+t_i z$ and $u_i+v_i z$ the two cubic profiles force

$$
 \sum_i c_i t_i v_i s_i=\sum_i c_i t_i v_i u_i=1.
$$

The bound on the entire closed unit disc is equivalent to $|s_i|+|t_i|\le1$ and similarly in the second band. With $a=(|s_i|+|u_i|)/2$ one has $|t_i v_i(s_i+u_i)|\le2a(1-a)^2\le8/27$. Adding the two constraints proves the lower bound. See [mask_minimum](../JointCofactors/MaskCost.lean). This is a coefficient cost, with no claim about the fewest masks possible.

## Optional exact correction for distinct divisors

A tuple in the article chooses prime **values**. For a repeated prime the two-list formula counts its two occurrences. The exceptional-set bound in the article is sufficient. The following additional argument removes the discrepancy identically using two signed averages.

Fix any square root $w_p^2=z_p$. Choose an independent uniform sign $e_p$ **per prime**, shared by its occurrences. Define $A(L)=\prod_{p\in L}e_p w_p$ and $B(R)=\prod_{p\in R}z_p$. Subtract from the right side of the displayed extraction the expression

$$
 D(L,R)=\mathbb E_e\left[
 \frac{1-i^{|L|}}2 A(L) \frac{1-(-1)^{|R|}}2 B(R)
 \right]
$$

and also $D(R,L)$. Expanding the two scalar differences expresses each correction as four averages of completely multiplicative masks with sum of absolute coefficients one. In a fixed dyad the relevant set of primes is finite. Uniform estimates pass through the expectation by the triangle inequality with no cost depending on its size.

The first average vanishes unless every prime in $L$ occurs an even number of times. The rotation difference kills the empty list, and the second difference requires odd $|R|$. Thus the only surviving case is $L=(p,p),R=(q)$, when the correction is exactly $z_p z_q$. The reversed correction handles the other order. The resulting formula counts each distinct cross-band pair once for every origin, at coefficient cost at most $35/4$. The correction is a written argument. [An exact polynomial check](../scripts/check_masks.py) verifies 84 multisets over six formal labels and averages all needed signs. It is separate from the Lean proof of the multiplicity formula.

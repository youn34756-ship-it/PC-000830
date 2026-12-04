# Weak-disorder packing in the Gaussian identity-specialist consumer–resource model

**Physics Commons PC-830 (PC-000830): mathematical proof of the machine-checkable target**

**Status:** Mathematical proof, using Gordon's Gaussian min–max comparison theorem. The exact registered PC-830 target now has a separate full Lean proof, including successful comparator and kernel replay (see README.md). The explicit numerical threshold and the stronger limit as disorder tends to zero in this manuscript are not part of the validated formal theorem. This addresses the precise fixed-disorder target of the official checker, not an exhaustive classification of every structured consumer–resource ensemble.

## Abstract

We prove that the externally supplied identity-specialist consumer–resource model with square signed Gaussian preference matrix
\[
 C_M=I_M+M^{-1}{\bf1}{\bf1}^{T}+\sigma M^{-1/2}Z_M
\]
and common maintenance cost \(m=1/10\) has a deterministic limiting fraction of surviving species at every sufficiently small fixed positive disorder strength. The limit is strictly greater than one half; in fact it tends to one as \(\sigma\downarrow0\). The proof uses convex duality, an auxiliary population saddle point on a two-dimensional Gaussian probability space, and two applications of Gordon's one-sided Gaussian min–max comparison. Introducing explicit nonnegative invasion slacks permits exact support recovery despite the discontinuity of the indicator of positive abundance. No cavity approximation, assumption of nonnegative Gaussian coefficients, or disorder strength depending on the system size is used.

## 1. Statement and finite-dimensional equilibrium

Write \(m=1/10\), and for each \(M\ge1\) let \(Z_M\) have independent standard normal entries. An equilibrium in this paper means
\[
 R>0,\quad N\ge0,\quad CR\le m{\bf1},\quad
 N_i((CR)_i-m)=0,\quad
 R_\alpha(1+(C^TN)_\alpha)=1.
 \tag{1}
\]
Inequalities on vectors are componentwise. Define \(\phi_M=M^{-1}\#\{i:N_i>0\}\).

**Theorem.** There is a constant \(\sigma_0>0\) such that for every fixed \(0<\sigma<\sigma_0\) there exists a deterministic \(\rho(\sigma)\in(1/2,1]\) with
\[
 \phi_M\longrightarrow \rho(\sigma)\qquad\text{in probability}.
 \tag{2}
\]
The equilibrium exists for every real \(C\) and is unique when \(C\) is invertible. For \(\sigma>0\), \(C_M\) is invertible almost surely at every \(M\). In addition, \(\lim_{\sigma\downarrow0}\rho(\sigma)=1\).

Set \(f(x)=x-\log x\) for \(x>0\), and \(f(x)=+\infty\) otherwise. The problem
\[
 \min_{R>0,\ CR\le m{\bf1}}\sum_{\alpha=1}^M f(R_\alpha)
 \tag{3}
\]
has a strictly feasible point \(R=t{\bf1}\) for sufficiently small \(t>0\), even for signed \(C\). Since \(f\ge1\) and \(f(x)\to+\infty\) both as \(x\downarrow0\) and \(x\to\infty\), its finite sublevel sets are compact subsets of the positive orthant. The minimum exists and is unique by strict convexity. Slater's condition and the convex KKT theorem yield multipliers \(N\ge0\), and stationarity gives
\[
 1-1/R+C^TN=0.
\]
Together with complementary slackness this is exactly (1). Conversely, (1) implies the KKT conditions and optimality. If \(C\) is invertible then \(N=(C^T)^{-1}(1/R-1)\) is unique. Its determinant is a nonzero polynomial of the Gaussian entries (evaluate at \(Z_M=0\)), and a nonzero polynomial has a Lebesgue-null zero set. Thus \(C_M\) is almost surely invertible.

For later measurability, the minimizer of (3) is continuous in \(C\) at every finite matrix. Indeed, for \(C_k\to C\), the vectors \((1-\delta)R(C)\) for fixed \(0<\delta<1\) are strictly feasible for \(C\), hence feasible for all sufficiently large \(k\). They bound the objectives of \(R(C_k)\) uniformly. Compactness of sublevels, feasibility of limits, and then \(\delta\downarrow0\) show that every limit is the unique minimizer at \(C\). On the invertible locus \(N\) is also continuous. Thus the full-rank equilibrium packing events are Borel.

## 2. Normalization and the Gaussian comparison

For vectors in \(\mathbb R^M\) use
\[
 \langle x,y\rangle_M=M^{-1}x^Ty,\quad
 \overline x=M^{-1}\sum_i x_i,\quad
 q_x=\sqrt{\langle x,x\rangle_M},\quad
 F_M(r)=M^{-1}\sum_i f(r_i).
\]
Introduce an explicit invasion slack \(s=m{\bf1}-Cr\), with \(s\ge0\). The normalized primary Lagrangian is
\[
 P_M(r,s,n)=F_M(r)+\langle n,r+s+(\bar r-m){\bf1}\rangle_M
             +{\sigma\over M\sqrt M}\,n^TZ_Mr.
 \tag{4}
\]
Here the multiplier \(n\) is unrestricted in sign, because the new constraint is an equality. Later, minimization over \(s\ge0\) will enforce \(n\ge0\) and complementary slackness.

For positive constants \(K_R,K_S,K_N\) to be chosen, define the compact convex sets
\[
 \mathcal R_M=\{r:r_i\ge e^{-M^2},\ q_r\le K_R\},\quad
 \mathcal S_M=\{s:s_i\ge0,\ q_s\le K_S\},\quad
 \mathcal N_M=\{n:q_n\le K_N\}.
 \tag{5}
\]
The sets are nonempty for the constants below. By the convex–concave minimax theorem,
\[
 \Phi_M=\min_{\mathcal R_M\times\mathcal S_M}\max_{\mathcal N_M}P_M,
 \qquad
 -\Phi_M=\min_{\mathcal N_M}\max_{\mathcal R_M\times\mathcal S_M}(-P_M).
 \tag{6}
\]

We use only the one-sided Gaussian min–max theorem, so no convexity is required for the *restricted* sets employed in localization. For deterministic compact index sets and continuous deterministic term \(\psi\), it compares the lower tail of the Gaussian bilinear min–max with that of the auxiliary min–max replacing \(n^TZr\) by
\[
 \|r\|_2 g^Tn+\|n\|_2 h^Tr,
 \tag{7}
\]
where \(g,h\) are independent standard Gaussian vectors. Specifically,
\(\mathbb P(\mathrm{PO}<t)\le2\mathbb P(\mathrm{AO}\le t)\).
We also use this with additional deterministic coordinates \(s\) on the minimizing or maximizing side. This extension follows directly from the covariance proof of the same comparison: augment the primary Gaussian process by an independent scalar normal times \(\|r\|_2\|n\|_2\). The variances agree with those of (7); the covariance of the augmented primary process minus that of (7), for two indices, equals
\[
 (\|r\|_2\|r'\|_2-r^Tr')
 (\|n\|_2\|n'\|_2-n^Tn')\ge0.
\]
It vanishes when the minimizing index is fixed, regardless of the slack coordinates. Gordon's finite-index comparison therefore applies, compact nets give the continuous version, and conditioning the independent scalar normal to be nonpositive gives the factor two. Multiplying the Gaussian terms by a positive deterministic normalization does not change the comparison.

The resulting auxiliary Lagrangian in the forward orientation is
\[
 A_M(r,s,n)=F_M(r)+\langle n,r+s+(\bar r-m){\bf1}\rangle_M
       +\sigma q_r\langle g,n\rangle_M+\sigma q_n\langle h,r\rangle_M.
 \tag{8}
\]
In the reversed orientation the auxiliary has the distribution of \(-A_M\), by symmetry of \(g,h\) and transposition of the Gaussian matrix. We will bound both orientations from below, thereby obtaining two-sided localization without assuming that (8) is globally convex–concave.

## 3. A population saddle point

Let \(\gamma\) be the product law of two independent standard normal random variables \(g,h\). All functions in this section belong to the real Hilbert space \(H=L^2(\gamma)\). Write \(\langle x,y\rangle=\mathbb E[xy]\), \(\bar x=\mathbb E x\), \(q_x=\|x\|_{L^2}\), \(F(r)=\mathbb E f(r)\), and
\[
 G(n)=\langle g,n\rangle,\qquad H_0(r)=\langle h,r\rangle.
\]
The notation \(H_0\) denotes a functional, not the Hilbert space.

First omit the explicit slack and consider
\[
 L(r,n)=F(r)+\langle n,r\rangle+(\bar r-m)\bar n
        +\sigma q_r G(n)+\sigma q_n H_0(r).
 \tag{9}
\]
Temporarily restrict the domains to
\[
 \mathcal R=\{r\ge0:q_r\le K_R,\ H_0(r)\le0\},\quad
 \mathcal N_+=\{n\ge0:q_n\le K_N,\ G(n)\ge0\},
 \tag{10}
\]
where \(F\) is extended-valued as above. The signs ensure convexity and weak lower semicontinuity in \(r\), and concavity and weak upper semicontinuity in \(n\). The nonnegative cones, norm balls and sign halfspaces are weakly closed; bounded closed convex sets in a Hilbert space are weakly compact. The functional \(F\) is convex and lower semicontinuous in the norm topology (by the subsequence version of Fatou's lemma, using \(f\ge1\)), hence weakly lower semicontinuous.

### 3.1. Uniform bounds and existence

Take the positive bounded reference function
\[
 r_{\rm ref}={m\over8}(1-\tfrac12\operatorname{sgn}h),
 \quad d_0=-H_0(r_{\rm ref})={m\over16}\mathbb E|h|>0,
 \quad q_0=\|r_{\rm ref}\|,\quad F_0^{\rm ref}=F(r_{\rm ref}).
\]
In particular \(r_{\rm ref}+\bar r_{\rm ref}\le m/2\). For every \(n\ge0\), the inequality
\[
 \sigma q_0 G(n)\le {m\over4}\bar n+
      \sigma q_0 q_n\|(g-m/(4\sigma q_0))_+\|_2
\]
follows by splitting \(g\) at \(m/(4\sigma q_0)\) and using Cauchy–Schwarz. As \(\sigma\downarrow0\), the tail norm tends to zero. Choose \(\sigma_1>0\), with \(\sigma_1<1/6\), so that for every \(0<\sigma<\sigma_1\),
\[
 q_0\|(g-m/(4\sigma q_0))_+\|_2\le d_0/2.
\]
Then
\[
 L(r_{\rm ref},n)\le F_0^{\rm ref}-{m\over4}\bar n
                         -{\sigma d_0\over2}q_n.
 \tag{11}
\]
Choose a fixed \(K_R> \max\{1,q_0,2(F_0^{\rm ref}-1+3m)\}+1\), and, at each fixed \(\sigma\), choose
\[
 K_N>\max\{10,\ 2(F_0^{\rm ref}-1)/(\sigma d_0)\}+1.
\]
The choice of \(K_N\) depends on fixed \(\sigma\), never on \(M\).

The minimax equality for (9) on (10) follows from Sion's theorem, applied to the convex subset of \(\mathcal R\) where \(F<\infty\) and the weakly compact convex set \(\mathcal N_+\). The finite objective on these domains is separately weakly lower/upper semicontinuous and convex/concave, as specified above. The minimum is attained on \(\mathcal R\) by weak lower semicontinuity of the supremum, using the finite feasible reference point; the maximum of the infimum is attained on \(\mathcal N_+\) by weak upper semicontinuity. Thus there is a saddle \((r_*,n_*)\) of finite value \(V\). In particular \(r_*>0\) almost everywhere.

Since \(0\in\mathcal N_+\),
\[
 1\le F(r_*)\le V\le L(r_{\rm ref},n_*)\le F_0^{\rm ref}-\sigma d_0q_{n_*}/2.
 \tag{12}
\]
This proves \(q_{n_*}\le 2(F_0^{\rm ref}-1)/(\sigma d_0)<K_N\).

For any \(r\in\mathcal R\) with \(F(r)<\infty\), take \(n=r/q_r+2g_+\). This satisfies \(n\ge0\), \(q_n\le1+\sqrt2<3\), and \(G(n)\ge-1+2\mathbb E[g g_+]=0\). Moreover,
\[
 L(r,n)\ge F(r)+(1-3\sigma)q_r-3m.
\]
Here \(\langle n,r\rangle\ge q_r\), \(\bar r\bar n\ge0\), \(\bar n\le3\), and \(\sigma q_n H_0(r)\ge-3\sigma q_r\). At the saddle, this yields \(q_{r_*}\le 2(F_0^{\rm ref}-1+3m)<K_R\). Both norm bounds are therefore strictly inactive.

If \(n_*=0\), then \(r_*=1\) almost everywhere since that is the unique minimizer of \(F\) and is feasible in (10). A sufficiently small positive constant multiplier \(n\) has \(G(n)=0\) and increases \(L(1,n)\) by \((2-m)n>0\), a contradiction. Consequently \(q_{n_*}>0\); also \(q_{r_*}>0\).

### 3.2. Strict signs and scalar equations

We first show \(H_0(r_*)<0\). If \(H_0(r_*)=0\), the maximization in \(n\) is linear, with coefficient \(r_*+\bar r_*-m+\sigma q_{r_*}g\). This coefficient is strictly positive whenever \(g\) is sufficiently large and positive, because \(r_*\ge0\). Adding a small positive multiple of the indicator of such a tail set to \(n_*\) increases (9), preserves nonnegativity and \(G(n)\ge0\), and remains in the norm ball since it is inactive. This contradicts maximality.

Use the abbreviations
\[
 u=\bar r_*,\quad v=\bar n_*,\quad q=q_{r_*},\quad p=q_{n_*},\quad
 a={\sigma G(n_*)\over q}\ge0,\quad b={-\sigma H_0(r_*)\over p}>0.
 \tag{13}
\]
The resource sign and norm constraints are now inactive. First variation in \(r\), tested on bounded functions supported on sets where \(r_*\) is bounded above and away from zero, gives
\[
 1-1/r_*+n_*+v+a r_*+\sigma p h=0\qquad\text{almost everywhere}.
 \tag{14}
\]
These test sets exhaust the space, so the equality holds almost everywhere; the right-hand terms also show \(1/r_*\in L^2\).

For maximization in \(n\), the single scalar sign constraint \(G(n)\ge0\) admits a nonnegative Lagrange multiplier \(\mu\), with \(\mu G(n_*)=0\). To justify this step, use the ordinary convex multiplier theorem for one scalar inequality on the convex domain \(\{n\ge0:q_n\le K_N\}\); a small positive multiple of \(g_+\) gives strict feasibility. The norm constraint is inactive. Differentiability of the norm at \(n_*\ne0\) and the pointwise normal-cone condition of the nonnegative cone then give
\[
 n_*={\big(r_*+u-m+(\sigma q+\mu)g\big)_+\over b}.
 \tag{15}
\]
For example, the normal-cone condition follows by testing the derivative against arbitrary nonnegative \(L^2\) functions, and by testing both directions on sets where \(n_*>0\).

For fixed \(h\), inserting (15) in (14) gives the unique positive root \(r\) of
\[
 1-1/r+v+ar+\sigma p h+
             { (r+u-m+(\sigma q+\mu)g)_+\over b}=0.
 \tag{16}
\]
The left side is continuous, strictly increasing in \(r>0\), tends to \(-\infty\) at zero and to \(+\infty\) at infinity. As \(g\) increases the root is nonincreasing. By (14), \(n_*=1/r_*-1-v-a r_*-\sigma p h\), which is strictly decreasing as a function of \(r_*\); hence \(n_*\) is nondecreasing as a function of \(g\). It is nonconstant for each finite \(h\), since (15) implies it grows without bound as \(g\to+\infty\). For almost every \(h\) the conditional function is in \(L^2\) of the standard Gaussian. For a nonconstant nondecreasing function \(w\) of a nondegenerate continuous real random variable \(X\),
\[
 2\operatorname{Cov}(X,w(X))=
  \mathbb E[(X-X')(w(X)-w(X'))]>0
\]
with an independent copy \(X'\). Applying this conditionally and using integrability shows \(G(n_*)>0\). Therefore \(\mu=0\) and \(a>0\).

The scalar equations become
\[
 \begin{aligned}
 1-1/r_*+n_*+v+a r_*+\sigma p h&=0,\\
 n_*&=b^{-1}(r_*+u-m+\sigma q g)_+.
 \end{aligned}
 \tag{17}
\]
Together with (13), they characterize the saddle in deterministic Gaussian expectations.

### 3.3. Extend to an unrestricted signed multiplier and a slack

Define
\[
 c_*=r_*+u-m+\sigma qg,\qquad s_*=(-c_*)_+,\qquad
 d=-\sigma H_0(r_*)=bp>0.
 \tag{18}
\]
Then \(c_*+s_*=bn_*\), \(s_*\ge0\), and \(s_* n_*=0\) almost everywhere. Choose \(K_S>\|s_*\|+1\).

On the population domains \(r>0\) almost everywhere with \(F(r)<\infty\), \(s\ge0\), and \(n\) of either sign, consider
\[
 \mathcal A(r,s,n)=F(r)+
    \langle n,r+s+(\bar r-m)+\sigma q_r g\rangle
     +\sigma q_n H_0(r).
 \tag{19}
\]
At \((r_*,s_*)\), for every \(n\in H\),
\[
 \mathcal A(r_*,s_*,n)
 = F(r_*)+b\langle n,n_*\rangle-d q_n
 \le F(r_*).
 \tag{20}
\]
Equality holds at \(n_*\) and on its nonnegative ray. At fixed \(n_*\), \(G(n_*)>0\), so the dependence of (19) on \(r\) is convex (strictly convex because of \(F\)); the pointwise derivative (17) vanishes at \(r_*\). More explicitly, the supporting inequalities for \(f\) and the norm, and \(1/r_*\in L^2\), show that \(r_*\) is the global unique minimizer over positive \(r\) with \(F(r)<\infty\). The dependence on \(s\) is the nonnegative term \(\langle n_*,s\rangle\), minimized at \(s_*\). Hence
\[
 \mathcal A(r,s,n_*)\ge \mathcal A(r_*,s_*,n_*)=F(r_*)=V,
 \tag{21}
\]
and (20)–(21) give a genuine saddle even without either sign restriction from (10). In particular \(V=F(r_*)\), as was not assumed in (12).

### 3.4. Population value and strong localization

The same norm bounds \(K_R,K_S,K_N\) are now imposed, with \(r>0\) a.e., \(F(r)<\infty\), \(s\ge0\), and \(n\) unrestricted in sign. Let
\[
 U(r,s)=\sup_{q_n\le K_N}\mathcal A(r,s,n)
 =F(r)+K_N\big(\|r+s+\bar r-m+\sigma q_rg\|+\sigma H_0(r)\big)_+ .
 \tag{22}
\]
Equations (20)–(21) show its minimum is \(V\).

We need a strong localization property, not just value convergence. Suppose \((r_j,s_j)\) is a sequence in these bounds with \(U(r_j,s_j)\to V\). By (21),
\(\mathcal A(r_j,s_j,n_*)\to V\). Weak compactness gives weakly convergent subsequences; at fixed \(n_*\) the objective is
\[
 F(r)+\langle n_*+v+\sigma p h,r\rangle+\sigma G(n_*)q_r-mv
            +\langle n_*,s\rangle .
\]
The last term is nonnegative for \(s\ge0\). By weak lower semicontinuity, the unique minimizing \(r\) must be \(r_*\) at every weak limit. Because the coefficient of \(q_r\) is strictly positive and the other lower-semicontinuous term is \(F\), near-minimality forces \(q_{r_j}\to q\) (otherwise a subsequence would have a strictly larger limiting lower bound). Weak convergence plus convergence of norms gives strong convergence \(r_j\to r_*\). Also \(\langle n_*,s_j\rangle\to0\) by (21) and the decomposition above, and \(F(r_j)\to V\) by \(V\le\liminf F(r_j)\) and \(F(r_j)\le U(r_j,s_j)\to V\).

Write \(c_j=r_j+\bar r_j-m+\sigma q_{r_j}g\), so \(c_j\to c_*\) strongly. Equation (22) gives
\[
 \limsup_j\|c_j+s_j\|\le d,\qquad
 \langle n_*,c_j+s_j\rangle\to b p^2=dp.
\]
Cauchy–Schwarz, or expansion of the squared distance from \(bn_*\), implies \(c_j+s_j\to bn_*\) strongly. Consequently \(s_j\to s_*\) strongly. These conclusions apply to the entire sequence by subsequence compactness.

In the opposite orientation let \(W(n)=\sup_{r,s}[-\mathcal A(r,s,n)]\) on the bounded domains. Its minimum is \(-V\). If \(W(n_j)\to -V\), testing \((r_*,s_*)\) gives
\[
 0\le d\left(q_{n_j}-{\langle n_*,n_j\rangle\over p}\right)\longrightarrow0 .
\]
Since \(q_{n_j}\le K_N\), the distance from \(n_j\) to the vector \(q_{n_j}n_*/p\) tends to zero. Any subsequence has a further subsequence \(n_j\to k n_*\) strongly, for some \(k\ge0\).

If \(k\ne1\), the derivative in \(r\) of \(\mathcal A(r,s_*,k n_*)\) at \(r_*\) is
\[
 (1-k)(1-1/r_*).
\]
It is not identically zero, since \(H_0(r_*)<0\) rules out \(r_*=1\) almost everywhere. Take a bounded variation on a set of positive measure where \(r_*\) is bounded above and away from zero and the derivative is nonzero, with sign opposite to the derivative. A sufficiently small variation preserves positivity, finite \(F\), and the strict norm bound, and strictly decreases \(\mathcal A(r,s_*,k n_*)\) below \(V\). This contradicts the assumption \(W(n_j)\to -V\), by testing the resulting fixed pair and passing to the limit in \(n_j\). Hence \(k=1\) and \(n_j\to n_*\) strongly. In particular all three population optimizers are uniquely localized.

## 4. From the auxiliary population problem to the original finite random matrix

This section establishes convergence of both abundance and invasion-slack distributions. It is included in detail because using the auxiliary saddle equations alone would be only a heuristic.

### 4.1. Approximation on the Gaussian probability space

For independent samples \((g_i,h_i)_{i=1}^M\) of \(\gamma\), almost surely their empirical probability measures converge weakly to \(\gamma\), and their second moments converge to the second moments of \(\gamma\). Thus they converge in the quadratic Wasserstein metric. We can couple the empirical measures to the Gaussian probability space by partitions \(E_{M,i}\) of Gaussian mass \(1/M\) so that the step functions \(g_M,h_M\), taking values \(g_i,h_i\) on the corresponding cells, satisfy
\[
 \|g_M-g\|_2+\|h_M-h\|_2\longrightarrow0.
 \tag{23}
\]
For completeness, such partitions can be constructed without assuming a transport map theorem. For a fixed bounded square and finite grid partition of it, match as much Gaussian mass and empirical mass as possible within each grid cell, splitting the atomless Gaussian sets into the required pieces. The unmatched mass in the bounded square tends to zero by convergence of the masses of the grid cells. Match remaining source mass arbitrarily to the residual target masses. Its squared-distance cost is bounded using twice the sum of the source and target squared norms on the unmatched sets, which is small for the bounded-square mismatch and for the tails by convergence of second moments. Let the grid mesh tend to zero and the square expand along a diagonal sequence. This gives (23), including the prescribed equal-mass pieces.

Embed every vector in (8) as a step function on these cells. Then finite normalized inner products, norms and \(F_M\) equal the population ones for the step functions. Replacing \(g_M,h_M\) by \(g,h\) changes (8) by at most
\[
 \sigma K_RK_N(\|g_M-g\|_2+\|h_M-h\|_2)=o(1),
 \tag{24}
\]
uniformly in all the bounded-domain vectors.

For any fixed \(x\in L^2(\gamma)\), conditional expectation on the partition gives a step approximation \(x^{(M)}\) with \(\|x^{(M)}-x\|_2\to0\). To see this, first approximate \(x\) in \(L^2\) by a bounded Lipschitz function of \((g,h)\); evaluating that Lipschitz function on \((g_M,h_M)\) converges in \(L^2\) by (23), and conditional expectation is the orthogonal projection onto the step functions. Conditional expectation preserves nonnegativity and does not increase the norm. For a positive \(r\) with \(F(r)<\infty\) and \(q_r<K_R\), take its conditional expectation and then floor it at \(e^{-M^2}\). It remains in \(\mathcal R_M\) eventually and converges strongly. Jensen's inequality gives \(F(\mathbb E[r\mid E_{M,i}])\le F(r)\) after integrating. Flooring positive values below \(e^{-M^2}<1\) can only decrease \(f\), and lower semicontinuity gives \(F(r^{(M)})\to F(r)\). This applies to \(r_*\) and to all the fixed positive tests of strictly interior norm constructed in section 3.4. Similarly \(s_*,n_*\) have strongly convergent step approximations within their finite domains.

### 4.2. Lower bounds and gaps in both auxiliary orientations

In the forward orientation, test the inner maximum at \(n_*^{(M)}\). Equations (24) and strong convergence of this test, together with (21), give uniformly
\[
 \max_n A_M(r,s,n)\ge \mathcal A(r,s,n_*)-o(1)\ge V-o(1).
 \tag{25}
\]
If a sequence of finite pairs \((r_M,s_M)\) has inner maxima at most \(V+o(1)\), then \(\mathcal A(r_M,s_M,n_*)\to V\). The weak-compactness and strict-norm-coefficient argument in section 3.4 gives strong convergence \(r_M\to r_*\), \(\langle n_*,s_M\rangle\to0\). The finite inner maximum has the *exact* formula
\[
 F_M(r_M)+K_N(\|r_M+s_M+\bar r_M-m+\sigma q_{r_M}g_M\|
                    +\sigma\langle h_M,r_M\rangle)_+ ,
 \tag{26}
\]
because \(n\) ranges over the entire Euclidean ball, and the coefficient vector in (26) is a step function. This implies \(F_M(r_M)\to V\), followed by strong convergence \(s_M\to s_*\) by the same norm and inner-product argument as in section 3.4, using (23).

In the reverse orientation test the inner maximum of \(-A_M\) at \((r_*^{(M)},s_*^{(M)})\). The approximation of \(F\), the strong approximations, and (24) are uniform in the outer bounded variable \(n\), hence
\[
 \max_{r,s}[-A_M(r,s,n)]\ge -\mathcal A(r_*,s_*,n)-o(1)\ge -V-o(1).
 \tag{27}
\]
If this inner maximum is at most \(-V+o(1)\), the ray argument from (20) in section 3.4 implies that along any subsequence a further subsequence converges strongly to \(k n_*\), \(k\ge0\). For \(k\ne1\), use the fixed variation of \(r_*\) and the slack \(s_*\) constructed there; its norm is strictly interior and its \(F\) finite, so section 4.1 supplies step approximations. Testing them contradicts the assumed near-minimality. Thus \(n_M\to n_*\) strongly.

In particular, in each orientation there is a strictly positive gap above its limiting value when the outer variable is restricted to have any fixed positive discrepancy in (i) its norm, or (ii) an empirical average of a fixed bounded Lipschitz test function of the corresponding coordinate, from the relevant population optimizer. For the forward orientation this holds for both \(r\) and \(s\); for the reverse orientation for \(n\). Indeed, otherwise a sequence with discrepancies bounded below and inner values tending to the limiting value would contradict the strong localization just proved. The gaps can be taken deterministic: the argument applies to *every* sequence of empirical Gaussian arrays for which the errors in (23) tend to zero, not just to almost every realization. If there were no deterministic positive gap for sufficiently large \(M\) and sufficiently small quadratic Wasserstein error, one could select arrays with errors and value discrepancies tending to zero while retaining the fixed bad discrepancy. The same partition and approximation arguments would give a contradiction. Equivalently, one may choose partitions with error tending to zero along every such sequence. The restricted sets defined by a norm or a bounded Lipschitz average discrepancy are deterministic compact subsets of the finite domains.

### 4.3. Transfer using one-sided comparison in both directions

By (25) the forward auxiliary min–max is at least \(V-o(1)\) with probability tending to one. By (27) the reversed auxiliary min–max is at least \(-V-o(1)\) with probability tending to one. Apply the one-sided comparison of section 2 first to \(\Phi_M\), then to \(-\Phi_M\), using (6). This proves
\[
 \Phi_M\longrightarrow V\qquad\text{in probability}.
 \tag{28}
\]
No upper-tail comparison for a nonconvex auxiliary problem is assumed.

For each deterministic restricted set in section 4.2, the same one-sided comparison gives a positive lower value gap with high probability for the corresponding restricted primary min–max. If an outer optimizer of the full primary min–max lies in the restricted set, the restricted primary value equals the full value. This contradicts (28) and the gap, except on an event of probability tending to zero. Apply this reasoning in both orientations of (6). Therefore, with probability tending to one all optimizers of the compact primary saddle problem have norms converging to those of the population optimizers, and for each fixed bounded Lipschitz function \(\psi:\mathbb R\to\mathbb R\) their empirical averages converge in probability to \(\mathbb E\psi(r_*)\), \(\mathbb E\psi(s_*)\), or \(\mathbb E\psi(n_*)\), respectively.

This localization does not identify a primary coordinate with a particular Gaussian auxiliary sample; only deterministic norms and empirical statistics are transferred.

### 4.4. The compact primary saddle gives the true equilibrium

The population norms are strictly inside the selected balls. Thus with probability tending to one the primary saddle has \(q_r<K_R,q_s<K_S,q_n<K_N\). A primary minimizer also satisfies \(F_M(r)\le\Phi_M\) by testing \(n=0\). Since \(f\ge1\), if some \(r_i=e^{-M^2}\), then \(F_M(r)\ge M\); this is impossible on the bounded-value event of (28) for large \(M\). Thus all resource lower floors are strictly inactive.

On these events, first variation of the primary saddle with respect to the unrestricted, norm-interior \(n\) enforces \(C_M r+s=m{\bf1}\). Minimization in \(s\) with inactive norm constraint and \(s\ge0\) gives \(n\ge0\) and \(n_i s_i=0\) for each coordinate. Differentiation with respect to the interior \(r\) gives \(1-1/r+C_M^T n=0\). Together these are exactly (1). Full rank holds almost surely, so the saddle agrees with the unique genuine equilibrium on an event of probability tending to one. Consequently the convergence of empirical statistics transfers to that equilibrium and its invasion slack \(s=m{\bf1}-C_MR\).

## 5. Exact support convergence

Let
\[
 \rho(\sigma)=\gamma\{n_*>0\}.
\]
By (17)–(18), \(n_*\) and \(s_*\) are nonnegative and complementary. They are not simultaneously zero except on a null set. In fact, if \(n_*=s_*=0\), then \(c_*=0\) and the resource equation reduces to
\[
 1-1/r_*+v+a r_*+\sigma p h=0.
\]
Because \(a>0\), this equation has exactly one positive root for every \(h\), depending only on \(h\). The additional equality \(c_*=0\) specifies precisely one value of the independent continuous normal variable \(g\), because \(\sigma q>0\). Fubini's theorem yields
\[
 \gamma\{n_*=s_*=0\}=0,\qquad
 \gamma\{n_*>0\}+\gamma\{s_*>0\}=1.
 \tag{29}
\]

For \(\delta>0\), the function \(\psi_\delta(x)=\min(1,x_+/\delta)\) is bounded Lipschitz and bounded above by \(\mathbf1_{\{x>0\}}\). Section 4 gives
\[
 M^{-1}\sum_i\psi_\delta(N_i)\to\mathbb E\psi_\delta(n_*),
 \qquad
 M^{-1}\sum_i\psi_\delta(s_i)\to\mathbb E\psi_\delta(s_*),
 \tag{30}
\]
in probability. Let \(\delta\downarrow0\) after the large-\(M\) limit. Monotone convergence proves a lower bound in probability \(\rho(\sigma)\) for the surviving fraction, and a lower bound \(1-\rho(\sigma)\) for the fraction of strictly positive slacks. Finite complementarity makes the two strictly-positive sets disjoint. The latter lower bound is therefore an upper bound in probability \(\rho(\sigma)\) for the surviving fraction. This proves (2), with a deterministic limit, for all \(0<\sigma<\sigma_1\). This argument handles the strict zero threshold exactly; mere weak convergence of the abundance distribution would not suffice.

## 6. Weak disorder implies a packing limit approaching one

It remains to show that the deterministic limit exceeds one half throughout a sufficiently small fixed positive disorder interval.

First, multiply the two equations in (17), respectively, by \(r_*\) and \(n_*\), then integrate. In the second equation use \(n_*c_*=b n_*^2\), and in the first use \(a q^2=\sigma qG(n_*)\), \(\sigma p H_0(r_*)=-bp^2\). Subtracting yields the exact mass identity
\[
 u-1+mv=0.
 \tag{31}
\]
Thus \(0\le v\le1/m=10\). From (12) we also have \(t:=\sigma p\le T_0:=2(F_0^{\rm ref}-1)/d_0\), uniformly as \(\sigma\downarrow0\); \(q\le K_R\) uniformly. Positivity of \(n_*\) and Cauchy–Schwarz give, for any \(L>0\),
\[
 0\le\sigma G(n_*)\le \sigma L v+t\|g\mathbf1_{\{|g|>L\}}\|_2.
 \tag{32}
\]
First taking \(L\) large, then \(\sigma\downarrow0\), shows \(\sigma G(n_*)\to0\) uniformly over the saddles considered here.

The zero-disorder resource and consumer values are
\[
 r_0=m/2=1/20,\qquad n_0=(1/r_0-1)/2=19/2,\qquad V_0=f(r_0).
\]
The constant multiplier \(n_0\) is feasible in (10) because \(G(n_0)=0\) and \(K_N>10\). At the saddle,
\[
 V\ge L(r_*,n_0)=F(r_*)+n_0(2u-m)+\sigma n_0 H_0(r_*)
 \ge V_0-\sigma n_0K_R.
 \tag{33}
\]
Indeed the function \(f(x)+2n_0 x-mn_0\) is minimized at \(x=r_0\) with value \(V_0\).

Fix any \(0<\eta<1\). We show that a saddle with \(\gamma\{n_*=0\}\ge\eta\) is impossible for all sufficiently small positive \(\sigma\). Let \(\kappa=\eta\), and consider
\[
 D(h)=-19+v+t h.
\]
Since \(19-v\in[9,19]\), the small-ball probability obeys the uniform bound
\[
 \mathbb P(|D(h)|\le\kappa)
 \le {2\kappa\over(9-\kappa)\sqrt{2\pi e}} < \eta/2.
 \tag{34}
\]
For \(t=0\) the probability is zero; for \(t>0\), the bound follows by maximizing the density \(t^{-1}(2\pi)^{-1/2}\exp(-(x+19-v)^2/(2t^2))\) over \(t>0\) and integrating over \(x\in[-\kappa,\kappa]\). Hence the set \(E=\{n_*=0,\ |D(h)|>\kappa\}\) has probability at least \(\eta/2\).

Choose \(0<\Delta\le\min(r_0/2,\kappa/1600)\), and test the population resource variable
\[
 r'=r_0-\Delta\,\operatorname{sgn}(D(h))\mathbf1_E.
\]
It is positive, bounded between \(1/40\) and \(3/40\), and satisfies the norm bound. Temporarily omit the nonnegative norm term \(\sigma G(n_*)q_r\) from (9). At the constant \(r_0\), the remaining expression is \(V_0\), because \(2r_0=m\) and \(\mathbb E h=0\). Its derivative on \(E\) is \(D(h)\) (since \(n_*=0\) there). The curvature of \(f\) on \([1/40,3/40]\) is bounded above by 1600. Taylor's inequality therefore shows a decrease of at least \(\kappa\Delta/2\) per point of \(E\), giving
\[
 L(r',n_*)\le V_0-\eta\kappa\Delta/4+
                     (3/40)\sigma G(n_*).
 \tag{35}
\]
By section 3.3 the saddle minimizes the resource objective at fixed \(n_*\) without the temporary sign constraint; in particular \(V\le L(r',n_*)\) (use slack \(s=0\) in (21)). Equations (32), (33), and (35) contradict each other when \(\sigma>0\) is sufficiently small depending only on \(\eta\) and the fixed constants, not on \(M\).

Thus for each \(\eta>0\), \(\rho(\sigma)>1-\eta\) for all sufficiently small positive \(\sigma\). It follows that \(\lim_{\sigma\downarrow0}\rho(\sigma)=1\). Taking \(\eta=1/2\) gives a fixed positive \(\sigma_0\le\sigma_1\) with \(\rho(\sigma)>1/2\) whenever \(0<\sigma<\sigma_0\).

**An explicit conservative sufficient threshold.** The same bounds yield \(\sigma_0=10^{-7}\), without optimizing constants. Indeed \(F_0^{\rm ref}<6\), \(d_0>0.004\), \(q_0\le3/160\), so one may choose \(K_R=12\) and \(T_0<2500\). The Gaussian tail estimate
\[
 \|g\mathbf1_{\{|g|>10\}}\|_2^2
 \le2(10+1/10)(2\pi)^{-1/2}e^{-50}<10^{-18}
\]
follows by integration by parts and the elementary Mills bound. In particular the tail norm is less than \(10^{-9}\). For \(0<\sigma\le10^{-7}\), the cutoff \(m/(4\sigma q_0)>10\) and thus the reference-function condition in section 3.1 holds. With \(\eta=\kappa=1/2\) and \(\Delta=1/3200\), the strict decrease in (35) is
\(\eta\kappa\Delta/4=1/51200\). The sum of the error bounds from (32), (33), and (35), with \(L=10\), is at most
\[
 (19/2)12\sigma+(3/40)(100\sigma+2500\cdot10^{-9})
 \le 1.23375\cdot10^{-5}<1/51200.
\]
This contradicts \(\gamma\{n_*=0\}\ge1/2\) and proves the stated explicit sufficient threshold. It is not claimed to be the sharp threshold.

This completes the proof of the theorem.

## 7. Exact correspondence with the official PC-830 target

For each fixed \(0<\sigma<\sigma_0\) use the deterministic \(\rho(\sigma)\) of section 5. At every \(M\ge1\), the prescribed Gaussian law is exactly that of \(Z_M\) in section 1. The affinity and scaling of \(C_M\), maintenance cost, number of consumers, resource equations, and definition of positive-abundance packing agree with the official model. Full rank and equilibrium existence hold almost surely at every finite \(M\); convergence in probability from sections 4–6 therefore implies, for each \(\epsilon>0\),
\[
 \mathbb P\big(C_M\text{ invertible},\
       \exists (N,R)\text{ satisfying (1)},\
       |\phi_M-\rho(\sigma)|<\epsilon\big)\longrightarrow1 .
\]
Replacing \(M\) by \(n+1\) is exactly the indexing used in the formal target `pc000830_weak_disorder_packing`.

The proof does not assume a finite-size absence of extinctions, an asymptotically vanishing disorder, nonnegative consumption coefficients, or any distribution of maintenance costs other than the constant prescribed in the problem. It provides a deterministic limit, not merely a high-probability lower bound. The construction of the population saddle supplies an implicit expectation characterization of that limit; an explicit numerical value for the threshold is not required.

**Verification scope:** the mathematical proof invokes standard finite/infinite-dimensional convex duality, Gaussian min–max comparison, and elementary probability and Hilbert-space facts. The exact registered theorem has been formalized and checked by Lean's comparator and kernel; the stronger claims in this manuscript are not certified by that formal theorem. Physics Commons platform verification and independent scientific review remain pending. The gated official task files are not redistributed. The more general open-ended website question about arbitrary structured preference ensembles is not claimed to be exhaustively classified.

## References

1. Physics Commons, PC-830, “Species-packing limits with structured resource preferences,” https://openrsi.foundation/openrsi-physics/#commons/p/PC-830 . Precise machine-checkable statement supplied in the official task package by the user.
2. W. Cui, R. Marsland III, P. Mehta, “Diverse communities behave like typical random ecosystems,” *Physical Review E* **104**, 034416 (2021), https://doi.org/10.1103/PhysRevE.104.034416 . The paper describes the structured identity-plus-noise design and finite-size simulations; it is background, not a substitute for the convergence proof above. Open version: https://pmc.ncbi.nlm.nih.gov/articles/PMC9005152/ .
3. C. Thrampoulidis, S. Oymak, B. Hassibi, “The Gaussian min-max theorem in the Presence of Convexity,” arXiv:1408.4837, https://arxiv.org/abs/1408.4837 . We use the one-sided comparison and its covariance proof, including in the reversed and restricted problems.

# An exact tensor-positivity threshold

**Physics Commons PC-90179 / Partial result / 17 December 2026**

Xinglang Zhang (Independent Researcher) and Zhiqing Cui (HKUST)

We determine the exact finite tensor hierarchy for a family in every dimension. This includes the example used by Müller-Hermes, Reeb and Wolf [2, Thm 1] and the Pauli slice of Filippov and Magadov [3, Example 3]. It gives decomposable powers a distance of order $1/n$ from the trivial alternatives in the parameter of [4]. We also give an explicit region of decomposability in the Werner reduction of [2, Thm 3]. **This does not decide existence for arbitrary fixed maps at all tensor orders.**

## Result and conventions

For $d\ge2$ define the unital trace-preserving linear map
$$
 G_{d,u}(X)=\frac1d \big[{\rm Tr}(X) I_d+u(X-\operatorname{diag} X)\big],
 \qquad u\ge0,
$$
where the diagonal is kept as a matrix. On each site one may choose a different $d$ and $u$.

**Threshold.** For a nonempty finite list, the following are equivalent:
$$
 \bigotimes_i G_{d_i,u_i}\ \text{is positive}
 \quad\Longleftrightarrow\quad
 \bigotimes_i G_{d_i,u_i}\ \text{is decomposable}
 \quad\Longleftrightarrow\quad
 \prod_i\max(1,u_i)\le 2.                                         \tag{1}
$$
Here decomposable means a sum of a completely positive (CP) and a completely copositive (coCP) map. For $1<u\le2$, $G_{d,u}$ is neither CP nor coCP, and its last positive tensor order is exactly $\lfloor\log 2/\log u\rfloor$. Thus for each $n\ge1$ and each $d\ge3$ the choice $u=2^{1/n}$ works through $n$ and fails at $n+1$. The exact finite threshold precludes an all-order example in this family.

Use the unnormalized Choi matrix $J_\Lambda=\sum_{ij}|i\rangle\langle j|\otimes\Lambda(|i\rangle\langle j|)$ with input first and $\Gamma$ transposition on the output. The expectation on $x\otimes y$ equals $\langle y|\Lambda(|\bar x\rangle\langle\bar x|)|y\rangle$, so block positivity is exactly positivity. CP is equivalent to $J_\Lambda\ge0$: one direction tests a maximally entangled vector, the other reshapes each vector of a positive rank-one decomposition as a Kraus matrix. CoCP corresponds to $J_\Lambda^\Gamma\ge0$. Hence $J=X+Y^\Gamma$ with $X,Y\ge0$ implies block positivity, by conjugating $y$ in the second term. The Choi matrix of a product is the product of Choi matrices regrouping all the inputs against all the outputs; **neither test vector is required to factor across sites**.

## Product certificate

Here is a sufficient condition allowing rectangular sites as well. At each site let $P,Q,K$ be Hermitian matrices on input times output with
$$
 Q\ge0,\quad P-Q\ge0,\quad P^\Gamma\ge0,\quad
 Q^\Gamma\pm K^\Gamma\ge0.                                         \tag{2}
$$
For $a_i\ge0$ take $J_i=P_i+a_i K_i$, $U_i=P_i+a_iQ_i$ and let $P,U,J$ without subscripts denote the respective **products** in the rest of this section. When $\prod_i(1+a_i)\le2$ we have the certificate
$$
 X=2P-U\ge0,\qquad Y=(U+J-2P)^\Gamma\ge0,\qquad J=X+Y^\Gamma.       \tag{3}
$$
Indeed $0\le U_i\le(1+a_i)P_i$ gives the first inequality by tensor order. For the second, the constant term cancels. Each nonempty subset $S$ contributes the nonnegative coefficient $\prod_{i\in S}a_i$ times
$$
 \left(\bigotimes_{i\in S} Q_i^\Gamma+
       \bigotimes_{i\in S} K_i^\Gamma\right)
       \otimes\bigotimes_{i\notin S}P_i^\Gamma,
$$
up to order. The parentheses equal twice the sum of tensor products of $(Q_i^\Gamma\pm K_i^\Gamma)/2$ with an even number of minus signs. This proves (3), including singular factors. No closure of the decomposable cone under arbitrary tensor products was used.

## Applying the certificate and crossing the threshold

Ignore positive Choi scalings. In fact let $C$ be any complex positive semidefinite correlation matrix (unit diagonal) at each site, and put
$$
 K=\sum_{j\ne k} C_{jk}|jj\rangle\langle kk|,\qquad
 J(u)=I+uK,\quad P=I+K,\quad Q=\sum_{j\ne k}|jk\rangle\langle jk|.
$$
For (1) use the all-ones correlation matrix, so $J(u)=dJ_{G_{d,u}}$. The same conclusion holds for these more general $J(u)$ if each site has a pair with $|C_{jk}|=1$. Without such pairs we only claim sufficiency.

Indeed $P-Q$ is a copy of $C$ on the equal-label subspace. On each unequal pair $|jk\rangle,|kj\rangle$, $K^\Gamma$ is a Hermitian two-by-two with zero diagonal and off-diagonal $C_{jk}$, thus a contraction. It vanishes on the equal-label subspace. Hence (2) holds, with $Q^\Gamma=Q$. For $u\ge1$ use $a=u-1$ in (3). For $0\le u<1$ replace the local $P$ by $J(u)$, a convex combination of $I$ and the former $P$, take $Q=K=0$ in (2), and use $a=0$. This proves sufficiency.

For necessity keep the sites with $u_i>1$; others can be tested on basis product vectors giving diagonal one. On each kept site use a saturated pair, labeled $0,1$ after relabeling, and remove its phase by a local diagonal unitary. Write $\mathbf0,\mathbf1$ for the two constant words on those sites. The unnormalized input-side vector $x=|\mathbf0\rangle+|\mathbf1\rangle$ and output-side vector $y=|\mathbf0\rangle-|\mathbf1\rangle$ give
$$
 \langle x\otimes y|J|x\otimes y\rangle=4-2\prod_{u_i>1}u_i.         \tag{4}
$$
There are four unit diagonal contributions and only the $\mathbf0\mathbf0,\mathbf1\mathbf1$ coherence and its adjoint survive off the diagonal. This is negative above the threshold; it vanishes at equality. It is the two-word GHZ test, compare [3, Prop 7]. For a saturated pair and $u>1$ the equal-label principal block of $J(u)$ and the unequal-label block of $J(u)^\Gamma$ each have eigenvalue $1-u<0$, checking both nontriviality requirements.

## Consequences for earlier families

**Finite-order construction.** The $P$ in [2, Eq (5)] is the rectangular identity plus $|11\rangle\langle22|$ and its adjoint on a selected two-by-two corner. For $0\le\epsilon<1$, divide $P-\epsilon I$ by $1-\epsilon$. The result is $I+uK$ with just that pair and $u=1/(1-\epsilon)$. The same proof applies: use $Q$ projecting onto $|12\rangle,|21\rangle$; $P-Q$ at unit gain is a positive all-ones block plus identities outside the corner. Thus the **exact** range for order $n$ is
$$
 0\le\epsilon\le 1-2^{-1/n}.
$$
For $\epsilon=1$ the two-word test on one site is negative, and for $\epsilon>1$ even the diagonal fails; at orders greater than one a product of a negative and positive one-site test need not exist if the operator is negative semidefinite. Accordingly the range here means **through** $n$, and exact order $n$ on the stipulated interval $[0,1)$. Equation (6) in [2] gives the sufficient interval through $(2^n+2^{-n})^{1/n}-2$.

**Pauli maps.** For a qubit, $G_{2,u}$ has Bloch multipliers $(u/2,u/2,0)$. Up to rotating the axes this is Example 3 of [3]. Signs of the two nonzero equal-magnitude entries can be adjusted by Pauli conjugations. Consequently for $(t,0,t)$ the condition $|t|\le 2^{1/n-1}$ from the GHZ test is sufficient at **every** $n$, including at the boundary, with decomposable powers. We do not address all Pauli triples or the general higher-power question of [5, section 9].

**Rate of approach to the CP/coCP alternatives under decomposability.** In the normalization of [4, Def 1.2], $\mu(\Lambda)$ is the infimum over CP maps $T$ with positive denominator of
$$
 \frac{\operatorname{Tr}(J_\Lambda J_T^T)}
      {\operatorname{Tr}(T^*(\Lambda(I)))}.
$$
For unital $\Lambda$ the denominator is $\operatorname{Tr}J_T$, so the infimum is the least Choi eigenvalue. For $G_{d,u}$ with $u>1$, both $\mu(G_{d,u})$ and $\mu(T_d\circ G_{d,u})$ equal $(1-u)/d$: on equal labels $K$ is the all-ones matrix minus identity, and the partial-transposed blocks were given above. Thus at $u=2^{1/n}$ both negatives have magnitude asymptotic to $\ln(2)/(dn)$. Theorem 1.2 of [4] gives a universal $O_d(1/n)$ upper bound on the smaller of the two negative magnitudes under order-$n$ decomposability (expand its root of a fixed constant). The **order** therefore cannot be improved at fixed square dimension. We make no assertion of an optimal leading constant or a corresponding upper bound assuming only positivity.

## A region in the Werner reduction

Write $W_d(f)$ for the unit-trace Werner state with **swap expectation** $f$, not the symmetric-sector probability $(1+f)/2$ of [4]. It is the $U\otimes U$ Haar twirl of any state with that swap expectation. The formula by linearity extends to any trace-one operator with $f\in[-1,1]$: the twirl has the given trace and swap trace and lies in the span of identity and swap [2, appendix]. In [2, Thm 3] the trace-preserving Werner map has Choi matrix $dW_d(f)$, using their parameter $p=f$.

For any list of $d_i\ge2$ and $-1/2\le f_i\le0$, take each factor to be $W_{d_i}(f_i)$ or its partial transpose, in any pattern. Their product is decomposable in the Choi sense whenever
$$
 \prod_i(1-2f_i)\le2.                                                \tag{5}
$$
In particular the candidates of [2, Eq (1)] are positive with decomposable powers through order $n$ for
$$
 -(2^{1/(2n)}-1)/2\le f<0 .
$$
These maps are neither CP nor coCP for $f<0$, since $W_d(f)^\Gamma$ has negative expectation $f/d$ on the normalized Bell vector, whereas $W_d(f)$ is a state. This is a sufficient interval, **not** an exact threshold for the Werner family.

To see (5), start with the qubit matrix $J(u)/4$ from (1) with $u=1-2f$. It has trace one. Conjugate on the second factor by the real unitary sending $|0\rangle$ to $|1\rangle$ and $|1\rangle$ to $-|0\rangle$. The resulting swap trace is $(2-2u)/4=f$. Embed both qubits into the same two coordinates of dimension $d$, then twirl. This gives $W_d(f)$ by local conjugations and averaging. To get its partial transpose, note that $J(u)^\Gamma$ is already the conjugate of $J(u)$ by a bit flip on the second qubit. Prepend this flip and conjugate all output-side matrices in the preceding procedure entrywise. This realizes the partial-transposed target also by local operations, with no need to apply a transpose physically. Product congruences and averaging preserve a decomposition $X+Y^\Gamma$ (conjugate the output-side matrices in the second summand). Apply (1) before these transformations.

## Scope of formal verification

In Certificate.lean, **Threshold.grouped_certificate** proves the product decomposition under local matrix premises on common finite alphabets. The proof uses the Schur product theorem on matrices pulled back along coordinate projections. The pullbacks have repeated rows and columns, not zero padding. An even/odd recursion gives the two PSD summands. **Threshold.gain_iff** proves the full block-positive and decomposable equivalences with the product bound for the all-ones family with a common alphabet and all $u_i\ge1$, including the GHZ test. Here gain uses unscaled $J(u)$, form sums the literal complex quadratic form, and BlockPositive quantifies over arbitrary input and output vectors. The translation to maps, mixed alphabets, correlation variants, parameters below one, rate comparison and Werner applications use the written argument. This is not a formalization of the general existence problem.

## References

1. L. Yan, [Physics Commons proposal 1984, PC-90179](https://github.com/OpenRSI-Foundation/physics-commons/issues/1984). See also S. Das, S. Bäuml and K. Horodecki, [The composition of any two PPT channels is key breaking](https://arxiv.org/abs/2612.02372v1), S8.2 and Open Problem S8.
2. A. Müller-Hermes, D. Reeb and M. M. Wolf, [Positivity of linear maps under tensor powers](https://arxiv.org/abs/1502.05630v2), Thms 1–3, (1)–(2), (5)–(6) and App A.
3. S. N. Filippov and K. Yu. Magadov, [Positive tensor products of maps and n-tensor-stable positive qubit maps](https://arxiv.org/abs/1604.01716v3), Propositions 7–9, Example 3.
4. A. Müller-Hermes, [Decomposability of linear maps under tensor powers](https://arxiv.org/abs/1805.11570v2), Def 1.2, Thms 1.1–1.2, Corollary 3.1 and section 4. Compare the Werner reduction in that work.
5. A. Müller-Hermes, [Decomposable Pauli diagonal maps and Tensor Squares of Qubit Maps](https://arxiv.org/abs/2006.14543v1), sections 7 and 9.

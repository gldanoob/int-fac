# A 3D terminal box combined with MNFS: end-to-end candidate, full ledger, and exact obstructions

**Status.** Paper-level algorithm design and accounting. This note constructs the
strongest candidate I can specify end to end from an \(r=3\) terminal box,
optionally composed with the multiple-number-field sieve (MNFS). It derives every
cost row in \(L_N[1/3,c]\) units, gives the final constant for the genuine and
accounting models, and isolates the first failing row. The headline is:

* The **natural power-basis** 3D field norm cannot satisfy A1: it has rational
  height \(M^{r-1}\) and algebraic height \(M^{(r-1)(1+2H)}\).
  At \(r=3\) the whole-ledger guarded value is
  \[
  C=12^{1/3}=2.289428485\ldots,
  \]
  the split-guard algebraic row is \(2.169845\ldots\), and the thin-box value is
  \((256/27)^{1/3}=2.116534736\ldots\). The line and dense enumeration models
  raise the guarded value to \(2.543809\ldots\) and \(3.053\ldots\).
* An **A1-size accounting object** exists: the ternary form
  \(F=F_0+2GR\) of `terminal-3d-form.md` §3 has \(|G|\asymp M^1\),
  \(|F|\asymp M^{1+2H}B^{dg}\), and gives
  \[
  C=6^{1/3}=1.817120593\ldots \quad(\text{full guard}),
  \]
  \[
  C=1.7222070367\ldots \quad(\text{split algebraic guard}),
  \qquad
  C=(128/27)^{1/3}=1.679894733\ldots \quad(\text{thin}).
  \]
  But this object is **not a field norm** for \(d_f>3\): it has no prime
  ideals, no child labels and no square certification (A6-field fails). Its
  constants are accounting values, not terminal NFS relations.
* The strongest *genuine* end-to-end candidate remains the concrete 2D MNFS at
  \[
  C=((92+26\sqrt{13})/27)^{1/3}=1.901883612\ldots .
  \]
  The 3D genuine field norm is worse at every guard and every enumeration
  model; the A1 accounting object only becomes competitive if A6-field is
  supplied.
* The first failing row is **(A1, A6-field)**: A1-size is constructible, but
  only by a non-norm ternary object; the genuine power-basis norm pays
  \(M^{r-1}\). The secondary gap is the thin-box pointwise supply at \(g<1\),
  and the exact-count boundary at \(g=1\).

The four companion notes `research/terminal-3d-form.md`,
`research/terminal-3d-cost.md`, `research/terminal-dimension-exact.md` and
`research/3d-mnfs-combination.md` appeared while this synthesis was being
written; they are the direct sources for §§3.2b, 5.3 and 7, and they sharpen the
verdict: A1-size is constructible only by a non-norm ternary object, and the
genuine power-basis 3D form is worse than 2D. The synthesis also uses
`research/terminal-dimension-barrier.md`,
`research/coppersmith-mnfs-constant.md`, `research/sub-190-survey.md`,
`research/keybreak-higher-degree-terminal-height.md`,
`research/keybreak-higher-degree-terminal-budget.md`,
`research/keybreak-asymmetric-terminal-budget.md`,
`research/keybreak-terminal-norm-floor.md`, `research/r44-box-geometry.md`, and
`research/cogentic-mnfs-sign-map.md`.

---

## 0. Verdict and the first failing row

| Model | Object / row | \(r\) | Norm height | Guard / sieve | \(c\) | Binding |
|---|---|---:|---|---:|---:|---|
| T | A1t ternary accounting, thin | 3 | \(M^1\) | free, \(g<1\) | **1.679895** | terminal scan |
| T | A1t ternary accounting, split algebraic | 3 | \(M^1\) | \(v\ge a\) | **1.722207** | scan \(=\) tests \(=\) supply |
| T | A1t ternary accounting, full | 3 | \(M^1\) | \(v\ge b\) | **1.817121** | terminal scan |
| C | genuine 3D mark, thin | 3 | \(M^2\) | free, \(g<1\) | **2.116535** | terminal scan |
| C | genuine 3D mark, split algebraic | 3 | \(M^2\) | \(v\ge a\) | **2.169845** | scan \(=\) tests \(=\) supply |
| D | genuine 3D mark, full | 3 | \(M^2\) | \(v\ge b\) | **2.289428** | terminal scan |
| D | genuine 3D mark, full + line | 3 | \(M^2\) | \(g=1,\ \delta=1/3\) | **2.543809** | height + enumeration |
| D | genuine 3D mark, full + dense | 3 | \(M^2\) | \(g=1,\ \delta=1\) | **3.053** | height + enumeration |
| — | genuine 2D MNFS | 2 | \(M^1\) | \(g=1\) | **1.901884** | scan \(=\) LA |
| — | GNFS | 2 | \(M^1\) | \(g=1\) | **1.922999** | scan \(=\) LA |

The *main-sieve rows* are lower than the terminal rows: 1.661448 for the A1t
fan and 2.093294 for the genuine mark fan. They are not binding because the
terminal descent is field-specific for a genuine norm (Section 5.3); for the
non-norm A1t object the fan survives only at the split algebraic guard, and the
whole ledger still takes the maximum with the rational entry (1.817121). The
1.722207 split value is checked exactly by (5.12); the 2.169845 genuine
split-guard value is the one reported in `3d-mnfs-combination.md` §4.3. Model
T is the ternary object of `terminal-3d-form.md` §3: it satisfies A1-size but
is not a field norm (A6-field fails). Models C/D are the fully specified
power-basis field norms; their supply and smoothness are still heuristic.
Models A/B of the earlier draft coincide numerically with the T rows for a
hypothetical genuine A1 field norm of §3.2, but the Minkowski count says such a
norm generically does not exist.

**First failing row.** In the natural, fully specified construction, the failing
row is the algebraic-height row of the norm bound A1:

\[
|\operatorname{Res}(F,P)|\le M(F)^2\,M(P)^d
 \asymp M^{2}\,B^{dg},
\qquad\text{not}\qquad M^{1}\,B^{dg}.
\]

The factor \(M^2\) comes from \(M(f)^{\deg P}=M(f)^2\): the field polynomial
is raised to the mark degree \(2\). Equivalently, the resultant bound is
\(|\operatorname{Res}(f,P)|\le M(f)^{\deg P}M(P)^{\deg f}=M^2V^d\). Substituting
\(h=2\) into the single-field terminal ledger below gives
\(C=(256/27)^{1/3}=2.116535\) (thin), \(C=2.169845\) (split algebraic) and
\(C=12^{1/3}=2.289428\) (full). (The 3D main-sieve row is \(2.093294\), lower
and non-binding.) The obstruction is not a constant-factor loss: it is the
entire dimension gain, reversed.

**What is missing.** (A1-size) is satisfiable only by the non-norm ternary
object; the genuine power-basis norm pays \(M^{r-1}\). The missing field half
is (A6-field): a degree-\(d_f\) norm form with the A1 heights, prime ideals,
child labels and a square step. The secondary gap is the pointwise thin-box
supply at \(g<1\) and the exact-count boundary at \(g=1\). The enumeration
model is a third, smaller effect: the sublattice sieve is needed to keep the
constants above, and the line/dense sieves add \(\delta b\).

**Failure mode.** As a route below the MNFS baseline, the synthesis fails at
the **norm-height row A1 / field-norm row A6-field**. The A1-size accounting
object gives 1.679895 (thin), 1.722207 (split algebraic) or 1.817121 (full),
but it is not a relation source. The genuine field norm gives 2.116535,
2.169845 or 2.289428 (plus enumeration), all above 1.901884. There is no
intermediate case in this accounting: the dimension gain is exactly the
norm-height exponent, and the natural form doubles it.

---

## 1. Units and notation

Let
\[
n=\log N,\qquad L=\log\log N,\qquad
\Lambda=n^{1/3}L^{2/3},\qquad
D=\frac{\Lambda}{L}=\Bigl(\frac{n}{L}\Bigr)^{1/3}.
\]
Then \(\log N=D^2\Lambda\) and \(\Lambda=D L\). Write
\[
L_N[1/3,c]=e^{(c+o(1))\Lambda}.
\]
Fix a field degree
\[
d=\kappa D
\]
with \(\kappa>0\) a constant, and put
\[
M=e^{D\Lambda/\kappa}=N^{1/d}.
\]
Heights of rational values and algebraic norms live on the larger \(D\Lambda\)
scale; a smoothness loss, being a \(u\log u\) quantity, lives on the
\(\Lambda\) scale. The dictionary between the terminal-box notation of
`terminal-dimension-barrier.md` and the MNFS notation of
`coppersmith-mnfs-constant.md` is:

| object | terminal-box notation | MNFS notation | relation |
|---|---|---|---|
| base | \(B=2^{e_B}\), \(\log B\sim b\Lambda\) | \(B=e^{\beta\Lambda}\) | \(b=\beta\) |
| box width per coordinate | \(B^g\) | \(e^{v\Lambda}\) | \(v=g\beta\) |
| box dimension | \(r\) | \(r\) | — |
| degree | \(d_f=\kappa D\) | \(d=\delta D\) | \(\kappa=\delta\) |
| rational cutoff | \(B\) | \(e^{\beta\Lambda}\) | same |
| algebraic cutoff | \(B\) | \(e^{a\Lambda}\) | \(a\le\beta\) |
| fan size | — | \(e^{\eta\Lambda}\) | \(\eta=\beta-a\) |
| column exponent | — | \(c_{\mathrm{col}}=\max(\beta,a+\eta)=\beta\) | |

I write the Gaussian coefficient exponent (called \(H\) in
`terminal-dimension-barrier.md`) as \(h_g\ge0\), to avoid the clash with
\(\Lambda\). The height of the algebraic norm of a degree-\(k\) mark is
\(M^{k(1+2h_g)}\); the rational value of a degree-\(k\) mark is \(M^k\). Set
\[
h_R=k,\qquad h_A=k(1+2h_g).
\]
For the paper's binary form \(k=1\), so \(h_R=1\), \(h_A=1+2h_g\), and
\((h_R+h_A)=2+2h_g\), exactly the factor in the paper's \(J\). For the ternary
degree-2 mark \(k=2\), \(h_R=h_A=2\) at \(h_g=0\). A1 is the assertion that for
every \(r\) there is a form with \(h_R=h_A=1\) (at \(h_g=0\)), independent of
\(r\).

I use two equivalent smoothness-loss normalizations. In the terminal-box
normalization,
\[
J=h_R\frac{1}{3\kappa b}+h_A\frac{1}{3\kappa b}+\frac{\kappa g}{3}
=\frac{h_R+h_A}{3\kappa b}+\frac{\kappa g}{3}.
\tag{1.1}
\]
In the split-cutoff MNFS normalization,
\[
s_R=\frac{h_R}{3\kappa\beta},\qquad
s_A=\frac{h_A}{3\kappa a}+\frac{\kappa v}{3a}.
\tag{1.2}
\]
At \(a=\beta\), \(v=g\beta\), (1.2) reduces to (1.1). The width term
\(\kappa v/(3a)\) is the \(\kappa g/3\) of the terminal ledger when \(a=\beta\).

---

## 2. The fixed program P3

The candidate is a single-input, from-scratch, randomized NFS-style algorithm
with a 3-coordinate mark box and an optional fan of fields. All parameters are
fixed constants in the \(L[1/3,c]\) normalization; the only asymptotic
quantities are \(N\), \(\Lambda\), \(D\), \(M\).

### 2.1 Input and preprocessing

1. Reject if \(N<2\). Strip small prime factors by trial division up to
   \((\log N)^2\). Reject perfect powers by integer roots. Henceforth \(N\) is
   odd, composite, squarefree to the algorithm's knowledge, and not a perfect
   power.
2. Choose the model constants \((\kappa,\beta,v,t,h_R,h_A)\) from the equality
   point of the selected model (Section 5). For Model A:
   \(\kappa=1.836816\), \(\beta=0.830724\), \(v=0.553816\), \(t=0.868517\).
   For Model B: \(\kappa=1.817121\), \(\beta=0.605707\), \(v=\beta\), \(t=1\).
   For Model C: \(\kappa=2.314244\), \(\beta=1.046647\), \(v=0.697765\),
   \(t=0.868517\). For Model D: \(\kappa=2.289428\), \(\beta=0.763143\),
   \(v=\beta\), \(t=1\).
3. Set \(B=e^{\beta\Lambda}\), \(d=\lfloor\kappa D\rfloor\),
   \(M=\lfloor N^{1/d}\rfloor\), and the box width \(V=e^{v\Lambda}\).

### 2.2 Field and form construction

4. Draw \(m\) uniformly from an interval of length \(M\) around \(M\) (the
   exact law is the KeyBreak environment law; any law with
   \(\log m=\log M+O(1)\) and the anti-concentration of
   `keybreak-terminal-norm-floor.md` suffices).
5. Build the base-\(m\) polynomial
   \[
   f(X)=\sum_{i=0}^{d}c_iX^i,\qquad
   N=\sum_{i=0}^{d}c_im^i,\quad 0\le c_i<m,
   \]
   so \(f(m)=N\equiv0\pmod N\) and \(|c_i|\le M\). Optionally perturb by a
   Gaussian coefficient vector as in the KeyBreak construction to improve the
   height law. Let \(K=\mathbb Q[X]/(f)=\mathbb Q(\alpha)\).
6. Construct the 3D form. This is the model-dependent step:
   * **Model C/D (degree-2 mark).** The form is
     \[
     \Phi(c_0,c_1,c_2)=\operatorname{Res}(f,\;c_0Y^2+c_1XY+c_2X^2).
     \]
     It is a homogeneous degree-\(d\) form in the three mark coefficients. The
     rational value is
     \[
     R(c_0,c_1,c_2)=c_0Q^2+c_1rQ+c_2r^2
     \]
     where \(Q\asymp M\) is the public prime and \(r/Q\equiv m\pmod N\).
   * **Model A/B (A1 form; the constructible A1-size variant is Model T of
     §3.2b).** The form is
     \[
     \Phi(a,b,c)=\operatorname{Norm}_{K/\mathbb Q}(a+b\alpha+c\gamma)
     \]
     for a fixed element \(\gamma\in\mathcal O_K\) with \(d-1\) small
     conjugates \(O(1)\) and one large conjugate \(O(M)\). The rational value is
     \(a+bm+c\,\phi(\gamma)\), where \(\phi:\mathcal O_K\to\mathbb Z/N\) is the
     evaluation \(\alpha\mapsto m\). The existence and construction of
     \(\gamma\) are the open step (Section 3).
   * **Terminal-lattice variant.** Replace \(1,\alpha,\gamma\) by a short
     basis of a rank-3 sublattice of the terminal prime-ideal lattice \(P\).
     This is the only route that could make the *terminal* step satisfy A1
     without a global small \(\gamma\); it is open.
7. If the form construction fails (no admissible \(\gamma\), no irreducible
   \(f\), content \(\ne1\)), restart at step 4. Charge the restart to the setup
   row.

### 2.3 Factor base and columns

8. Rational factor base: all primes \(\le B\).
9. Algebraic factor base: for each field used, all prime ideals of
   \(\mathcal O_K\) of norm \(\le e^{a\Lambda}\). In the MNFS mode, use
   \(F=e^{\eta\Lambda}\) fields, each with its own algebraic base; the union of
   algebraic columns has exponent \(a+\eta=\beta\).
10. The column exponent is
    \[
    c_{\mathrm{col}}=\max(\beta,a+\eta)=\beta.
    \]
    The matrix has \(e^{\beta\Lambda}\) columns up to \(e^{o(\Lambda)}\).

### 2.4 Relation collection

11. In the MNFS mode, draw a fan \(f_1,\dots,f_F\) of \(F=e^{\eta\Lambda}\)
    irreducible degree-\(d\) polynomials with a common root \(m\bmod N\) and
    coefficient height \(M^{1+2h_g}\). In the single-field terminal mode, set
    \(F=1\), \(\eta=0\).
12. Enumerate the mark box
    \[
    \mathcal B=\{(c_0,c_1,c_2): |c_i|\le V\},
    \]
    or its lattice slice. In the main sieve there is no congruence, so
    \(|\mathcal B|\asymp V^3=e^{3v\Lambda}\). In a terminal descent step the
    parent prime \(\ell\) imposes one linear congruence, so the point count is
    \(V^3/\ell=e^{(3v-\beta)\Lambda}\).
13. For each mark, form the rational value \(R\). Test \(R\) for
    \(B\)-smoothness by trial division over the rational base plus ECM/MPQS on
    the cofactor. This is the rational filter.
14. For each rationally eligible mark, for each field \(f_i\) of the fan, form
    the algebraic norm \(\Phi_i\) and test it for \(B\)-smoothness. A relation
    is a mark whose rational value is smooth and whose algebraic norm is smooth
    in at least one field of the fan (MNFS "some field" semantics). Record the
    exponent vector over the rational and algebraic columns, tagged by field.
    The per-value smoothness test (trial division by the base plus ECM/MPQS on
    the cofactor) costs \(e^{o(\Lambda)}\): the cofactor is \(L[2/3]\)-sized and
    ECM is \(L[1/2]\) in that size, hence sub-\(L[1/3]\). This cost is absorbed
    into the scan/test rows below.
15. Stop when the number of relations exceeds the number of columns by
    \(e^{o(\Lambda)}\); this is the supply condition.

### 2.5 Linear algebra

16. Assemble the sparse \(\mathbb F_2\) matrix of exponent vectors. Its
    dimension is \(e^{\beta\Lambda}\), its row weight is
    \(O(d+\log V)=e^{o(\Lambda)}\) (after descent, every large prime is
    replaced by factor-base columns).
17. Solve for a nonzero kernel vector by Wiedemann (or Lanczos). Cost
    \(e^{2\beta\Lambda+o(\Lambda)}\).

### 2.6 Square root and extraction

18. For a dependency \(S\), compute the rational square root
    \(X=\sqrt{\prod_{j\in S}R_j}\) by a product tree. The product has
    \(e^{\beta\Lambda}\) factors of height \(M^{h_R}=e^{h_RD\Lambda/\kappa}\);
    the bit size of the product is \(e^{\beta\Lambda}\cdot D\Lambda=e^{\beta\Lambda+o(\Lambda)}\),
    so the product-tree cost is \(e^{\beta\Lambda+o(\Lambda)}\).
19. Compute the algebraic square root \(Y_i=\sqrt{\prod_{j\in S}\Phi_{i,j}}\)
    in each field \(i\) used, by the standard number-field square-root
    algorithm (Montgomery/Couveignes). Its cost is
    \(e^{\beta\Lambda+o(\Lambda)}\) because \(d=e^{o(\Lambda)}\).
20. Evaluate each field root at \(m\), multiply the evaluations, and form
    \[
    \chi=\Bigl[X\,\big/\prod_i\phi_i(Y_i)\Bigr]\bmod N.
    \]
    Then \(\gcd(\chi-1,N)\) (or \(\gcd(X-\prod_i\phi_i(Y_i),N)\)) is a proper
    factor whenever the sign map is nonzero at some prime power. The sign-map
    condition and the \(1/2\) success probability are in
    `cogentic-mnfs-sign-map.md`.

### 2.7 Descent and recursion

21. Every algebraic norm produced in step 14 may contain prime ideals of norm
    \(>B\). Such a large prime is *not* a column; it must be descended.
22. For each large prime \(\mathfrak p\) of norm \(\ell=e^{y\Lambda}\), run the
    terminal box of Section 4 with parent \(\ell\) and child cutoff \(B\):
    find an element of the lattice of \(\mathfrak p\) whose norm is
    \(\ell\cdot(\text{\(B\)-smooth})\).
23. Recursively descend the new large primes. The number of levels is
    \(O(D/\beta)=e^{o(\Lambda)}\), and the branching is assumed
    \(e^{o(\Lambda)}\). Therefore the total descent cost is the maximum
    per-level row times \(e^{o(\Lambda)}\), not a product of rows.
24. If a terminal box fails to find a relation after its budget, discard the
    parent and retry; the expected number of retries is \(e^{o(\Lambda)}\)
    (heuristic).

### 2.8 Termination

25. Verify the candidate factor by division. If it is proper, recurse on the
    cofactor (the number of prime factors is \(O(\log N)=e^{o(\Lambda)}\)).
26. If the gcd is trivial or \(N\), take the next kernel vector. The kernel
    dimension is \(e^{\beta\Lambda}-e^{\beta\Lambda}+e^{o(\Lambda)}=e^{o(\Lambda)}\)
    in the worst case; in practice the matrix has many dependencies. If the
    sign map has rank zero on all sampled dependencies, restart at step 4 with
    a fresh field. The expected number of restarts is \(O(1)\) under the
    sign-map heuristic.
27. The algorithm is Las Vegas at the outer level: every claimed factor is
    verified, and a failed trial is discarded. The expected running time is
    \(e^{(C+o(1))\Lambda}\).

---

## 3. The 3D form: three constructions and the A1 obstruction

### 3.1 Construction M: the degree-2 mark (fully specified; Models C/D)

Let \(P(X,Y)=c_0Y^2+c_1XY+c_2X^2\) be primitive of degree \(\le2\), with
\(|c_i|\le V=e^{v\Lambda}\). The rational value is
\[
R=P(r,Q)=c_0Q^2+c_1rQ+c_2r^2\asymp M^2V,
\]
so \(h_R=2\). The algebraic value is
\[
\Phi=\operatorname{Res}(f,P).
\]
The Mahler bound gives
\[
|\Phi|\le M(f)^2M(P)^d\le M^{2+o(1)}V^{d+o(1)},
\]
so \(h_A=2\) (at \(h_g=0\)). The box has \(V^3=e^{3v\Lambda}\) marks. One
linear congruence (the incoming root \(P(r_0,Q)\equiv0\bmod\ell\)) cuts it to
\(e^{(3v-\beta)\Lambda}\) points. This is a complete, writable end-to-end
construction. Its norm height is \(M^2\), not \(M^1\): it is the standard
"\(t=3\) higher-dimensional NFS" and gives the constants of Models C/D.

The lower bound (typical size) is not proved by the Mahler bound. The
KeyBreak height estimates (`keybreak-higher-degree-terminal-height.md`) give,
for a degree-\(k\) mark of coefficient height \(e^{v\Lambda}\),
\[
\log|\operatorname{Res}(F,P)|
= k\log M+k\log\sigma+(d-1)\log V-o(d),
\]
i.e. \(h_A=k(1+2h_g)\) with high probability over the Gaussian field law. For
\(k=2\) this is \(h_A=2\). The upper bound is proved (Mahler); the lower bound
is heuristic.

### 3.2 Construction S: a small element \(\gamma\) (A1; Models A/B)

Let \(K=\mathbb Q(\alpha)\) be the NFS field, with one large embedding
\(|\alpha_1|\asymp M\) and \(d-1\) small embeddings
\(|\alpha_i|=O(1)\). Suppose there is
\[
\gamma\in\mathcal O_K\setminus(\mathbb Q+\mathbb Q\alpha)
\]
with
\[
|\gamma_i|=O(1)\quad(2\le i\le d),\qquad
|\gamma_1|=O(M).
\]
Then for \(a,b,c\in[-V,V]\),
\[
a+b\alpha+c\gamma
\]
has large conjugate \(b\alpha_1+O(V)=O(VM)\), and small conjugates
\(O(V)\). Hence
\[
|\operatorname{Norm}(a+b\alpha+c\gamma)|
\asymp M\,V^d=M\,B^{dg},
\]
so \(h_R=h_A=1\) and A1 holds. The rational value is
\[
\phi(a+b\alpha+c\gamma)=a+bm+c\,\phi(\gamma).
\]
If \(\phi(\gamma)=O(M)\), the three terms are all \(O(VM)\), so the rational
value has height \(M^1V\) and its smoothness loss is still
\(h_R/(3\kappa\beta)\) at leading order (the \(V\)-factor is
\(e^{O(\Lambda)}=e^{o(D\Lambda)}\)).

**The existence of \(\gamma\) is the gap.** I now show why it is not a
formality.

> **Proposition 3.1 (Minkowski count).**
> Let \(K\) be a degree-\(d\) field with discriminant
> \(|\Delta_K|\asymp M^{2(d-1)}\), as for the base-\(m\) polynomial with one
> root of size \(M\) and \(d-1\) roots of size \(O(1)\). For fixed \(C,C'>0\),
> the number of \(\gamma\in\mathcal O_K\) with
> \(|\gamma_i|\le C\) for \(2\le i\le d\) and \(|\gamma_1|\le C'M\) is
> \[
> O\!\left(\frac{M\cdot 1^{d-1}}{\sqrt{|\Delta_K|}}\right)
> =O(M^{2-d})\to0.
> \]
> Hence for \(d\ge3\) a generic field has no such \(\gamma\) outside the
> two-dimensional span of \(1,\alpha\). **[elementary given the discriminant
> estimate; the discriminant estimate is standard for the base-\(m\) law]**

*Sketch.* The Minkowski embedding of \(\mathcal O_K\) is a lattice of
covolume \(\sqrt{|\Delta_K|}\). The box
\([-C'M,C'M]\times[-C,C]^{d-1}\) has volume \(O(M)\), so it contains
\(O(M/\sqrt{|\Delta_K|})=O(M^{2-d})\) lattice points. \(\square\)

The proposition does not say "no \(\gamma\)"; it says the supply is \(O(1)\),
not \(e^{\Theta(\Lambda)}\). A positive-density family of fields cannot have
such a \(\gamma\) for a fixed \(C\), because the count tends to zero. Special
fields can: the clean special case is a root of unity \(\zeta\in\mathcal O_K\),
for which all conjugates have modulus \(1\), so the box count is \(O(1)\) but
the element exists whenever \(K\) contains \(\mathbb Q(\zeta)\).

> **Proposition 3.2 (root of unity forces a root of unity mod \(N\)).**
> Suppose \(\zeta\in\mathcal O_K\) is a root of unity of order \(q>2\) and
> \(\phi:\mathcal O_K\to\mathbb Z/N\) is the evaluation
> \(\alpha\mapsto m\). Then \(\phi(\zeta)\in\mathbb Z/N\) is a \(q\)-th root
> of unity. If \(N\) has no nontrivial \(q\)-th root of unity (for example, a
> semiprime with both prime factors \(\equiv2\bmod3\) and \(q=3\)), the
> construction does not exist. Finding such a root for general \(N\) is not
> known to be easier than factoring. **[elementary]**

Thus the only A1-compatible direction we can name constructively is a root of
unity, and it covers only special \(N\). This is the precise sense in which
"the existence of the 3D form" is missing: it is not a matter of choosing a
better polynomial; it is a constraint on the arithmetic of \(N\).

For the *terminal* descent lattice \(P\) (an ideal of norm \(\ell\)), the
covolume is \(N(P)\sqrt{|\Delta_K|}=\ell\,M^{d-1}\), larger than
\(\sqrt{|\Delta_K|}\), so the same count (with an extra \(1/\ell\)) gives
\(O(M^{2-d}/\ell)\) elements with the required profile. The lattice is
*sparser*, not denser. The requirement is a rank-3 sublattice whose basis has
the *conjugate profile* (one large, \(d-1\) small) and whose box norm is
\(M B^{dg}\). That is a 3-dimensional CVP problem in a rank-\(d\) lattice, and
no proof or construction is known. This is the terminal version of the same
gap.

### 3.2b Construction T: the ternary accounting object (A1-size, not a norm)

The concurrent note `terminal-3d-form.md` §3 constructs a different 3D
object. Choose \(q_0,r_0,s_0\in(M/2,M]\) and put
\[
G(X,Y,Z)=q_0X-r_0Y-s_0Z,
\]
so \(G(r_0,s_0,q_0)=0\). Choose a homogeneous degree-\(d_f\) form \(F_0\) with
\[
F_0(r_0,s_0,q_0)=N,\qquad \|F_0\|_\infty=O(M),
\]
and a Gaussian homogeneous degree-\((d_f-1)\) form \(R\) of height
\(\sigma=M^{2H}\). Set
\[
F=F_0+2GR.
\]
Then \(F(r_0,s_0,q_0)=N\), so \(F\) and \(G\) vanish at the common point mod
\(N\). The sizes are
\[
|G(a,b,c)|\asymp MB^g,\qquad
|F(a,b,c)|\asymp M^{1+2H}B^{d_fg},
\]
so the literal **A1-size** statement holds with coefficient exponent \(1\)
and width exponent \(d_f\). The loss is the paper's
\(J=\kappa g/3+2(1+H)/(3\kappa b)\), and the dimension-barrier calculation
gives \(1.679895\) (thin) and \(6^{1/3}=1.817121\) (full guard) — the numbers
of Models A/B/T.

The catch is **A6-field**. The form \(F\) is a ternary homogeneous form of
degree \(d_f\). For \(d_f>3\) it is not the norm form of a degree-\(d_f\) field
extension of \(\mathbb Q\): a ternary form corresponds to a 3-dimensional
coefficient space, i.e. a *quadratic* element, and that is Construction M with
coefficient height \(M^{2(1+2H)}\), not \(M^{1+2H}\). A general ternary cubic
is not a norm form either (norm forms are a proper subvariety). Consequently:

* there is no number field \(K\), hence no prime ideals, no child labels and no
  descent recursion;
* a generic ternary form is absolutely irreducible, so
  \(F\equiv0\pmod\ell\) is a plane curve, not a union of linear factors; there
  is no degree-one prime ideal of norm \(\ell\), and the supply count
  \(B^{3g-1}\) is only the density of the curve modulo \(\ell\), not a lattice
  determinant;
* the square step needs a product of algebraic values to be a square in \(K\);
  a product of ternary form values has no ideal interpretation;
* the rational side \(G\) and the algebraic side \(F\) share a zero mod \(N\)
  but are not linked by a ring homomorphism, so no algebraic cofactor can be
  certified.

Thus Construction T satisfies **(A6-size)** and fails **(A6-field)**. Its
\(1.679895/1.817121\) numbers are accounting values, not terminal NFS
relations. `terminal-3d-form.md` §3.3, `3d-mnfs-combination.md` §3.3.

A second formal lift, the **linear-form lift**
\[
G=L_1-mL_2,\qquad F^{(i)}=f^{(i)}(L_1,L_2),
\]
with \(L_1,L_2\) linear forms in \(R\) variables, realises A1-size and a
genuine \(R\)-variable rational form. But \((L_1,L_2)\) has an
\((R-2)\)-dimensional kernel: on a box of side \(e^{v\Lambda}\), each value
pair has \(e^{(R-2)v\Lambda}\) preimages, all with the same \(G\) and
\(F^{(i)}\). The supply count \(e^{Rv-a}\) wrongly counts those preimages as
independent; the honest supply is \(e^{2v-a}\). The lift is *degenerate* and
gives no dimension gain. `3d-mnfs-combination.md` §3.2.

### 3.3 A1, stated precisely

For the record, the assumption used by every 3D constant is:

> **(A1) Ternary norm bound.** There are constants \(h_R,h_A\) with
> \(h_R=h_A=1\) and, for every admissible \(N\), a homogeneous degree-\(d\)
> form \(\Phi\in\mathbb Z[X_1,X_2,X_3]\), a linear form
> \(R\in\mathbb Z[X_1,X_2,X_3]\), and a ring homomorphism
> \(\phi:\mathbb Z[\alpha]\to\mathbb Z/N\) such that
> \[
> \Phi=\operatorname{Norm}_{K/\mathbb Q}\Bigl(\sum_{i=1}^3X_i\beta_i\Bigr),
> \qquad R=\phi\Bigl(\sum_{i=1}^3X_i\beta_i\Bigr),
> \]
> for a rank-3 lattice \(\mathbb Z\beta_1+\mathbb Z\beta_2+\mathbb Z\beta_3
> \subset\mathcal O_K\), and on the box \(|X_i|\le V\),
> \[
> M^{1-o(1)}V^{d-o(1)}
> \le |\Phi(X)|\le M^{1+o(1)}V^{d+o(1)},
> \qquad
> |R(X)|\le M^{1+o(1)}V^{1+o(1)}.
> \]
> **[accounting for the upper bounds; open for the existence and the lower
> bound]**

The upper bound is what the cost model needs. The lower bound is what the
smoothness yield needs; without it, the norms could be atypically small and
the Dickman estimate would be pessimistic (not a soundness problem, but a
cost-accounting problem). Both are unproved for \(r=3\).

### 3.4 Why the natural "two-polynomial" tricks do not repair A1

* **Multiply by a rational.** Replacing \(\gamma\) by \(\gamma/p\) makes all
  conjugates small, but the integer element \(p\gamma\) has norm multiplied by
  \(p^d\); the denominator contributes a large prime outside the factor base.
  The smoothness test sees the numerator \(p^d\Phi\), whose height is
  \(M^{1+o(1)}p^{d}V^d\), not \(MV^d\). If \(p>B\), the denominator is not
  smooth. If \(p\le B\), the denominator is a column, but then
  \(\gamma/p\) is not an integral basis element and the lattice changes with
  \(p\).
* **Use \(\alpha^2\).** The element \(a+b\alpha+c\alpha^2\) is the degree-2 mark
  in disguise; its large conjugate is \(cM^2\), so the height is \(M^2\).
  This is Model C.
* **Use a unit.** A unit with all \(d-1\) small conjugates \(O(1)\) has
  \(|\gamma_1|=1/\prod_{i\ge2}|\gamma_i|=O(1)\), hence is bounded in every
  embedding, hence a root of unity by Kronecker. Units with a large conjugate
  have a large conjugate in some small embedding too, which blows up the norm
  product.
* **Use a different field for the third coordinate.** That is MNFS, not a 3D
  box: the third coordinate indexes a field, not a direction in one field. It
  changes the relation-yield row, not the norm height. See Section 4.4.

---

## 4. Smoothness, supply, and the unified ledger

### 4.1 The two losses

For a value of height \(e^{hD\Lambda/\kappa}=M^h\) tested against a cutoff
\(e^{b\Lambda}\), the Dickman parameter is
\[
u=\frac{hD}{\kappa b}+o(D),
\]
and
\[
-\log\rho(u)\sim u\log u
=\frac{h}{3\kappa b}\Lambda+o(\Lambda).
\]
Thus the rational loss is
\[
s_R=\frac{h_R}{3\kappa\beta}.
\]
For the algebraic norm \(M^{h_A}e^{dv\Lambda}\) tested against
\(e^{a\Lambda}\),
\[
u_A=\frac{h_AD}{\kappa a}+\frac{dv}{a}
=\frac{D}{\kappa a}(h_A+\kappa^2v),
\]
so
\[
s_A=\frac{h_A}{3\kappa a}+\frac{\kappa v}{3a}.
\]
These are **(1.2)**. The total per-point loss is
\[
s=s_R+s_A.
\]
In the single-field terminal normalization \(a=\beta\), \(v=g\beta\), this is
\[
s=\frac{h_R+h_A}{3\kappa\beta}+\frac{\kappa g}{3}=J,
\]
which is **(1.1)**. **[heuristic: Dickman with uniform \(o(1)\); the addition
of the two \(u\log u\) losses is the linearization at
\(u=\Theta(D)\)]**

### 4.2 The main-sieve supply

Let the box have dimension \(r\), width \(V=e^{v\Lambda}\), and no congruence
(the main sieve). The number of marks is \(e^{rv\Lambda}\). A fraction
\(e^{-s\Lambda}\) is smooth on both sides (times the fan factor
\(e^{\eta\Lambda}\) for the "some field" semantics). The number of relations
is
\[
e^{(rv-s+\eta+o(1))\Lambda}.
\]
A dependency needs \(e^{c_{\mathrm{col}}\Lambda}=e^{\beta\Lambda}\) relations.
Hence the **main supply row** is
\[
rv-s_R-s_A+\eta\ge\beta.
\tag{4.1}
\]
With \(\eta=\beta-a\), (4.1) is equivalent to
\[
rv-a\ge s_R+s_A.
\tag{4.2}
\]

### 4.3 The terminal supply

A terminal step kills one parent prime \(\ell=e^{\beta\Lambda}\); it needs
*one* relation, not \(e^{\beta\Lambda}\). The box is a slice of the
special-prime lattice, so its point count is \(e^{(rv-\beta)\Lambda}\). The
supply is
\[
rv-\beta-s_R-s_A+\eta\ge0,
\]
which, with \(\eta=\beta-a\), is again
\[
rv-a\ge s_R+s_A.
\tag{4.3}
\]
So the main and terminal supplies have the *same* inequality once the fan is
present. The difference is the cost row: the terminal step pays for one box,
the main sieve pays for the matrix.

### 4.4 What the fan does and does not do

The fan multiplies the number of algebraic tests by \(e^{\eta\Lambda}\) and the
algebraic column exponent by \(\eta\), so \(c_{\mathrm{col}}\) stays
\(\max(\beta,a+\eta)=\beta\). It does **not** change the per-field norm height:
each \(f_i\) still has coefficient height \(M^{1+2h_g}\), so each per-field
norm is still \(M^{1+2h_g}B^{dg}\). This is the content of
`coppersmith-mnfs-constant.md` §3: MNFS splits the cutoffs and pays the gap
with fields; it does not shrink the norm. Consequently, combining MNFS with a
3D box gives the *same* height parameter \(h=h_A=h_R\) as the 3D box alone;
the fan only changes the \(t\)-dependence of the supply, not the height.

In the A1 models there is a further multiplication of the hypothesis: the fan
requires an A1 form for *each* field \(K_i\) of the fan, i.e.
\(e^{\eta\Lambda}\) small elements \(\gamma_i\), one per field. The Minkowski
count of §3.2 applies to each; the existence problem is multiplied by the fan
size. In the degree-2 mark model the form
\(\operatorname{Res}(f_i,P)\) exists automatically for every field, which is
why Models C/D are fully specified and Models A/B are not.

### 4.5 The row table

All rows are exponents in \(\Lambda\). \(C\) is the budget.

| Row | Main sieve | Terminal descent |
|---|---|---|
| setup (base-\(m\), field) | \(o(1)\) | \(o(1)\) |
| setup (3D form / \(\gamma\) search) | \(\sigma\) (open) | \(\sigma\) (open) |
| box scan | \(rv\) | \(rv\) |
| rational filter | \(rv\) | \(rv\) |
| algebraic tests (fan) | \(rv-s_R+\eta\) | \(rv-s_R+\eta\) |
| relation supply | \(rv-a\ge s_R+s_A\) | \(rv-a\ge s_R+s_A\) |
| matrix assembly | \(\beta\) | — |
| sparse linear algebra | \(2\beta\) | — |
| kernel / dependency | \(\beta\) | — |
| rational square root | \(\beta+o(1)\) | — |
| algebraic square root | \(\beta+o(1)\) | — |
| gcd / verification | \(\beta+o(1)\) | — |
| terminal raw draw | — | \(\beta+s-\eta\) |
| descent depth / branching | — | \(o(1)\) multiplier |
| retries / restarts | \(o(1)\) | \(o(1)\) |

At the optimum of the free models, \(rv=2\beta=C\), so the scan and the linear
algebra tie; the tests, assembly, square root and gcd rows are strictly below
\(C\). In the guarded models, \(rv=r\beta=C\) with \(r=3\), the scan ties, and
the linear algebra row is \(2\beta=2C/3<C\). The terminal raw draw equals the
scan at the equality point.

---

## 5. Derivation of the constants

### 5.1 Free models: the one-parameter family

Assume the box guard does not bind (\(g<1\)), i.e. the thin-box supply is
granted. Put
\[
C=rv=2\beta,\qquad a=t\beta,\qquad v=C/r,\qquad \beta=C/2.
\]
Then (4.2) becomes
\[
C\left(1-\frac t2\right)
\ge \frac{2}{3\kappa C}\Bigl(h_R+\frac{h_A}{t}\Bigr)
+\frac{2\kappa}{3tr}.
\tag{5.1}
\]
AM–GM over \(\kappa\):
\[
C\left(1-\frac t2\right)
\ge \frac43\sqrt{\frac{h_R+h_A/t}{trC}},
\]
hence
\[
C^3\ge
\frac{16\,(h_Rt+h_A)}{9\,r\,t^2\,(1-t/2)^2}.
\tag{5.2}
\]
For \(h_R=h_A=h\),
\[
C^3\ge \frac{16h(1+t)}{9rt^2(1-t/2)^2}.
\tag{5.3}
\]
The \(t\)-dependent factor
\[
\frac{1+t}{t^2(1-t/2)^2}
\]
has its minimum at
\[
t_*=\frac{\sqrt{13}-1}{3}=0.8685170918\ldots,
\]
where its value is
\[
K=\frac{92+26\sqrt{13}}{24}=7.739347215\ldots.
\]
Therefore
\[
C^3=\frac{16hK}{9r}
=\frac{2h\,(92+26\sqrt{13})}{27r}.
\tag{5.4}
\]
For \(r=3\) these are the **main-sieve rows** of the 3D+MNFS program:

* **Model A main sieve (\(h=1\)):**
  \[
  C_{A,\mathrm{main}}
  =\left(\frac{2(92+26\sqrt{13})}{81}\right)^{1/3}
  =1.661448369\ldots .
  \]
* **Model C main sieve (\(h=2\)):**
  \[
  C_{C,\mathrm{main}}
  =\left(\frac{4(92+26\sqrt{13})}{81}\right)^{1/3}
  =2.093293774\ldots .
  \]

The equality point for general \(h\) is
\[
\beta=\frac C2,\quad v=\frac Cr,\quad
\kappa^2=\frac{hr(1+t_*)}{C},\quad
a=t_*\beta,\quad \eta=(1-t_*)\beta.
\tag{5.5}
\]
For Model A: \(\kappa=1.836816\), \(\beta=0.830724\), \(v=0.553816\),
\(a=0.721498\), \(\eta=0.109226\), \(s_R=0.218452\), \(s_A=0.721498\).
For Model C: \(\kappa=2.314244\), \(\beta=1.046647\), \(v=0.697765\),
\(a=0.909031\), \(\eta=0.137616\), \(s_R=0.275232\), \(s_A=0.909031\).
The supply (4.2) is tight: \(rv-a=s_R+s_A\).

At this point the scan \(rv=C\), the linear algebra \(2\beta=C\), the tests
\(C-s_R+\eta\), the square root and gcd \(\beta\), and the supply all fit
inside \(C\). The binding rows of the *main sieve* are scan and linear
algebra. These rows are not yet the final constants: the terminal descent is
field-specific and does not admit the fan, and it is priced in §5.3.

### 5.2 Guarded models: \(g\ge1\)

The terminal lattice has one congruence modulo \(\ell=e^{\beta\Lambda}\). The
pointwise count is justified only when the box side exceeds \(\ell\), i.e.
\(g\ge1\) (Lemma 2 of `terminal-dimension-barrier.md`). Set \(v=\beta\). The
box scan is \(r\beta\), the linear algebra is \(2\beta\), and for \(r=3\)
the scan binds: \(C=3\beta\). The terminal supply is
\[
(r-1)\beta\ge s_R+s_A
=\frac{h_R+h_A}{3\kappa\beta}+\frac{\kappa}{3}.
\tag{5.6}
\]
The cost is
\[
c=\beta+\frac{h_R+h_A}{3\kappa\beta}+\frac{\kappa}{3}.
\tag{5.7}
\]
For fixed \(\beta\), minimize over \(\kappa\):
\[
c=\beta+\frac{2}{3}\sqrt{\frac{h_R+h_A}{\beta}}.
\]
Minimize over \(\beta\):
\[
\beta=\Bigl(\frac{h_R+h_A}{9}\Bigr)^{1/3},\qquad
c=\Bigl(3(h_R+h_A)\Bigr)^{1/3}.
\tag{5.8}
\]
For \(r=3\) the supply (5.6) is tight at this point; for \(r>3\) it is slack,
so (5.8) is the guarded constant for every \(r\ge3\) (with \(h\) fixed). For
the degree-\((r-1)\) mark, \(h_R+h_A=2(r-1)\), so the constant grows with \(r\):

* **Model B (A1-size, \(h_R+h_A=2\)):**
  \[
  C_B=(6)^{1/3}=1.817120593\ldots .
  \]
* **Model D (degree-2 mark at \(r=3\), \(h_R+h_A=4\)):**
  \[
  C_D=(12)^{1/3}=2.289428485\ldots .
  \]

These are the values of the A1-size object (Model T, ternary non-norm) and,
numerically, of the hypothetical genuine A1 field norm of §3.2. For the genuine
power-basis mark, only Model D applies.

For Model B: \(\beta=C/3=0.605707\), \(\kappa=C=1.817121\),
\(s_R=0.302853\), \(s_A=0.908560\), \(s_R+s_A=1.211414=2\beta\). The main
scan is \(3\beta=C\), the main tests are \(C-s_R=1.514268\), the linear
algebra is \(2\beta=1.211414\). The terminal scan and raw draw both equal
\(C\). The fan is inactive (\(t=1\), \(\eta=0\)): any \(t<1\) raises the tests
row above \(C\) or the algebraic loss above the supply.

For Model D: \(\beta=C/3=0.763143\), \(\kappa=C=2.289428\),
\(s_R=0.381571\), \(s_A=1.144714\), \(s_R+s_A=1.526286=2\beta\). The main
scan is \(C\), the linear algebra \(2\beta=1.526286\). The terminal raw draw
is \(C\).

### 5.3 The terminal row and the shared \(\beta\)

The descent is field-specific. A request prime \(\ell\) is an ideal
\(\mathfrak p\) in one field \(K_i\); a relation that kills it must be an
element of \(\mathfrak p\) in \(K_i\). The MNFS fan cannot be evaluated at that
element in another field. Therefore the terminal step is **single-field**:
\(a=\beta\), \(\eta=0\). This is the same reduction as the paper's
terminal-step barrier, and it changes the binding row.

#### Free terminal (thin box, \(g<1\), \(\theta=1\), single field)

With \(h_R=h_A=h\), the loss is
\[
J=\frac{2h}{3\kappa\beta}+\frac{\kappa v}{3\beta},
\]
the supply is \((rv-\beta)\ge J\), and the cost is \(c=\beta+J\). At the
optimum \(c=rv\) and \(J=c-\beta\), so
\[
c-\beta=\frac{2h}{3\kappa\beta}+\frac{\kappa c}{3r\beta}
\;\Longrightarrow\;
c(3r\beta-\kappa)=3r\beta^2+\frac{2rh}{\kappa}
\;\Longrightarrow\;
c=\frac{3r\beta^2+2rh/\kappa}{3r\beta-\kappa}.
\tag{5.9}
\]
Minimizing over \(\kappa\) and \(\beta\) gives the dimension-barrier free
value (its (3.1) with \(\rho=h\)):
\[
C_{\mathrm{term,free}}=\Bigl(\frac{128h}{9r}\Bigr)^{1/3}.
\tag{5.10}
\]
For \(r=3\):

* **Model A terminal (\(h=1\)):**
  \[
  C_{A,\mathrm{term}}=\Bigl(\frac{128}{27}\Bigr)^{1/3}
  =1.679894733\ldots,
  \]
  with \(\beta=0.839947\), \(\kappa=1.88988\), \(v=0.559965\).
* **Model C terminal (\(h=2\)):**
  \[
  C_{C,\mathrm{term}}=\Bigl(\frac{256}{27}\Bigr)^{1/3}
  =2.116534736\ldots,
  \]
  with \(\beta=1.058267\), \(\kappa=2.38111\), \(v=0.705511\).

#### Shared \(\beta\)

In a single run the base \(B=e^{\beta\Lambda}\) is shared by the main sieve and
the descent, so the true constant is
\[
C=\min_{\beta,\kappa,v,t}\max\{\text{all rows at that }\beta\}.
\]
At the terminal-optimal \(\beta=C/2\) the main linear-algebra row is
\(2\beta=C\), so it ties the terminal row; the main scan and tests can be kept
at or below \(C\). (The main-sieve *global* optimum is lower, 1.661448 /
2.093294, but it sits at a smaller \(\beta\), which the terminal row does not
allow.) Therefore the free end-to-end constants are
\[
C_A^{\mathrm{free}}=1.679894733\ldots,\qquad
C_C^{\mathrm{free}}=2.116534736\ldots .
\]
The main-sieve gains 1.661448 and 2.093294 are real but **non-binding**.

#### Guarded

At \(g=1\) the terminal row is §5.2's constant:
\[
C_A^{\mathrm{guard}}=6^{1/3}=1.817120593\ldots,\qquad
C_D^{\mathrm{guard}}=12^{1/3}=2.289428485\ldots .
\]
At the terminal-optimal \(\beta\), the main sieve can be brought to the same
value by choosing \(v=\beta\), \(t=1\), so the shared-\(\beta\) final is the
guarded terminal constant. The main-sieve 1.661448 is again wasted.

#### Split guard and the accounting A1t point

For a **genuine field norm** the request prime is an ideal in one field, so the
fan is inactive and the guard is against the common rational cutoff \(b\). For
the **non-norm A1t object** the algebraic side has no field, and the note
`3d-mnfs-combination.md` keeps the fan active with the *split guard* \(v\ge a\)
against the algebraic request prime \(a<b\). The ledger is
\[
\text{scan }3v,\quad
\text{tests }3v-s_R+\eta,\quad
\text{sparse }2b,\quad
\text{supply }3v\ge a+J,
\]
with
\[
J=\frac{1}{3\delta}\Bigl(\frac1b+\frac1a\Bigr)+\frac{\delta v}{3a}.
\]
At the optimum all active rows are tight:
\[
v=a=\frac C3=0.574069\ldots,\quad b=0.821946\ldots,\quad
\delta=1.636058\ldots,
\]
\[
\eta=b-a=s_R=0.247877\ldots,\quad J=2a=1.148138\ldots,
\]
and
\[
C=1.7222070367\ldots,
\tag{5.11}
\]
where \(C^3\) is the largest real root of
\[
16y^3-24y^2-345y+256=0.
\tag{5.12}
\]
The sparse row \(2b=1.643893\ldots<C\) is slack. This is the **algebraic-row**
accounting value. A terminal ledger that must also service a rational request
prime uses the full guard \(v\ge b\) and costs \(6^{1/3}=1.817121\); the
whole-ledger maximum is therefore 1.817121. The genuine field-norm analogue is
2.169845 (split algebraic row) / 2.289428 (full), both above the 2D fan
1.9018836. `3d-mnfs-combination.md` §4.3, §5.

#### Enumeration overhead

The 3D terminal box has \(S^3\) ambient cells and \(S^3/\ell\) lattice points.
The per-box cost is \(N B^{\delta+o(1)}\) with
\[
\delta=\begin{cases}
0,&\text{sublattice sieve},\\
1/3,&\text{line sieve},\\
1,&\text{dense ambient sieve},
\end{cases}
\]
so the terminal cost gains \(+\delta b\). At \(\delta=0\) the constants above
stand. At \(\delta=1/3\) the genuine mark gives
\((4000/243)^{1/3}=2.543809\) and the A1t object gives
\((10/9)6^{1/3}=2.019023\); at \(\delta=1\) they give
\((256/9)^{1/3}=3.053\) and \((128/9)^{1/3}=2.422827\). The sublattice sieve is
therefore part of the algorithm spec, not an implementation detail.
`terminal-3d-cost.md` §3, `terminal-dimension-exact.md` §3–4.

**Composition verdict.** The MNFS fan lowers the main-sieve row from 1.679895
to 1.661448 (A1) and from 2.116535 to 2.093294 (mark) at the main sieve's own
\(\beta\). But the genuine terminal descent is single-field, and at its
optimal \(\beta=C/2\) the main linear-algebra row is \(2\beta=C\), so the
shared base forces the main row back up to the terminal value. For the non-norm
A1t object the fan survives only at the split algebraic guard, and the whole
ledger still takes the maximum with the rational entry (1.817121). Hence
**MNFS + r=3 does not beat the r=3 terminal box alone in any genuine model**;
and the r=3 terminal box alone beats MNFS only if A1-size, A6-field and (for
the thin value) the thin-box supply are all granted.

### 5.4 Baselines

* **GNFS** (\(r=2\), one field, \(h=1\), common cutoff \(a=\beta\)): the same
  chain with \(r=2\), \(t=1\) gives
  \[
  C_{\mathrm{GNFS}}=(64/9)^{1/3}=1.922999427\ldots .
  \]
* **MNFS** (\(r=2\), fan, \(h=1\)): (5.4) at \(r=2\) gives
  \[
  C_{\mathrm{MNFS}}
  =\Bigl(\frac{92+26\sqrt{13}}{27}\Bigr)^{1/3}
  =1.901883612\ldots,
  \]
  with \(\beta=0.950941806\), \(\kappa=1.401753235\),
  \(a=0.825909212\), \(\eta=0.125032594\),
  \(s_R=0.250065188\), \(s_A=0.825909212\). This is the published
  Coppersmith/Lee–Venkatesan constant.
* **Multiplicative norm** (if the algebraic width exponent grows like
  \(r d\), e.g. a product of \(r\) degree-\(d\) forms): the norm-growth ratio
  is \(\rho=r\), and the dimension-barrier free formula (2.1) gives
  \[
  C_{\mathrm{mult}}=(128/9)^{1/3}=2.422827457\ldots,
  \]
  independent of \(r\) (the "third row" of
  `terminal-dimension-barrier.md` §3.1). This is the worst case and shows
  how sensitive the constant is to A1. (This is a different failure from the
  degree-\(k\) mark, which raises the coefficient height \(M^k\).)

### 5.5 Sensitivity to \(r\), \(m\), \(h_g\)

* **Dimension.** For the free A1 main sieve,
  \(C_r=C_2(2/r)^{1/3}\): \(r=3\) gives 1.661448, \(r=4\) gives 1.509526.
  For the degree-\(k\) mark, \(h=k=r-1\), so the main-sieve row obeys
  \(C_r^3=2(r-1)(92+26\sqrt{13})/(27r)\): \(r=3\) gives 2.093294,
  \(r=4\) gives 2.177113. The mark's height grows with \(r\), which is why
  the "more dimensions" gain reverses. The terminal rows are
  \((128h/(9r))^{1/3}\); they are the end-to-end constants.
* **Pairs.** Under the shared-all-smooth semantics, \(m\) pairs multiply the
  loss by \(m\), and the guarded constant scales as \(m^{2/3}\):
  \(C\propto m^{2/3}\). Separate boxes leave the max unchanged; any-one
  semantics leaves the leading order unchanged. Pairs do not help.
* **Gaussian height.** \(C\propto(1+h_g)^{1/3}\) in every row, from the
  coefficient factor \(M^{1+2h_g}\). At \(h_g=1\), the A1-size object becomes
  \(12^{1/3}=2.289428\). The Gaussian exponent is not a free improvement; it
  is the price of the randomized field construction.

---

## 6. Every row, explicitly, for Model A and Model C

### 6.1 Model A (A1, free, \(r=3\))

Parameters (main sieve, its own optimum): \(C=1.661448\), \(\beta=0.830724\),
\(v=0.553816\), \(\kappa=1.836816\), \(a=0.721498\), \(\eta=0.109226\),
\(s_R=0.218452\), \(s_A=0.721498\). The last two rows are the single-field
terminal row at *its* optimum, not at the main-sieve parameters.

| Step | Exponent | Value | Status |
|---|---:|---:|---|
| base-\(m\) setup | \(o(1)\) | — | proved |
| 3D form / \(\gamma\) search | \(\sigma\) | open | **missing** |
| box scan \(rv\) | \(C\) | 1.661448 | accounting |
| rational filter | \(C\) | 1.661448 | accounting |
| algebraic tests \(rv-s_R+\eta\) | 1.552222 | < C | accounting |
| main supply \(rv-a\) vs \(s_R+s_A\) | 0.939950 = 0.939950 | tight | heuristic (Dickman) |
| matrix assembly | \(\beta\) | 0.830724 | accounting |
| linear algebra | \(2\beta=C\) | 1.661448 | proved algorithm, heuristic model |
| kernel | \(\beta\) | 0.830724 | proved for a given matrix |
| rational sqrt | \(\beta\) | 0.830724 | proved |
| algebraic sqrt | \(\beta\) | 0.830724 | proved given the dependency |
| gcd / verify | \(\beta\) | 0.830724 | proved |
| terminal, free model | \((128/27)^{1/3}\) | 1.679895 | **binds (free)** |
| terminal, split algebraic | cubic (5.12) | 1.722207 | **binds (split)** |
| terminal, guarded model | \(6^{1/3}\) | 1.817121 | **binds (guarded)** |

The table prices the *main sieve* at its own optimum. It is not the final
constant. The terminal descent is single-field for a genuine norm; the A1t
object (Model T) also admits the split algebraic guard. The terminal row costs
1.679895 (thin), 1.722207 (split algebraic) or 1.817121 (full, \(\beta=0.605707\),
\(\kappa=1.817121\)). Hence the end-to-end constant is **1.679895 thin /
1.722207 split / 1.817121 full**; the thin and split values require the
non-norm A1t object, and the whole ledger with a rational entry is 1.817121.
The main-sieve optimum 1.661448 is lower; at the shared terminal \(\beta\) the
main linear-algebra row \(2\beta\) ties the terminal row.

### 6.2 Model C (degree-2 mark, free, \(r=3\))

Parameters (main sieve, its own optimum): \(C=2.093294\), \(\beta=1.046647\),
\(v=0.697765\), \(\kappa=2.314244\), \(a=0.909031\), \(\eta=0.137616\),
\(s_R=0.275232\), \(s_A=0.909031\). The last two rows are the single-field
terminal row at *its* optimum.

| Step | Exponent | Value | Status |
|---|---:|---:|---|
| base-\(m\) setup | \(o(1)\) | — | proved |
| degree-2 form | \(o(1)\) | — | proved construction |
| box scan \(rv\) | \(C\) | 2.093294 | accounting |
| rational filter | \(C\) | 2.093294 | accounting |
| algebraic tests \(rv-s_R+\eta\) | 1.955678 | < C | accounting |
| main supply \(rv-a\) vs \(s_R+s_A\) | 1.184263 = 1.184263 | tight | heuristic |
| matrix assembly | \(\beta\) | 1.046647 | accounting |
| linear algebra | \(2\beta=C\) | 2.093294 | proved algorithm, heuristic model |
| square root / gcd | \(\beta\) | 1.046647 | proved |
| terminal, free model | \((256/27)^{1/3}\) | 2.116535 | **binds (free)** |
| terminal, split algebraic | \(3d\)-mnfs §4.3 | 2.169845 | **binds (split)** |
| terminal, guarded model | \(12^{1/3}\) | 2.289428 | **binds (guarded)** |

The table prices the *main sieve* at its own optimum. It is not the final
constant. The terminal descent is single-field; it costs 2.116535 (thin),
2.169845 (split algebraic) or 2.289428 (full, \(\beta=0.763143\),
\(\kappa=2.289428\)). Hence the end-to-end constant is **2.116535 thin /
2.169845 split / 2.289428 full**. Both are worse than MNFS 1.901884. The
main-sieve optimum 2.093294 is lower; at the shared terminal \(\beta\) the main
linear-algebra row ties the terminal row.

---

## 7. Proved, heuristic, and missing

### 7.1 Status ledger

| Step | Status | Evidence |
|---|---|---|
| base-\(m\) polynomial \(f(m)=N\), \(|c_i|\le M\) | **proved** | elementary |
| binary norm bound \(\|f\|_\infty\) | **proved** | coefficient bound |
| ternary resultant upper bound \(M^2V^d\) | **proved** | Mahler bound |
| typical norm lower bound \(M^2V^d\) | **heuristic** | KeyBreak height law |
| power-basis height \(M^{r-1}\) (A1-size false) | **proved upper, heuristic lower** | `terminal-3d-form.md` Lemma 1 |
| A1-size ternary object \(F_0+2GR\) | **accounting/elementary** | `terminal-3d-form.md` §3 |
| A6-field (the A1 object is a degree-\(d_f\) norm) | **false/structural** | `terminal-3d-form.md` §3.3 |
| genuine A1 field norm \(M^1\) for \(r=3\) | **open; Minkowski-obstructed** | §3.2, Prop. 3.1–3.2 |
| thin-box pointwise supply \(g<1\) | **false pointwise; true on average** | Lemma 2 |
| exact count \(V^r/\ell+O(V^{r-1})\); aligned \(g=1\) exact | **proved** | Lemma 2, `terminal-dimension-exact.md` §2 |
| split guard \(v\ge a\) (algebraic request) | **accounting** | `3d-mnfs-combination.md` §4.3 |
| sink \(1.722207\) cubic | **elementary arithmetic** | (5.11)–(5.12) |
| enumeration \(\delta=0,1/3,1\) | **algorithmic** | `terminal-3d-cost.md` §3 |
| smoothness probability \(\rho(u)\) | **heuristic** | Dickman |
| relation independence / uniformity | **heuristic** | standard NFS |
| rank / dependency supply | **heuristic** | standard NFS |
| sparse linear algebra | **proved algorithm; accounting row** | Wiedemann |
| rational square root | **proved** | product tree |
| algebraic square root | **proved given the dependency** | Montgomery/Couveigne |
| sign map nonzero / gcd splits | **heuristic, arithmetic condition identified** | `cogentic-mnfs-sign-map.md` |
| descent per-level supply | **heuristic** | terminal-box model |
| descent depth \(e^{o(\Lambda)}\) | **accounting** | \(O(D)\) levels, \(e^{o(\Lambda)}\) branching |
| termination / expected \(O(1)\) restarts | **heuristic** | sign-map rank |
| final constants \(1.679895,1.722207,1.817121,2.116535,2.169845,2.289428\) | **elementary arithmetic** | §5, §9 |
| enumeration constants \(2.019023,2.543809,2.422827,3.053\) | **elementary arithmetic + algorithmic** | §5.3, §9 |

### 7.2 The first failing row

There are two distinct failures, and they should not be conflated.

**Failure I (genuine field norm, A1-size).** The natural power-basis form has
rational height \(M^{r-1}\) and algebraic height \(M^{(r-1)(1+2H)}\). The exact
obstruction is the resultant degree:

\[
\operatorname{Res}(f,c_0Y^2+c_1XY+c_2X^2)
\]

is homogeneous of degree \(d\) in the mark coefficients; its Mahler bound is
\(M(f)^2M(P)^d\), so its height on \(|c_i|\le V\) is \(M^2V^d\). There is no
way to make the mark degree 2 and keep the height \(M^1V^d\): the exponent
\(2\) is the degree of the mark. The only escape is a *linear* element, i.e.
\(r=2\), or a third basis direction whose conjugates are \(O(1)\) in the small
embeddings, which Prop. 3.1 shows is an \(O(1)\)-supply special event and
Prop. 3.2 shows needs a root of unity mod \(N\) in the constructible case.

**Failure II (A1-size object, A6-field).** The ternary object \(F_0+2GR\)
does satisfy the A1 sizes, so A1-size is not the only obstruction. It fails
because it is not a degree-\(d_f\) norm: no prime ideals, no child labels, no
square certification, and a generic nonlinear congruence
\(F\equiv0\pmod\ell\). This is the precise sense in which "the existence of the
3D form" is missing: one can write down a form with the right *sizes*, but not
one with the right *field structure*.

**Failure III (guarded terminal row).** Even granting A1-size and A6-field,
the main 3D sieve reaches 1.661448, but the descent's \(g\ge1\) terminal box
costs \(6^{1/3}=1.817121\); if the thin-box supply is granted the descent costs
\((128/27)^{1/3}=1.679895\). The exact obstruction is the point count at
\(g<1\): the congruence modulus is \(e^{\beta\Lambda}\), the box side is
\(e^{v\Lambda}\), and the pointwise main term \(V^3/\ell\) dominates the error
\(O(V^2)\) only when \(V\gg\ell\), i.e. \(v>\beta\). At \(v=\beta\) the count
can be zero for a particular \((\ell,\theta)\) (take \(\theta=(0,0,1)\),
\(V<\ell\)); the aligned box \(V=\ell\) is exact. This is Lemma 2 of
`terminal-dimension-barrier.md` and `terminal-dimension-exact.md` §2.

**Failure IV (enumeration).** Even with the sublattice sieve, the terminal row
is the cap; with the line or dense sieve the enumeration row \(\delta b\) is
larger than the height row for the genuine mark (2.543809, 3.053). The
sublattice sieve is therefore part of the algorithm, not a free choice.

### 7.3 What would repair the synthesis

1. **A1-size + A6-field.** Construct, for a positive-density family of \(N\),
   a ternary **norm** form with \(h_R=h_A=1\), prime ideals and a square step.
   By §3.2 the small-\(\gamma\) route needs a fixed \(\gamma\) with \(d-1\)
   small conjugates \(O(1)\); the two known sub-routes are (a) a root of unity
   \(\zeta\in K\) and a \(q\)-th root of unity mod \(N\), and (b) a special
   field with a small element found by lattice reduction. Route (a) covers
   only special \(N\); route (b) is a CVP problem with no proof of the required
   conjugate profile. The ternary \(F_0+2GR\) object is not a repair: it
   satisfies A1-size and fails A6-field.
2. **Thin-box supply.** Prove the pointwise (or second-moment) count
   \(V^3/\ell\) for the actual request primes at \(v<\beta\). This would remove
   the guard and make the A1-size object's 1.679895 end-to-end (still
   conditional on A6-field).
3. **Terminal lattice A1.** Prove that the terminal ideal lattice \(P\) has a
   rank-3 sublattice with the required conjugate profile, and that its box
   norm is \(MV^d\). This is the terminal analogue of A1 and is independent of
   the global form.
4. **Sign-map rank.** Prove that the MNFS/multi-field dependencies have a
   nonzero sign image with probability \(e^{-o(\Lambda)}\), or use the
   two-field squareclass matching of `cogentic-mnfs-sign-map.md` with a proved
   supply.
5. **Descent branching.** Prove that the descent tree has \(e^{o(\Lambda)}\)
   nodes at each level. Without this, the per-level row must be multiplied by
   the branching exponent.
6. **Enumeration.** Keep the sublattice sieve, or prove that the line/dense
   overhead \(\delta b\) can be removed. The exact count `terminal-3d-cost.md`
   §3 and `terminal-dimension-exact.md` §3 give \(\delta=0,1/3,1\).

### 7.4 What cannot work

* **More coordinates with a degree-\((r-1)\) mark.** The height grows as
  \(r-1\), and the main-sieve constant (5.4) increases: \(2.093294\) at
  \(r=3\), \(2.177113\) at \(r=4\); the thin end-to-end terminal values are
  \(2.116535\) and \(2.201285\) (the guarded values are larger). This is the
  standard "higher-dimensional NFS is worse for integers" fact
  (`sub-190-survey.md` §4.3).
* **Shared \(m\) pairs.** The loss multiplies by \(m\); the guarded constant
  scales as \(m^{2/3}\). No leading-order gain.
* **Separate boxes for the fan.** The ledger is a max; adding boxes cannot
  lower a max. The MNFS gain is a *shared* rational side, not more boxes.
* **A cheap smoothness test alone.** At the MNFS optimum the algebraic-test
  row is slack (1.776851 vs 1.901884). Cheaper tests do not lower the binding
  scan/LA rows. At the 3D optimum the tests row is also slack
  (1.552222 vs 1.661448). The binding rows are the scan and the linear
  algebra, or the terminal box.

---

## 8. Correctness and termination

### 8.1 The square congruence

For a dependency \(S\), the construction gives
\[
\prod_{j\in S}R_j=X^2\quad\text{in }\mathbb Z,
\qquad
\prod_{j\in S}(a_j+b_j\alpha+c_j\gamma)=Y^2\quad\text{in }K,
\]
and the evaluation \(\phi\) sends the second identity to
\[
\phi(Y)^2=\prod_{j\in S}R_j=X^2\pmod N.
\]
In the MNFS mode the second identity is required in *each* field \(K_i\) used
by the dependency: the matrix columns are field-tagged, the relation's
algebraic value is tested in one field of the fan, and a dependency may mix
fields. The square-root step computes a root \(Y_i\) in every field that
appears and multiplies the evaluations \(\phi_i(Y_i)\); the rational product
is shared across all fields. The sign-map condition below is the multi-field
version.
Thus \(\phi(Y)\) and \(X\) are two square roots of the same residue. If their
ratio is a nontrivial square root of unity at some prime power dividing \(N\),
then \(\gcd(\phi(Y)-X,N)\) is a proper factor. The sign-map analysis of
`cogentic-mnfs-sign-map.md` shows that a uniform dependency succeeds with
probability at least \(1/2\) once the sign map has nonzero rank; the rank is
not implied by the matrix nullity alone. This is the main extraction
heuristic.

### 8.2 Why the algorithm terminates

* The main sieve produces \(e^{\beta\Lambda}\) relations; the matrix has
  \(e^{\beta\Lambda}\) columns and at least one more row, so a nonzero kernel
  vector exists (linear algebra is exact over \(\mathbb F_2\)).
* Each kernel vector either splits \(N\) or is discarded. The expected number
  of vectors tried is \(O(1)\) under the sign-map heuristic. If the whole
  kernel is exhausted without a split, restart with a fresh field; the
  expected number of restarts is \(O(1)\).
* The descent terminates because each level reduces the prime norm by a
  factor \(e^{\beta\Lambda}\), and the number of levels is
  \(O(D/\beta)=e^{o(\Lambda)}\). At each level the terminal box either finds a
  relation (continue) or fails (retry); the expected retries are
  \(e^{o(\Lambda)}\).
* The outer recursion on the cofactor terminates because \(N\) has
  \(O(\log N)=e^{o(\Lambda)}\) prime factors, and each split reduces the
  input size.
* Every output is verified by division, so the algorithm is Las Vegas: it
  never outputs a wrong factor, and the expected time is
  \(e^{(C+o(1))\Lambda}\) under the stated heuristics.

---

## 9. Reproduction

The constants and equality points were checked with the following Python 3
script (standard library only; no repository files touched).

```python
import math

s13 = math.sqrt(13)
K = (92 + 26*s13)/24          # 7.739347215...
tstar = (s13 - 1)/3           # 0.8685170918...

def free(r, h):
    """Free (thin-box) model: C^3 = 16 h K / (9 r)."""
    C = (16*h*K/(9*r))**(1/3)
    beta = C/2
    v = C/r
    kappa = math.sqrt(h*r*(1+tstar)/C)
    a = tstar*beta
    sR = h/(3*kappa*beta)
    sA = (h/kappa + kappa*v)/(3*a)
    assert abs((r*v - a) - (sR+sA)) < 1e-12
    return C, beta, v, kappa, a, sR, sA

def guard(r, h):
    """Guarded model: C = (3(h_R+h_A))^(1/3), h_R=h_A=h."""
    C = (3*2*h)**(1/3)
    beta = C/3
    kappa = C
    sR = h/(3*kappa*beta)
    sA = h/(3*kappa*beta) + kappa/3
    assert abs((r-1)*beta - (sR+sA)) < 1e-12 or r > 3
    return C, beta, kappa, sR, sA

def term_free(r, h):
    """Single-field free terminal: C = (128 h / (9 r))^(1/3)."""
    C = (128*h/(9*r))**(1/3)
    beta = C/2
    v = C/r
    kappa = math.sqrt(2*r*h/C)
    sR = h/(3*kappa*beta)
    sA = h/(3*kappa*beta) + kappa*v/(3*beta)
    assert abs((r*v - beta) - (sR+sA)) < 1e-12
    return C, beta, v, kappa, sR, sA

for label, (r, h) in [("A1 r=3", (3,1)), ("A1 r=4", (4,1)),
                      ("mark r=3", (3,2)), ("mark r=4", (4,3)),
                      ("MNFS r=2", (2,1))]:
    C, beta, v, kappa, a, sR, sA = free(r, h)
    print(f"{label:10s} main  C={C:.9f} beta={beta:.6f} v={v:.6f} "
          f"kappa={kappa:.6f} a={a:.6f} sR={sR:.6f} sA={sA:.6f}")

for label, (r, h) in [("A1 r=3", (3,1)), ("mark r=3", (3,2)),
                      ("A1 r=4", (4,1)), ("mark r=4", (4,3))]:
    C, beta, v, kappa, sR, sA = term_free(r, h)
    print(f"{label:10s} term  C={C:.9f} beta={beta:.6f} v={v:.6f} "
          f"kappa={kappa:.6f} sR={sR:.6f} sA={sA:.6f}")

for label, (r, h) in [("A1 r=3", (3,1)), ("mark r=3", (3,2)),
                      ("A1 r=4", (4,1)), ("mark r=4", (4,3))]:
    C, beta, kappa, sR, sA = guard(r, h)
    print(f"{label:10s} guard C={C:.9f} beta={beta:.6f} "
          f"kappa={kappa:.6f} sR={sR:.6f} sA={sA:.6f}")

print("GNFS ", (64/9)**(1/3))
print("MNFS ", ((92+26*s13)/27)**(1/3))
print("mult ", (128/9)**(1/3))
print("6^(1/3) ", 6**(1/3), "12^(1/3)", 12**(1/3))

# A1t split-guard accounting value: largest real root of
# 16 y^3 - 24 y^2 - 345 y + 256, then C = y^(1/3).
def bisect(f, lo, hi):
    for _ in range(200):
        mid = (lo + hi)/2
        if f(lo)*f(mid) <= 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi)/2

y = bisect(lambda y: 16*y**3 - 24*y**2 - 345*y + 256, 5.0, 5.2)
print("split A1t ", y**(1/3))          # 1.7222070367
print("line mark ", (4000/243)**(1/3)) # 2.543809428
print("dense mark", (256/9)**(1/3))    # 3.052571313
print("line A1t  ", (10/9)*6**(1/3))   # 2.019022881
print("dense A1t ", (128/9)**(1/3))    # 2.422827457
```

Expected output (rounded):

```
A1 r=3     main  C=1.661448370 beta=0.830724 v=0.553816 kappa=1.836816 a=0.721498 sR=0.218452 sA=0.721498
A1 r=4     main  C=1.509526023 beta=0.754763 v=0.377382 kappa=2.225145 a=0.655525 sR=0.198477 sA=0.655525
mark r=3   main  C=2.093293774 beta=1.046647 v=0.697765 kappa=2.314244 a=0.909031 sR=0.275232 sA=0.909031
mark r=4   main  C=2.177113258 beta=1.088557 v=0.544278 kappa=3.209214 a=0.945430 sR=0.286253 sA=0.945430
MNFS r=2   main  C=1.901883612 beta=0.950942 v=0.950942 kappa=1.401753 a=0.825909 sR=0.250065 sA=0.825909
A1 r=3     term  C=1.679894733 beta=0.839947 v=0.559965 kappa=1.889882 sR=0.209987 sA=0.629961
mark r=3   term  C=2.116534736 beta=1.058267 v=0.705512 kappa=2.381102 sR=0.264567 sA=0.793701
A1 r=4     term  C=1.526285657 beta=0.763143 v=0.381571 kappa=2.289428 sR=0.190786 sA=0.572357
mark r=4   term  C=2.201284833 beta=1.100642 v=0.550321 kappa=3.301927 sR=0.275161 sA=0.825482
A1 r=3     guard C=1.817120593 beta=0.605707 kappa=1.817121 sR=0.302853 sA=0.908560
mark r=3   guard C=2.289428485 beta=0.763143 kappa=2.289428 sR=0.381571 sA=1.144714
A1 r=4     guard C=1.817120593 beta=0.605707 kappa=1.817121 sR=0.302853 sA=0.908560
mark r=4   guard C=2.620741394 beta=0.873580 kappa=2.620741 sR=0.436790 sA=1.310371
GNFS  1.9229994270765445
MNFS  1.901883612
mult  2.4228274571095194
6^(1/3)  1.8171205928321397 12^(1/3) 2.2894284851066637
split A1t  1.7222070367
line mark  2.543809428
dense mark 3.052571313
line A1t   2.019022881
dense A1t  2.422827457
```

The `mark r=4` guarded row uses \(h_R=h_A=k=r-1=3\), hence
\(C=(18)^{1/3}=2.620741\); the free row uses \(h=3\), hence
\(C=(16\cdot3K/36)^{1/3}=2.177113\). The \(r=2\) free row is the published
MNFS constant, which is the check that the general formula specializes
correctly. The `term` rows are the single-field terminal free constants of
Section 5.3; they are the end-to-end constants, because they are larger than
the corresponding `main` rows at the shared \(\beta\).

---

## 10. Summary

The strongest end-to-end candidate one can write down from the \(r=3\)
terminal box is:

* **A1-size accounting object (Model T)**, conditional on A6-field and (for
  the thin value) the thin-box supply:
  \(C=(128/27)^{1/3}=1.679895\) thin,
  \(C=1.722207\) split algebraic, \(C=6^{1/3}=1.817121\) full. The main
  3D+MNFS sieve reaches 1.661448 but is non-binding; the field-specific
  terminal descent is the cap, and the whole ledger takes the rational entry
  1.817121. The object is not a field norm, so these are accounting values.
* **Genuine field norm (Models C/D)**, fully specified via the degree-2 mark:
  \(C=(256/27)^{1/3}=2.116535\) thin, \(C=2.169845\) split algebraic,
  \(C=12^{1/3}=2.289428\) full; with the line and dense enumeration models
  \(2.543809\) and \(3.053\). The main-sieve row 2.093294 is lower and
  non-binding. All are worse than the 2D MNFS baseline \(1.901884\).
* **Best genuine combined constant:** the concrete 2D MNFS at
  \(1.9018836\), not the 3D box.

The first failing row is the pair (A1-size, A6-field): A1-size is
constructible only by the non-norm ternary object, and the genuine power-basis
norm pays \(M^{r-1}\). The secondary gaps are the thin-box pointwise supply
at \(g<1\), the exact-count boundary at \(g=1\), and the enumeration
\(\delta b\) (sublattice/line/dense). Combining MNFS with the 3D box does not
lower the genuine constant, because the fan cannot be used in the
field-specific terminal descent; for the non-norm object the fan survives only
at the split algebraic guard, and the whole ledger still takes the maximum
with the rational entry. Until A1-size, A6-field and the terminal thin-box
supply are supplied, no 3D-terminal-box algorithm in this accounting beats
MNFS, and no claim below \(1.901884\) is justified end to end.

---

### Sources read

* `research/terminal-dimension-barrier.md` — the \(r\)-dimensional accounting,
  Prop. 1/3, Lemma 2, the \(6^{1/3}\) guard, the pair semantics.
* `research/terminal-3d-form.md` — the explicit power-basis 3D form, Lemma 1
  (\(M^{r-1}\) coefficient growth), the non-norm ternary object
  \(F_0+2GR\), and the rank-3 binary-lift reduction.
* `research/terminal-3d-cost.md` — the \(r=3\) enumeration models:
  sublattice \(12^{1/3}\), line \((4000/243)^{1/3}\), dense \((256/9)^{1/3}\);
  the non-norm object's \(1.817121,2.019023,2.422827\).
* `research/terminal-dimension-exact.md` — the exact count and guards, the
  \(r=3,4,5,6\) general formula, and the branch structure.
* `research/3d-mnfs-combination.md` — the joint box+fan ledger, the split guard
  \(1.722207\), the A1t/A1g/N model separation, and the nondegeneracy
  obstruction.
* `research/coppersmith-mnfs-constant.md` — the MNFS \(1.901884\) ledger, the
  split cutoffs, the height-free terminal optimum, the proof-status table.
* `research/sub-190-survey.md` — the \(t=2,3,4\) higher-dimensional NFS
  constants \(1.9230,2.1165,2.2013\), the NFS framework lower bound \(1.526\).
* `research/keybreak-higher-degree-terminal-height.md`,
  `research/keybreak-higher-degree-terminal-budget.md`,
  `research/keybreak-asymmetric-terminal-budget.md` — the degree-\(k\) mark
  resultant height \(kA+\delta v\) and the \((k+1)v\) volume exponent.
* `research/keybreak-terminal-norm-floor.md` — the actual sampled norm heights
  \(\log|F|=\log M+\log\sigma+d\log V+O(\Lambda)\).
* `research/r44-box-geometry.md` — why box geometry cannot lower the r44 cap,
  and the first-box AM–GM identity.
* `research/cogentic-mnfs-sign-map.md` — the sign-map condition for a
  multiple-field dependency to split \(N\), and the \(1/2\) success
  probability.

# Red-teaming the negative results: the loopholes, the near misses, and the survivor candidates

**Status.** New research note. It changes no existing file, ledger, Lean file or
Makefile, and makes no claim of a new factoring bound. The target is a
**uniform classical per-input** bound
$L_N[1/3,c]=\exp((c+o(1))H)$ with $c<1.90$ for general $N$. The labels are
those of the other memos: **[proved]**, **[elementary]**, **[accounting]**,
**[heuristic]**, **[open]**, and **[model-relative]**.

**Executive verdict.** No survivor exists inside the stated uniform model. The
best per-input constant remains the MNFS value
$1.9018836118\ldots$, which is only $0.0018836$ above $1.90$. The red team
found **five** places where the negative conclusion is thinner than its
wording suggests, and **one** place where it is not robust at all:

| # | Loophole | Best value | Status |
|---|---|---:|---|
| **R1** | Same-field (shared-column) MNFS fan | $1.5263$ at the SNFS-like point (unpaid ledger can be lower) | **main conditional survivor**: the height-$m$ fan would reproduce the SNFS constant; the Minkowski count forces height $e^{D/\delta H}$ and the height doubling returns the single-field $1.923$; the distinct-field column charge is cheaper ($1.9019$) |
| **R2** | A1 third basis direction / genuine 3D norm | $1.817$ / $1.6799$ | **dead in the generic case**: Minkowski supply count $O(1)$; only a root of unity mod $N$ escapes, and that is special $N$ |
| **R3** | Sparse linear-algebra exponent $\lambda<2$ | $1.9019\to1.90$ at $\lambda_*=1.98723$ | **model-relative, not robust**: a $0.64\%$ improvement in the sparse solve would cross $1.90$; no known algorithm achieves it |
| **R4** | Auxiliary higher-genus (EGT) source, $Q=N^\delta$ | $1.886$–$1.900$ | **conditional survivor**: needs $(ATT)$ and $\kappa<1.0153$; $(ATT)$ is likely quadratic-residuosity-hard |
| **R5** | Batch/factory per-target $1.6386$ | $1.639$ | **not per-input**: the uniform first-input total is $2.0069$; the batch total is $1.9052$ |

The important structural finding is **R1**: the same-field fan's natural
SNFS-like unpaid point is $1.5263$ (the full unpaid ledger can be driven lower,
but only in a degenerate/vacuous regime with factor base $\to1$). The negative
result is therefore not saved by a "test-cost cancellation"; it is saved by the
**Minkowski supply count plus the height cost** of the family the fan would
need. The distinct-field MNFS $1.9019$ is the best **constructible** fan: its
column charge $a+\eta$ is the price of distinctness, and it is cheaper than the
height doubling a same-field fan would need. The rational fan does cancel to
$1.923$ (its gain is on the smaller, rational loss and the algebraic side
remains); the same-field **algebraic** fan is the dangerous one, because it
would make the algebraic side effectively free.

---

## 0. The two doors to a sub-1.90 constant

Every algorithm in the ten memos is a maximum over rows:

$$
C_{\rm total}=\max\{C_{\rm rel},C_{\rm term},C_{\rm private},\dots\}.
$$

There are only two doors below $1.90$:

1. **Lower the relation-collection/terminal fan row.** The best is MNFS
   $1.9018836$. This is $0.099\%$ above $1.90$. A constant shave of
   $0.1485\%$ in both losses, or $0.1935\%$ in the algebraic loss, or
   $0.6385\%$ in the rational loss, crosses. (Reproduced in §5.)
2. **Lower the single-field terminal/base-case floor.** The 2D terminal floor
   is $(64/9)^{1/3}=1.9229994$; the only sub-$1.923$ terminal values in the
   repo are the 3D box with A1 ($1.8171$ guarded, $1.6799$ thin) and the
   non-norm ternary form, neither of which is a genuine relation source. The
   genuine 3D field norm is $2.1165$ (thin) or $2.2894$ (guarded), i.e.
   **worse** than 2D.

The ten memos are mostly about door 2 (terminal dimension) and the
composition of door 1 with r44. The red team's main effort is on the
$0.099\%$ gap of door 1, because that is where a small, checkable improvement
would be decisive.

---

## 1. `terminal-dimension-barrier.md`: the box guard and the multiple pairs

### 1.1 Probe: relax the box guard $g\ge1$ by averaging over the base case

The memo's thin-box values $(128/27)^{1/3}=1.679895$ ($r=3$) and
$(32/9)^{1/3}=1.526286$ ($r=4$) are rejected because the pointwise lattice
count $S^r/\ell+O(S^{r-1})$ is not justified when $S<\ell$. The exact count is

$$
N(S)=\frac{S^r}{\ell}+O(S^{r-1}),\qquad S=B^g,\ \ell\asymp B .
$$

For $g<1$ the error $S^{r-1}$ dominates the main term. The memo's example
$\theta=(0,\dots,0,1)$ with $S<\ell$ gives zero. But the terminal base case
does not need **one** target: it needs relations for all $e^{bH}$ prime ideals
of norm $\le B$. For a random root $\theta$, the count is concentrated; a
small fraction of bad targets can be retried with the guarded box at a
constant-factor overhead.

**Check.** The averaging is real, but it does not produce a sub-1.90
**genuine** terminal value:

* The 2D free-width optimum is $g=1$, so there is no thin 2D gain.
* The genuine 3D power-basis thin value is $(256/27)^{1/3}=2.116535$, above
  $1.90$. The guarded value is $12^{1/3}=2.289428$, also above.
* The $1.679895$ thin value is the **A1 non-norm** ternary object of
  `terminal-3d-form.md` §3, which has no field, no ideals and no square step.
  The averaging cannot turn it into a relation source.
* The 4D/5D genuine thin values are $2.201285$ and $2.249154$, increasing.

Verdict: **the thin-box averaging is a real relaxation of the guard, but it
does not lower the genuine terminal row below $1.90$.** It only makes the
non-norm A1 object slightly more tempting; that object fails for a different
reason (R2).

### 1.2 Probe: multiple pairs with OR semantics and batch smoothness

The memo's §5.3 says the OR discount $\log m$ cancels against the $m$ tests.
The obvious loophole is a **batch smoothness test** that examines the $m$
forms in sublinear time. Bernstein's batch testing is $e^{o(H)}$ per
candidate, not sublinear in the count; the scan coefficient $2v$ is unchanged
(see `smoothness-constant-shaving.md` §5). A genuinely sublinear-in-$m$ exact
smoothness test would be a separate algorithmic breakthrough, not a property
of the NFS ledger.

**Check.** The cancellation is exact in the exponent:
$2v+\theta$ scan and $+\theta$ supply. A batch test that costs
$e^{(1-\varepsilon)\theta}$ per group would give a gain $\varepsilon\theta$,
but no such test is known. The r44 bank uses 38 fixed levels
($38=L^{o(1)}$), not an exponential fan; its gain is $o(1)$.

Verdict: **robust** for the exact-smoothness model.

### 1.3 Probe: a smaller request prime ($\theta<1$)

The supply is $(rg-\theta)b\ge J$ with $\theta=1$ (one congruence, determinant
$\ell\asymp B$). If the terminal request prime were $\ell=B^\theta$ with
$\theta<1$, the supply would improve. But the request prime is fixed by the
descent schedule: the parent is $B^{1+o(1)}$ and the child cutoff is $B$. A
smaller request prime means more descent levels; the total is a sum over
levels, dominated by the top. The local row improves but the schedule pays
elsewhere. There is no free $\theta$.

Verdict: **model-relative**, not a survivor; the descent depth is not a free
parameter in the paper's ledger.

### 1.4 Probe: share the base case (the $c=b+J$ decomposition)

The terminal cost is $c=b+J$: $b$ for the $e^{bH}$ base targets, $J$ for the
per-target raw draw. The r44 bank is exactly a shared base; its box identity
still gives $s\ge(64/9)^{1/3}=1.923$. The advance condition
$(9/4)b^2J^2>s$ and $s^2\ge4u$ force $s\ge1.923$ **for every** $b,J$. Sharing
the base changes the schedule, not the floor.

Verdict: **robust**; the 1.923 floor is a joint bound on $b+J$.

---

## 2. `terminal-3d-form.md`: the A1 coefficient and the third direction

### 2.1 Probe: a non-power basis with coefficient height $M$ instead of $M^2$

This is the strongest loophole in the terminal track. The power basis
$\alpha=a-b\theta-c\theta^2$ has
$|G|\asymp M^2B^g$ and $|F|\asymp M^{2(1+2H)}B^{d_fg}$; the extra $M$ is the
coefficient height. If there were a 3D $\mathbb Q$-subspace
$V=\langle\alpha_0,\alpha_1,\alpha_2\rangle\subset K$ with

* norm-form coefficient height $\asymp M^{1+2H}$ (not $M^{2(1+2H)}$),
* rational evaluation $\asymp M^{1+o(1)}$ (not $M^2$),
* the evaluation map mod $\ell$ still surjective (determinant $\ell$),

then A1 would hold and the guarded 3D value $6^{1/3}=1.817121$ (or the thin
$1.679895$) would be available. The 3D memo leaves this **open**.

**Check (supply count).** The elements $\beta\in\mathcal O_K$ with
$\varphi(\beta)=m$ (the fixed root) form the coset $m+\ker\varphi$. The ideal
$\ker\varphi$ has norm $N$, so its covolume in the Minkowski space is
$N\sqrt{|\Delta_K|}$. For the base-$m$ field
$|\Delta_K|\asymp N^2$, so the covolume is $\asymp N^2$. A box of side
$H_{\rm box}$ has volume $H_{\rm box}^d$, hence the coset contains
$\lesssim H_{\rm box}^d/N^2$ elements **at the level of the volume/covolume
count**. For the Fan-Factories height $H_{\rm box}\asymp (r+1)m$ with
$r=e^{\eta H}$, this is

$$
\frac{((r+1)m)^d}{N^2}
=\frac{e^{\eta H}N}{N^2}
=\frac{e^{\eta H}}{N}
=e^{(\eta-D^2)H}\longrightarrow0 .
$$

For $r=e^{\eta H}$ same-field elements one needs
$e^{\eta H}\lesssim e^{\eta H}/N$, which is impossible. The only known
escapes are **special families** with a controlled conjugate profile:

* the original root $\theta$ (one large conjugate $m$, $d-1$ small ones),
  which is one element, not $e^{\eta H}$;
* a unit with all conjugates $O(1)$, which is a root of unity by Kronecker;
* a root of unity $\zeta$ requires a nontrivial $\zeta\bmod N$, i.e. a
  nontrivial root of unity modulo $N$, which for general $N$ does not exist
  and is not known to be constructible without factoring.

The count is a **supply heuristic** (the volume/covolume count is not a
rigorous upper bound for thin/skewed boxes; the root $\theta$ itself is a
counterexample to the naive count). It does not prove that no exotic family
exists; it proves that the **generic** supply is $O(1)$ and that the only
known special escape is a root of unity mod $N$. This is the precise open
door: a constructible family of $e^{\eta H}$ elements of $K$ with the fixed
root, height $M^{1+o(1)}$, and $d-1$ small conjugates would be a survivor.

**Check (unpaid fan).** The same-field fan is **not** cancelled at $1.923$.
A fan whose members share the field $K$ has shared algebraic columns:
$c=\max(r,\gamma)$, not $\max(r,\eta+\gamma)$. The fan size $\eta$ can be
chosen to satisfy the supply, and the cost is

$$
\max\{2\alpha,\,2c,\,\eta+2\alpha-s_R,\,c+s_A\}.
$$

At the optimum the test row binds and the minimizer of
$\max\{2\alpha,2c,c+s_A\}$ at $\alpha=c=C/2$, $\gamma=c$ is

$$
C\ge\left(\frac{32}{9}\right)^{1/3}=1.526286\ldots,
$$

the **SNFS constant**. The same-field fan makes the algebraic side effectively
free (an OR over many polynomials in one field), which is exactly the SNFS
saving. The fan exponent at this point is $\eta=s_R=2/(3\delta C)=0.381\ldots$, a
constant, and the height is $\asymp m$. If such a height-$m$ family existed,
the constant would be $1.5263$ at this natural nondegenerate point. (The full
unpaid ledger can be driven lower only by letting the factor base and box
degenerate, $c,\alpha\to0$ with fan size $\to1$, which is not a relation
source.) This is the **main conditional survivor**.

**Check (height/count).** The $1.5263$ requires $e^{\eta H}$ elements of the
same field $K$ with $\varphi(\theta)=m$ and height $\asymp m$. The Minkowski
count above gives $e^{\eta H}/N\to0$ at that height. To have $e^{\eta H}$
elements one needs height $e^{\eta'H}m$ with
$\eta'\ge D/\delta$ (from $e^{\eta'd}/N\ge e^{\eta H}$), **independent of
$\eta$**. The height loss then rises from $1/\delta$ to
$1/\delta+\eta'/D\approx2/\delta$, a **constant doubling**. Substituting the
doubled algebraic height into
$\max\{2\alpha,2c,c+s_A\}$ at $\alpha=c=C/2$ gives
$s_A=4/(3\delta C)+\delta/3$ and the condition
$4/(3\delta C)+\delta/3\le C/2$, whose AM–GM minimum is

$$
C\ge\left(\frac{64}{9}\right)^{1/3}=1.922999\ldots,
$$

the **single-field** value. So the same-field fan's unpaid $1.5263$ is
destroyed by the height doubling; the height-doubling model gives $1.923$. (The
exact counted family is a supply heuristic; the true count may be more
restrictive. The qualitative point is that the height-$m$ family is absent.)
The distinct-field MNFS $1.9019$ is slightly better, and it is the best
constructible fan.

**Check (distinct-field comparison).** The distinct-field fan avoids the height
doubling because each field has its own root $\theta_j$ of height $m$; its price
is the column charge $e^{\eta+\gamma}$, which is **cheaper** than the height
doubling. The optimization of that cheaper price is the MNFS $1.9019$. So the
MNFS gain is the best **constructible** fan; the same-field fan's better
unpaid value is unavailable.

This is the precise content of R1. The load-bearing assumption is the
same-field supply/height count, not a test-cost cancellation.

### 2.2 Probe: anisotropic widths, especially $g_c>g$

The memo's §2.6 considers shrinking the third coordinate ($g_c<g$) and shows
it does not help. The red team's first instinct was to **widen** it
($g_c>g$): the supply $(2g+g_c-1)b$ grows, and the large-root factor
$c\theta_1^2$ carries $B^{g_c}$ at no cost. The catch is the small roots: for
$g_c>g$ the small-root factors are $c\theta_i^2\asymp B^{g_c}$ each, not
$B^g$, so the algebraic norm is $B^{g_c d_f}M^2$, and the B-exponent jumps
from $d_fg$ to $d_fg_c$.

**Check.** The correct loss is

$$
J=\frac{4}{3\delta b}+\frac{\delta\max(g,g_c)}{3},
\qquad
\text{supply }(2g+g_c-1)b\ge J,
\qquad C=b+J .
$$

For fixed $g_c>g$, $J$ is independent of $g$ and the supply increases with
$g$, so the optimum is at $g=g_c$; for $g_c<g$, $J$ is independent of $g_c$
and the supply increases with $g_c$, so again $g_c=g$. The anisotropic
optimum is **isotropic**. A numerical grid over $(g,g_c)$ returns
$2.1175$ near $g=g_c=0.65$, i.e. the free isotropic value $2.116535$; the
guarded isotropic value is $12^{1/3}=2.289428$. No anisotropic point beats
them.

Verdict: **robust**; widening the third coordinate is not free.

### 2.3 Probe: the ternary non-norm form $F=F_0+2GR$

The ternary form of §3 satisfies A1 and gives $1.679895/1.817121$, but it is
not a field norm. The obvious loophole is to use it anyway, with a **plane
curve square certification** instead of a number-field square step. The memo's
§3.3 lists the failures: no field, no prime ideals, no child labels, no ideal
interpretation of the factorization, and no algebraic cofactor for
$1=(G/\ell)(\ell/G)$. A plane curve over $\mathbb Q$ has a Jacobian, but the
Jacobian is an abelian variety over $\mathbb Q$, not a finite group; the
finite group appears only after reduction mod a prime $p\mid N$, which is the
attached higher-genus route of R4. There is no known square certification for
the ternary form itself.

Verdict: **robust** as a relation source; the 1.6799/1.817 numbers are
accounting values.

### 2.4 Probe: the rank-3 lattice with binary forms

The memo's §4 shows it is either 2D in disguise ($1.923$) or an injective
lift with $g_s\ge1.5$ ($9^{1/3}=2.080084$). The only gap is the projection
count: could a 3D lattice of pairs have more **distinct** $(G,F)$ values than
the projected 2D box? The memo's argument is that coordinates which do not
change $(G,F)$ are multiplicity, not supply. This is elementary.

Verdict: **robust**.

---

## 3. `terminal-4d-5d.md`: the mark degree $k=r-1$

### 3.1 Probe: anisotropic higher mark / thin top coefficient

The memo's guarded floor is $(6k(1+H))^{1/3}$ for $k=r-1\ge2$, increasing in
$k$; the free floor is $(128k(1+H)/(9(k+1)))^{1/3}$, increasing to
$(128/9)^{1/3}=2.422827$. The loophole is to make the top coefficient
$c_k$ thin ($g_k<g$), hoping to keep the rational value linear and the norm
height at $M$ instead of $M^k$.

**Check.** The rational value still carries $a_k m^k$ for $a_k\ne0$; the
algebraic form still has the constant term $f_0^k$ of size $M^{k(1+2H)}$. The
optimizer either takes $g_k=g$ for supply or sets $a_k=0$ and reduces to
$k-1$. There is no intermediate regime because $M\gg B^{g-g_k}$ in the
terminal scale (the same argument as the 3D §2.6). The table is monotone:
$2.289$ ($r=3$), $2.621$ ($r=4$), $2.884$ ($r=5$), and the free values
increase too.

Verdict: **robust**; no $r>3$ beats $r=3$ for a genuine field norm, and $r=3$
is worse than 2D.

### 3.2 Probe: the enumeration cost (sublattice vs line vs dense)

The exact note `terminal-dimension-exact.md` adds the enumeration cost
$S^rB^{\delta+o(1)}$ with $\delta=0$ (sublattice), $1/r$ (line), $1$ (dense).
The dense model gives $3.053,3.333,\dots$, worse; the line model
$2.019,2.543,\dots$; the sublattice is the best and reproduces the guarded
values. A faster enumeration (hash/bucket) would be a separate algorithmic
advance; the point count $N$ is the number of candidates, and the smoothness
test is $B^{o(1)}$ per candidate.

Verdict: **robust**; the sublattice model is the best of the three, and it
does not change the ranking.

---

## 4. `multiple-rational-sides.md`: the rational fan cancels

### 4.1 Probe: a rational fan with disjoint bases

The only way a rational fan could help is if the rational forms had **disjoint
factor bases**. $\mathbb Q$ has one prime base. A "rational fan" of forms
$a-bm_i$ with distinct $m_i$ is a same-field fan in $\mathbb Q$. Its gain is
on the **smaller, rational loss**; the algebraic side remains, and the
cancellation lemma gives the single-field $1.923$. This is **not** the
dangerous same-field **algebraic** fan of R1: that fan would make the
algebraic side effectively free and give the SNFS $1.5263$, but it is blocked
by the same-field supply/height count. If the rational roots are distinct
small roots of one polynomial, Lemma 2 of the memo forces height
$\ge k/\delta$, and the constant rises to
$2.19$ ($k=2$), $2.42$ ($k=3$). If the forms are a product (Reading C), the
constant is $2.42$ at $k=2$. If they are separate pairs, the ledger is a
maximum over rows. If they are lifts of the same root, the values differ by
$bN$ and are $e^{-\Theta(D)H}$-smooth, not $L[1/3]$.

**Check.** The cancellation lemma is exact:
$2v+\theta+\eta-s_R-s_A\ge c$, $c=\max(r,a+\eta)$, and the scan is
$2v+\theta$; $\theta$ cancels. The rational side has one base; the algebraic
fan has disjoint bases; the asymmetry is the whole story.

Verdict: **robust**.

### 4.2 Probe: batch smoothness of the rational forms

The same as §1.2: batch testing is $e^{o(H)}$, not sublinear in the count.

Verdict: **robust**.

### 4.3 Probe: rational fan + MNFS composition

The memo's §8 gives the 3D relation-collection accounting
$C^3\ge8(Rt+2)/(9Rt^2(1-t/2)^2)$; at $R=3$ it is $1.780256$, below $1.90$.
But this is an **accounting** value conditional on an $R$-variable relation
form (A6). The genuine 3D field norm fails A1 (R2), and the rank-3 lattice
reduces to 2D or $2.080$. The $1.780$ is not an algorithm constant.

Verdict: **conditional on A6**, which R2 addresses.

---

## 5. `coppersmith-mnfs-constant.md`: the $0.099\%$ gap

This is the closest door. The memo derives $1.9018836118$ from the split
cutoff $r=b$, per-field $a<b$, fan $e^{\eta H}$, and the AM-GM
$t_*=(\sqrt{13}-1)/3$. The red team checked four things: the global optimum,
the same-field fan, the constant shaves, and the linear-algebra exponent.

### 5.1 Probe: the full parameter optimization (not just $\alpha=\beta=C/2$)

The memo's derivation assumes the scan and linear algebra tie
($2\alpha=2c=C$) and the fan satisfies $\eta=\beta-\gamma$. A global
optimization over $(\alpha,\beta,\gamma,\eta,\delta)$ could in principle find
a better interior point. Running differential evolution on the full ledger
(supply $\eta+2\alpha-s_R-s_A\ge\max(\beta,\eta+\gamma)$, cost
$\max(2\alpha,2\max(\beta,\eta+\gamma),\max(\beta,\eta+\gamma)+s_A)$) returns

$$
C=1.901883611878\ldots
$$

at $\alpha=\beta=0.9509418$, $\gamma=0.8259099$, $\eta=0.1250320$,
$\delta=1.4017508$ — the memo's point. The constrained version with
$\eta=\beta-\gamma$ returns the same in the limit. There is no better interior
point.

Verdict: **the global optimum is the memo's optimum.**

### 5.2 Probe: the same-field fan (R1)

Already treated in §2.1. The natural SNFS-like unpaid point is the constant
$1.5263$, not the single-field $1.923$; the full unpaid ledger can be lower in
a degenerate large-degree regime. This is the most dangerous loophole. The
obstruction is the Minkowski supply/height count: a height-$m$ family of
$e^{\eta H}$ elements of one field with the fixed root does not exist; a family
tall enough to exist pays a height doubling ($1/\delta\to2/\delta$), which
returns exactly the single-field $1.923$. The distinct-field MNFS $1.9019$ is
the best **constructible** fan; the column charge $a+\eta$ is the price of
distinctness, and it is cheaper than the height doubling. This is the precise
robustness statement for the MNFS constant.

### 5.3 Probe: a constant shave of the losses

The master formulas of `smoothness-constant-shaving.md` are

$$
C_{\rm GNFS}(\alpha,\beta)=\Bigl(\frac{32}{9}\beta(\alpha+\beta)\Bigr)^{1/3},
\qquad
C_{\rm MNFS}(\alpha,\beta)=\min_{0<t\le1}
\Bigl(\frac{8}{9}\frac{\beta(\alpha+\beta/t)}{t(1-t/2)^2}\Bigr)^{1/3}.
$$

The thresholds for $1.90$ are

| shave | GNFS | MNFS |
|---|---:|---:|
| uniform $\alpha=\beta=\lambda$ | $1.789\%$ | $0.1485\%$ |
| algebraic only ($\beta$ shaved) | $2.38\%$ | $0.1935\%$ |
| rational only ($\alpha$ shaved) | $7.09\%$ | $0.6385\%$ |

The memo's list (Dickman/CEP, large primes, ECM, batch, multiple bounds) gives
$\alpha=\beta=1$ at leading order, so none crosses. The only remaining
constant shaves are **structural**: a smaller norm (SNFS, special form), a
same-field fan with height $M$ (R1, conditional; unpaid $1.5263$), or a
class-group transport (conditional on (SPR)). The smoothness side cannot
supply the $0.1935\%$.

Verdict: **robust for every relation-side technique**; the structural shaves
are R2/R4.

### 5.4 Probe: the sparse linear-algebra exponent $\lambda$

This is the one assumption that is **not** robust. The NFS ledger charges
$2c$ for the sparse solve. If the sparse solve exponent is $\lambda c$ with
$\lambda<2$, the MNFS optimization changes. At the optimum
$\alpha=C/2$, $\beta=C/\lambda$, the supply after AM-GM over $\delta$ gives

$$
C^3(t)=\frac{8(1+\lambda t/2)}{9t^2(1-t/2)^2},
\qquad
C(\lambda)=\min_{0<t<1}C(t).
$$

At $\lambda=2$ this is the memo's $1.9018836$ (at $t_*$). At
$\lambda=1.98723$ it is exactly $1.90$. The table is:

| $\lambda$ | $C$ |
|---:|---:|
| 2.000 | 1.9018836 |
| 1.990 | 1.9004089 |
| 1.98723 | **1.9000000** |
| 1.980 | 1.8989316 |
| 1.950 | 1.8944838 |
| 1.900 | 1.8870170 |

So a **$0.64\%$ improvement in the sparse solve exponent** would cross $1.90$
without any change to the relation source. Does the MNFS matrix have
structure that could deliver it? The matrix is
$[R\mid A]$, with $R$ the shared rational block and $A$ block-diagonal over
the fan fields. Eliminating $A$ gives a dense Schur complement on $R$, so
block elimination returns $2c$; block Wiedemann also returns $2c$. The
rational block is a random sparse matrix; there is no known structure that
gives $\lambda<2$. The standard Wiedemann/Lanczos exponent is $2$, and no
NFS-specific improvement is known.

Verdict: **model-relative**. The negative result "MNFS is the best" is
conditional on $\lambda\ge1.98723$. This is the **narrowest** assumption in
the whole chain and the one a future sparse-linear-algebra advance would
break. It is not a survivor today, but it is the exact place where the
$0.099\%$ gap lives.

### 5.5 Probe: a fan with different degrees or per-field cutoffs

The memo's §6(c) argues a single optimal $(a,\eta)$ dominates a union of
cutoffs; the per-field different bounds are dominated by the best field. The
Fan Factories construction gives all fields the same degree; a fan with
different degrees would have different heights $M_i=N^{1/d_i}$, and the
best field dominates the yield while the column charge is the sum. The
optimum is a single degree. The memo's `mnfs-k-optimization.md` confirms the
exact infimum over the fan exponent is $1.9018836$, and any fixed finite fan
is $1.923$.

Verdict: **robust**.

---

## 6. `ffs-transfer.md`: the function-field constant does not transfer

### 6.1 Probe: a sub-generic height $\theta<1$ for general $N$

The interpolation $C(\theta)=((32/9)(1+\theta))^{1/3}$ gives
$C(0)=1.526286$ (SNFS) and $C(1)=1.922999$ (GNFS). To beat $1.90$ one needs
$\theta<0.92909$, a $7.1\%$ reduction of the height exponent. The memo's
density count says the number of $N\le X$ representable as $f(m)$ with height
$N^{\theta/d}$ is $X^{\theta+o(1)}=o(X)$ for every fixed $\theta<1$. The
base-$m$ construction gives $\theta=d/(d+1)\to1$; lattice/Minkowski selection
gives the same order; a fixed $\theta<1$ is the SNFS special-form miracle.

**Check.** The count is elementary: the number of polynomials is
$(2H+1)^{d+1}\le X^{\theta+o(1)}$, the number of roots is $X^{1/d+o(1)}$, and
the number of divisors per value is $X^{o(1)}$, so the total is
$X^{\theta+o(1)}$. Searching over many $m$ gives an extreme-value saving of
$e^{-\Theta(H)}$, which is $o(DH)$ in the height exponent, not a constant
fraction. A general-$N$ sub-generic representation is density zero.

Verdict: **robust** for per-input general $N$.

### 6.2 Probe: the tower NFS $1.526$ claim

The sub-190 survey records the Zhu–Lv–Liu framework result: the exponent
$1/3$ is proved, and the constant $(32/9)^{1/3}$ is stated for the standard
NFS/tower framework. The constant part is **claimed**, not independently
verified in the available appendix, and the framework is a lower bound on the
standard NFS/tower family, not an algorithm for general $N$. The SNFS
$1.526$ is achieved only on special forms (density zero).

Verdict: **not a survivor** in the verified literature; would be a major
external claim if the constant part held for general $N$.

### 6.3 Probe: the characteristic obstruction

A unital map $\mathbb F_q\to\mathbb Z/N$ forces $N\mid q=p^m$, i.e. $N$ is a
power of a known prime. The FFS relation lifts only modulo $q$, not $N$. These
are exact obstructions, not quantitative gaps.

Verdict: **robust**.

---

## 7. `higher-genus-source.md`: the auxiliary EGT conditional survivor

### 7.1 Probe: attach an EGT curve with $\kappa\to1$

The EGT constant is $c_\kappa=(64\kappa/9)^{1/3}$, with $\kappa=nd/g$. The
adjunction bound $g\le(n-1)(d-1)$ gives $\kappa>1$, so $c_\kappa>1.923$ for
every actual smooth curve family; the infimum is $1.923$. For an **attached**
curve (reduction mod $p\mid N$), $q=p$ and $Q\ge p^g$; the EGT regime
$g\ge(\log p)^\rho$ makes $\log Q=\omega(\log N)$, so the $L[1/3]$ coefficient
diverges. Fixed genus 2/3 attached is polynomial ($N^{1/2}$, $N^{2/3}$).
Higher-degree number-field class groups are $L[1/2,\sqrt{2(1-1/d)}]$, with
$d=2$ the LP $L[1/2,1]$ and larger $d$ worse.

**Check.** The adjunction bound is [proved]; the attachment incompatibility is
[elementary given EGT]. No attached sub-$1.90$ route.

Verdict: **robust for attached groups.**

### 7.2 Probe: the auxiliary EGT route $Q=N^\delta$

This is the only **constructible-group** sub-$1.90$ cost model in the repo (the
same-field fan of R1 has a lower unpaid value but no known height-$m$ family).
Take an
auxiliary genus-$g$ curve over a small $\mathbb F_q$ with $Q=q^g=N^\delta$,
$g\approx(\delta\log N)^{2/3}$, $q\approx\exp((\delta\log N)^{1/3})$. The EGT
constant in $N$ units is

$$
c_{\rm aux}(\delta)=c_\kappa\,\delta^{1/3}
=\Bigl(\frac{64\kappa}{9}\Bigr)^{1/3}\delta^{1/3}.
$$

At $\kappa=1$, $c_{\rm aux}=1.922999\delta^{1/3}$. The factor-base edge
$|S|\le|Q|$ requires $\delta\ge b^{3/2}=(8/9)^{1/2}=0.94281$. The sub-$1.90$
window is

$$
\delta\in[0.94281,\;0.96455),
\qquad
c_{\rm aux}\in(1.8856,\;1.9000].
$$

The window is nonempty only for $\kappa<1.0153$ (solve
$(8\kappa/9)^{1/2}<0.96455/\kappa$), i.e. only for extremal curve families
approaching the adjunction bound. The (SPR-g) construction cost $\delta/4$ is
$0.24$, below the EGT constant, so the EGT row dominates.

**The missing theorem is (ATT).** A polynomial-time map from the auxiliary
relation lattice to a square congruence mod $N$. For an auxiliary curve over
a small $\mathbb F_q$, the curve has no $N$-dependence; there is no known
homomorphism to $(\mathbb Z/N)^\times$ or to the square classes mod $N$. A
nontrivial such map would give a quadratic character mod $N$, i.e. solve the
quadratic-residuosity problem, which is not known to be in $P$ and is
believed hard. The (ATT) route is therefore not a technical lemma; it is
likely as hard as factoring/QR.

Verdict: **conditional survivor**. If a future construction supplies
$(ATT)$ (and an extremal family with $\kappa<1.0153$), the constant
$1.886$–$1.900$ is real. Today it is not a factoring algorithm.

### 7.3 Probe: fixed-genus auxiliary $Q=\exp(\eta H)$

For $g=2$, the fixed-genus index calculus costs $q^{2-2/g}=q$, i.e.
$L_N[1/3,\eta/2]$; for $g=3$, $L_N[1/3,4\eta/9]$; for non-hyperelliptic
genus 3, $L_N[1/3,\eta/3]$. These are sub-$1.90$ for $\eta<3.8$ (genus 2) or
$\eta<4.275$ (genus 3), but they are constants for the **discrete logarithm**
in the auxiliary Jacobian, not for factoring. (ATT) is still missing. Same
verdict: conditional.

### 7.4 Probe: a higher-genus cover attached via a Shimura/Brandt module

The attached class-group source for a quadratic order is the LP $L[1/2,1]$.
A higher-genus attached group (Shimura curve, quaternionic class group) has
size $\asymp N$ and index calculus $L[1/2]$, not $L[1/3]$. The finite-field
EGT saving needs a small base field; $\mathbb Z/N$ has none.

Verdict: **robust**.

---

## 8. `input-distribution-faster.md`: averaging is not worst-case

### 8.1 Probe: a positive-density fast path

The averaging lemma: if a fast path covers a subset of measure $\delta$ with
cost $T_f=L[1/3,c_f]$ and the complement costs $T_s=L[1/3,c_s]$, the average
is $L[1/3,\max(c_f,c_s-\gamma)]$ with $\gamma=\log(1/\delta)/H$. A fixed
positive density, density one, or $1/\mathrm{poly}(b)$ fast path has
$\gamma=0$, so the average is $c_s$. The exceptional set must be
$e^{-\Omega(H)}$ or $N^{-c}$.

**Check.** The balanced-semiprime rigorous paths are $L[1/2,O(1)]$ (RH) or
$L[2/3,O(1)]$ (unconditional), both worse than $L[1/3,1.923]$. The
smooth-predecessor/close-factor easy sets have fixed or $N^{-1/4}$ measure, so
the hard complement has fixed measure. The special-form class is density zero.
The smooth many-factor class $C_{\rm many}^{\rm sm}(g)$ is sub-$1.90$ for
$g>0.37$, but it is a restricted class; arbitrary $k$-factor inputs keep the
hard cofactor $1.923$; the typical integer has $g\to0$.

Verdict: **robust** for the worst-case per-input question.

### 8.2 Probe: a worst-case-to-average reduction

The memo's random self-reduction fails to preserve the promises: multiplying
$N$ by a smooth number adds known factors and leaves the hard cofactor;
multiplying by a prime gives a known factor; the density-based local supplies
can miss every balanced pair (`partner-target-barrier.md`). A cap-and-fallback
wrapper preserves the worst case but cannot lower it.

Verdict: **robust**.

### 8.3 Probe: per-input expected time vs input average

The memo distinguishes $c_{\rm avg}$ (input average) from $c_\pi$ (per-input
expected time over coins). A randomized fast path with a cap has
$c_\pi=\max(c_{\rm fast\ cap},c_{\rm general})=c_{\rm general}$ unless it
succeeds on **every** input with high probability, which is the standard NFS.
No distributional shortcut gives a per-input gain.

Verdict: **robust**.

---

## 9. `mnfs-r44-combination.md`: the 1.9431 row and the 1.923 floor

### 9.1 Probe: a partial fan with a shared r44 base

The combined ledger is

$$
C_{\rm comb}(\varepsilon)=\min_{\delta,\alpha,\beta,\gamma}
\max\{2\alpha,2\beta,\beta+\sigma/(3\gamma),B+\varepsilon\eta\},
$$

with $B=S=1.9431416161$ (second residual timer) and $\eta=0.1250326$. Since
$M(\eta)\le1.923<B$ for $0\le\eta\le\eta_*$, the max is $B+\varepsilon\eta$;
the fan is switched off at $\eta=0$, and the combined constant is $B$. A
partial fan cannot lower the max below $B$.

**Check.** The fan tax $\eta=0.1250$ is larger than the MNFS gain
$0.0211$; even at zero tax, the timer row $B$ is above $1.90$. The only way to
$1.9019$ is to drop the r44 non-box rows entirely, which is plain MNFS.

Verdict: **robust** for the r44 ledger.

### 9.2 Probe: the 38 levels as a same-field fan

The 38 levels are sequential cleanups in one field, not 38 Coppersmith
fields. A fixed 38 is $L^{o(1)}$, not $e^{0.125H}$; reinterpreting them as a
fan gives $r=38=L^{o(1)}$, and the MNFS yield gain disappears. A real fan
needs $e^{0.125H}$ fields, each with its own bank; the replication tax is
$\eta=0.1250$, and the main-field discriminant $D^2H$ (vs the auxiliary
$O(H)$) makes the bank cost model invalid. This is the R1 same-field issue in
a different guise: the 38 levels share the field, and a same-field fan large
enough to matter needs the height-$e^{D/\delta H}$ family that does not exist;
a counted family pays a height doubling and a $\Theta(D)$ test.

Verdict: **robust**.

### 9.3 Probe: a new timer model

The r44 two-timer exclusion $1.9431365$ is [model-relative] for the
shared-base two-timer class. A new timer model could lower $S$, but the
**box floor** $1.923$ binds below the timer: the r44 ledger is single-field,
and the terminal box identity gives $s\ge1.923$ for every $b,J$. To get below
$1.90$, one must break the $1.923$ floor, which is the terminal dimension/A1
problem (R2), not a timer problem.

Verdict: **model-relative but bounded below by 1.923**; no sub-1.90 timer
route without breaking the box floor.

### 9.4 Probe: the class-group transport (SPR)

The r44-class-group transport could replace the 38-level bank at coefficient
$0$ if the norm-windowed short-product theorem (SPR) held. The r44 sharp cap
shows that even replacing all 39 auxiliary rows by a coefficient below $J$
still only reaches the timer $S$; the class-group transport does not lower
$S$. The $1.923$ box floor remains. (SPR) is [open]; the MITM/birthday
variants need (EXP)/(CSP).

Verdict: **conditional**, and insufficient alone.

---

## 10. `faster-factoring-landscape.md`: what the table really says

The landscape table lists MNFS $1.9019$ as the best general per-input
constant. The red-team reading is:

* the **only** sub-$1.90$ general per-input rows are conditional
  (auxiliary EGT, R4) or not per-input (factory/batch, R5);
* the 3D A1 row $1.8171$ is an accounting object, not a relation source
  (R2);
* the $1.6799$/$1.5263$ thin rows are non-norm A1 values, not genuine field
  norms;
* the SNFS $1.5263$ is special-form/density zero;
* the proved general bound is $L[1/2,1]$ (LP).

The table is correct under the uniform model. The one column it does not
show is the **linear-algebra exponent** $\lambda$; the MNFS row is
$1.9019$ at $\lambda=2$ and $1.90$ at $\lambda=1.98723$. That is the
table's hidden assumption (R3).

---

## 11. Scorecard

| Memo | Negative conclusion | Loophole probed | Best alternative | Verdict |
|---|---|---|---|---|
| `terminal-dimension-barrier.md` | 2D 1.923 is optimal for genuine norms; 3D guarded 1.817 only under A1 | thin-box averaging, OR/batch, $\theta<1$, shared base | 1.6799 non-norm / 1.817 A1 | **dead for genuine norms**; averaging real but no sub-1.90 genuine value |
| `terminal-3d-form.md` | genuine 3D is 2.1165/2.2894; 6^{1/3} is non-norm | non-power basis with height $M$; anisotropic widths; non-norm square step; rank-3 lattice | 1.817/1.6799 | **dead generic**: Minkowski supply $O(1)$, root-of-unity escape special $N$; anisotropic optimum isotropic |
| `terminal-4d-5d.md` | $(6k)^{1/3}$ increases with $k$; 2D optimal | thin top coefficient; enumeration cost | 2.621 ($r=4$), 2.884 ($r=5$) | **robust** |
| `multiple-rational-sides.md` | rational fan cancels; distinct roots $\ge2.19$; product worse | disjoint rational bases; batch; rational+MNFS | 1.9019 (single side) | **robust**; $\mathbb Q$ has one base |
| `coppersmith-mnfs-constant.md` | 1.9019 is the best constructible fan | global optimization; same-field fan; constant shave; linalg exponent; different degrees | 1.9019; $\le1.5263$ same-field unpaid; 1.90 at $\lambda=1.98723$ | **robust given the same-field count**; **model-relative in $\lambda$**; **conditional survivor in the same-field fan** |
| `ffs-transfer.md` | no transfer; $\theta<1$ density zero | sub-generic height; tower 1.526; characteristic | 1.526 special-form | **robust** for general $N$ |
| `higher-genus-source.md` | no attached sub-1.90; EGT infimum 1.923 | auxiliary $Q=N^\delta$; fixed genus; Shimura | 1.886–1.900 auxiliary | **conditional survivor**: needs (ATT) and $\kappa<1.0153$ |
| `input-distribution-faster.md` | no broad distribution sub-1.90 | positive-density fast path; self-reduction; per-input expected time | 1.923/1.9019 | **robust** for worst-case per-input |
| `mnfs-r44-combination.md` | combined 1.9431; fan tax 0.125 | partial fan; 38 levels as fan; new timer; class group | 1.9431; 1.923 floor | **robust** given the 1.923 floor; timer model-relative |
| `faster-factoring-landscape.md` | MNFS 1.9019 is the best general per-input | hidden linalg exponent; batch/factory | 1.9019 | **correct under uniform model**; R3/R4 are the only gaps |

---

## 12. What a survivor would have to look like

The red team's conclusion is that a survivor must break one of the following
**specific** statements. This is the exact to-do list, with the thresholds:

1. **Sparse linear algebra (R3).** A structure-exploiting solve for the
   MNFS matrix with exponent $\lambda<1.98723$ (a $0.64\%$ improvement)
   gives $C<1.90$ with the existing relation source. The matrix is
   $[R\mid A]$ with $R$ shared rational and $A$ block-diagonal algebraic;
   eliminating $A$ gives a dense Schur complement, so block elimination and
   block Wiedemann both give $\lambda=2$. A new algorithm would have to
   exploit the **sieve structure** of $R$ or the **block structure** of $A$
   beyond elimination. No such algorithm is known. This is the narrowest gap.

2. **Auxiliary EGT attachment (R4).** A proof of $(ATT)$ for an auxiliary
   curve with $Q=N^\delta$, $\delta\in[0.94281,0.96455)$, and an extremal
   family with $\kappa<1.0153$, plus $(SPR-g)$. The constant is
   $1.886$–$1.900$. The obstruction is not the EGT index calculus (which is
   [heuristic] but standard); it is the map to a square congruence mod $N$.
   A nontrivial such map gives a quadratic character mod $N$, i.e. solves
   QR, which is believed hard. A survivor here would be a major
   number-theoretic construction, not a parameter tweak.

3. **A same-field fan with height $M$ (R1).** A family of $e^{\eta H}$
   polynomials defining the **same** field $K$, with the common root
   $m\bmod N$, height $M^{1+o(1)}$, and a test of the $e^{\eta H}$ members
   cheap enough that the test row does not dominate. This is the **most
   valuable** missing construction: the natural SNFS-like unpaid point is
   $(32/9)^{1/3}=1.5263$, not $1.9019$, and the full unpaid ledger can be
   lower in a degenerate large-degree regime. The Minkowski supply count gives
   $O(1)$ generic height-$m$ elements; the only known special family is roots
   of unity. To have $e^{\eta H}$ elements the height must be
   $e^{D/\delta H}m$, which doubles the height loss ($1/\delta\to2/\delta$)
   and returns the single-field $(64/9)^{1/3}=1.923$. A construction that
   supplies $e^{\eta H}$ same-field elements at height $M^{1+o(1)}$ (or a
   family whose height loss does not double) would be the survivor. It would
   also make the A1 3D basis (R2) constructible, since the two are the same
   conjugate-profile problem.

4. **A 3D basis with height $M$ (R2).** A constructible 3D $\mathbb Q$-subspace
   of $K$ with norm-form height $M^{1+2H}$, rational evaluation $M$, and
   surjective evaluation mod $\ell$. The Minkowski count gives $O(1)$
   generic supply; the only known escape is a root of unity $\zeta\in K$ with
   a nontrivial $\zeta\bmod N$, which is special $N$. A new special family
   (e.g. a small element found by CVP with the required conjugate profile)
   would be the survivor; it must also pass the square step. Even then, the
   genuine 3D thin value is $2.1165>1.90$; only the A1 value $1.6799$ is
   sub-$1.90$, so the family must hit A1 exactly. The same-field fan (item 3)
   is the more valuable version of this problem: it would give $1.5263$.

5. **A thin-box pointwise supply for the genuine 3D.** This would make
   $2.1165$ a theorem, but it is still above $1.90$; it does not help unless
   combined with R2. The A1 thin $1.6799$ is the only sub-1.90 thin value,
   and it is not a genuine norm.

6. **A way below the single-field 1.923 floor.** The r44 timer, the class-group
   transport, and the shared base all stop at the box identity
   $s=b+J\ge1.923$. A survivor must break the box geometry itself (a new
   terminal device) or replace the terminal relation source with a disjoint
   one (R4). A new timer model alone cannot.

7. **A uniform per-input version of the batch/factory (R5).** The factory's
   $1.6386$ is per-target after $2.0069$ precomputation; the batch's
   $1.8839$ at $\mu=0.0213$ has total $1.9052$. A uniform algorithm that
   builds only the part of the table it needs, in $<1.90$ total, would be a
   survivor. The batch note's joint table/testing/linear-algebra floor
   $1.6386$ suggests that even free algebraic smoothness leaves the linear
   algebra at $1.6386$; the precomputation is the obstruction. No such
   uniform construction is known.

---

## 13. Reproduction

The checks use Python 3 with `numpy`/`scipy`; they touch no repository file.

```python
import math, numpy as np
from scipy.optimize import minimize, differential_evolution

# --- MNFS global optimum (full ledger) ---
def mnfs(x):
    a,b,g,e,d = x
    if min(a,b,g,e,d) <= 1e-12: return 1e6
    sR = 1/(3*d*b); sA = (1/d + d*a)/(3*g)
    C = max(2*a, 2*max(b,e+g), max(b,e+g)+sA)
    supp = e + 2*a - sR - sA - max(b,e+g)
    return C + 100*(-supp) if supp < 0 else C
res = differential_evolution(mnfs, [(0.05,2.0)]*5, tol=1e-10, seed=0, polish=True)
print(res.fun, res.x)          # 1.901883611878..., the memo's point

# --- shave thresholds (master formula) ---
def C_mnfs(alpha,beta):
    f = lambda t: (8/9)*beta*(alpha+beta/t)/(t*(1-t/2)**2)
    ts = np.linspace(1e-6,1-1e-6,400000)
    return f(ts).min()**(1/3)
print(C_mnfs(1,1))             # 1.901883611865
# uniform / alg-only / rat-only thresholds are 0.9985148, 0.9980652, 0.9936151

# --- linalg exponent lambda ---
def C_lam(lam):
    f = lambda t: (8*(1+lam*t/2)/(9*t*t*(1-t/2)**2))**(1/3)
    ts = np.linspace(1e-6,1-1e-6,400000)
    return f(ts).min()
for lam in [2.0,1.99,1.98723,1.98,1.95,1.90]:
    print(lam, C_lam(lam))     # 1.9018836, 1.9004089, 1.9000000, ...

# --- genuine 3D terminal ---
def iso_free(x):
    g,b,d = x
    J = 4/(3*d*b) + d*g/3
    C = b+J; supp = (3*g-1)*b-J
    return C + 1e5*(-supp) if supp < 0 else C
best = min((minimize(iso_free, np.random.default_rng(s).uniform(0.1,1.5,3),
                     method='Nelder-Mead', options={'maxiter':30000})
            for s in range(10)), key=lambda r: r.fun)
print(best.fun, best.x)        # 2.1165347..., (256/27)^(1/3)
# guarded: 12^(1/3) = 2.2894285

# --- auxiliary EGT window ---
c_g = (64/9)**(1/3)
for delta in [0.94281,0.95,0.96,0.96455]:
    print(delta, c_g*delta**(1/3), delta/4)
# 1.8856, 1.8904, 1.8970, 1.9000; SPR-g cost ~0.24

# --- batch/factory ---
print(((12+5*math.sqrt(6))/3)**(1/3))    # 2.0068501
print(((20+8*math.sqrt(6))/9)**(1/3))    # 1.6385862
print(1.8839+0.0213)                     # 1.9052 (batch total)
```

The key exact values used above:

$$
\begin{aligned}
&(64/9)^{1/3}=1.9229994271,\quad
((92+26\sqrt{13})/27)^{1/3}=1.9018836118,\\
&(256/27)^{1/3}=2.1165347360,\quad
12^{1/3}=2.2894284851,\\
&6^{1/3}=1.8171205928,\quad
(128/27)^{1/3}=1.6798947332,\\
&(32/9)^{1/3}=1.5262856567,\quad
\lambda_*=1.9872301799,\\
&S=1.9431416161,\quad
B_{\rm box}=1.9431411646,\quad
1.923=1.9229994271.
\end{aligned}
$$

---

## 14. Status ledger

| Step | Status | Where |
|---|---|---|
| MNFS global optimum $1.9018836$ | **[elementary given the ledger] + [heuristic]** | §5.1 |
| same-field fan's natural SNFS-like point is $1.5263$ (the unpaid ledger can be lower) | **[elementary given the accounting]** | §2.1, §5.2 |
| same-field fan's height-$m$ supply is $O(1)$; a counted family needs height $e^{D/\delta H}$ and its height doubling returns $1.923$ | **[heuristic/structural]** (volume/covolume count; special-family caveat) | §2.1 |
| distinct-field column charge $a+\eta$ is the cheapest constructible price | **[structural]** + **[heuristic]** (Minkowski supply) | §2.1, §5.2 |
| A1 third direction generic supply $O(1)$ | **[heuristic/structural]** (volume/covolume; not a theorem for thin boxes) | §2.1 |
| root-of-unity escape needs $\zeta\bmod N$ | **[elementary]** | §2.1 |
| genuine 3D thin/guarded $2.1165/2.2894$ | **[elementary given the Dickman accounting]** | §2.2 |
| anisotropic optimum is isotropic | **[elementary given the accounting]** | §2.2 |
| thin-box averaging does not lower the genuine 3D below $1.90$ | **[elementary + accounting]** | §1.1 |
| shave thresholds $0.1485/0.1935/0.6385\%$ | **[elementary]** | §5.3 |
| linalg threshold $\lambda_*=1.98723$ | **[model-relative]** | §5.4 |
| auxiliary EGT window $1.886$–$1.900$ | **[heuristic]**, conditional on **(ATT)** and $\kappa<1.0153$ | §7.2 |
| (ATT) likely implies QR | **[structural/heuristic]** | §7.2 |
| batch/factory uniform total $2.0069$; batch total $1.9052$ | **[accounting/heuristic]** | §10, R5 |
| FFS density-zero / no transfer | **[elementary + proved obstruction]** | §6 |
| distributional fast paths do not lower the per-input worst case | **[elementary averaging lemma]** | §8 |
| r44 $1.9431$ and the $1.923$ box floor | **[model-relative] + [elementary]** | §9 |
| any sub-$1.90$ uniform per-input survivor | **none known** | all |

**Which assumption is essential.** For the terminal track it is the
coefficient multiplier of the 3D norm (R2); for the relation track it is the
**same-field supply/height count** (R1) and the **sparse-solve exponent**
(R3). The first is a structural fact about elements of one number field (with
a Minkowski supply count and a root-of-unity exception); the second is a
cost-model axiom with a $0.64\%$ margin. The ten negative results are robust
for every **relation-side/smoothness/sharing** technique that is
**constructible**; they are **not** robust to a $0.64\%$ improvement in sparse
linear algebra, and they are **conditional** on the missing same-field fan
(R1, unpaid $1.5263$) or the missing (ATT) theorem for the auxiliary
higher-genus source (R4, $1.886$–$1.900$). Those are the places a survivor
could still come from.

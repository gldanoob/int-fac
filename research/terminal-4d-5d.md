# Terminal forms in dimensions $r=4$ and $r=5$: degree-controlled in $B$, box-controlled in height

This note analyzes explicit $4$- and $5$-variable terminal forms as candidates
for the dimension gain of `terminal-dimension-barrier.md`. It is a companion to
that memo and does not modify it.

The short answer is two-sided.

* **The $B$-exponent is degree-controlled for every honest form.** For a
  degree-$d$ homogeneous algebraic form (a norm form of a degree-$d$ field, or a
  resultant against a degree-$d$ field polynomial) evaluated on a box of side
  $B^g$, the algebraic norm is $\asymp B^{dg}$. The exponent is $d$, the field
  degree; it never becomes $r$, the box dimension. This is homogeneity, not an
  assumption. So the clause of (A1) that the task calls load-bearing —
  "$\beta$ tied to the field degree, not the box dimension" — **holds** for
  $r=4,5$.
* **The full (A1) fails anyway, in the height.** (A1) also fixes the *size* at
  $M^{1+2H}B^{\beta g}$ and the rational value at $M^{1+o(1)}$. No explicit
  $r\ge3$ form keeps those: the $r$ box coordinates enter the values with
  additional powers of the radix $M$, so the correct norm is
  $M^{\mu(1+2H)}B^{dg}$ with $\mu=r-1$ (mark, digit and norm forms), not
  $M^{1+2H}B^{dg}$. The height exponent is what grows with the box dimension,
  while the $B$-exponent stays at the field degree.

Consequently the guarded floor of the explicit $r$-variable family is

$$
c\ \ge\ \bigl(6(r-1)(1+H)\bigr)^{1/3},
$$

not $6^{1/3}$: for $r=4$ it is $18^{1/3}=2.620741\ldots$ and for $r=5$ it is
$24^{1/3}=2.884499\ldots$, both *above* the $2$D constant $1.922999\ldots$.
The memo's prediction that $6^{1/3}=1.817121$ saturates at $r=3$ is therefore:

* **confirmed as a statement about the abstract (A1) accounting** — Proposition
  3 of the memo is independent of $r$ once $r\ge3$; but
* **refuted as a statement about realizable forms** — no explicit $r=4$ or $r=5$
  form has the fixed height (A1) requires; the digit/norm form gives a strictly
  larger, increasing floor, and even $r=3$ already gives $12^{1/3}=2.289428>
  6^{1/3}$.

Status labels are those of the memo: **[elementary]** (proved here from the
accounting), **[accounting]** (an axiom of the cost model), **[heuristic]**
(Dickman uniformity), **[structural]** (a monotonicity statement for the
explicit families, not a classification of all forms), **[open]**.

---

## 0. The three degrees

Three integers must not be confused.

| symbol | meaning | value in the task |
|---|---|---|
| $r$ | box dimension: number of free integer coordinates | $4$ or $5$ |
| $d$ | algebraic degree: degree of the field / norm form | $d=\kappa D^{1/3}$ |
| $k$ | mark degree: $\deg P$; the box is the coefficient vector of $P$ | $k=r-1$ |

The example in the task, $a-bm-cm^2-dm^3$, is the coefficient vector
$(a,-b,-c,-d)$ of a degree-$k=3$ mark $P(X)=a-bX-cX^2-dX^3$. It is a *linear*
form in the four box coordinates but a *degree-$3$* object in the radix $m$.
The box dimension is $r=4$; the algebraic degree of the field is $d$; the mark
degree is $k=3$.

The paper's binary form is $k=1$, $r=2$. The family below is the exact
generalization of it, so the binary case reappears as the base case and the
memo's constants are recovered.

---

## 1. Model and conventions

Keep the memo's normalization:
$n=\log N$, $D=n/\log n$, $\Lambda=n^{1/3}(\log n)^{2/3}$,
$B=2^{e_B}$ with $\log B\sim b\Lambda$, field degree
$d\sim\kappa D^{1/3}$, and $M$ the terminal base with
$\log M\sim\kappa^{-1}D^{1/3}\Lambda$ (so $D^{1/3}\log D\sim\Lambda$).

**The box.** $r$ integer coordinates $x_1,\dots,x_r$ with
$|x_i|\le B^g$. Volume $B^{rg}$.

**The lattice and its determinant.** One linear congruence modulo the request
prime $\ell\asymp B$; the solution lattice has determinant
$\ell\asymp B^{1+o(1)}$. Write $\theta=1+o(1)$ for the determinant exponent.
The box therefore contains
$$
\#\{\text{lattice points}\}\ \asymp\ B^{rg-\theta}\ =\ B^{rg-1+o(1)}.
\tag{1.1}
$$

**The two values.** To each point is attached a rational integer $G(x)$ and an
algebraic norm $F(x)=N_{K/\mathbb Q}(\alpha(x))$. Their $B$-sizes are
$\asymp B^{e_G g}$ and $\asymp B^{e_F g}$ for exponents $e_G,e_F$, and their
$M$-sizes are recorded by $\mu_G,\mu_F$:
$$
|G|\asymp M^{\mu_G}B^{e_G g},\qquad
|F|\asymp M^{\mu_F(1+2H)}B^{e_F g},
\tag{1.2}
$$
where $M(f)\asymp M^{1+2H}$ is the Mahler measure (height) of the field
polynomial $f$. The paper's binary case is
$$
e_G=0\ (\text{lower order}),\quad e_F=d,\quad \mu_G=1,\quad \mu_F=1,
\tag{1.3}
$$
which is exactly (A1): $|G|\asymp M^{1+o(1)}$, $|F|\asymp M^{1+2H}B^{dg}$.

**Smoothness.** For a value of size $X$ and smoothness bound $B$, set
$u_X=\log X/\log B$; the $B$-smoothness probability is Dickman
$\rho(u_X)$, with $-\log\rho(u_X)\sim u_X\log u_X$. The two sides are treated
as independent. Because every $u_X$ is $\Theta(D^{1/3})$ and
$D^{1/3}\log D\sim\Lambda$, the loss is linearized: a rational factor $M^{a}$
together with an algebraic factor $M^{a(1+2H)}B^{eg}$ contributes
$$
\frac{a}{3\kappa b}+\frac{a(1+2H)}{3\kappa b}+\frac{\kappa e g}{3}
=\frac{a(2+2H)}{3\kappa b}+\frac{\kappa e g}{3}
\tag{1.4}
$$
to the loss coefficient $J$. (The $B$-part of a *rational* value is lower
order: an additive $g$ inside $u_X$ only changes $u_X\log u_X$ by
$g\log D=o(H)$.) This is the memo's (0.2) with $a=e=1$. **[heuristic]**

**Constraints.** With $u=c-b$ the raw-draw excess,
$$
\text{(supply)}\quad (rg-\theta)b\ge J,
\qquad
\text{(cost)}\quad u\ge J,\qquad c=b+u.
\tag{1.5}
$$
The box guard of the memo is $g\ge1$. **[accounting]**

---

## 2. The explicit forms

### 2.1 Binary form: $k=1$, $r=2$ (recovery of the paper)

$P(X)=c_0+c_1X$, the box is $(c_0,c_1)\in[-B^g,B^g]^2$, and $F$ is the
paper's binary form (the field polynomial $f$) with $M(f)\asymp M^{1+2H}$.
Then
$$
|G|=|c_0Q+c_1r_0|\asymp B^gM,\qquad
|F|\asymp M^{1+2H}B^{dg}.
$$
The rational $B^g$ factor is lower order, so (1.3) holds and the memo's
$J=\kappa g/3+2(1+H)/(3\kappa b)$ is recovered. The determinant is $B$, the
supply is $B^{2g-1}$, and the guarded floor is $(64/9)^{1/3}$. This is the only
case where $\mu_G=\mu_F=1$. **[elementary given the paper's binary form]**

### 2.2 Digit / mark form of degree $k$, box dimension $r=k+1$

Let $K=\mathbb Q(\theta)$ have degree $d$, let $f$ be its defining form with
Mahler measure $M(f)\asymp M^{1+2H}$, and let
$$
P(X)=\sum_{i=0}^{k}c_iX^i,\qquad |c_i|\le B^g,\qquad k=r-1.
$$
The rational value and the algebraic norm are
$$
G_k=Q^kP(r_0/Q)=\sum_{i=0}^{k}c_i\,r_0^iQ^{k-i},
\qquad
N=\operatorname{Res}(f,P)=a_d^{k}\prod_{j=1}^{d}P(\theta_j)
\tag{2.1}
$$
with $r_0,Q\asymp M$, $\theta_j$ the roots of $f$, and $a_d$ its leading
coefficient (so $N=\prod_jP(\theta_j)$ in the monic case).

**Rational value.** Each term of $G_k$ is $\asymp B^gM^k$, so
$$
|G_k|\asymp B^gM^k,
\qquad e_G=1,\quad \mu_G=k.
\tag{2.2}
$$

**Algebraic norm.** The Mahler inequality gives
$|\operatorname{Res}(f,P)|\le M(f)^kM(P)^d$, and $M(P)\asymp B^g$. In the box
ledger the bound is taken sharp (the Gaussian field construction attains it up
to $e^{o(H)}$), so
$$
|N|\asymp M^{k(1+2H)}B^{dg},
\qquad e_F=d,\quad \mu_F=k.
\tag{2.3}
$$
The $B$-exponent is $d g$: degree-controlled. The $M$-exponent is
$k(1+2H)=(r-1)(1+2H)$: box-controlled. A direct symbolic check of the scaling
is in §8: for $F(X)=X^d+M$ and any $k\le d$,
$|\operatorname{Res}(F,P)|\approx B^{dg}M^k$.

**Determinant, form degree, smoothness.** The congruence
$P(r_0/Q)\equiv0\pmod\ell$ is one linear condition on $(c_0,\dots,c_k)$
(the coefficients $r_0^iQ^{k-i}$ are nonzero mod $\ell$ for
$\gcd(r_0,Q)=1$). Hence the lattice determinant is $\ell\asymp B$ and the box
supply is
$$
B^{(k+1)g-1}=B^{rg-1}.
\tag{2.4}
$$
The form degrees are: rational $G_k$ linear in the box (degree $1$),
algebraic $\operatorname{Res}(F,P)$ homogeneous of degree $d$ in the box
(degree $d$). The smoothness losses are, by (1.4) with $a=k$, $e=1$ for $G_k$
and $a=k(1+2H)$, $e=d$ for $F$:
$$
J_k=\frac{k}{3\kappa b}+\frac{k(1+2H)}{3\kappa b}+\frac{\kappa g}{3}
=\frac{\kappa g}{3}+\frac{2k(1+H)}{3\kappa b}.
\tag{2.5}
$$
For $k=1$ this is the memo's (1.1). The only change is $2(1+H)\mapsto
2k(1+H)$: the height is raised to the $k$-th power.

**Equivalent reading.** (2.5) is the memo's (A1) model with the effective
height
$$
1+H_k=k(1+H),
\qquad H_k=k-1+kH .
\tag{2.6}
$$
Indeed $J_k=\kappa g/3+2(1+H_k)/(3\kappa b)$ and the $B$-exponent is still
$d$, so *within the accounting* everything is the memo's Proposition 1/3 with
$H$ replaced by $H_k$. The point of the note is that this replacement is
forced by the arithmetic of the $r$-variable form.

### 2.3 Homogeneous norm form and rank-$r$ lattice

The same object is the full power-basis element
$$
\alpha=\sum_{i=0}^{k}c_i\theta^i,\qquad
N=\operatorname{Res}(f,P)=N_{K/\mathbb Q}(\alpha).
$$
Thus "the $4$-variable form $a-b\theta-c\theta^2-d\theta^3$" and "the
degree-$3$ mark" are the same construction. Its norm is a homogeneous degree-$d$
form in the four coefficients; evaluating on the box of side $B^g$ gives
$B^{dg}$ times the value at the unit box. The unit-box value is
$\asymp M^k$ when the field has Mahler measure $\asymp M$ (the paper's regime:
one large root or a leading coefficient of size $M$, the other roots bounded).
Hence (2.3).

A rank-$r$ lattice $\Lambda$ of determinant $B$ changes only the supply
(2.4), not the form: the norm form is still homogeneous of degree $d$, so the
$B$-exponent is still $d g$. Choosing a non-power basis does not change this;
it can only redistribute the $M$-powers between the rational value and the
norm, and the resultant inequality bounds the trade-off.

The *generic* degree-$d$ field with all $d$ roots of size $\asymp M$ has
Mahler measure $\asymp M^d$, i.e. $2H=d-1$. Then (2.6) gives
$1+H_k=k(d+1)/2$ and a guarded floor $\bigl(3k(d+1)\bigr)^{1/3}$ that grows
with $d\to\infty$. Such a field is not a feasible terminal form at fixed
$L[1/3]$ cost; the paper's binary form necessarily lives in the small-Mahler
regime $H=o(d)$. So $H$ is not free at $r\ge3$: the only fixed-height regime is
$H=O(1)$, and even there $\mu=r-1$.

### 2.4 The degree-$r$ form trap

There are two different ways a form can have $B$-exponent $r$, and they must be
separated.

* *A fixed form of degree $r$* (for example a degree-$4$ form in $4$
  variables). Its norm is $\asymp B^{rg}$, so the $B$-exponent is the box
  dimension and (A1)'s $\beta$-clause fails with $\beta=r$. In the memo's
  $D^{1/3}$ units this is $\kappa_\beta=r/D^{1/3}\to0$: the algebraic norm is
  only $L[1/3]$-sized, so its smoothness charge is $O(\log D)=o(H)$ and the
  algebraic side would be almost free. But a *fixed*-degree form cannot be a
  norm form for a general $N$: a general $N$ needs a field of degree
  $d=d(N)\to\infty$ whose norm carries $N$, and a bounded-degree form cannot
  carry it. So this case is not reachable. The trap is real but empty.
* *A product of $r$ degree-$d$ forms* (a "multiplicative norm", e.g. a product
  of $r$ norms of the same field). Its norm is $\asymp B^{rdg}$, so
  $\beta=r d=\rho d$ with $\rho=r$. This is the memo's §3.1 third row and gives
  $(128/9)^{1/3}=2.422827$ (free width), or more with the guard — no gain.
  It is reachable but strictly worse.

The useful algebraic forms are therefore the ones of degree exactly $d$: they
keep the $B$-exponent at $dg$ (the $\beta$-clause) but pay the height of
§2.2. **The only field-valid degree-$d$ forms are the norm/mark forms of
§2.2–2.3; their $B$-exponent is $dg$ and their height is $M^{r-1}$.** This is
why the $\beta$-clause survives while the height clause does not.

---

## 3. The two barriers

> **Proposition A (loss).** For the degree-$k$ mark form on a degree-$d$ field
> with Mahler exponent $1+2H$, the smoothness loss is
> $$
> J_k=\frac{\kappa g}{3}+\frac{2k(1+H)}{3\kappa b},
> \qquad k=r-1.
> \tag{3.1}
> $$
> **[elementary given the Dickman accounting]**

The proof is the two-line specialization of (1.4), displayed in (2.5).

> **Proposition B (free-width floor).** Assume the supply and cost constraints
> (1.5) with $\theta=1$, $g$ free. Then
> $$
> \boxed{\;
> c\ \ge\ \left(\frac{128\,k\,(1+H)}{9(k+1)}\right)^{1/3}
> =\left(\frac{128\,(r-1)(1+H)}{9r}\right)^{1/3}.
> \;}
> \tag{3.2}
> $$
> **[elementary given the accounting]**

*Proof.* At the optimum both constraints are equal, so
$g=(1+J_k/b)/(k+1)$. Substitute (3.1) and multiply by $3(k+1)b$:
$$
J_k\bigl(3(k+1)b-\kappa\bigr)=\kappa b+\frac{2(k+1)k(1+H)}{\kappa}.
$$
Since $u\ge J_k$,
$$
3(k+1)ub\ \ge\ \kappa(u+b)+\frac{2(k+1)k(1+H)}{\kappa}
=\kappa c+\frac{2(k+1)k(1+H)}{\kappa}.
$$
Now $ub\le c^2/4$, so the left side is at most $\tfrac34(k+1)c^2$, while the
right side is at least
$2\sqrt{2(k+1)k(1+H)c}$. Squaring
$\tfrac34(k+1)c^2\ge2\sqrt{2(k+1)k(1+H)c}$ gives
$c^3\ge128k(1+H)/(9(k+1))$. $\square$

> **Proposition C (guarded floor, $g\ge1$).** Assume (1.5), $\theta=1$,
> $g\ge1$, and $k\ge2$ (i.e. $r\ge3$). Then
> $$
> \boxed{\;
> c\ \ge\ \bigl(6k(1+H)\bigr)^{1/3}
> =\bigl(6(r-1)(1+H)\bigr)^{1/3}.
> \;}
> \tag{3.3}
> $$
> For $k=1$ ($r=2$) the constraint is tight and the floor is the $2$D value
> $(64(1+H)/9)^{1/3}$. **[elementary given the accounting]**

*Proof.* Since $J_k$ is increasing in $g$, set $g=1$. Then
$J_k=\kappa/3+2k(1+H)/(3\kappa b)$, and the supply is
$(rg-1)b=kb\ge J_k$. The unconstrained minimum of $c=b+J_k$ in $b$ is at
$b^{*2}=2k(1+H)/(3\kappa)$, where $J_k=\kappa/3+b^*$, so
$c=\kappa/3+2b^*$. Minimizing in $\kappa$ gives $b^*=\kappa/3$ and
$\kappa^3=6k(1+H)$, hence $c=\kappa=(6k(1+H))^{1/3}$. The supply is slack there
iff $kb^*\ge J_k=\kappa/3+b^*=2b^*$, i.e. $k\ge2$. For $k=1$ the slack fails
and the tight branch $b=J_k$, $c=2J_k$ gives the known $2$D value. $\square$

Propositions B and C are the memo's Propositions 1 and 3 with $H\mapsto H_k$
defined in (2.6). The specialization $k=1$ reproduces the memo exactly; the
specialization $k\ge2$ is the new content.

---

## 4. Numbers and the saturation verdict

All with $H=0$ (the paper's binary regime; general $H$ multiplies every entry
by $(1+H)^{1/3}$).

| $r$ | $k=r-1$ | guarded $(6k)^{1/3}$ | free-width $(128k/(9(k+1)))^{1/3}$ |
|---:|---:|---:|---:|
| 2 | 1 | **1.922999427** | **1.922999427** |
| 3 | 2 | 2.289428485 | 2.116534736 |
| **4** | **3** | **2.620741394** | **2.201284833** |
| **5** | **4** | **2.884499141** | **2.249153774** |
| 6 | 5 | 3.107232506 | 2.279967929 |
| 7 | 6 | 3.301927249 | 2.301478331 |
| $\to\infty$ | $\to\infty$ | $\sim(6r)^{1/3}$ | $\to(128/9)^{1/3}=2.422827$ |

For contrast, the memo's (A1) accounting with fixed $H=0$ gives

| $r$ | A1 guarded | A1 free-width |
|---:|---:|---:|
| 3 | 1.817121 | 1.679895 |
| 4 | 1.817121 | 1.526286 |
| 5 | 1.817121 | 1.416878 |

The two tables answer the question.

1. **Under the abstract (A1) model** ($\mu=1$, fixed $H$), Proposition 3 is
   independent of $r$ for $r\ge3$: the guarded floor is $6^{1/3}$ for $r=3,4,5$
   and all larger $r$. The memo's "saturates at $r=3$" is **confirmed**.
2. **For the explicit forms** (the only realizable $\mu$), the guarded floor is
   $(6(r-1)(1+H))^{1/3}$, strictly increasing in $r$: $2.289$ at $r=3$,
   $2.621$ at $r=4$, $2.884$ at $r=5$. It is never $6^{1/3}$, and at $r=4,5$ it
   is well above the $2$D constant $1.923$. The memo's saturation is
   **refuted** as a statement about forms.
3. The free-width table makes the refutation independent of the box guard:
   even if the thin-box count were proved for the actual request primes, the
   mark-form floors $2.201$ ($r=4$) and $2.249$ ($r=5$) are still above $2$D
   and still increase with $r$. There is no dimension gain at any $g$.

The mechanism is transparent from (3.1): adding a coordinate adds one power of
the radix to *both* the rational value and the algebraic norm. The $B$-side
gains the factor $B^{dg}$ at the field degree (good, degree-controlled), but
the height side pays $M^{k}$, and the height term is the larger currency.

---

## 5. The corrected norm exponent

For a degree-$k$ mark / norm form on a degree-$d$ field of Mahler measure
$M^{1+2H}$ and box side $B^g$, the two values are

$$
\boxed{\;
\log|G_k|=(r-1)\log M+g\log B+O(H),
\qquad
\log|N|=(r-1)(1+2H)\log M+d\,g\log B+O(H).
\;}
\tag{5.1}
$$

Equivalently,
$$
|G_k|\asymp M^{\,r-1}B^{g},
\qquad
|N|\asymp M^{\,(r-1)(1+2H)}B^{\,dg}.
\tag{5.2}
$$

So the answer to "degree-controlled or box-controlled?" is:

* the **$B$-exponent is degree-controlled**: it is $d$ (the field degree), not
  $r$ (the box dimension), for every $r$;
* the **$M$-exponent is box-controlled**: it is $r-1$, not the fixed $1+2H$
  that (A1) assumes.

(A1) bundles the two. Its $\beta$-clause is true; its height clause is false
for $r\ge3$. The corrected exponent is (5.1)–(5.2). Proved **[elementary]** for
the mark/norm form via the Mahler inequality
$|\operatorname{Res}(f,P)|\le M(f)^kM(P)^d$ and the rational evaluation; the
assertion that these are the *only* nondegenerate $r$-variable forms is
**[structural]**, and whether an exotic construction can lower the height
exponent below $r-1$ is **[open]** (see §6).

Two consequences:

1. The dimension gain of the memo is not free: it converts a $B$-gain into an
   $M$-loss. At the optimum the $M$-loss wins, and the floor rises.
2. The "corrected norm exponent" is not a smaller exponent; it is a *larger
   height*. This is why the explicit forms cannot beat $2$D even though their
   $\beta$ is degree-controlled.

### 5.1 Why the height cannot stay at $1$

Adding the degree-$k$ coefficient $c_k$ changes the large-root factor of the
resultant from $\asymp B^g$ to $\asymp B^gM^k$, so the algebraic norm gains
exactly $M^k$. Equivalently, the resultant is the $k$-th power of the field's
leading coefficient (or of the large-root term), both $\asymp M^k$ in the
paper's regime. There is no basis choice that removes this: a basis element
that maps to a *small* residue mod $N$ must have a *large* conjugate (product
formula), and the norm sees the conjugate. The binary case $k=1$ is the unique
case where one factor is small and the rest are $O(1)$.

---

## 6. Cross-checks and scope

**KeyBreak higher-degree marks.** The repo's `keybreak-higher-degree-terminal-height.md`
and `keybreak-higher-degree-terminal-budget.md` analyze exactly the mark-degree
parameter (their $k$, here $k=r-1$). Their rational height is $k/\delta$ and
their algebraic height is $kA+\delta v$; the supply is $(k+1)v-y$. This is the
same $M$-power structure as (5.2). Their conclusions — higher mark degree rules
out $C\le2.177$, and the short-width table rises from $2.074$ for $k=1$ to
$2.326,2.467,2.566,2.645$ for $k=2,3,4,5$ — are the same monotone worsening.
The numbers differ because those notes include the private field and the full
budget ledger; the terminal-only floors here are the $H=0$, one-pair
specialization.

**The companion 3D note.** `terminal-3d-form.md` (written independently of
this note, during the same investigation) derives the $r=3$ case $k=2$ of
(3.1)–(3.3) and the power-basis lemma
$|G|\asymp M^kV$, $|F_k|\asymp M^{k(1+2H)}V^{d_f}$; it obtains
$2.116535$ (thin) and $12^{1/3}=2.289428$ (guarded). This note is the
$k=3,4$ ($r=4,5$) continuation of the same computation, and the two agree
on the general-$r$ formulas. The 3D note additionally separates the
A1-satisfying *non-norm* ternary form (which reproduces $1.679895/1.817121$
but has no field, ideals or square step) from the genuine field norm; that
distinction is the same one used in §2.4 here.

**The MNFS track.** `coppersmith-mnfs-constant.md` §3.3 is emphatic that MNFS
does *not* change the individual algebraic norm: it splits the cutoff and fans
fields, keeping the per-field norm $M B^{dg}$. That is the opposite direction
from the dimension box: MNFS adds fields at fixed mark degree, while the
$r$-variable box raises the mark degree at one field. The two are not
interchangeable, and neither lowers the height.

**The memo's (A6).** `terminal-dimension-barrier.md` §1.2 flags the existence
of an $r\ge3$ form satisfying (A1) as open. This note closes the natural
candidate family negatively: the mark/digit/norm forms, which are the explicit
generalizations of the binary form, do **not** satisfy (A1) at $r\ge3$; they
satisfy the corrected (5.2). An (A1)-satisfying $r\ge3$ form would need
$\mu=1$, i.e. an $r$-variable degree-$d$ form whose unit-box value is $O(1)$
while its box evaluation is $B^{dg}$ and its rational specialization is $M$.
By §5.1 that is excluded for the power basis; a proof for arbitrary forms is
open.

**The r44 ledger.** Nothing here changes the r44 headline. The terminal row is
not binding there (`r44-box-geometry.md`, `paper-t3-hybrid-check.md`), and the
corrected floors are *larger* than the memo's, so they cannot be used to lower
any existing row.

---

## 7. Status ledger

| Step | Status | Where |
|---|---|---|
| $B$-exponent $=d$ for a degree-$d$ homogeneous form | **elementary** (homogeneity) | §2.2–2.3 |
| binary case $k=1$ recovers paper / memo | **elementary** | §2.1 |
| rational $M^{k}B^g$, norm $M^{k(1+2H)}B^{dg}$, $k=r-1$ | **elementary** (Mahler + evaluation) | §2.2 |
| lattice determinant $B$, supply $B^{rg-1}$, one congruence | **accounting** | §2.2 |
| loss $J_k=\kappa g/3+2k(1+H)/(3\kappa b)$ | **heuristic** (Dickman + linearization) | §3 |
| free-width floor $(128k(1+H)/(9(k+1)))^{1/3}$ | **elementary** given the accounting | §3, Prop. B |
| guarded floor $(6k(1+H))^{1/3}$ for $k\ge2$ | **elementary** given the accounting | §3, Prop. C |
| $6^{1/3}$ saturation under abstract (A1) | **elementary** (memo Prop. 3) | §4 |
| no explicit $r=4,5$ form attains (A1) in this family | **structural** | §5 |
| classification of all $r$-variable forms | **open** | §5.1, §6 |
| degree-$r$ form has $\beta=r$ but is not field-valid | **elementary** / **accounting** | §2.4 |

---

## 8. Reproduction

The constants and floors were checked with the script below (Python 3; no
repository files touched beyond this note).

```python
import math

# memo base cases
assert abs((64/9)**(1/3) - 1.9229994270765445) < 1e-12
assert abs(6**(1/3)    - 1.8171205928321397) < 1e-12
assert abs((128/9)**(1/3) - 2.4228274571095194) < 1e-12

# mark-form floors, r = k+1
for k in range(1, 7):
    r = k + 1
    guard = (64/9)**(1/3) if k == 1 else (6*k)**(1/3)
    free  = (128*k/(9*(k+1)))**(1/3)
    print(f"r={r} k={k}: guarded={guard:.9f}  free={free:.9f}")

# guarded equality point: kappa=(6k)^(1/3), b=kappa/3, J=2kappa/3,
# supply is slack for k>2 (tight at k=2)
for k in range(2, 7):
    kap = (6*k)**(1/3)
    b = kap/3
    J = kap/3 + 2*k/(3*kap*b)
    assert abs(J - 2*kap/3) < 1e-12          # J = 2 kappa/3
    assert k*b >= J - 1e-12                  # supply slack (equality at k=2)
    assert abs(b + J - kap) < 1e-12          # c = kappa
print("guarded equality points verified")

# free-width equality point: g=2/r, b=u=c/2, kappa=sqrt(2rk/c) (H=0)
for k in range(1, 7):
    r = k+1
    c = (128*k/(9*r))**(1/3)
    g = 2/r
    kappa = math.sqrt(2*r*k/c)               # AM-GM equality: kappa*c = 2rk/kappa
    b = c/2
    J = kappa*g/3 + 2*k/(3*kappa*b)
    assert abs(J - b) < 1e-8
    assert abs((r*g - 1)*b - J) < 1e-8
    assert abs(kappa*c - 2*r*k/kappa) < 1e-6
print("free-width equality points verified")

# numerical minimization (grid) of the guarded model, k=1..4
def min_guarded(k, steps=1500):
    best, arg = float('inf'), None
    for ik in range(steps):
        kap = 0.2 + (8-0.2)*ik/steps
        for ib in range(steps):
            b = 0.05 + (4-0.05)*ib/steps
            J = kap/3 + 2*k/(3*kap*b)
            if k*b < J - 1e-15:
                continue
            c = b + J
            if c < best:
                best, arg = c, (b, kap)
    return best, arg
for k in range(1, 5):
    v, a = min_guarded(k)
    formula = (64/9)**(1/3) if k == 1 else (6*k)**(1/3)
    print(f"k={k}: numeric={v:.6f} formula={formula:.6f} arg={a}")
```

A direct symbolic check of the norm scaling of §2.2 uses
$F(X)=X^d+M$ (Mahler measure $M$) and a degree-$k$ mark with coefficients of
size $\Lambda=B^g$; then $|\operatorname{Res}(F,P)|\approx\Lambda^dM^k$,
i.e. $B^{dg}M^k$, for every $k\le d$. The companion script
`/tmp/opencode/check_resultant.py` (run during this analysis) confirmed
$d=2,3,4$ and $k=1,2,3$ to within the predicted constant factor.

---

### Files

* `research/terminal-dimension-barrier.md` (read-only): the $r$-dimensional
  model, (A1)–(A6), Propositions 1 and 3, and the $6^{1/3}$ saturation.
* `research/keybreak-higher-degree-terminal-height.md`,
  `research/keybreak-higher-degree-terminal-budget.md`,
  `research/keybreak-short-width-terminal-degree.md` (read-only): the
  mark-degree ledger, the matching height/M-power structure, and the monotone
  worsening of the coefficient with $k$.
* `research/coppersmith-mnfs-constant.md` (read-only): why the field fan does
  not change the individual norm, and why it is a different mechanism.

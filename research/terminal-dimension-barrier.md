# The terminal-step barrier in dimension $r$ and with $m$ pairs

This note generalizes the terminal-step barrier
$c\ge(64/9)^{1/3}=1.922999\ldots$ proved for the two-dimensional terminal
box in `paper-t3-310.tex`, Proposition 4 and Section "Limits and barriers".
It asks two questions:

1. does a terminal lattice with $r\ge3$ coordinates lower the barrier?
2. does a terminal step with $m$ rational/algebraic pairs lower it?

Short answer: **under the paper's own norm growth the accounting admits a
dimension gain, but it is capped by the paper's box guard at
$6^{1/3}=1.817121$ for every $r\ge3$; the uncapped values
$(128/27)^{1/3}=1.679895$ ($r=3$) and $(32/9)^{1/3}=1.526286$ ($r=4$)
need a thin-box equidistribution that fails for individual lattices.
Multiple pairs
never lower the barrier: separate pairs leave it unchanged, a shared box
raises it by $m^{2/3}$, and the any-one-smooth semantics gives no
leading-order change.** None of this changes the paper's headline
$1.9431$, because the terminal row is not the binding row there.

The 2D case is optimal exactly when the algebraic norm grows with the box
dimension at least half as fast as the box volume; this is stated as a
criterion in §4, not as a fact about number fields.

Throughout, a step is labelled

* **[source]** — written out and claimed proved in `paper-t3-310.tex`;
* **[elementary]** — proved in this note;
* **[accounting]** — an axiom of the cost model, not a theorem about
  factoring;
* **[heuristic]** — a probabilistic or uniformity assertion that is not
  proved here (and is not proved in the paper either).

---

## 0. The 2D proof, restated

Put $n=\log N$, $D=n/\log n$, $\Lambda=n^{1/3}(\log n)^{2/3}$ and
$B=2^{e_B}$ with $\log B\sim b\Lambda$. The field degree is
$d_f\sim\kappa D^{1/3}$ and $M=\lfloor N^{1/d_f}\rfloor$, so
$\log M\sim \kappa^{-1}D^{1/3}\Lambda$.

The terminal step has a request prime $\ell\sim B^{1+o(1)}$, a child cutoff
$B$, and a box of width $B^{g+o(1)}$ in each coordinate. With
$H\ge0$ the Gaussian coefficient exponent, the two numbers tested for
smoothness are

$$
|G(a,b)|\asymp M^{1+o(1)},\qquad
|F(a,b)|/\ell\asymp M^{1+2H+o(1)}B^{d_f g}.
\tag{0.1}
$$

(Division by $\ell\sim B$ only changes the exponent $d_f g$ by $o(1)$,
which is absorbed.) The paper's total smoothness loss is

$$
J=\frac{\kappa g}{3}+\frac{2+2H}{3\kappa b}.
\tag{0.2}
$$

Here is the derivation of (0.2), because the generalization uses it. For a
number of size $\prod p_i^{a_i}$ the $B$-smoothness probability is
$\rho(u)$ with $u=\log(\text{number})/\log B$, and
$-\log\rho(u)\sim u\log u$. Write $U=U_1+U_2$ with

$$
U_1=(1+2H)\frac{\log M}{\log B}
   =\frac{(1+2H)D^{1/3}}{\kappa b},\qquad
U_2=d_f g=\kappa gD^{1/3}.
$$

Both are $\Theta(D^{1/3})$, and $D^{1/3}\log D\sim\Lambda$, so
$U\log U\sim (U_1+U_2)\tfrac13\log D$ and the losses add:
$(1+2H)/(3\kappa b)$ from $M^{1+2H}$, $\kappa g/3$ from $B^{d_f g}$.
The rational factor $M$ contributes $1/(3\kappa b)$. This gives (0.2).
**[heuristic]** (Dickman with uniformity; the addition is the
linearization of $U\log U$ at $U=\Theta(D^{1/3})$).

The proof of Proposition 4 is the following chain. The box contains
$\asymp B^{2g-1}$ points of the special-prime lattice (one congruence of
determinant $\ell\asymp B$), so supply needs
$(2g-1)b\ge J$. The raw-draw cost is the number of trials to a smooth
point, $e^{J\Lambda}$, so $u\ge J$ where $u=c-b$. Then:

$$
g\ge\frac{1+J/b}{2}
\;\Longrightarrow\;
J(6b-\kappa)\ge \kappa b+\frac4\kappa
\;\Longrightarrow\;
u(6b-\kappa)\ge \kappa b+\frac4\kappa .
\tag{0.3}
$$

Since $ub\le c^2/4$ and $\kappa c+4/\kappa\ge4\sqrt c$,

$$
6ub\ge\kappa c+\frac4\kappa,\qquad
6ub\le\frac32 c^2,\qquad
\kappa c+\frac4\kappa\ge4\sqrt c,
$$

hence

$$
\frac32 c^2\ge 4\sqrt c\ \Longrightarrow\
c^{3/2}\ge\frac83\ \Longrightarrow\ c\ge(64/9)^{1/3}.
\tag{0.4}
$$

The infimum is attained: $g=1$, $b=u=c/2$, $\kappa=2/\sqrt c$. Checked
numerically to machine precision. **[source]** for the chain,
**[accounting]** for $u\ge J$ and for the supply count,
**[heuristic]** for $\rho$.

Two features of (0.3)–(0.4) matter below. First, the whole bound is an
AM–GM on the two numbers $ub$ and $\kappa c+4/\kappa$. Second, the supply
constraint enters only through the single factor $(2g-1)$, the number of
free lattice coordinates minus the determinant exponent $1$.

---

## 1. The general terminal step

The task's letter $d$ for the box dimension is written $r$ here, to avoid
a clash with the field degree $d_f$.

### 1.1 Parameters

* $r\ge2$: number of box coordinates (the "dimension").
* $g$: each coordinate ranges over $[-B^g,B^g]$, so the box volume is
  $B^{rg}$.
* $\theta$: exponent of the lattice determinant, in units of $\log B$;
  the terminal prime-ideal lattice has one congruence modulo
  $\ell\asymp B$, hence $\theta=1+o(1)$.
* $\beta=\kappa_\beta D^{1/3}$: exponent of $B$ in the algebraic norm, so
  $|F|\asymp M^{1+2H}B^{\beta g}$. The paper has
  $\beta=d_f=\kappa D^{1/3}$, i.e. $\kappa_\beta=\kappa$.
* $\rho:=\kappa_\beta/\kappa$. The paper has $\rho=1$.
* $m$: number of rational/algebraic pairs evaluated at the same point.
* $H\ge0$, $b$, $u$, $c=b+u$ as before.

### 1.2 The accounting axioms

**(A1) Norm size.** $|F|\asymp M^{1+2H}B^{\beta g}$ with
$\beta=\kappa_\beta D^{1/3}$ and $\kappa_\beta$ independent of $r$ unless
stated otherwise. This is the load-bearing assumption. It says the
algebraic norm is governed by the *field degree* and the *width*, not by
the number of box coordinates.

**(A2) One congruence, determinant $B^{1+o(1)}$.** The point must satisfy
one linear congruence modulo the request prime $\ell\asymp B$; the lattice
has determinant $\ell$. Hence the box contains
$\asymp B^{rg-1}$ lattice points. More generally $\theta$ replaces $1$.

**(A3) Independence / supply.** Each lattice point is smooth on the
required sides with probability $e^{-J\Lambda}$, independently enough
that the expected number of usable relations in the box is
$B^{rg-\theta}e^{-J\Lambda}$; one relation is needed per box (a demand of
$B^{\epsilon}$ relations replaces $\theta$ by $\theta+\epsilon$).

**(A4) Raw-draw cost.** The number of trials to a usable relation is
$e^{J\Lambda}$, so the row costs $u\ge J$ with $c=b+u$. This is the
"near-base raw-draw" row. **[accounting]**

**(A5) Smoothness.** Dickman $\rho$ with uniform $o(1)$ remainders, as in
(0.2). **[heuristic]**

**(A6) Existence.** For every $r$ there is a form $F$ with the required
vanishing modulo $N$, coefficient scale $M^{1+2H}$, and norm as in (A1).
The paper constructs this only for $r=2$ (binary $F$); (A6) is an
assumption for $r\ge3$. **[accounting for $r=2$; open for $r\ge3$]**

### 1.3 The loss and the constraints

For one pair,

$$
J=\frac{\kappa_\beta g}{3}+\frac{2(1+H)}{3\kappa b}.
\tag{1.1}
$$

For $m$ pairs sharing the box and all required smooth, the per-point loss
is $mJ$ (the pair values are independent, so probabilities multiply):

$$
J_m=mJ=m\left(\frac{\kappa_\beta g}{3}+\frac{2(1+H)}{3\kappa b}\right).
\tag{1.2}
$$

The constraints are

$$
\text{(supply)}\quad (rg-\theta)b\ge J_m,
\qquad
\text{(cost)}\quad u\ge J_m,\qquad c=b+u.
\tag{1.3}
$$

At the optimum both are equal: $g=(\theta+J_m/b)/r$ and $u=J_m$, so
$c=b+J_m$.

---

## 2. The parameterized barrier

> **Proposition 1 (free-width accounting barrier).**
> Assume (A1)–(A6), $\theta=1$, and that $g$ is free (no box guard).
> Then every feasible budget satisfies
> $$
> \boxed{\;c\ \ge\ \left(\frac{128\,(1+H)\,\rho\,m^2}{9r}\right)^{1/3}\;}
> \tag{2.1}
> $$
> with $\rho=\kappa_\beta/\kappa$. The bound is attained at
> $$
> b=u=\frac c2,\qquad g=\frac2r,\qquad
> \kappa^2=\frac{2r(1+H)}{\rho\,c}.
> \tag{2.2}
> $$

**[elementary]** given the accounting. The proof is the 2D chain with
$2g-1$ replaced by $rg-1$ and $J$ by $J_m$.

*Proof.* Put $J_m=mJ$ and $\kappa_\beta=\rho\kappa$. Substituting
$g=(1+J_m/b)/r$ into (1.2),

$$
J_m=\frac{m\kappa_\beta}{3r}\Bigl(1+\frac{J_m}{b}\Bigr)
    +\frac{m(2+2H)}{3\kappa b}.
$$

Multiply by $3rb/m$:

$$
\frac{3rb}{m}J_m=\kappa_\beta b+\kappa_\beta J_m+\frac{2r(1+H)}{\kappa},
$$

i.e.

$$
J_m\Bigl(\frac{3rb}{m}-\kappa_\beta\Bigr)
 =\kappa_\beta b+\frac{2r(1+H)}{\kappa}.
\tag{2.3}
$$

Since $J_m\le u$,

$$
u\Bigl(\frac{3rb}{m}-\kappa_\beta\Bigr)
 \ge \kappa_\beta b+\frac{2r(1+H)}{\kappa}.
$$

Multiply by $m$ and expand:

$$
3rub\ \ge\ m\kappa_\beta(u+b)+\frac{2rm(1+H)}{\kappa}
        =\ m\kappa_\beta c+\frac{2rm(1+H)}{\kappa}.
\tag{2.4}
$$

Now $ub\le c^2/4$, so the left side is at most $\tfrac34 rc^2$. The right
side is at least $2\sqrt{m\kappa_\beta c\cdot 2rm(1+H)/\kappa}
=2m\sqrt{2r(1+H)\rho c}$. Hence

$$
\tfrac34 rc^2\ \ge\ 2m\sqrt{2r(1+H)\rho c}
\ \Longrightarrow\
c^{3/2}\ \ge\ \frac{8m}{3r}\sqrt{2r(1+H)\rho}
\ =\ \frac{8m}{3}\sqrt{\frac{2(1+H)\rho}{r}},
$$

which is (2.1). The equality conditions are $ub=c^2/4$ (so $b=u=c/2$),
$g=2/r$, and equality in AM–GM, which gives the displayed $\kappa$.
$\square$

**Check $r=2$, $m=1$, $\rho=1$, $H=0$:** (2.1) is
$(128/18)^{1/3}=(64/9)^{1/3}$, and (2.2) gives $g=1$,
$\kappa=2/\sqrt c$, $b=u=c/2$ — exactly the 2D equality point. So
Proposition 1 is a strict generalization of Proposition 4 of the paper.

**Remark on demand.** If one box must supply $B^{\epsilon}$ relations
rather than one, replace $\theta$ by $\theta+\epsilon$ in (1.3). For
$\epsilon\ge0$ the right side of (2.4) only grows, so (2.1) remains a
valid lower bound; it is exact at $\epsilon=0$. It need not be tight for
$\epsilon>0$.

---

## 3. Dimension: the numbers

Take the paper's norm growth, $\rho=1$, $H=0$, one pair. Then (2.1)
specializes to

$$
c_r\ \ge\ \left(\frac{128}{9r}\right)^{1/3}.
\tag{3.1}
$$

| $r$ | box width $g=2/r$ | $\kappa$ | $c_r=(128/(9r))^{1/3}$ |
|---:|---:|---:|---:|
| 2 | 1 | 1.44225 | **1.922999427** |
| 3 | 2/3 | 1.88988 | **1.679894733** |
| 4 | 1/2 | 2.28943 | **1.526285657** |
| 5 | 2/5 | 2.65686 | 1.416878092 |
| 6 | 1/3 | 3.00000 | 1.333333333 ($=4/3$) |
| 8 | 1/4 | 3.63424 | 1.211413729 |

The mechanism is transparent: at the optimum the box volume is always
$B^{rg}=B^2$, but a higher-dimensional box attains that volume with a
*smaller per-coordinate width* $g=2/r$, hence a **smaller algebraic norm**
$B^{d_f g}$ and a smaller smoothness loss $\kappa g/3$.

### 3.1 When is 2D optimal?

From (2.1), with $m=1$,

$$
c_r\ \ge\ c_2
\iff
\frac{\rho}{r}\ \ge\ \frac12
\iff
\rho\ \ge\ \frac r2.
\tag{3.2}
$$

In terms of the norm exponent $\beta=\rho\kappa D^{1/3}$,

$$
\boxed{\ c_r\ge c_2\iff \beta\ \ge\ \frac r2\,d_f.\ }
\tag{3.3}
$$

So **2D is optimal exactly when each added box coordinate multiplies the
algebraic norm exponent by at least $d_f/2$.** Three natural regimes:

| norm growth | $\rho$ | $c_r$ | verdict |
|---|---|---|---|
| field-degree norm, $\beta=d_f$ (paper) | $1$ | $(128/(9r))^{1/3}$ | dimension helps for $r>2$ |
| half-field per coordinate, $\beta=\tfrac r2d_f$ | $r/2$ | $(64/9)^{1/3}$ for all $r$ | 2D optimal, no gain |
| one field-degree per coordinate, $\beta=r\,d_f$ | $r$ | $(128/9)^{1/3}=2.422827$ for all $r$ | 2D no worse (tied) |

The middle row is the exact threshold. The last row is the
"multiplicative" norm model (a product of $r$ degree-$d_f$ forms); there
the barrier is dimension-independent at the *larger* value $2.422827$.
So the answer to "is 2D optimal?" is:

* **No**, under the paper's stated norm growth (first row).
* **Yes (tied)**, under multiplicative norm growth (third row).
* **Yes (strictly)**, under the threshold assumption $\rho\ge r/2$.

The paper's own hypothesis is the first row, so the accounting alone does
**not** prove 2D optimality. The next section shows why the first-row gain
is not realizable.

---

## 4. The box guard: why $g\ge1$, and the exact $6^{1/3}$

The optimum (3.1) has $g=2/r$. For $r\ge3$ this is $g<1$, i.e. the box
side $B^g$ is *smaller than the modulus* $\ell\asymp B$. Then the naive
count $B^{rg-1}$ is not justified pointwise.

> **Lemma 2 (exact count; [elementary]).** Let $\ell$ be prime,
> $\theta\in(\mathbb Z/\ell)^r$ with $\theta_r\not\equiv0$, and
> $S\ge1$. The number of $x\in[1,S]^r$ with
> $\theta\cdot x\equiv0\pmod\ell$ is
> $$
> \frac{S^r}{\ell}+O(S^{r-1}).
> \tag{4.1}
> $$
> *Proof.* For each $(x_1,\dots,x_{r-1})$ there is exactly one residue
> $x_r\bmod\ell$; the interval $[1,S]$ contains $S/\ell+O(1)$ integers of
> that residue. Sum over the $S^{r-1}$ tuples. $\square$

The main term dominates the error iff $S^r/\ell\gg S^{r-1}$, i.e.
$S\gg\ell$. With $S=B^g$ and $\ell\asymp B$ a sufficient pointwise
condition is $g>1$. For $g<1$ the formula is not justified: the count can
be $0$ for a particular $(\ell,\theta)$ — take $\theta=(0,\dots,0,1)$ and
$S<\ell$, so only $x_r\equiv0\pmod\ell$ works and $0\notin[1,S]$ — while
$S^r/\ell$ can exceed $1$. Thus:

* **pointwise** (every request prime), the supply needs $g\ge1$;
* **on average over random $\theta$** the expected count is exactly
  $S^r/\ell$, which is the content of (A3) and is **[heuristic]** as a
  supply statement for the specific primes the descent meets.

The paper's box schedule also forces $g\ge1$ ("boxes exceed twice the
base"; the r03 witness uses $g=1.36$). So the defensible accounting
imposes

$$
g\ \ge\ 1.
\tag{4.2}
$$

### 4.1 Redo with $g\ge1$

Since $J$ is increasing in $g$, set $g=1$. Then (1.1) is

$$
J=\frac{\kappa_\beta}{3}+\frac{2(1+H)}{3\kappa b},
\qquad
\text{supply } (r-1)b\ge J,\qquad c=b+J.
\tag{4.3}
$$

> **Proposition 3 (box-guard barrier, $\rho=1$).** Assume (A1)–(A6),
> $\theta=1$, $g\ge1$, $\rho=1$. Then
> $$
> \boxed{\;
> c\ \ge\
> \begin{cases}
> m^{2/3}\bigl(\tfrac{64(1+H)}{9}\bigr)^{1/3}, & r=2,\\[2pt]
> m^{2/3}\bigl(6(1+H)\bigr)^{1/3}, & r\ge3.
> \end{cases}\;}
> \tag{4.4}
> $$
> For $m=1$, $H=0$: $r=2$ gives $(64/9)^{1/3}=1.922999$ and $r\ge3$
> gives $6^{1/3}=1.817121$. **[elementary]** given the accounting.

*Proof.* For fixed $\kappa$, minimize $b+J$ subject to $(r-1)b\ge J$.

*Branch A (supply slack).* The unconstrained minimum in $b$ has
$b^*=\sqrt{2m(1+H)/(3\kappa)}$ and $J=m\kappa/3+b^*$, so
$c=\kappa m/3+2b^*$. Minimizing in $\kappa$ gives
$\kappa^3=6(1+H)/m$, at which $b^*=\kappa m/3$ and
$c=m^{2/3}(6(1+H))^{1/3}$. The supply slack condition is
$(r-1)b^*\ge J$, i.e. $(r-2)b^*\ge m\kappa/3$; at $b^*=\kappa m/3$ this is
$r-2\ge1$, i.e. $r\ge3$. So branch A is feasible exactly for $r\ge3$
(at $r=2$ it is infeasible).

*Branch B (supply tight, $r=2$).* $(r-1)b=J$ with $r=2$ gives $b=J$ and
$c=2J$. Then $J^2=m\kappa J/3+2m(1+H)/(3\kappa)$. Rescaling
$J=m^{2/3}J_1$, $\kappa=m^{-1/3}\kappa_1$ (valid: both sides scale as
$m^{4/3}$) reduces to $m=1$, whose minimum is $c=2J=(64(1+H)/9)^{1/3}$.
Restoring $m$ gives the first line. $\square$

So under the geometry-respecting guard the dimension gain is exact and
saturates immediately:

| $r$ | $m=1$ | $m=2$ | $m=3$ | $m=4$ |
|---:|---:|---:|---:|---:|
| 2 | 1.922999 | 3.052571 | 4.000000 | 4.845655 |
| $\ge3$ | **1.817121** | 2.884499 | 3.779763 | 4.578857 |

($H=0$.) Note $6^{1/3}/ (64/9)^{1/3}=(27/32)^{1/3}=0.944941$: the total
available dimension gain is a $5.5\%$ reduction of the terminal row, from
1.9230 to 1.8171, and it is exhausted at $r=3$.

---

## 5. Multiple pairs

There are three inequivalent meanings of "$m$ pairs", and they give
different answers.

### 5.1 Separate boxes (the r12–r15 chain semantics)

Each pair has its own terminal search and its own box. The ledger is a
maximum over rows, so the surviving coefficient is

$$
c\ \ge\ \max_{1\le i\le m} c_i,
\qquad
c_i\ \ge\ \left(\frac{128(1+H)\rho_i}{9r_i}\right)^{1/3}
\ \text{(free) or (4.4) (guarded).}
\tag{5.1}
$$

Adding pairs cannot lower a maximum. This is the rigorous no-go, and it
matches the paper's chain accounting: the r12–r15 proof uses
$bj>2\sqrt c/3$ with $j=c-b$ and concludes $c^{3/2}>8/3$; the inequality
is **linear** in the excess $j$, so any finite chain of fields pays the
same exchange rate and cannot beat $(64/9)^{1/3}$. **[source]**

### 5.2 Shared box, all $m$ pairs smooth

Now one point must be smooth on all $2m$ sides. Then (1.2)–(1.3) apply
and Proposition 1 gives the exact factor

$$
c\ \ge\ m^{2/3}\cdot c_1,
\tag{5.2}
$$

where $c_1$ is the one-pair constant. At $r=2$, $m=3$ this is exactly
$4$, and $m=6$ gives $6.349604$ (free) or $6.000000$ (guarded). Sharing a
box therefore *raises* the barrier by $m^{2/3}$; it is the worst of the
three semantics.

Why $m^{2/3}$ and not $m$? The loss per point is $mJ$, so both the cost
and the supply grow by $m$; the optimizer then moves $b$ and $\kappa$,
and the AM–GM converts the two factors of $m$ into $m^{2/3}$.

### 5.3 Shared box, any one pair smooth (OR semantics)

If a relation only needs *some* pair smooth, the per-point probability is
$\approx m e^{-J\Lambda}$, so the loss is $J\Lambda-\log m$. Since
$\log m=o(\Lambda)$ for $m=e^{o(\Lambda)}$, this is **not a leading-order
gain**: the factor $m$ cancels against the $m$ tests needed to detect
which pair is smooth. If $m=e^{\mu\Lambda}$, the discount $\mu$ is
exactly offset by the $e^{\mu\Lambda}$ bookkeeping of $m$ fields. So OR
semantics leaves the barrier unchanged. **[accounting; heuristic for the
independence of the $m$ tests]**

**Conclusion for pairs:** no lowering. Separate $\Rightarrow$ unchanged;
shared-and-all $\Rightarrow$ $m^{2/3}$ worse; any-one $\Rightarrow$
unchanged. This is consistent with the paper's observation that
Coppersmith-style multiple fields lower only the last step and the gain
does not survive once the old-row charges are kept.

---

## 6. Table of constants

All with $\rho=1$, $H=0$, one pair unless stated.

| quantity | exact | decimal |
|---|---|---:|
| 2D barrier (paper) | $(64/9)^{1/3}$ | 1.922999427 |
| 3D, free width (thin box) | $(128/27)^{1/3}=\tfrac43\sqrt[3]{2}$ | 1.679894733 |
| 4D, free width (thin box) | $(32/9)^{1/3}=2(4/9)^{1/3}$ | 1.526285657 |
| 6D, free width | $4/3$ | 1.333333333 |
| $r\ge3$, box guard $g\ge1$ | $6^{1/3}$ | 1.817120593 |
| $r\ge2$, multiplicative norm $\rho=r$ | $(128/9)^{1/3}$ | 2.422827457 |
| 2D, $m=2$ shared | $2^{2/3}(64/9)^{1/3}$ | 3.052571313 |
| 2D, $m=3$ shared | $4$ | 4.000000000 |
| 3D, $m=2$ shared, guarded | $24^{1/3}$ | 2.884499141 |
| 3D, $m=3$ shared, guarded | $54^{1/3}$ | 3.779763150 |
| 2D, $H=1$ | $(128/9)^{1/3}$ | 2.422827457 |
| 3D, $H=1$, guarded | $12^{1/3}$ | 2.289428485 |

The $H$-dependence is exactly $(1+H)^{1/3}$ in every entry, from the
coefficient factor $M^{1+2H}$.

---

## 7. Status ledger

| Step | Status | Where |
|---|---|---|
| 2D chain (0.3)–(0.4) | **[source]** | `paper-t3-310.tex`, Prop. 4 proof |
| $J$ decomposition (0.2) | **[heuristic]** (Dickman + linearization) | §0 |
| supply $(rg-\theta)b\ge J_m$ | **[accounting]** + **[heuristic]** (A3) | §1.2 |
| raw-draw cost $u\ge J$ | **[accounting]** (A4) | §1.2 |
| norm $M^{1+2H}B^{\beta g}$, $\beta$ independent of $r$ | **[accounting]** (A1); binary case **[source]** | §1.2 |
| existence of an $r$-variable $F$, $r\ge3$ | **open** (A6) | §1.2 |
| Prop. 1 (free width) | **[elementary]** given A1–A6 | §2 |
| Lemma 2 (exact count) | **[elementary]** | §4 |
| Prop. 3 ($g\ge1$) | **[elementary]** given A1–A6 | §4.1 |
| thin-box count $B^{rg-1}$ at $g<1$ | **false pointwise**, true on average | §4 |
| $m^{2/3}$ (shared, all smooth) | **[elementary]** given A1–A6 | §5.2 |
| OR semantics no gain | **[accounting]** + **[heuristic]** | §5.3 |
| chain no gain (5.1) | **[source]** | `paper-t3-310.tex` r12–r15 proof |

**Which assumption is essential.** Everything hinges on (A1). If the
algebraic norm grows like the *box dimension* rather than the *field
degree*, then $\rho$ grows with $r$ and the dimension gain disappears
(§3.1). The paper proves the norm only for the binary form; the
generalization to $r\ge3$ is not constructed. So the dimension result is
a statement about the cost model, not about a realized algorithm.

**Which step is the honest cap.** Lemma 2 is the reason the free-width
numbers are not a theorem: they assume a pointwise count that fails when
$S<\ell$. The guarded numbers (4.4) are the ones compatible with the
paper's own box schedule. If a future supply argument proves the
thin-box count for the actual request primes (e.g. a second-moment bound
over the prime/root), then $r=3,4$ would give $1.679895,1.526286$; that
is the precise open door.

---

## 8. What this does and does not say about the paper

1. **The barrier is an accounting infimum.** Proposition 4 says: in the
   terminal-step ledger, no budget below $(64/9)^{1/3}$ is feasible. It is
   not a lower bound for factoring. The dimension analysis reinforces
   this: the constant moves with the *modeled* norm growth.

2. **The terminal row is not the binding row of the paper.** The r44
   headline is $1.9431417$ (auxiliary ideal searches + rational entry),
   and the terminal-step floor is $1.923$. Lowering the terminal floor to
   $1.8171$ (guarded, $r\ge3$) or to $1.6799/1.5263$ (thin box) does not
   lower the headline, because `max` is controlled by the r44 rows. It only removes
   the terminal step as a *floor* for future designs that also lower those
   rows. This is the same conclusion as `research/paper-t3-hybrid-check.md`:
   a cheaper terminal row cannot undercut a maximum whose other rows are
   larger.

3. **To beat $1.923$ in the terminal step itself**, one needs one of:
   * a realized $r\ge3$ form with norm growth $\beta=d_f$ (then the
     guarded constant is $6^{1/3}$), or
   * a proof of the thin-box supply (then $(128/(9r))^{1/3}$), or
   * a cheaper relation source (the paper's own conclusion).
   Multiple pairs do not help under any of the three semantics above.

4. **A proof that 2D is optimal** requires the norm-growth hypothesis
   $\beta\ge\frac r2 d_f$ (3.3). Under the paper's $\beta=d_f$ that
   hypothesis is false for $r>2$. So the 2D barrier is optimal for the
   *2D ansatz*, not for the stated norm growth in higher dimension.

---

## 9. Reproduction

The constants and equality points were checked with the script below
(Python 3; no repository files touched).

```python
import math
c2 = (64/9)**(1/3)                 # 1.922999427076544
c6 = 6**(1/3)                      # 1.817120592832140
c3 = (128/27)**(1/3)               # 1.679894733193164
c4 = (32/9)**(1/3)                 # 1.526285656737776
# 2D equality point
k = 2/math.sqrt(c2); b = c2/2; J = k/3 + 2/(3*k*b)
assert abs(J-b) < 1e-12 and abs((2*1-1)*b-J) < 1e-12
# guarded r>=3 equality point: b=k/3, J=2k/3, k=6^(1/3)
k = c6; b = k/3; J = k/3 + 2/(3*k*b)
assert abs(J-2*b) < 1e-12 and abs((3*1-1)*b-J) < 1e-12
# free r=3 equality point
k = math.sqrt(6/c3); b = c3/2; g = 2/3; J = k*g/3 + 2/(3*k*b)
assert abs(J-b) < 1e-12 and abs((3*g-1)*b-J) < 1e-12
```

A direct numerical minimization of $c=b+J_m$ under (1.3), with
$g=\max(g_{\min},(1+J_m/b)/r)$, reproduces (2.1) for
$(r,\rho,H,m)=(2,1,0,1),(3,1,0,1),(3,1,1,1),(3,1,0,2),(2,1,0,3)$ and
(4.4) for $g_{\min}=1$, to $10^{-9}$.

---

### Files

* `paper-t3-310.tex` (read-only): Proposition 4, Section "Limits and
  barriers", r06/r12–r15 ledger.
* `research/paper-t3-hybrid-check.md`: why the terminal row does not
  undercut the r44 maximum.

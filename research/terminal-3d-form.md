# The explicit 3D terminal form: A1 fails for genuine field norms

This note tests the load-bearing assumption **(A1)** of
`research/terminal-dimension-barrier.md` by constructing the natural
three-coordinate terminal form.  The short answer is:

* A1 has two halves.  The **width half** is true: for a genuine
  three-variable field norm the algebraic form is homogeneous of degree
  $d_f$, so the $B$-exponent is still $\beta=d_f$ (not $r d_f$).  The
  **coefficient half** is false: the algebraic coefficient scale is
  $M^{(r-1)(1+2H)}$, and the rational one is $M^{r-1}$, not
  $M^{1+2H}$ and $M$.  The extra factor is $M^{r-1}$ in the
  *coefficient*, not an extra power of $B$ in the width.
* For the explicit form $\alpha=a-b\theta-c\theta^2$ the rational value
  is $|G|\asymp M^2B^g$ and the algebraic form is
  $|F|\asymp M^{2(1+2H)}B^{d_f g}$.  The smoothness loss is
  $$
  J=\frac{\kappa g}{3}+\frac{2(2+2H)}{3\kappa b},
  $$
  and the $r=3$ barrier is
  $$
  c\ge \left(\frac{256}{27}\right)^{1/3}=2.116535\ldots
  \quad\text{(thin box)},\qquad
  c\ge 12^{1/3}=2.289428\ldots
  \quad\text{(guarded }g\ge1\text{)}.
  $$
  Both exceed the 2D value $(64/9)^{1/3}=1.922999\ldots$.  An
  anisotropic third coordinate can at best tie the 2D value in the
  free-width accounting (and its guarded value is again $12^{1/3}$); it
  cannot lower it.  The extra dimension does not help; for the isotropic
  form it hurts.
* A **ternary homogeneous form** of degree $d_f$ with coefficient height
  $M^{1+2H}$ does satisfy A1.  An explicit construction is
  $F=F_0+2GR$ with $G$ linear and $F_0(r_0,s_0,q_0)=N$.  It gives exactly the
  note's numbers $1.679895$ (thin) and $1.817121$ (guarded).  But this
  form is not the norm form of a degree-$d_f$ field when $d_f>3$; it has
  no prime ideals, no child labels, and no square certification.  It is
  an **accounting object**, not a terminal NFS relation.  The actual
  field degree here is $d_f\sim\kappa D^{1/3}$, far larger than 3.
* A **rank-3 lattice** whose forms still factor through the binary pair
  $(a,b)$ is a 2D box in disguise.  At best it reproduces
  $(64/9)^{1/3}$; a genuinely injective 3D lift has effective width
  $g_s=3g/2$ and, with the 3D guard $g\ge1$, the worse value
  $9^{1/3}=2.080084\ldots$.

Thus, for genuine NFS norms, the dimension gain predicted by A1 is not
realized.  The terminal floor remains $1.923$ for the 2D form; the
$6^{1/3}=1.817121$ number is conditional on an A1 object that is not a
field norm.  The paper's headline $1.9431$ is unaffected.

Throughout, the labels are those of `terminal-dimension-barrier.md`:
**[source]**, **[elementary]**, **[accounting]**, **[heuristic]**, plus
**[structural]** for a semantic or algebraic obstruction that is not a
numerical theorem.

---

## 0. What A1 actually says

Use the barrier note's notation: $n=\log N$, $D=n/\log n$,
$\Lambda=n^{1/3}(\log n)^{2/3}$, $B=2^{e_B}$ with $\log B\sim b\Lambda$,
$d_f\sim\kappa D^{1/3}$, and $M=\lfloor N^{1/d_f}\rfloor$, so that
$\log M\sim\kappa^{-1}D^{1/3}\Lambda$.  Let $r$ be the box dimension,
$g$ the coordinate width in $B$-units, $\ell\asymp B$ the request prime,
and $H\ge0$ the Gaussian coefficient exponent.

For the 2D terminal step the two tested numbers are
$$
|G(a,b)|\asymp M^{1+o(1)},\qquad
|F(a,b)|/\ell\asymp M^{1+2H+o(1)}B^{d_fg}.
\tag{0.1}
$$
The smoothness loss is
$$
J=\frac{\kappa g}{3}+\frac{2+2H}{3\kappa b}.
\tag{0.2}
$$
The barrier proof uses only the two constraints
$$
\text{(supply)}\quad (rg-1)b\ge J,\qquad
\text{(cost)}\quad u\ge J,\qquad c=b+u.
\tag{0.3}
$$

A1 is the pair of assertions

* **(A1-width)** the $B$-exponent of the algebraic form is
  $\beta=d_f$, independent of $r$;
* **(A1-coefficient)** the coefficient factor is $M^{1+2H}$,
  independent of $r$.

The barrier depends on **both**.  The coefficient factor enters $J$
through the term $2(1+H)/(3\kappa b)$; the width enters through
$\kappa g/3$.  If the coefficient factor grows with $r$, the barrier
moves even though the width exponent is still $d_f$.

A genuine 3D terminal form must be a *relation source*, not merely a
form.  The data are:

1. a number field $K=\mathbb Q(\theta)$ of degree $d_f$;
2. a three-dimensional $\mathbb Q$-subspace of $K$, with a basis
   $\alpha_0,\alpha_1,\alpha_2$;
3. a rational root $m$ modulo $N$, with the evaluation map
   $\mathrm{ev}_m(\theta)=m$;
4. the algebraic number $\alpha=\sum a_i\alpha_i$, its rational image
   $G=\mathrm{ev}_m(\alpha)$, and its norm $N_{K/\mathbb Q}(\alpha)$
   (or the integer homogeneous form $\operatorname{Res}(f,P)$);
5. one congruence on the algebraic side, $F\equiv0\pmod\ell$ (or
   $G\equiv0\pmod\ell$ in a convention where the request is rational),
   defining the special-prime lattice.  In the NFS terminal step the
   request is a prime ideal, so the congruence is normally
   $F\equiv0\pmod\ell$; the rational value $G$ is then tested for
   smoothness and need not vanish modulo $\ell$.  If the request is
   rational, the roles of $G$ and $F$ swap; the division by $\ell$
   changes only the $o(1)$ term in the exponents, so none of the
   barriers below depends on this convention.

The natural choice, and the one NFS uses, is the power basis
$\alpha=a-b\theta-c\theta^2$ with
$$
G=a-bm-cm^2,\qquad
\alpha=a-b\theta-c\theta^2 .
\tag{0.4}
$$
The integer algebraic form is
$$
F(a,b,c)=\operatorname{Res}_T\bigl(f(T),\,a-bT-cT^2\bigr)
=f_d^2\prod_{i=1}^{d_f}\bigl(a-b\theta_i-c\theta_i^2\bigr),
\tag{0.5}
$$
where $f(T)=f_d\prod(T-\theta_i)$ is the field polynomial.

---

## 1. The coefficient-degree lemma

> **Lemma 1 (power-basis coefficient growth; [elementary] upper bound,
> [heuristic] lower bound).**
> Let $\alpha=\sum_{i=0}^{k}a_i\theta^i$ with
> $|a_i|\le V=B^g$, and let
> $F_k=\operatorname{Res}_T(f(T),\sum a_iT^i)$, a homogeneous form of
> degree $d_f$ in the $k+1$ variables.  Assume the field form has
> coefficient height $M^{1+2H}$ and $m\asymp M$.  Then, for a typical
> point with $a_k\ne0$,
> $$
> |G|\asymp M^kV,\qquad
> |F_k|\asymp M^{k(1+2H)}V^{d_f}.
> \tag{1.1}
> $$
> In particular the box dimension is $r=k+1$, the $B$-exponent of
> $F_k$ is $d_fg$, and the multiplier of the coefficient term in $J$ is
> $k=r-1$, not $1$.

*Proof.*  For the rational value, the top term is $a_km^k$, which
dominates the lower terms by powers of $M$; hence $|G|\asymp VM^k$.

For the algebraic form, write $P(T)=\sum a_iT^i$.  The resultant is
$\operatorname{Res}(f,P)=f_d^k\prod_iP(\theta_i)$.  The coefficient of
$a_k^{d_f}$ in $F_k$ is
$$
f_d^{d_f}\Bigl(\prod_i\theta_i\Bigr)^k=f_0^k .
\tag{1.2}
$$
Since the constant term $f_0$ of the KeyBreak field polynomial has size
$M^{1+2H}$ (the Gaussian term $2GR$ contributes $M\cdot M^{2H}$ at the
constant coefficient), the height of $F_k$ is at least
$M^{k(1+2H)}$.  Conversely,
each coefficient is a polynomial in the roots of total degree at most
$kd_f$, and the number of monomials is
$\binom{d_f+k}{k}=M^{o(1)}$, so the height is at most
$M^{k(1+2H)+o(1)}$.  Evaluating at $|a_i|\le V$ gives the upper bound
$|F_k|\le M^{k(1+2H)+o(1)}V^{d_f}$.  The lower bound is the usual
anti-concentration of the norm form on a positive-density set
(the Gaussian coefficient law of the paper makes the top monomial
dominant); this is the same **[heuristic]** input as the paper's norm
height.  $\square$

**Check $k=1$:** (1.1) is
$|G|\asymp MV$, $|F|\asymp M^{1+2H}V^{d_f}$, which is the paper's 2D
form, and the multiplier of the coefficient term in $J$ is $1$.  So
Lemma 1 is a strict generalization of the 2D norm growth.

**What Lemma 1 does *not* say.**  It does not say the $B$-exponent
grows like $r d_f$; the width exponent is always $d_f$.  The failure is
entirely in the coefficient: each extra power of $\theta$ multiplies the
form height by $M^{1+2H}$ and the rational value by $M$.  The box side
$V=B^g$ is much smaller than $M$ in the terminal regime
($\log V=g\log B=O(\Lambda)$ while
$\log M\sim\kappa^{-1}D^{1/3}\Lambda$ with $D^{1/3}\to\infty$), so the
extra $M$ cannot be absorbed by shrinking the box.

**A basis-independent reading (heuristic).**  For the power basis the
norm form's Mahler measure is
$\prod_i\max(1,|\theta_i|)^2=M(f)^2\asymp M^{2(1+2H)}$ for $k=2$, and
the height of a homogeneous form is at least its Mahler measure divided
by the number of monomials.  A change of basis changes the Mahler
measure (it is the product of the max norms of the new basis vectors at
the embeddings), so this does not by itself prove a basis-independent
lower bound.  The covolume of the three-dimensional coefficient lattice
is basis-independent, and the power basis has covolume $\asymp M^2$; a
basis that lowered the max-norm product below $M^{2-o(1)}$ would need a
very special short basis.  We do not claim such a basis is impossible;
the explicit power-basis computation is what the note proves.  The
status is **[structural/heuristic]**.

A concrete check of the obstruction: replacing $\theta^2$ by
$\theta^2-t$ with an integer $t$ can reduce the largest-root factor
only if $|t|\asymp M^2$; but then the $d_f-1$ small roots each
contribute $|t|\asymp M^2$ instead of $1$, so the Mahler product rises
from $M^2$ to $M^{2d_f-1}$.  Small $t$ leaves the largest-root factor
at $M^2$.  The power basis is the balanced choice.

---

## 2. The explicit quadratic form

Take
$$
\alpha=a-b\theta-c\theta^2,\qquad
G=a-bm-cm^2,\qquad
F=\operatorname{Res}_T(f(T),a-bT-cT^2).
\tag{2.1}
$$
This is the natural 3D form: three coefficients, one rational value, one
algebraic norm, and the same root $m$ on both sides.

### 2.1 Lattice and supply

The descent request is a prime ideal of norm $\ell$.  If $r_\ell$ is the
root of $f$ modulo $\ell$ that defines it, the point must satisfy
$$
F(a,b,c)=\operatorname{Res}_T(f(T),a-bT-cT^2)\equiv0\pmod\ell,
\quad\text{i.e.}\quad
a-br_\ell-cr_\ell^2\equiv0\pmod\ell .
\tag{2.2}
$$
This is **one linear congruence** in $(a,b,c)\in\mathbb Z^3$ with
coefficient vector $(1,-r_\ell,-r_\ell^2)\bmod\ell$.  The first
coefficient is $1$, so the vector is nonzero modulo every prime $\ell$.
Therefore the special-prime lattice
$$
L_\ell=\{(a,b,c)\in\mathbb Z^3:\ a-br_\ell-cr_\ell^2\equiv0\pmod\ell\}
\tag{2.3}
$$
has determinant $\ell\asymp B$.  In a box
$|a|,|b|,|c|\le B^g$ the lattice has
$$
\#(L_\ell\cap[-B^g,B^g]^3)
=\frac{B^{3g}}{\ell}+O(B^{2g})
=B^{3g-1+o(1)}
\tag{2.4}
$$
points (Lemma 2 of the barrier note, with $r=3$, $\theta=1$).  The
rational value $G=a-bm-cm^2$ is *not* required to vanish modulo $\ell$;
it is tested for smoothness as in (0.1).  The
pointwise count is justified when $B^g\gg\ell$, i.e. $g>1$; at $g=1$
it is borderline; for $g<1$ it can fail pointwise.  The primitive
condition $\gcd(a,b,c)=1$ removes only a constant fraction
($1/\zeta(3)$), so it does not change the exponent.

### 2.2 Sizes

By Lemma 1 with $k=2$, $V=B^g$:
$$
|G|\asymp M^2B^g,\qquad
|F|\asymp M^{2(1+2H)}B^{d_fg}.
\tag{2.5}
$$
The form $F$ has degree $d_f$ in the three variables and coefficient
height $M^{2(1+2H)}$.  The extra $M^2$ is visible directly: the
coefficient of $c^{d_f}$ in $F$ is $f_0^2$, of size $M^{2(1+2H)}$, and
the rational value's top term is $cm^2$, of size $M^2B^g$.

### 2.3 Smoothness probability

For a number $X$, the $B$-smoothness probability is $\rho(u)$ with
$u=\log X/\log B$ and $-\log\rho(u)\sim u\log u$.  The two exponents are
$$
u_G=\frac{2D^{1/3}}{\kappa b}+g+o(1),\qquad
u_F=\frac{2(1+2H)D^{1/3}}{\kappa b}+d_fg+o(1).
\tag{2.6}
$$
(The division by $\ell$ changes $u_F$ by
$\log\ell/\log B=1+o(1)$, which is absorbed in the $o(1)$.)
Both are $\Theta(D^{1/3})$, and $D^{1/3}\log D\sim\Lambda$, so the
losses linearize and add:
$$
J=\frac{\kappa g}{3}+\frac{2(2+2H)}{3\kappa b}.
\tag{2.7}
$$
This is (0.2) with the coefficient term multiplied by $k=2$.  The
rational width $g$ is lower order and is absorbed in $o(1)$.
**[heuristic]** (Dickman with uniformity; same status as the paper).

### 2.4 Barrier

Take $H=0$ for the numerical constants in this subsection; the
$H$-dependence is in §5.  The constraints are
$$
\text{(supply)}\quad (3g-1)b\ge J,\qquad
\text{(cost)}\quad u\ge J,\qquad c=b+u.
\tag{2.8}
$$
Substituting $g=(1+J/b)/3$ at the optimum and repeating the AM–GM chain
of Proposition 1 in the barrier note gives the free-width bound
$$
c\ \ge\ \left(\frac{128\cdot 2}{9\cdot 3}\right)^{1/3}
=\left(\frac{256}{27}\right)^{1/3}
=2.116534735957599\ldots .
\tag{2.9}
$$
The equality point is
$$
g=\frac23,\qquad b=u=\frac c2,\qquad
\kappa^2=\frac{2\cdot3\cdot2}{c}
=\frac{12}{c},
\tag{2.10}
$$
i.e. $c=(256/27)^{1/3}$, $\kappa=2.3811015779\ldots$,
$b=1.0582673680\ldots$, $J=b$.

For $g\ge1$, set $g=1$.  Then (2.7) is
$J=\kappa/3+4/(3\kappa b)$, and the supply is $2b\ge J$.  The unconstrained
minimum of $b+J$ has
$$
b=\left(\frac49\right)^{1/3},\qquad
\kappa=12^{1/3},\qquad
J=2b,
\tag{2.11}
$$
so the supply is exactly tight and
$$
c=3b=12^{1/3}=2.289428485106664\ldots .
\tag{2.12}
$$
This is the honest guarded value; the thin value (2.9) is not
pointwise justified because $g=2/3<1$.

### 2.5 A1 verdict for the quadratic form

The $B$-exponent is $d_f$: A1-width holds.  The algebraic coefficient
factor is $M^{2(1+2H)}$ (not $M^{1+2H}$) and the rational factor is
$M^2$ (not $M$): A1-coefficient fails.  The corrected norm growth is
$$
|F|\asymp M^{(r-1)(1+2H)}B^{d_fg},\qquad
|G|\asymp M^{r-1}B^g
\tag{2.13}
$$
for $r=3$.  The isotropic barrier is $2.116535$ (thin) or $2.289428$
(guarded); the anisotropic thin-$c$ variant of §2.6 ties the 2D value
$1.922999$ at best.  No choice beats 2D.  So the explicit quadratic
form is strictly **worse** than 2D in the guarded accounting, and can
only tie it in a thin-box accounting.

### 2.6 Anisotropic third coordinate

One might try a different $c$-width $|c|\le B^{g_c}$, hoping to keep
the rational value linear.  This fails because $M\gg B^g$.  With
$c\ne0$,
$$
|G|\asymp \max(B^gM,\,B^{g_c}M^2)=B^{g_c}M^2
\tag{2.14}
$$
since $B^{g_c}M^2\gg B^gM$ is equivalent to $B^{g_c-g}\gg M^{-1}$,
which holds for every $g_c\ge0$ because $M\gg B^g\ge B^{g-g_c}$.  The
algebraic form is
$$
|F|\asymp B^{g_c}M^2\cdot B^{g(d_f-1)}
\tag{2.15}
$$
(the largest root contributes $c\theta_{\max}^2$; the other $d_f-1$
roots contribute $B^g$ each).  Compared with the 2D norm
$MB^{d_fg}$, this is larger by
$$
\frac{|F|}{MB^{d_fg}}\asymp \frac{M}{B^{g-g_c}}\ \gg\ 1 .
\tag{2.16}
$$
The supply gains only $B^{g_c}$, so the extra norm factor $M/B^{g-g_c}$
is not compensated at leading order.  For $g\ge1$ the optimizer sets
$g_c=g$ (maximum supply at the same leading $J$), giving the isotropic
barrier (2.9), $2.289428$.  If one ignores the guard and takes the
shortest $c$-range that still contains a complete residue system modulo
$\ell$, $g_c=1$, the best free width is $g=1/2$, where the supply is
$2gb=b$ and the barrier is exactly the 2D
$(64/9)^{1/3}=1.922999$; it is not a gain.  There is no intermediate
regime in the value: the integer $c$ is either $0$ or at least $1$, and
the $cm^2$ term already dominates $a-bm$ at $c=1$ since
$M\gg B^{g-g_c}$ in the terminal scale.  **[elementary]**

---

## 3. The ternary homogeneous form: A1 holds, but it is not a norm

There is an explicit three-variable form that does satisfy A1.  It is
useful to write it down, because it isolates the real obstruction.

### 3.1 Construction

Choose integers $q_0,r_0,s_0\in(M/2,M]$ with
$\gcd(q_0,r_0,s_0)=1$ and $q_0$ odd, and set
$$
G(X,Y,Z)=q_0X-r_0Y-s_0Z .
\tag{3.1}
$$
Then $G(r_0,s_0,q_0)=0$.  Choose a homogeneous degree-$d_f$ form $F_0$ with
$$
F_0(r_0,s_0,q_0)=N,\qquad \|F_0\|_\infty=O(M),
\tag{3.2}
$$
the three-variable analogue of the paper's 2D interpolation.  The
existence of such an $F_0$ with height $O(M)$ is the 3D part of A6; it
is not proved here, and the barrier numbers below are conditional on
it.  Draw a homogeneous degree-$(d_f-1)$ form $R$ with Gaussian
coefficients of height $\sigma=M^{2H}$, and put
$$
F=F_0+2GR .
\tag{3.3}
$$
Since $G(r_0,s_0,q_0)=0$,
$$
F(r_0,s_0,q_0)=F_0(r_0,s_0,q_0)=N,
\tag{3.4}
$$
so $F$ and $G$ vanish at the common point $[r_0:s_0:q_0]$ modulo $N$.
The coefficient height of $F$ is
$\|F\|_\infty=O(M^{1+2H})$.

### 3.2 Lattice and sizes

The descent congruence is $F(a,b,c)\equiv0\pmod\ell$.  If $F$ has a
linear factor modulo $\ell$—the favourable case in which a degree-one
request can be defined—the congruence is one linear equation in
$\mathbb Z^3$ and the box contains $B^{3g-1+o(1)}$ points.  A generic
ternary form is absolutely irreducible, so this linear case is an extra
existence assumption, not implied by $F(r_0,s_0,q_0)=N$; without it the
congruence is a degree-$d_f$ surface, whose density modulo $\ell$ is
still $1/\ell$ but which has no degree-one prime ideal.  The accounting
below assumes the favourable linear case.  The two values are
$$
|G(a,b,c)|\asymp MB^g=M^{1+o(1)},\qquad
|F(a,b,c)|\asymp M^{1+2H}B^{d_fg}.
\tag{3.5}
$$
(The tested algebraic value is $F/\ell$; the division is absorbed in
the $o(1)$.)  This satisfies the **A1 size statement** with $\beta=d_f$ and
coefficient $M^{1+2H}$.
The smoothness loss is the paper's (0.2),
$$
J=\frac{\kappa g}{3}+\frac{2+2H}{3\kappa b},
\tag{3.6}
$$
and the barrier calculation of the dimension note applies verbatim:
$$
c\ge\left(\frac{128}{27}\right)^{1/3}=1.679894733\ldots
\quad\text{(thin)},\qquad
c\ge6^{1/3}=1.817120593\ldots
\quad\text{(guarded)}.
\tag{3.7}
$$
So the note's $r=3$ numbers are correct **for this object**.

### 3.3 Why it is not a terminal NFS form

The form $F$ is a ternary homogeneous form of degree $d_f$.  It is not,
for $d_f>3$, the norm form of a degree-$d_f$ field extension of
$\mathbb Q$.  The norm form of an element in a $k$-dimensional
coefficient space is a degree-$d_f$ form in $k$ variables; a ternary
form corresponds to a 3-dimensional coefficient space, i.e. $k=2$ (a
*quadratic* element), and that is the case of §2 with coefficient
height $M^{2(1+2H)}$, not $M^{1+2H}$.  For $d_f=3$, a general ternary
cubic is still not a norm form (the norm forms form a proper
subvariety); the norm form of a cubic field is the $k=2$ case.  The actual field degree in
the paper is $d_f\sim\kappa D^{1/3}$, which is large, so the ternary
form is definitely not a norm form.

Consequences for the algorithm:

* There is no number field $K$, so there are no prime ideals, no child
  labels, and no descent recursion.
* A generic ternary form is absolutely irreducible, so
  $F\equiv0\pmod\ell$ is a plane curve, not a union of linear factors.
  There is no degree-one prime ideal of norm $\ell$; the supply count
  $B^{3g-1}$ is only the density of the curve modulo $\ell$, not a
  lattice determinant.  The accounting of §3.2 already assumes the
  non-generic linear case; the actual $F=F_0+2GR$ is generic, so even
  that favourable case is not guaranteed.
* The square step needs a product of algebraic values to be a square in
  $K$ (with ideal and character tests).  A product of ternary form
  values is not a norm-square in any fixed field; the factorization of
  $F(a,b,c)$ has no ideal interpretation.
* The rational side $G$ and the algebraic side $F$ are not linked by a
  ring homomorphism; they merely share a common zero modulo $N$.  The
  relation identity $1=(G/\ell)\cdot(\ell/G)$ has no algebraic
  cofactor that can be certified.

Thus (3.3) satisfies the literal **A1** size statement and the literal
**A6** existence statement, but fails the semantic requirement that $F$
be a norm form with prime ideals and a square step.  The
$1.679895/1.817121$ numbers are accounting values for a non-realizable
relation source.  They do not lower the terminal floor of a real NFS
descent.

**Could a rank-3 algebra supply the missing structure?**  A
finite-dimensional commutative $\mathbb Q$-algebra of dimension 3 has a
norm form of degree at most 3, so it cannot give a degree-$d_f$ norm for
$d_f>3$.  A degree-$d_f$ algebra needs dimension at least $d_f$; its
norm form has at least $d_f$ variables, and evaluating it on a 3D box
would set most coefficients to zero or to functions of three variables,
which returns to the power-basis/quadratic case.  So the ternary form
is not rescued by passing to a larger algebra.  **[structural]**

---

## 4. The rank-3 lattice with binary forms

A different reading of "3D box" keeps the binary forms $G(a,b)$,
$F(a,b)$ and lets the third coordinate parametrize a 3D lattice of
pairs.  This is the "rank-3 lattice" candidate.

### 4.1 The reduction to a 2D projection

Suppose the forms depend only on a linear projection
$\pi(a,b,c)=(a',b')\in\mathbb Z^2$.  The relevant values are
$$
|G|\asymp M S,\qquad |F|\asymp M^{1+2H}S^{d_f},
\tag{4.1}
$$
where $S=\max(|a'|,|b'|)$ is the side of the projected 2D box.  The
descent congruence is on the binary algebraic form
$F(a',b')\equiv0\pmod\ell$, so the projected pairs satisfy a 2D
special-prime congruence of determinant $\ell$.  The number of
*distinct* pairs $(G,F)$ in the 3D box is therefore at most
$S^2/\ell$ (times a constant).  Coordinates of the 3D box that do not
change $(G,F)$ are multiplicity, not supply: they repeat the same
relation.

Therefore the problem is exactly the 2D terminal problem with effective
width
$$
g_s=\frac{\log S}{\log B}.
\tag{4.2}
$$
The 2D barrier is minimized at $g_s=1$ and increases for $g_s>1$; see
(4.4) below.  So the best a rank-3 lattice can do is the 2D value.

### 4.2 Two cases

**(a) Degenerate cover.**  If the 3D box maps onto a 2D box of side
$S=B^g$ (each pair has many preimages), then $g_s=g$ and the barrier is
the 2D barrier.  With the 2D guard $g\ge1$,
$$
c\ge(64/9)^{1/3}=1.922999\ldots .
\tag{4.3}
$$
This is the 2D value, not a gain.

**(b) Genuinely injective lift.**  If the map is injective on the
$B^{3g}$ triples, the projected box must have area $\asymp B^{3g}$, so
its side is $S\asymp B^{3g/2}$ and $g_s=3g/2$.  The 3D guard $B^g\gg\ell$
gives $g>1$, hence $g_s>1.5$.  For fixed $g_s$, the supply-tight 2D
barrier is
$$
c(g_s)=\left(\frac{64g_s^4}{9(2g_s-1)^2}\right)^{1/3}.
\tag{4.4}
$$
Indeed, at the supply-tight point $J=(2g_s-1)b$ and $c=2g_s b$;
minimizing $J=\kappa g_s/3+2/(3\kappa b)$ over $\kappa$ gives
$b^3=8g_s/(9(2g_s-1)^2)$, hence (4.4).
It is minimized at $g_s=1$ and increases for $g_s>1$; as
$g_s\to1.5^+$,
$$
c(1.5)=9^{1/3}=2.080083823\ldots .
\tag{4.5}
$$
So the injective 3D lift is worse than 2D as well.

### 4.3 Verdict

A rank-3 lattice with binary forms either degenerates to 2D
($1.922999$) or, if genuinely injective, pays $2.080084$.  It never
goes below $(64/9)^{1/3}$.  The "extra dimension" is either wasted
multiplicity or an effective width increase.

---

## 5. The corrected general-$r$ barrier

Combining Lemma 1 with the accounting of the barrier note gives the
following.

> **Proposition 2 (genuine field-norm barrier).**
> Let the terminal form be the power-basis norm of a degree-$k$ element,
> so $r=k+1$ and the norm growth is (1.1).  Then
> $$
> J_k=\frac{\kappa g}{3}+\frac{k(2+2H)}{3\kappa b},
> \tag{5.1}
> $$
> and every feasible budget satisfies
> $$
> c\ \ge\ \left(\frac{128\,k\,(1+H)}{9r}\right)^{1/3}
> \quad\text{(free width)},
> \tag{5.2}
> $$
> and, for $g\ge1$,
> $$
> c\ \ge\
> \begin{cases}
> \left(\dfrac{64(1+H)}{9}\right)^{1/3}, & k=1\ (r=2),\\[6pt]
> \bigl(6k(1+H)\bigr)^{1/3}, & k\ge2\ (r\ge3).
> \end{cases}
> \tag{5.3}
> $$
> **[elementary]** given the accounting, with the same Dickman
> **[heuristic]** as the paper.

*Proof.*  Substitute (5.1) into (0.3) and repeat the AM–GM chain of
Proposition 1 of the barrier note.  The free-width equality point is
$g=2/r$, $b=u=c/2$, $\kappa^2=2rk(1+H)/c$.  For $g\ge1$, set $g=1$;
branch A ($k\ge2$) has $b=(k(2+2H)/9)^{1/3}$, $\kappa=(6k(1+H))^{1/3}$,
$J=2b$, and supply $(r-1)b=kb\ge2b$; branch B ($k=1$) gives the 2D
constant.  $\square$

Anisotropic widths do not produce a value below the isotropic barrier
for the same $k$.  If the top coefficient $a_k$ has width
$B^{g_k}\le B^g$, the rational value still carries $M^k$ (the $a_km^k$
term dominates for $a_k\ne0$), and the algebraic coefficient still
carries $M^{k(1+2H)}$; only the width term changes, by $O(1)$ in the
$D^{1/3}$ exponent, which is lower order.  The §2.6 analysis is the
$k=2$ case: the best anisotropic choice ties the 2D value and does not
beat it.  Since the isotropic barrier increases with $k$, the minimum is
still at $k=1$.

For $H=0$ the numbers are:

| $r$ | $k=r-1$ | free $(128k/(9r))^{1/3}$ | guarded |
|---:|---:|---:|---:|
| 2 | 1 | **1.922999427** | **1.922999427** |
| 3 | 2 | 2.116534736 | **2.289428485** |
| 4 | 3 | 2.201284833 | 2.620741394 |
| 5 | 4 | 2.249153774 | 2.884499141 |
| 6 | 5 | 2.279967929 | 3.107232506 |
| 7 | 6 | 2.301478331 | 3.301927249 |
| $\infty$ | — | 2.422827457 | — |

The free column increases monotonically to
$(128/9)^{1/3}=2.422827457$, the "multiplicative norm" value of the
barrier note.  The guarded column increases without bound.  The
minimum over $k\ge1$ is at $k=1$, i.e. $r=2$.  So **2D is optimal among
genuine power-basis field norms**.

The barrier note's threshold criterion (3.3),
$\beta\ge(r/2)d_f$, is not the right invariant here.  The genuine
field norm has $\beta=d_f$, which is below the threshold for $r>2$, yet
the barrier does *not* fall, because the coefficient multiplier $k=r-1$
raises $J$.  The note's free-width formula (2.1) with $\rho=1$ assumed
the coefficient multiplier stayed at $1$; that assumption is exactly what
fails.

---

## 6. What this does to the dimension-barrier note

1. **The width exponent survives; the coefficient factor does not.**
   For the explicit quadratic form the algebraic form is homogeneous of
   degree $d_f$, so the $B$-exponent is $d_fg$, not $r d_fg$.  The
   failure of A1 is the extra power of $M$ in both coefficient factors:
   $M^{r-1}$ rational and $M^{(r-1)(1+2H)}$ algebraic.  The
   barrier note's phrase "$\beta$ independent of $r$" is true for the
   width and false for the coefficient; the two are bundled in A1.

2. **The $6^{1/3}=1.817121$ number is conditional on a non-norm
   object.**  It is correct for the ternary form of §3, which satisfies
   A1 but has no field, no ideals, and no square step.  For the genuine
   3D field norm the guarded value is $12^{1/3}=2.289428$, which is
   *above* the 2D $1.923$.  The dimension gain is not merely capped:
   for the natural 3D field norm it is reversed, and for the rank-3
   lattice it is at most zero.

3. **The thin-box $1.679895$ number does not help either.**  Even
   without the box guard, the isotropic quadratic form gives
   $2.116535>1.923$, and the best anisotropic thin-box variant only ties
   $1.923$.  The thin-box question is therefore irrelevant to the 3D
   field-norm route; it only matters for the non-norm ternary form.

4. **The rank-3 lattice does not lower the floor.**  It is either 2D in
   disguise ($1.923$) or an injective lift with $g_s\ge1.5$
   ($2.080$).  It cannot reach $1.817$ or $1.680$.

5. **The paper's headline is untouched.**  The terminal row is not the
   binding row of the r44 ledger (see
   `research/paper-t3-hybrid-check.md` and
   `research/r44-box-geometry.md`).  The 2D terminal floor $1.923$
   remains below the r44 maximum $1.9431416\ldots$, so the headline does
   not move.  What changes is the *interpretation* of the dimension
   note: the $r\ge3$ gain is an artifact of A1, not a realizable NFS
   improvement.

6. **What would be needed for a genuine 3D gain.**  One of:
   * a three-dimensional coefficient space whose norm form has
     coefficient height $M^{1+2H}$ (A1) **and** a field structure
     (prime ideals, square certification).  Lemma 1 proves the power
     basis cannot do this; whether some other basis can is open (the
     Mahler/covolume discussion in §1 suggests not, but does not prove
     it), and no such construction is known here;
   * a proof that the ternary form of §3 can be used as a relation
     source despite not being a norm (e.g. a square-certification
     theorem for plane curves), which is a different algorithm;
   * a cheaper relation source altogether, which is the paper's own
     conclusion.

---

## 7. Status ledger

| Step | Status | Where |
|---|---|---|
| 2D norm growth and $J$ | **[source]** + **[heuristic]** | barrier note §0, paper Prop. 4 |
| Lemma 1, power-basis coefficient growth | **[elementary]** upper, **[heuristic]** lower | §1 |
| Quadratic form $G=a-bm-cm^2$, $F=\operatorname{Res}$ | **[elementary]** | §2 |
| Lattice determinant $\ell$, supply $B^{3g-1}$ | **[elementary]** (Lemma 2) | §2.1 |
| Quadratic $J=\kappa g/3+2(2+2H)/(3\kappa b)$ | **[heuristic]** (Dickman) | §2.3 |
| Quadratic barrier $2.116535$ / $2.289428$ | **[elementary]** given accounting | §2.4 |
| Anisotropic $c$ cannot help | **[elementary]** | §2.6 |
| Ternary form satisfies A1 | **[accounting]** / construction | §3.1 |
| Ternary form is not a field norm (fails semantic A6); nonlinear congruence | **[structural]** | §3.3 |
| Ternary barrier $1.679895$ / $1.817121$ | **[elementary]** given A1 | §3.2 |
| Rank-3 lattice reduces to 2D or $2.080$ | **[elementary]** given projection count | §4 |
| General-$r$ barrier (5.2)–(5.3) | **[elementary]** given accounting | §5 |
| 2D optimal among power-basis norms | **[elementary]** from (5.2)–(5.3) | §5 |
| Power-basis Mahler factor $M^{2(1+2H)}$ | **[elementary]** | §1 |
| Basis independence of the $M^2$ factor | **[structural/heuristic]**, open | §1 |
| A 3D norm form satisfying A1 (coefficient multiplier 1) | **open**; power basis fails | §1, §6.6 |

**Which assumption is essential now.**  In the barrier note everything
hinged on A1.  The present analysis shows that A1 is *not* a harmless
generalization of the 2D norm: the width half is true, but the
coefficient half is false for the natural 3D field norm.  The
load-bearing statement for the dimension gain is therefore not
"$\beta=d_f$" but "coefficient multiplier $=1$"; in the power-basis
family that statement is equivalent to $r=2$.

---

## 8. Reproduction

The constants and equality points:

```python
import math

c2   = (64/9)**(1/3)              # 1.9229994270765445
q3f  = (256/27)**(1/3)            # 2.116534735957599  quadratic, free
q3g  = 12**(1/3)                  # 2.289428485106664  quadratic, guarded
a1f  = (128/27)**(1/3)            # 1.6798947331931642 ternary, free
a1g  = 6**(1/3)                   # 1.8171205928321397 ternary, guarded
rk   = 9**(1/3)                   # 2.080083823051904  injective rank-3
lim  = (128/9)**(1/3)             # 2.4228274571095194 multiplicative limit

# quadratic, free width: g=2/3, b=u=c/2, kappa^2=12/c
c = q3f
kappa = math.sqrt(12/c)
b = c/2
g = 2/3
J = kappa*g/3 + 2*2/(3*kappa*b)
assert abs(J-b) < 1e-12
assert abs((3*g-1)*b - J) < 1e-12

# quadratic, guarded g=1: b=(4/9)^(1/3), kappa=12^(1/3), J=2b
c = q3g
kappa = c
b = (4/9)**(1/3)
J = kappa/3 + 4/(3*kappa*b)
assert abs(J-2*b) < 1e-12
assert abs(2*b-J) < 1e-12

# general-r table
for r in range(2, 9):
    k = r-1
    free = (128*k/(9*r))**(1/3)
    guard = c2 if r == 2 else (6*k)**(1/3)
    print(r, k, free, guard)

# 2D equality point
c = c2
kappa = 2/math.sqrt(c)
b = c/2
J = kappa/3 + 2/(3*kappa*b)
assert abs(J-b) < 1e-12
assert abs(b-J) < 1e-12
```

A direct numerical minimization of $c=b+J$ under (2.8) reproduces
$2.116535$ for $g$ free and $2.289428$ for $g=1$ to grid accuracy; the
equality points (2.10) and (2.11) are exact.

---

### Files

* `research/terminal-dimension-barrier.md` (read-only): A1, the
  free-width and guarded barriers, the $6^{1/3}$ number.
* `research/paper-t3-hybrid-check.md`, `research/r44-box-geometry.md`:
  why the terminal row does not move the r44 headline.
* `/tmp/opencode/paper-t3-310.tex` (read-only): Proposition 4 and the
  terminal-step proof.

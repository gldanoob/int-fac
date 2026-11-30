# A1 under attack: the norm exponent of an $r$-dimensional terminal box

This note attacks the load-bearing assumption (A1) of
`research/terminal-dimension-barrier.md`:

> **(A1)** In an $r$-dimensional terminal box the algebraic norm is
> $|F|\asymp M^{1+2H}B^{\beta g}$ with $\beta=\kappa_\beta D^{1/3}$
> tied to the field degree and independent of $r$.

**Direct answers.**

1. *Is A1 false?* As a full statement, yes for typical $N$ at $r\ge3$ in
   the canonical NFS-compatible family. The $\beta$-part is true; the
   $M^{1+2H}$ part is false.
2. *Concrete family with a growing norm exponent.* The coefficient box of
   a degree-$(r-1)$ mark. For $f=X^d-A$ and a generic degree-$k$ mark,
   $\operatorname{Res}(f,P)\asymp M^{k(1+2H)}B^{dg}$; the numeric witness
   in §3 shows $M^2V^3$ where A1 predicts $MV^3$.
3. *Can $\beta$ be kept independent of $r$?* Yes. In the canonical family
   $\beta=d_f$ for every $r$. We could not prove the suggested no-go; the
   load-bearing failure is the $M$-exponent, not $\beta$.
4. *Corrected $r=3$ constants.* Free width
   $(256/27)^{1/3}=2.116535$; box guard $12^{1/3}=2.289428$. The claimed
   $1.679895/1.817121$ are $2^{-1/3}$ times these and are unattainable by
   the natural (power-basis) three-variable norm; the unit-congruent-to-1
   loophole of §4.3 is the only escape we could not exclude.
5. *Strongest justified form and missing theorem.* A1 at $r=2$; for
   $r\ge3$ the canonical norm is $M^{(r-1)(1+2H)}B^{d_f g}$ with the
   rational value $M^{r-1}$. The exact missing existence statement is the
   small-height norm form with rational height $M$ and the $\ell$-rank
   condition, stated in §6.2.

The detailed conclusion is mixed, and it is not the conclusion the 1.817
route needs.

* **The $\beta$-part survives every attack we could mount.** In the
  canonical NFS-compatible family the $B$-exponent is exactly
  $\beta=d_f$, independent of $r$. The attempted disproof of
  "$r\ge3$ forces $\beta$ to grow" fails.
* **The full A1 fails for typical $N$ at $r\ge3$ in the canonical
  NFS-compatible family.** The part that grows is not $\beta$ but the
  *coefficient/norm height*, i.e. the $M^{1+2H}$ prefactor. For the
  natural degree-$(r-1)$ terminal mark the resultant is
  $$
  |\operatorname{Res}(f,P)|\asymp M^{(r-1)(1+2H)}B^{d_f g},
  $$
  not $M^{1+2H}B^{d_f g}$. The smoothness product that controls the
  barrier is $(r-1)$ times the 2D product.
* **Corrected $r=3$ constants.** With $H=0$:
  $$
  \text{free width } \left(\frac{256}{27}\right)^{1/3}=2.1165347\ldots,
  \qquad
  \text{box guard } 12^{1/3}=2.2894285\ldots .
  $$
  The claimed values $1.6798947$ and $1.8171206$ are exactly
  $2^{-1/3}$ times these; they are the values one obtains by dropping one
  factor of $M$ on the algebraic side *and* one on the rational side,
  i.e. by replacing the actual $M^2\cdot M^2$ by $M\cdot M$.
* **The corrected free values are the standard higher-dimensional NFS
  values already recorded in this repository.** `sub-190-survey.md` §4.3
  gives $t=3$: $(128(t-1)/(9t))^{1/3}=2.1165$ and $t\to\infty$:
  $(128/9)^{1/3}=2.423$, and states that $t=2$ is optimal. The 1.817
  route contradicts that standard calculation because it assumes A1.
* **The natural three-variable norm does not attain the claimed values.**
  The closest special family is a density-zero set of inputs whose NFS
  polynomial has a very small constant term (so that $\alpha$ is a
  small-norm element). There the *algebraic* resultant loses one factor of
  $M$, but the *rational* value still contributes $M^2$; the best constants
  are $1.922999$ (free) and $9^{1/3}=2.080084$ (guarded), not
  $1.679895/1.817121$. The claimed values would need both the algebraic and
  the rational $M$-exponents to be one; the only mechanism we could not
  exclude is a unit congruent to $1$ modulo the prime ideal, and its
  regulator is too large for a generic field (§4.3).

The exact missing existence theorem is stated in §6: a small-height norm
form with an $\ell$-congruence for every $N$. The power basis has height
$M^{r-1}$; the only conceivable escape is a supply of unusually small
independent field elements (units or near-units), and no such construction
is known. For generic NFS fields the successive-minimum heuristic gives a
height at least of order $M^{d_f-1}$, far above $M^{1+2H}$.

A concurrent note, `research/terminal-3d-form.md`, constructs the explicit
quadratic form $\alpha=a-b\theta-c\theta^2$ and reaches the same $r=3$
numbers; the present note generalizes the calculation to arbitrary $r$,
derives the resultant/lattice bound, isolates the rational-value
obstruction that defeats the small-$a_0$ exception, and states the missing
existence theorem. `research/terminal-4d-5d.md` and
`research/terminal-3d-cost.md` confirm the guarded formula and the $r=3$
price.

The note is deliberately adversarial. It does not claim that the terminal
row is the binding row of the paper; it claims that the *dimension* gain
inside the terminal row is an artifact of A1, and that correcting A1
reverses the sign of the gain.

---

## 0. Notation and the two exponents

We use the notation of `terminal-dimension-barrier.md`:

* $n=\log N$, $D=n/\log n$, $\Lambda=n^{1/3}(\log n)^{2/3}$;
* $B=2^{e_B}$, $\log B\sim b\Lambda$;
* $d_f=d=\kappa D^{1/3}$ is the field degree, $M=\lfloor N^{1/d}\rfloor$,
  so $\log M\sim \kappa^{-1}D^{1/3}\Lambda$;
* $r\ge2$ is the box dimension, $g$ the width exponent, so each coordinate
  ranges over $[-B^g,B^g]$ and the box volume is $B^{rg}$;
* $\ell\asymp B$ is the request prime, $\rho_\ell$ a root of $f$ modulo
  $\ell$;
* $f\in\mathbb Z[X]$ is the degree-$d$ NFS polynomial, with coefficient
  height $\asymp M^{1+2H}$; $H\ge0$ is the Gaussian height parameter;
* $P\in\mathbb Z[X]$ is the terminal mark, of degree $k=r-1$, with
  coefficients in the box;
* $Q\asymp M$ and $r_0\asymp M$ are the KeyBreak radix parameters, with
  $m=r_0/Q$ bounded; the rational value attached to $P$ is
  $G_k=Q^kP(r_0/Q)$.

The smoothness ledger of the terminal note uses one loss exponent for the
algebraic norm and one for the rational value. Write the algebraic norm as
$$
|\operatorname{Res}(f,P)|\asymp M^{A_M}B^{\kappa_\beta g},
\qquad
A_M\ge0,\quad \kappa_\beta>0,
\tag{0.1}
$$
so that A1 is the triple
$$
A_M=1+2H,\qquad A_R=1,\qquad \kappa_\beta=\kappa
\quad(\text{the paper's } \beta=d_f=\kappa D^{1/3}).
\tag{0.2}
$$
The rational value contributes $M^{A_R}$: the 2D terminal note has
$A_R=1$, while the degree-$k$ mark of §2.2 has $A_R=k$. It contributes no
$B$-power in this normalization. (If the actual KeyBreak rational value
$G_k\asymp M^kV$ is used, add $g/3$ to every $J$ below; all corrected
constants only increase, so the conclusions are unchanged.)

The total $M$-exponent is $A=A_M+A_R$; for A1 it is $2+2H$. The total
$B$-exponent is $\kappa_\beta g$. The Dickman loss is
$$
J=\frac{\kappa_\beta g}{3}+\frac{A}{3\kappa b}
\tag{0.3}
$$
in the units of `terminal-dimension-barrier.md` (0.2): the first term is
the $B$-loss, the second the $M$-loss. For A1 with $A=2+2H$ this is
exactly (1.1) of that note. The supply and cost constraints are
$$
(rg-\theta)b\ge J,\qquad u\ge J,\qquad c=b+u,\qquad \theta=1.
\tag{0.4}
$$

The two numbers that the AM–GM actually sees are the $M$-loss
$A/(3\kappa b)$ and the $B$-loss $\kappa_\beta g/3$. Their product, not
$\kappa_\beta$ alone, determines the barrier. This is the source of every
correction below.

---

## 1. The $r=2$ case is a theorem

For $r=2$, $k=1$, $P(X)=X$. Then
$$
\operatorname{Res}(f,X)=\pm f(0)=\pm a_0,
\qquad |a_0|\le M^{1+2H},
$$
and the homogenized binary form is $F(a,b)=b^df(a/b)$. For
$|a|,|b|\le B^g$,
$$
|F(a,b)|\le (d+1)M^{1+2H}B^{dg},
$$
so $A_M=1+2H$, $\kappa_\beta=\kappa$, and A1 holds. This is the paper's
binary terminal step, and it is the only case in which the mark degree is
one.

The reason is structural: the algebraic norm of the linear element
$a-b\alpha$ is a *degree-$d$ form in two variables*. Its coefficient
height is the height of $f$, and its $B$-exponent is $d g$. There is no
extra factor of $M$ beyond the constant term of $f$.

At $r=2$ the free-width barrier is
$$
c_2\ge\left(\frac{128(1+H)}{9\cdot2}\right)^{1/3}
=\left(\frac{64(1+H)}{9}\right)^{1/3},
\tag{1.1}
$$
which is $1.922999$ for $H=0$, and the guarded barrier is the same value
(branch B of the note's Proposition 3). Nothing in this section is under
attack.

---

## 2. The canonical $r$-dimensional box: degree-$(r-1)$ marks

The natural NFS-compatible $r$-dimensional box is the coefficient box of a
degree-$k$ mark $P$, with $k=r-1$:
$$
P(X)=c_kX^k+c_{k-1}X^{k-1}+\cdots+c_0,
\qquad |c_i|\le V=B^g.
\tag{2.1}
$$
The terminal congruence is the single linear condition
$$
P(\rho_\ell)\equiv0\pmod\ell,
\qquad \rho_\ell^d+\cdots\equiv0\pmod\ell,
\tag{2.2}
$$
which is exactly one congruence modulo $\ell$. The lattice
$$
\Lambda_\ell=\Bigl\{c\in\mathbb Z^{k+1}:\sum_{i=0}^k c_i\rho_\ell^i\equiv0\pmod\ell\Bigr\}
\tag{2.3}
$$
has determinant $\ell$: the linear form $c\mapsto\sum c_i\rho_\ell^i$ is
surjective onto $\mathbb F_\ell$ (the coefficient $c_0$ alone covers every
residue), so $\Lambda_\ell$ has index $\ell$ in $\mathbb Z^{k+1}$. The box
$[-V,V]^{k+1}$ therefore contains $\asymp B^{rg}/\ell=B^{rg-1}$ lattice
points, exactly the supply (A2) of the terminal note. For $g=1$ the
main term is not dominant pointwise, which is the note's box guard; we
return to it in §5.

### 2.1 The resultant identity

Since $f$ has roots $\alpha_1,\dots,\alpha_d$ and leading coefficient
$a_d$,
$$
\operatorname{Res}(f,P)=a_d^k\prod_{j=1}^d P(\alpha_j).
\tag{2.4}
$$
The standard height bound (Mahler measure bounded by the Euclidean
coefficient norm) gives
$$
|\operatorname{Res}(f,P)|
\le M(f)^kM(P)^d
\le C_{d,k}\,M^{k(1+2H)}V^d,
\tag{2.5}
$$
with $C_{d,k}\le (d+1)^{k/2}(k+1)^{d/2}$.

The bound is sharp for a generic mark. Write $a_0=f(0)$. The term of
total degree $d$ in the coefficients of $P$ that uses $c_k$ in every
factor is
$$
c_k^d\prod_{j=1}^d\alpha_j^k=c_k^d\,(\pm a_0)^k.
\tag{2.6}
$$
For a generic NFS polynomial $a_0\asymp M$ (see §2.3), and for
$c_k\asymp V$ this term is $\asymp M^k V^d$. The remaining monomials are
also bounded by $C M^kV^d$; on a positive-density set of coefficient
choices the top term dominates and no cancellation occurs. Hence for
large $M$, generically,
$$
|\operatorname{Res}(f,P)|\asymp M^{k(1+2H)}V^d
=M^{k(1+2H)}B^{dg}.
\tag{2.7}
$$
Thus the algebraic exponents are
$$
A_M=k(1+2H)=(r-1)(1+2H),
\qquad
\kappa_\beta=\kappa
\quad(\text{so } \beta=d_f).
\tag{2.8}
$$
**The $B$-exponent is unchanged and independent of $r$; the $M$-exponent
is multiplied by $k=r-1$.** This is the precise failure of A1. The tested
value is $\operatorname{Res}(f,P)/\ell$; dividing by $\ell\asymp B$
changes the $B$-exponent by $1$, absorbed in $o(1)$ as in the terminal
note.

### 2.2 The rational value

With $Q\asymp M$ and $r_0\asymp M$,
$$
G_k=Q^kP(r_0/Q)=\sum_{i=0}^k c_i r_0^iQ^{k-i},
\qquad
|G_k|\le (k+1)VM^k.
\tag{2.9}
$$
In the terminal note's normalization the rational value contributes
$M^k$ (no $B$-power); if the actual value $M^kV$ is used, add $g/3$ to
$J$. Either way the rational $M$-exponent is $k$, so the total is
$$
A=A_M+A_R=k(1+2H)+k=k(2+2H)=(r-1)(2+2H).
\tag{2.10}
$$
For $k=1$ this is $2+2H$, the terminal note's value. For $k=2$ it is
$4+4H$: exactly twice the 2D $M$-loss.

### 2.3 Why $a_0\asymp M$ is the generic case

The base-$m$ NFS polynomial has
$$
N=m^d+a_{d-1}m^{d-1}+\cdots+a_1m+a_0,
\qquad 0\le a_i<m,
\tag{2.11}
$$
so $a_0=N\bmod m$. For $N$ uniform in the interval
$[m^d,(m+1)^d)$, the residue $N\bmod m$ is equidistributed modulo $m$;
hence $a_0\asymp M$ with probability $1-O(1)$, while the exceptional
event $a_0=O(M^\epsilon)$ has probability $O(M^{\epsilon-1})$. The
inputs with $a_0=O(1)$ therefore have density $O(M^{-1+\epsilon})$ and
are discussed in §5.3. For a generic input the term (2.6) is present and
the exponent (2.8) is sharp.

The leading coefficient can be taken $a_d=1$; the other coefficients are
the base-$m$ digits, each of size at most $M$, and generically of size
$\asymp M$. Thus $M(f)\asymp M$ and the height bound is tight.

---

## 3. A concrete family, and a numeric witness

Take
$$
f(X)=X^d-A,\qquad A\asymp M,
\qquad
P(X)=c_kX^k+c_{k-1}X^{k-1}+\cdots+c_0,
\quad |c_i|\le V.
\tag{3.1}
$$
Then $M(f)=A$ and (2.5) is
$$
|\operatorname{Res}(f,P)|\le A^kM(P)^d\le C\,A^kV^d.
\tag{3.2}
$$
For the one-parameter subfamily $P=X^k+c$ there are exact identities:
$$
\begin{aligned}
\operatorname{Res}(X^3-A,X^2+c)&=A^2+c^3,\\
\operatorname{Res}(X^4-A,X^2+c)&=(c^2-A)^2,\\
\operatorname{Res}(X^4-A,X^3+c)&=-A^3+c^4,\\
\operatorname{Res}(X^5-A,X^2+c)&=A^2+c^5.
\end{aligned}
\tag{3.3}
$$
The one-parameter identities are illustrative; some of them have only
two terms, so the larger of $A^k$ and $c^d$ can dominate. The full
$M^kV^d$ scaling is visible for a genuinely generic mark. For a generic
quadratic mark,
$$
\operatorname{Res}(X^3-A,\,c_2X^2+c_1X+c_0)
=A^2c_2^3-3Ac_0c_1c_2+Ac_1^3+c_0^3.
\tag{3.4}
$$
With $c_i\asymp V$ and $A\asymp M$, the first term dominates and the
resultant is $\asymp M^2V^3=M^2B^{3g}$. A1 predicts $MB^{3g}$; the actual
norm is larger by a factor $\asymp M$.

Numerically, with $A=10^{12}$, $V=10^3$ and random
$c_i\in[V/2,V]$:

| draw | $\log_{10}|\operatorname{Res}|$ | A1: $\log_{10}(AV^3)$ | actual: $\log_{10}(A^2V^3)$ |
|---:|---:|---:|---:|
| 1 | 32.284 | 21 | 33 |
| 2 | 32.158 | 21 | 33 |
| 3 | 32.666 | 21 | 33 |

The measured values sit at $M^2V^3$ (up to the constant $c_2^3/V^3$), not
at $MV^3$. This is the concrete family in which the norm exponent grows
with $r$: for $r=3$ the exponent of $M$ is $2$, for $r=4$ it is $3$, and
so on.

The family satisfies the terminal congruence (2.2): for any root
$\rho_\ell$ of $f$ mod $\ell$, $P(\rho_\ell)\equiv0\pmod\ell$ defines the
same one-congruence lattice (2.3) of determinant $\ell$. Nothing in the
construction depends on the special shape of $f=X^d-A$; the special shape
only makes the identities (3.3) transparent. The exponent count (2.7) is
the general resultant count (2.5)--(2.6).

---

## 4. Why this is not an artifact: interpolation and independent elements

One might object that the box coordinates need not be the coefficients of
a polynomial; they could be values of the mark at $r$ points, or a general
lattice of field elements. The following two arguments show why the
coefficient box is the canonical case. The first is elementary for fixed
evaluation points; the second is structural, and its unit loophole is
stated explicitly.

### 4.1 Evaluation coordinates reduce to coefficient coordinates

Let $t_1,\dots,t_r$ be distinct evaluation points and let the box
coordinates be $y_i=P(t_i)$ for a polynomial $P$ of degree $<d$. Then $P$
is recovered from the $y_i$ by Lagrange interpolation. The resultant
$\operatorname{Res}(f,P)$ is a polynomial of degree $d$ in the $y_i$; in
the coefficient basis it is the same polynomial, and the interpolation
matrix is fixed (or depends only on the $t_i$). If the $t_i$ are fixed and
the box is a genuine $r$-dimensional box, the height of the norm form in
the $y$-coordinates is comparable to its height in the coefficient
coordinates. Thus evaluation coordinates do not lower the exponent; they
only relabel the coefficient box. If the $t_i$ are chosen after seeing the
field, the norm form can have smaller height on a lower-dimensional
subfamily, but then the effective dimension is smaller and the supply
gain is fake.

### 4.2 Independent elements have degree at least $r-1$

Every element of $\mathbb Z[\alpha]$ is $h(\alpha)$ for a unique polynomial
$h$ of degree $<d$. If $\beta_1=h_1(\alpha),\dots,\beta_r=h_r(\alpha)$
are $\mathbb Q$-linearly independent, then the polynomials $h_i$ span an
$r$-dimensional subspace of $\mathbb Q[X]/(f)$. The polynomials of degree
$\le r-2$ form a space of dimension $r-1$; hence at least one $h_i$ has
degree $\ge r-1$.

For a non-unit $h_i$ of degree $k_i\ge r-1$, the norm
$\operatorname{Res}(f,h_i)$ is generically of size $\asymp M^{k_i}$: the
resultant is homogeneous of degree $k_i$ in the coefficients of $f$, and
the generic coefficient of $h_i^{d}$ is $(\pm a_0)^{k_i}$ times the
leading coefficient, of size $M^{k_i}$ when $a_0\asymp M$. Therefore the
norm form
$$
F(x)=\operatorname{N}_{K/\mathbb Q}\Bigl(\sum_{i=1}^r x_i\beta_i\Bigr)
\tag{4.1}
$$
has a coefficient of size at least $\asymp M^{r-1}$; its height is at
least that large. The power basis
$\beta_i=\alpha^{i-1}$ attains height $\asymp M^{r-1}$; it is the
smallest explicit family we know.

This is the structural statement behind (2.8): **$r$ independent field
elements force at least one polynomial direction of degree $r-1$, hence
a norm-form height of order $M^{r-1}$.** The norm form has degree $d$
regardless of $r$, so the $B$-exponent cannot grow; the only growth is in
the coefficient height. This is why the attempted "$\beta$ must grow with
$r$" no-go fails, and why the correct invariant is the product (5.13).

### 4.3 The loophole: units and small-height elements

The argument of §4.2 is not a theorem for every field element, because the
resultant can be smaller than $M^{k}$ if $h_i(\alpha)$ has small norm.
The extreme case is a unit: $\operatorname{N}(h_i(\alpha))=\pm1$, so the
coefficient of $x_i^d$ in (4.1) is $\pm1$, not $M^{k_i}$. Units and
near-units are the only way we can see to lower the height without
lowering the degree.

For a generic NFS field the unit group has rank $d-1$, but the polynomial
representatives of units are not uniformly small: the regulator is of
order $M^{d-1+o(1)}$ for a generic field of discriminant
$M^{2d-2+o(1)}$, and the successive minima of $\mathcal O_K$ are
generically of order $M^{(d-1)/d}$, not $1$. In particular, for a generic
base-$m$ polynomial with $a_0\asymp M$, the small-norm elements are
scarce, and the bound $M^{r-1}$ is the relevant one. The exceptional
fields with $a_0=O(1)$ are the small-norm case; they are analysed in
§5.3.

A specific attempt at the loophole is to take the third element
$\beta_2$ to be a unit congruent to $1$ modulo the prime ideal
$\mathfrak p_m=(N,\alpha-m)$. Then $\operatorname{ev}_m(\beta_2)=1$, so
the rational value is $x_0+x_1m+x_2$, of $M$-exponent one. The norm of
$\beta_2$ is one, so the coefficient of $x_2^d$ is small. But the
congruence subgroup of units is a finite-index subgroup of the full unit
group, so its regulator is at least the full regulator; the smallest such
unit is no smaller than the generic smallest unit, of archimedean size at
least $M^{1+o(1)}$, not $M^{1/d}$. The mixed coefficients of the norm
form still carry $M^2$. For the sparse $f=X^d-A$ the discriminant is only
$M^{d-1}$; the regulator gives a unit of size at most $M^{1/2+o(1)}$, and
a unit as small as $M^{1/d}$ would be an exceptional (SNFS-like)
coincidence. The third independent power-basis element is $\alpha^2$ of
size $M^{2/d}$, and the height is $M^2$. So the unit route does not reach
A1 for generic fields. It is, however, the precise place where a future
construction would have to succeed, and the note does not claim a theorem
excluding it.

The exact statement that would rescue A1 is therefore an existence theorem
for small-height norm forms, not a consequence of the NFS congruence. We
state it in §6.

---

## 5. Corrected constants

### 5.1 General $r$

Substitute (2.10) into (0.3):
$$
J=\frac{\kappa g}{3}+\frac{k(2+2H)}{3\kappa b},
\qquad k=r-1.
\tag{5.1}
$$
This is the terminal note's (1.1) with $2(1+H)$ replaced by
$k(2+2H)$.

**Free width (no guard).** Following the AM–GM of Proposition 1 with
total $M$-exponent $A=k(2+2H)$,
$$
c\ \ge\ \left(\frac{64}{9}\frac{k(2+2H)}{r}\right)^{1/3}
=\left(\frac{128(1+H)(r-1)}{9r}\right)^{1/3}.
\tag{5.2}
$$
The equality point is
$$
b=u=\frac c2,\qquad g=\frac2r,\qquad
\kappa=\frac{3rc}{8}.
\tag{5.3}
$$

**Box guard $g\ge1$.** Set $g=1$. The unconstrained minimum in $b$ has
$b^*=\sqrt{k(2+2H)/(3\kappa)}$, and minimising in $\kappa$ gives
$$
c\ \ge\ \bigl(3k(2+2H)\bigr)^{1/3}
=\bigl(6(1+H)(r-1)\bigr)^{1/3}.
\tag{5.4}
$$
The equality point is
$$
\kappa=c=\bigl(3k(2+2H)\bigr)^{1/3},\qquad
b=\frac{\kappa}{3},\qquad J=\frac{2\kappa}{3}.
\tag{5.5}
$$
Branch A is feasible exactly when $(r-2)b^*\ge\kappa/3$, i.e.
$r\ge3$; at $r=2$ the guarded value is branch B, $(64(1+H)/9)^{1/3}$.

### 5.2 Table

With $H=0$:

| $r=k+1$ | free (5.2) | guarded (5.4) |
|---:|---:|---:|
| 2 | $1.922999$ | $1.922999$ (branch B) |
| 3 | $\mathbf{2.116535}$ | $\mathbf{2.289428}$ |
| 4 | $2.201285$ | $2.620741$ |
| 5 | $2.249154$ | $2.884499$ |
| 6 | $2.279968$ | $3.107233$ |
| 8 | $2.317351$ | $3.476027$ |
| $\infty$ | $(128/9)^{1/3}=2.422827$ | grows like $(6r)^{1/3}$ |

The free constant is *increasing* in $r$, with minimum at $r=2$. The
guarded constant grows without bound. Both signs are opposite to the
terminal note's A1 table, where the free constant decreases like
$r^{-1/3}$ and the guarded constant saturates at $6^{1/3}$.

The corrected $r=3$ values are exactly $2^{1/3}$ times the claimed ones:
$$
\frac{(256/27)^{1/3}}{(128/27)^{1/3}}
=\frac{12^{1/3}}{6^{1/3}}=2^{1/3}=1.259921\ldots .
\tag{5.6}
$$
The factor is transparent: at $r=3$, $k=2$, the $M$-loss doubles from
$2(1+H)$ to $4(1+H)$.

### 5.3 The exceptional small-$a_0$ family

For $k=2$ the resultant formula (3.4) is special: the term involving
$c_2^d$ is $a_0^2c_2^d$, every term mixing $c_2$ or $c_1$ with another
coefficient is proportional to $a_0$, and the only remaining term is
$c_0^d$. If $a_0=O(1)$, the *algebraic* height drops from $M^2$ to $M$
(the $c_0^d$ term is only $V^d$):
$$
|\operatorname{Res}(f,P)|\asymp M\,V^d=M\,B^{dg}
\quad\text{when } a_0=O(1),\ k=2.
\tag{5.7}
$$
But the *rational* value is still
$$
|G_2|=|Q^2P(r_0/Q)|\asymp M^2V=M^2B^g,
\tag{5.8}
$$
because the top term $c_2r_0^2$ is $\asymp M^2V$ and is independent of
$a_0$. The rational $M^2$ cannot be cancelled by shifting $a$: the box
has $|a|\le V$, while $bm+cm^2$ is of order $M^2V$, and $M\gg V$ in the
terminal regime. The only way to remove the term is $c=0$, which is the
2D box in disguise; shrinking the $c$-range reduces the supply and is the
anisotropic case of `terminal-3d-form.md` §2.6, which does not restore
A1. Hence the total $M$-exponent is
$A=1+2=3$ (for $H=0$), not $2$. The free and guarded constants of this
special family are therefore
$$
\left(\frac{64\cdot3}{9\cdot3}\right)^{1/3}
=\left(\frac{64}{9}\right)^{1/3}=1.922999,
\qquad
(3\cdot3)^{1/3}=9^{1/3}=2.080084,
\tag{5.9}
$$
**not** $1.679895$ and $1.817121$. The claimed A1 values need both the
algebraic and the rational $M$-exponents to be one; no genuine 3D box
has both. Setting $c=0$ removes the $M^2$ rational term but also removes
the third coordinate, returning to the 2D algorithm.

This special family is density zero. For the base-$m$ polynomial,
$a_0=N\bmod m$; the event $a_0\le M^\epsilon$ has probability
$O(M^{\epsilon-1})$ for random $N$. The algorithm cannot choose $m$ to
make $a_0$ small without changing the input: $a_0\equiv N\pmod m$ is
fixed once $m=\lfloor N^{1/d}\rfloor$ is chosen, and trying many $m$'s
costs a subexponential factor but does not change the density estimate.

The one-power algebraic saving also does not extend to $r\ge4$ in the
generic case. For $k=3$ the resultant has terms of total $f$-degree three
that involve three large coefficients (e.g. $a_i a_j a_l$ with
$i,j,l\ge1$), and these are of size $M^3$ even when $a_0=O(1)$. Even
granting the saving for every $k$, the total would be
$A=(k-1)+k=2r-3$, and the free constant
$[64(2r-3)/(9r)]^{1/3}$ is $1.922999$ at $r=3$ and $2.071$ at $r=4$:
still no gain over 2D.

**Consequence.** A1 is not a general-$N$ theorem, and the special family
does not rescue even the $r=3$ claim. A1 is a theorem for $r=2$; for
$r=3$ the best genuine constants are $1.922999$ (special, free) or
$2.116535$ (generic, free), and the guarded versions are $2.080084$ or
$2.289428$. The claimed $1.679895/1.817121$ are unattainable by the
natural power-basis three-variable norm with a nonzero third coordinate;
the only escape we could not exclude is the unit-congruent-to-$1$ basis of
§4.3. The 1.817 route therefore does not give a general-$N$ improvement,
even if one grants every other accounting axiom of the terminal note.

### 5.4 Robustness: moving the growth from $M$ to $\beta$ does not help

The same constants arise if one models the growth as an increase of the
$B$-exponent instead of the $M$-exponent. Consider the hypothetical model
$$
|\operatorname{Res}|\asymp M^{2(1+H)}B^{k\,d\,g}
\tag{5.10}
$$
(a product of $k$ degree-$d$ norms, with the total $M$-exponent held at
$2(1+H)$). Then $A=2(1+H)$, $\kappa_\beta=k\kappa$, and (0.3) is
$$
J=\frac{k\kappa g}{3}+\frac{2(1+H)}{3\kappa b}.
\tag{5.11}
$$
The free AM–GM gives
$$
c\ge\left(\frac{64}{9}\frac{2(1+H)k}{r}\right)^{1/3}
=\left(\frac{128(1+H)(r-1)}{9r}\right)^{1/3},
\tag{5.12}
$$
identical to (5.2). The guarded AM–GM gives
$(3\cdot2(1+H)k)^{1/3}$, identical to (5.4). A genuine product of $k$
norms also multiplies the $M$-exponent by $k$; that only makes the
constant larger. The hypothetical isolates the $B$-growth.

The invariant is the product of the total $M$-exponent and the
$B$-coefficient:
$$
\frac{A\kappa_\beta}{\kappa}=2(1+H)k.
\tag{5.13}
$$
A1 asserts this product is $2(1+H)$ for every $r$; the canonical family
makes it $2(1+H)(r-1)$. The AM–GM cannot distinguish whether the factor
$r-1$ sits in $A$ or in $\kappa_\beta$; either way the barrier is
multiplied by $(r-1)^{1/3}$. This is why the terminal note's criterion
(3.3), which is stated only in terms of $\beta$, is incomplete: the
correct criterion is on the product (5.13).

The corrected 2D-optimality criterion is
$$
c_r\ge c_2
\iff
\frac{A\kappa_\beta}{r\kappa}\ge 1+H.
\tag{5.14}
$$
A1 gives $2(1+H)/r$, so 2D is optimal only for $r\le2$ (dimension helps
for $r>2$). The canonical family gives $2(1+H)(r-1)/r\ge1+H$ for every
$r\ge2$, with equality at $r=2$; hence **2D is optimal for every $r$**.
The dimension gain is reversed, not merely reduced.

---

## 6. The strongest justified form of A1, and the exact missing theorem

### 6.1 What survives

The following statements are justified by the resultant and height
arguments above.

1. **($r=2$, unconditional within the accounting.)** For the binary
   terminal step, $A_M=1+2H$, $\kappa_\beta=\kappa$, and A1 holds. This is
   the paper's case.

2. **($\beta$-part for every $r$, canonical family.)** For the degree-
   $(r-1)$ mark, the algebraic $B$-exponent is exactly $d_f$, independent
   of $r$. The task's suggested no-go "$\beta$ must grow with $r$" is
   false in this family. The failure is in the $M$-prefactor.

3. **($r\ge3$, canonical family.)** The norm is
   $$
   |\operatorname{Res}(f,P)|\asymp M^{(r-1)(1+2H)}B^{d_f g},
   \qquad
   |G_k|\asymp M^{r-1},
   $$
   and the barrier is (5.2)/(5.4). This is the strongest general
   statement we can prove from the NFS congruence plus the resultant
   height bound.

4. **($r=3$, exceptional family.)** If $a_0=O(1)$ and $k=2$, the
   *algebraic* height drops to $M$, but the rational value is still $M^2$.
   The resulting constants are $1.922999$ (free) and
   $9^{1/3}=2.080084$ (guarded), not the claimed
   $1.679895/1.817121$. This is a density-zero family, not a general
   theorem, and it does not even reach the 2D gain.

### 6.2 The exact missing existence theorem

Within the norm-form class, A1 for general $N$ and $r\ge3$ is equivalent,
within the terminal accounting, to the following statement. This is the
exact existence statement that the 1.817 route needs.

> **Theorem (A1-existence).** For every sufficiently large $N$ and every
> $r\ge3$, there are a degree-$d$ NFS field $K=\mathbb Q(\alpha)$ with
> $f(\alpha)=0$, $f(m)\equiv0\pmod N$, a request prime
> $\ell\asymp B$ with root $\rho_\ell$ of $f\bmod\ell$, and elements
> $\beta_1,\dots,\beta_r\in\mathbb Z[\alpha]$ such that
>
> (i) $\beta_1,\dots,\beta_r$ are $\mathbb Q$-linearly independent;
>
> (ii) the norm form
> $F(x)=\operatorname{N}_{K/\mathbb Q}(\sum x_i\beta_i)$ has coefficient
> height at most $M^{1+2H}$, **and** the rational value
> $\operatorname{ev}_m(\sum x_i\beta_i)$ has height at most $M$ on the box
> (equivalently, the total $M$-exponent, algebraic plus rational, is at
> most $2(1+H)$, i.e. the product (5.13) is at most $2(1+H)$);
>
> (iii) the images of the $\beta_i$ modulo the prime ideal
> $\mathfrak p_\ell=(\ell,\alpha-\rho_\ell)$ have rank $r-1$, so that
> the box intersected with
> $\{x:\sum x_i\beta_i\equiv0\pmod{\mathfrak p_\ell}\}$ has
> $\asymp B^{rg-1}$ points;
>
> (iv) the resulting norms satisfy the Dickman supply and cost
> conditions (0.4).

The power basis $\beta_i=\alpha^{i-1}$ satisfies (i), (iii), (iv) but
fails (ii): its norm-form height is $M^{r-1}$ and its rational value is
$M^{r-1}$. The exceptional small-$a_0$ family satisfies the algebraic
half of (ii) for $r=3$, but not the rational half. For a generic NFS
field, $|\Delta_f|\asymp M^{2d-2}$, so
$\operatorname{covol}(\mathcal O_K)\asymp M^{d-1}$; Minkowski's second
theorem gives a geometric mean of the successive minima of order
$M^{(d-1)/d}$. The rational integers and the power basis provide the
small chain $1,\alpha,\dots$, but any *other* $r$ independent elements
have max size at least the generic successive-minimum scale, and the
resulting norm-form height is at least of order $M^{d-1}$ in the generic
case, far above $M^{1+2H}$ for $d>2+2H$. This is a heuristic lower bound
(the unit loophole of §4.3 is the exception), not a theorem. Thus (ii) is
not merely unproved; the generic height heuristic makes it incompatible
with (i) and (iii) except through that loophole.

### 6.3 What would refute this note

The note would be refuted by any one of the following.

* An explicit construction, for every $N$ (or for a positive-density set
  of $N$), of $r\ge3$ independent $\beta_i\in\mathbb Z[\alpha]$ with
  norm-form height $\le M^{1+2H}$, rational height $\le M$, and the rank
  condition (iii). This would prove A1-existence and restore the 1.817
  route.
* A proof that the terminal box can use evaluation coordinates that are
  not equivalent to a coefficient box and that lower the height below
  $M^{r-1}$ for a positive-density set of inputs.
* A new arithmetic mechanism that makes the effective product (5.13)
  smaller than $2(1+H)(r-1)$ for the actual fields the descent meets.

Absent one of these, the dimension gain in the terminal row is an artifact
of A1, and the corrected $r=3$ constants are $2.116535$ (free) and
$2.289428$ (guarded).

---

## 7. Reproduction

The following Python 3 script reproduces the constants, the equality
points and the numeric resultant witness. It touches no repository files.

```python
import math, random

# --- corrected constants (H = 0) ---
def free(r, H=0.0):
    return (128.0*(1+H)*(r-1)/(9.0*r))**(1/3)

def guard(r, H=0.0):
    return (6.0*(1+H)*(r-1))**(1/3)

for r in range(2, 9):
    print(r, free(r), guard(r))
# guard(2) is branch A and is infeasible at r=2; the guarded 2D value is
# (64/9)^(1/3) = 1.922999... (branch B).

print("r=3 free ", free(3))          # 2.116534735957599
print("r=3 guard", guard(3))         # 2.2894284851066637
print("ratio    ", free(3)/((128/27)**(1/3)))  # 2^(1/3)

# --- equality points ---
for r in (2, 3, 4):
    k = r - 1
    A = k*(2+2*0.0)                  # H = 0
    c = free(r)
    kap = 3*r*c/8.0
    b = c/2.0
    J = kap*(2.0/r)/3.0 + A/(3.0*kap*b)
    assert abs(J-b) < 1e-12

for r in (3, 4):
    k = r - 1
    A = k*(2+2*0.0)
    c = guard(r)
    kap = c
    b = A**(1/3)/3**(2/3)
    J = kap/3.0 + A/(3.0*kap*b)
    assert abs(J - 2*kap/3.0) < 1e-12
    assert k*b >= J - 1e-12       # tight at r=3, slack for r>3

# --- numeric resultant witness, d=3, k=2 ---
def res_cubic_quad(A, c0, c1, c2):
    # Res(X^3-A, c2 X^2 + c1 X + c0)
    return A*A*c2**3 - 3*A*c0*c1*c2 + A*c1**3 + c0**3

random.seed(7)
A, V = 10**12, 10**3
for _ in range(3):
    c0, c1, c2 = [random.randint(V//2, V) for _ in range(3)]
    R = res_cubic_quad(A, c0, c1, c2)
    print(math.log10(abs(R)),
          math.log10(A*V**3),          # A1 prediction
          math.log10(A*A*V**3))        # actual M^2 V^3
```

The measured logarithms sit at the third column, not the second, for all
draws.

---

## 8. Status ledger

| Step | Status | Where |
|---|---|---|
| $r=2$ norm $M^{1+2H}B^{dg}$, A1 | **[source]** (paper's binary case) | §1 |
| degree-$k$ mark box, one congruence, determinant $\ell$ | **[elementary]** | §2 |
| resultant bound $\le M(f)^kM(P)^d$ | **[elementary]** (Mahler) | §2.1 |
| generic lower bound $\asymp M^{k(1+2H)}V^d$ | **[elementary]** + $a_0\asymp M$ generic | §2.1, §2.3 |
| $A_M=k(1+2H)$, $\kappa_\beta=\kappa$ | **[elementary]** given the family | §2.1 |
| interpolation/evaluation reduction | **[elementary]** for fixed points; **[structural]** in general | §4.1 |
| independent elements force degree $\ge r-1$ | **[elementary]** | §4.2 |
| norm-form height $\gtrsim M^{r-1}$ | **[heuristic]** for arbitrary elements (unit loophole) | §4.2–4.3 |
| corrected free constant (5.2) | **[elementary]** given (2.10) | §5.1 |
| corrected guarded constant (5.4) | **[elementary]** given (2.10) | §5.1 |
| product invariant (5.13) | **[elementary]** | §5.4 |
| exceptional $a_0=O(1)$, $k=2$: algebraic height drops, full A1 still fails | **[elementary]** + density estimate | §5.3 |
| A1-existence for every $N$ | **open; no explicit family; generic height heuristic indicates false** | §6.2 |

---

## 9. Relation to the other notes

* `research/terminal-dimension-barrier.md` assumes A1 and obtains
  $6^{1/3}=1.817121$ at $r\ge3$ (guarded) and $1.679895$ (free). The
  correction (5.6) multiplies both by $2^{1/3}$ at $r=3$; the resulting
  values are the standard $t=3$ higher-dimensional NFS values.
* `research/sub-190-survey.md` §4.3 records
  $(128(t-1)/(9t))^{1/3}$ with $t=3$ at $2.1165$ and $t\to\infty$ at
  $2.423$, and states that $t=2$ is optimal. Our free formula (5.2) is
  exactly that formula with $t=r$. The 1.817 route and the survey cannot
  both describe the same norm model; the survey's standard calculation is
  the one that includes the $M$-height.
* `research/faster-factoring-landscape.md` lists the 1.817 value as
  conditional on "the algebraic norm grows with the field degree, not the
  box dimension; the existence of an explicit $r\ge3$ terminal form is
  open." This note sharpens the condition: the $B$-exponent does grow with
  the field degree, but the $M$-height grows with the box dimension, and
  the open existence statement is the small-height norm form of §6.2, not
  a mere $r\ge3$ form.
* `research/keybreak-higher-degree-terminal-budget.md` and
  `keybreak-short-width-terminal-degree.md` already treat degree-$k$
  terminal marks and obtain the $k/\delta$ rational height and the
  $kA$ algebraic height. The present note is the same calculation in the
  terminal dimension notation, specialised to the $M$-exponent.
* `research/terminal-3d-form.md` (concurrent) constructs the explicit
  quadratic form $\alpha=a-b\theta-c\theta^2$, proves the same coefficient
  growth $M^{2(1+2H)}$, and obtains the same $r=3$ values
  $2.116535/2.289428$. It also shows that the ternary form satisfying A1
  is an accounting object, not a field norm. The present note generalizes
  that calculation to arbitrary $r$, derives the resultant/lattice bound,
  identifies the rational-value obstruction that defeats the small-$a_0$
  exception, and states the exact existence theorem.
* `research/terminal-4d-5d.md` (concurrent) records the guarded floors
  $(6(r-1)(1+H))^{1/3}$ for $r=4,5$, matching (5.4).
  `research/terminal-3d-cost.md` prices the enumeration of the $r=3$ box
  and confirms $12^{1/3}$. `research/terminal-dimension-exact.md` adds a
  different enumeration model (charging the full box scan) and obtains
  larger $r=3$ values, $2.422827$ and above; that is a stronger
  correction, not a contradiction of the norm exponent computed here.

---

### Files

* `research/terminal-dimension-barrier.md` (read-only): A1, (A2)–(A6),
  Propositions 1 and 3, the $6^{1/3}$ and $(128/27)^{1/3}$ values.
* `research/sub-190-survey.md` (read-only): §4.3, the standard
  higher-dimensional NFS constants.
* `research/faster-factoring-landscape.md` (read-only): the 1.817 row and
  its stated conditionality.
* `research/keybreak-higher-degree-terminal-budget.md` (read-only): the
  degree-$k$ resultant height $kA+\delta v$ and rational height $k/\delta$.
* `research/terminal-3d-form.md` (read-only, concurrent): the explicit
  quadratic form, the $M^{2(1+2H)}$ coefficient, and the same
  $2.116535/2.289428$ values.
* `research/terminal-4d-5d.md`, `research/terminal-3d-cost.md`,
  `research/terminal-dimension-exact.md` (read-only, concurrent): the
  guarded formula for $r=4,5$, the $r=3$ enumeration price, and the
  enumeration-charged variant.

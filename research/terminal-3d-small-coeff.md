# The small-coefficient third terminal variable: the norm still grows

This note tests the proposal that a three-variable terminal form can keep
axiom **(A1)** of `research/terminal-dimension-barrier.md` by putting the
third coefficient in a *small range*, e.g.
$$
\alpha=a-b\theta-c\theta^2,\qquad
P(T)=a-bT-cT^2,\qquad |c|\ll |a|,|b|,
$$
or the rescaled variant $a+\varepsilon bm+\varepsilon^2cm^2$.  The short
answer is:

* **A1 fails, and the small coefficient does not repair it.**  The
  degree-two resultant carries an extra factor $f_d$, the leading
  coefficient of the field polynomial.  The factor is already present at
  $c=0$:
  $$
  F_2(a,b,0)=f_d\,F_1(a,b),
  \qquad F_k(a,b,c)=\operatorname{Res}_T\!\bigl(f(T),P_k(T)\bigr).
  $$
  Since $f_d\asymp M^{1+2H}$, the algebraic reference is
  $M^{2(1+2H)}B^{dg}$, not $M^{1+2H}B^{dg}$.  Shrinking $c$ cannot remove
  it, because the coefficient of $a^d$ in $F_2$ is $f_d^2$ and the box
  must contain a range of $a$ of width at least $\ell\asymp B$.
* **The norm is flat in the $c$-box at leading order.**  For every
  integer $c$ with $|c|\le B^g$ the typical/RMS algebraic value is
  $\asymp M^{2(1+2H)}B^{dg}$ up to a factor polynomial in $d_f$.  The
  regime in which the $c$-linear term drops below the binary level is
  $|c|\lesssim B^g/M$, which is $o(1)$ at the terminal scale and hence
  contains no nonzero integer.  Reducing the $c$-box therefore only
  reduces the supply.
* **Best constants.**  For the genuine three-variable form the *same*
  polynomial is evaluated on both sides,
  $P(m)=a-bm-cm^2$ rationally and $P(\theta)$ algebraically.  The
  thin-box value is
  $$
  (256/27)^{1/3}=2.116534736\ldots
  $$
  and the guarded value is
  $$
  12^{1/3}=2.289428485\ldots .
  $$
  Both exceed the two-dimensional barrier $(64/9)^{1/3}=1.922999$, and the
  guarded value exceeds $6^{1/3}=1.817121$.  (If one keeps the paper's
  rational *normalization* $|G|\asymp M$ while making the algebraic mark
  quadratic — a hybrid that is not the image of the same mark under
  $\theta\mapsto m$ — the values become $1.923$ and $9^{1/3}=2.080084$;
  they are still $\ge1.923$.)  So the construction does **not** beat
  $1.923$ and does **not** reach the $1.817$ guarded floor.
* **The general lower bound.**  For a degree-$k$ mark
  $P=\sum_{j=0}^{k}a_jT^j$, the coefficient of $a_j^d$ in
  $\operatorname{Res}(f,P)$ is
  $\pm f_d^{\,k-j}f_0^{\,j}$.  Since $f_0,f_d\asymp M^{1+2H}$, the RMS
  algebraic value is at least
  $M^{k(1+2H)}S_j^d/\mathrm{poly}(d)$ for **every** coordinate box side
  $S_j$.  Hence the coefficient exponent is $k(1+2H)$ and grows with
  $r=k+1$; the guarded barrier is
  $\bigl(6k(1+H)\bigr)^{1/3}$ for the genuine power-basis form (or
  $\bigl(3(1+k(1+2H))\bigr)^{1/3}$ for the hybrid), and it is increasing
  in $k$.  The one-dimensional binary form ($k=1$) remains optimal.
* The $1.679895/1.817121$ numbers are not reached by a genuine field norm.
  They require either the non-norm ternary A1 object of
  `research/terminal-3d-form.md` §3 or assumption **(A6′)** of
  `research/terminal-3d-cost.md` (a small algebraic integer in the third
  direction).  A small *coefficient* is not a substitute for a small
  *algebraic integer*.

The terminal row is not the binding row of the r44 ledger, so none of this
moves the paper's headline $1.9431417$.  It changes only the interpretation
of the dimension memo's $r\ge3$ gain.

Labels follow `research/terminal-dimension-barrier.md`:
**[source]**, **[elementary]**, **[accounting]**, **[heuristic]**.

---

## 0. Notation and the two candidate forms

Write
$$
n=\log N,\quad D=\frac{n}{\log n},\quad
\Lambda=n^{1/3}(\log n)^{2/3}=D^{1/3}\log n,
$$
$$
\log B=b\Lambda,\qquad d_f=\kappa D^{1/3},\qquad
\log M=\kappa^{-1}D^{1/3}\Lambda,
$$
so $M=N^{1/d_f}$ and $\log(M^{1/d_f})=\Lambda/\kappa^2$.  Let $H\ge0$ be
the Gaussian coefficient exponent, so the paper's algebraic reference is
$|F|\asymp M^{1+2H}B^{d_fg}$ and its binary form has $H=0$.  Let
$\ell\asymp B$ be the request prime and $B$ the child cutoff.

Let $f(T)=f_d\prod_{i=1}^{d}(T-\theta_i)$ be the field polynomial and
$f_0=f(0)$ its constant coefficient.  In the paper's construction
$f_0,f_d=\Theta(M^{1+2H})$.  Write
$$
P_k(T)=\sum_{j=0}^{k}a_jT^j,\qquad
F_k=\operatorname{Res}_T(f,P_k)
=f_d^{\,k}\prod_{i=1}^{d}P_k(\theta_i).
\tag{0.1}
$$
The mark is $(a_0,\dots,a_k)$, the box has sides $S_j=B^{g_j}$, and the
number of box coordinates is $r=k+1$.

There are two ways to write down the third variable.

**(i) Power basis (the genuine three-variable form).**  The rational and
algebraic sides are the images of the *same* element under
$\theta\mapsto m$:
$$
G(a,b,c)=P(m)=a-bm-cm^2,\qquad
F_2=\operatorname{Res}_T(f,a-bT-cT^2).
\tag{0.2}
$$
Both sides carry $M^2$:
$$
|G|\asymp M^2B^g,\qquad
|F_2|\asymp M^{2(1+2H)}B^{d_fg}.
\tag{0.3}
$$
This is the model used in `research/terminal-3d-form.md` §2 and the one
the task's forms $a-bm-cm^2$ and $a+\varepsilon bm+\varepsilon^2cm^2$
describe.  It is the main model below.

**(ii) Linear-rational hybrid.**  If one keeps the paper's linear rational
form
$$
G(X,Y)=QX-r_0Y,\qquad Q,r_0\asymp M,
\tag{0.4}
$$
and makes only the algebraic mark quadratic, then $G$ does not see $c$
and
$$
|G|\asymp M^{1+o(1)},\qquad
|F_2|\asymp M^{2(1+2H)}B^{d_fg}.
\tag{0.5}
$$
This is *not* the image of $a-b\theta-c\theta^2$ under a ring
homomorphism: the rational image of that element is $a-bm-cm^2$, not
$Qa-r_0b$.  It is therefore not a genuine relation source of the same
mark; it is the paper's rational normalization applied to a quadratic
algebraic side.  It is recorded because it gives the most favourable
constants ($9^{1/3}$ guarded) and so strengthens the negative verdict.

A word on what "three variables" must mean.  If the third box coordinate
does not change the element — for example if the algebraic side depends
only on a linear combination of two coordinates — then the third
coordinate parametrizes a fibre on which both values are constant.  A
fibre of length $\asymp S$ contributes one smoothness event, not $S$, and
the effective supply is two-dimensional.  The construction (0.2) is
genuinely three-dimensional: the map
$(a,b,c)\mapsto a-b\theta-c\theta^2$ is injective on the coefficient box
because $1,\theta,\theta^2$ are linearly independent over $\mathbb Q$.

---

## 1. The exact resultant and the extra factor $f_d$

The following identities are elementary and are the whole obstruction.

> **Lemma 1 (resultant coefficients; [elementary]).**
> Let $f\in\mathbb Z[T]$ be primitive of degree $d$, with leading
> coefficient $f_d$ and constant coefficient $f_0$, and let
> $P_k=\sum_{j=0}^{k}a_jT^j$.  Then
> $$
> F_k=\operatorname{Res}_T(f,P_k)=f_d^{\,k}\prod_{i=1}^{d}P_k(\theta_i),
> \tag{1.1}
> $$
> and, for $0\le j\le k$, the coefficient of $a_j^{d}$ in $F_k$ is
> $$
> [a_j^{d}]\,F_k
> =(-1)^{dj}\,f_d^{\,k-j}f_0^{\,j}.
> \tag{1.2}
> $$
> In particular
> $$
> F_k(a_0,\dots,a_{k-1},0)
> =f_d\,F_{k-1}(a_0,\dots,a_{k-1}),
> \qquad
> [a_0^d]F_k=f_d^{\,k}.
> \tag{1.3}
> $$

*Proof.*  (1.1) is the standard resultant formula.  For (1.2), take the
$a_j$ term from every factor:
$$
f_d^{\,k}\prod_i a_j\theta_i^{j}
=f_d^{\,k}a_j^{d}\Bigl(\prod_i\theta_i\Bigr)^{j}
=f_d^{\,k}a_j^{d}\Bigl(\frac{f_0}{f_d}\Bigr)^{j}(-1)^{dj},
$$
using $\prod_i\theta_i=(-1)^d f_0/f_d$.  Setting $a_k=0$ in (1.1) gives
$F_k=f_d^{k}\prod P_{k-1}(\theta_i)=f_d\,F_{k-1}$.  $\square$

For $k=2$ and $H=0$ the three top coefficients are
$$
[a^d]F_2=f_d^2,\qquad
[b^d]F_2=f_df_0,\qquad
[c^d]F_2=f_0^2,
\tag{1.4}
$$
all of size $M^2$ up to a bounded factor.  The identity
$F_2(a,b,0)=f_dF_1(a,b)$ is the precise sense in which the third
coefficient is not "free": the degree-two homogenization multiplies the
binary form by $f_d$ even when $c=0$.

**Numerical check.**  Take $d=4$, $M=10^4$ and the *integer* polynomial
$$
f(T)=10^4\prod_{k=6}^{9}\Bigl(T-\frac{k}{5}\Bigr)
=10^4T^4-6\cdot10^4T^3+1.34\cdot10^5T^2-1.32\cdot10^5T+48384,
$$
so $f_d=10^4$ and $f_0=48384$.  Symbolic expansion gives
$$
[a^4]F_2=10^8=f_d^2,\quad
[b^4]F_2=4.8384\times10^8=f_df_0,\quad
[c^4]F_2=2.341011456\times10^9=f_0^2,
$$
and $F_2(a,b,0)/F_1(a,b)=10^4=f_d$.  For a general $k$, the coefficients
of $a^d,b^d,c^d,e^d$ are
$f_d^k,f_d^{k-1}f_0,f_d^{k-2}f_0^2,f_0^k$, matching (1.2).

### 1.1 The RMS lower bound

Lemma 1 gives a lower bound that does not depend on the shape of the box.

> **Corollary 2 (algebraic value is $\gtrsim M^{k(1+2H)}S_j^{d}$;**
> **[elementary] given $f$).**  For a box with $|a_j|\le S_j$ and any
> fixed values of the other coordinates,
> $$
> \Bigl(\mathbb E_{a_j}|F_k|^2\Bigr)^{1/2}
> \ \ge\ \frac{|f_d|^{\,k-j}|f_0|^{\,j}\,S_j^{d}}{\sqrt{2d+1}}
> \ =\ \frac{M^{k(1+2H)}S_j^{d}}{\mathrm{poly}(d)} .
> \tag{1.5}
> $$
> Consequently, for every $j$, a positive fraction of the box has
> $|F_k|\ge M^{k(1+2H)}S_j^d/\mathrm{poly}(d)$.

*Proof.*  The coefficient of $a_j^d$ is
$f_d^{k-j}f_0^j$; the second moment of $a_j^d$ over $[-S_j,S_j]$ is
$S_j^{2d}/(2d+1)$; all other monomials have nonnegative contributions to
the second moment.  Markov's inequality gives the positive-fraction
statement.  $\square$

The point of (1.5) is that it holds for **each** coordinate.  Shrinking
the $c$-box cannot lower the bound coming from the $a$-box, and shrinking
the $a$-box is forbidden by the lattice guard (the congruence is solved
for $a_0$, whose coefficient is $1$).  The leading algebraic exponent is
therefore
$$
2(1+2H)\ \text{for }k=2,\qquad
k(1+2H)\ \text{for general }k,
\tag{1.6}
$$
independent of the box ratios.

---

## 2. Why the small coefficient is not cheap

### 2.1 The integer constraint

The third coefficient is an integer.  The regime in which the $c$-term
is smaller than the binary term is
$$
|c|\,\lesssim\,\frac{S}{M}
=\frac{B^{g}}{M}
=\exp\Bigl(-\bigl(\kappa^{-1}D^{1/3}-gb\bigr)\Lambda\Bigr)
=o(1),
\tag{2.1}
$$
because $D^{1/3}\to\infty$ while $g,b,\kappa$ are bounded on the
$L[1/3]$ scale.  Since $S/M\to0$, the interval $|c|\le S/M$ contains no
nonzero integer.  Thus for every admissible mark either $c=0$ (the
binary case) or $|c|\ge1$, and $|c|=1$ is already exponentially larger
than the crossover scale.

At $|c|=1$ the degree-two form is, up to a factor polynomial in $d$,
$$
|F_2(a,b,1)|\asymp f_d^2S^{d}
=M^{2(1+2H)}B^{dg},
\tag{2.2}
$$
the same leading size as the full box.  The ratio to the binary value
$f_dS^d=M^{1+2H}B^{dg}$ is
$$
\frac{|F_2(a,b,1)|}{|F_1(a,b)|}
\asymp\frac{f_d}{1}
=M^{1+2H}\ \longrightarrow\ \infty .
\tag{2.3}
$$
So the smallest nonzero third coefficient already costs a full factor
$M^{1+2H}$ in the algebraic value.

The same threshold controls the rational value.  For
$G=a-bm-cm^2$ with $m\asymp M$, the three terms have sizes $B^g$, $MB^g$
and $cM^2$; the $c$-term exceeds the $b$-term exactly when
$c>B^g/M$.  Thus for every nonzero integer $c$ both the rational value and
the algebraic value are at the $M^2$ level.  The hybrid's linear rational
normalization $|G|\asymp M$ is not attainable by the same mark: it is the
$c=0$ rational value combined with a $c\ne0$ algebraic form.

**A numerical illustration.**  With $d=4$, $M=10^4$, $S=10^2$ and the
integer polynomial above, sampling $4\times10^3$ integer marks gives
$$
\begin{array}{c|c|c}
\text{box} & \text{median }|F_2| & \text{order}\\ \hline
|a|,|b|,|c|\le S & 3.2\times10^{16} & M^2S^d=10^{16}\\
|c|\le 1 & 2.7\times10^{14} & M^2S^d/\mathrm{poly}\\
c=0\ (F_1) & 2.4\times10^{10} & MS^d=10^{12}
\end{array}
$$
The $c\le1$ row is within a polynomial factor of $M^2S^d$, not of
$MS^d$; the $c=0$ binary row is the only one at the lower scale.  This is
Lemma 1 with $f_d=10^4$: the degree-two form is already $f_d$ times the
binary form at $c=0$.

### 2.2 The box optimisation is degenerate

Let all three sides be $B^{g}$ except the $c$-side, which is $B^{g_c}$
with $0\le g_c\le g$.  By Corollary 2 the algebraic lower bound is
$$
|F_2|\ \gtrsim\ M^{2(1+2H)}B^{dg}
\tag{2.4}
$$
from the $a$-coordinate alone, **for every** $g_c$.  The supply, however,
is
$$
\#\{\text{lattice points}\}
\ \asymp\ \frac{S_0S_1S_2}{\ell}
=B^{(2g+g_c)-1+o(1)}.
\tag{2.5}
$$
Since (2.4) does not improve as $g_c$ decreases while (2.5) loses
$B^{g-g_c}$, the optimum is $g_c=g$.  The "small coefficient" is a
strictly dominated direction: it buys no norm reduction and costs supply.

The same conclusion holds for the general anisotropic box: for fixed
$\max_jg_j=g$, Corollary 2 gives the bound $M^{k(1+2H)}B^{dg}$ from the
coordinate attaining the maximum, while the supply
$\bigl(\sum_jg_j-1\bigr)b$ is maximized by taking all $g_j=g$.  Hence the
isotropic box is optimal.

### 2.3 The $\varepsilon$-parametrisation

The form $a+\varepsilon bm+\varepsilon^2cm^2$ is the coefficient box
$$
S_0=S,\qquad S_1=\varepsilon S,\qquad S_2=\varepsilon^2S
\tag{2.6}
$$
(in the scaled variables).  Two things can happen.

* If $\varepsilon$ is not the reciprocal of an integer, then
  $\varepsilon b\theta+\varepsilon^2c\theta^2$ is not in the order
  $\mathbb Z[\theta]$, the element is not an algebraic integer, and the
  integer resultant is not the norm of the mark.  The construction is
  not a legitimate relation source.
* If $\varepsilon=1/T$ with $T\in\mathbb Z$, integrality forces $T\mid b$
  and $T^2\mid c$.  The number of admissible coefficient pairs is then
  $S\cdot(S/T)\cdot(S/T^2)=S^3/T^3$, a supply loss of $T^3$, while
  Lemma 1 still gives the coefficient $f_d^2$ in the resultant.  No
  leading gain.

In both readings, the scaling cannot change the degree-two coefficient
$f_d^2$; it can only reduce the supply.  This is the precise sense in
which "scaling one variable with a small coefficient" fails: the
coefficient of $\theta^2$ in an algebraic integer is an integer, and the
resultant's leading behaviour is governed by the homogenization degree,
not by the size of that integer.

---

## 3. The accounting and the constants

### 3.1 The loss

Let $G$ be the rational value and $F$ the algebraic reference.  For a
value of size $B^u$ the $B$-smoothness loss is
$-\log\rho(u)\sim u\log u$, and since $u=\Theta(D^{1/3})$ and
$\log u\sim\frac13\log D$,
$$
-\log\rho(u)\sim\frac{u}{3D^{1/3}}\Lambda .
\tag{3.1}
$$
Thus a value $\asymp M^{a}B^{\beta g}$ contributes
$\frac{a}{3\kappa b}+\frac{\beta g}{3}$ to $J$.  **[heuristic]**
(Dickman with uniformity, as in the paper.)

**Genuine model (i).**  From (0.3):
$$
J_2=\frac{\kappa g}{3}+\frac{2(2+2H)}{3\kappa b}.
\tag{3.2}
$$
For $H=0$ this is $J_2=\kappa g/3+4/(3\kappa b)$.

**Linear-rational hybrid (ii).**  From (0.5):
$$
J_2=\frac{\kappa g}{3}+\frac{1+2(1+2H)}{3\kappa b}
=\frac{\kappa g}{3}+\frac{3+4H}{3\kappa b}.
\tag{3.3}
$$
For $H=0$ this is $J_2=\kappa g/3+1/(\kappa b)$.

The binary $k=1$ reference is
$$
J_1=\frac{\kappa g}{3}+\frac{2+2H}{3\kappa b}
=\frac{\kappa g}{3}+\frac{2}{3\kappa b}\quad(H=0).
\tag{3.4}
$$
The genuine quadratic form adds $2/(3\kappa b)$ to (3.4); the hybrid
adds $1/(3\kappa b)$.

**Remark on the rational width.**  The losses (3.2)–(3.3) charge the
*coefficient* of the rational value ($M^2$ in the genuine model, $M$ in
the hybrid) but, following the paper's normalization, not its box-width
factor $B^{g}$.  If one charges $|G|\asymp M^2B^{g}$ (genuine) or
$|G|\asymp MB^{g}$ (hybrid) instead, every $J$ gains a further $g/3$ and
all constants increase (the guarded $9^{1/3}$ moves to about $2.13$, and
$12^{1/3}$ moves higher).  The numbers in the table are therefore the most
favourable ones; the negative verdict is robust to the rational-side
convention.

### 3.2 Supply, guard and cost

The congruence is one linear equation in the $k+1$ coefficients,
$F_k\equiv0\pmod\ell$ (or $G\equiv0\pmod\ell$), with coefficient $1$ on
$a_0$.  Solving for $a_0$ gives
$$
\#\{\text{lattice points}\}
=\frac{S_0\cdots S_k}{\ell}+O\Bigl(\prod_{j\ne0}S_j\Bigr),
\tag{3.5}
$$
so the pointwise count is justified when $S_0\gg\ell$, i.e. $g_0\ge1$.
For the isotropic box this is the guard $g\ge1$.  The supply constraint is
$$
(3g-1)b\ \ge\ J_2\quad(r=3),
\tag{3.6}
$$
and the cost is $u\ge J_2$, $c=b+u$, so $c=b+J_2$ (the sparse-solve row
$2b$ is checked separately; at the optimum it is below or equal).

### 3.3 The constants

For a loss $J=\kappa g/3+A/(3\kappa b)$ the general $r=3$ barrier is
$$
c_{\rm free}=\Bigl(\frac{64A}{27}\Bigr)^{1/3}
\quad\text{(thin, }g=2/3\text{)},
\tag{3.7}
$$
and, for $g=1$ and $A\ge2$ (branch A, supply $(r-1)b\ge J$),
$$
c_{\rm guard}=(3A)^{1/3}.
\tag{3.8}
$$
This is the AM–GM chain of Proposition 1 of the barrier note with the
coefficient $A$.

| model | $A$ (H=0) | thin $c$ | guarded $c$ |
|---|---:|---:|---:|
| binary 2D ($k=1,r=2$) | $2$ | $(64/9)^{1/3}=1.922999$ | $1.922999$ |
| binary/non-norm 3D A1 object ($k=1,r=3$) | $2$ | $(128/27)^{1/3}=1.679895$ | $6^{1/3}=1.817121$ |
| quadratic, linear-rational hybrid (ii) | $3$ | $(64/9)^{1/3}=1.922999$ | $9^{1/3}=2.080084$ |
| quadratic, genuine three-variable (i) | $4$ | $(256/27)^{1/3}=2.116535$ | $12^{1/3}=2.289428$ |

The "binary/non-norm 3D A1 object" row is the ternary form of
`research/terminal-3d-form.md` §3: it satisfies A1 but is not a field norm
(it has coefficient $M^{1+2H}$, not $M^{2(1+2H)}$).  The genuine quadratic
field norm is the last row ($A=4$); the third row is the hybrid.  Both
quadratic rows are $\ge1.923$, and their guarded values are $>1.923$.
The $r=2$ row uses branch B of Proposition 3 of the barrier note (supply
$b\ge J$); the $r=3$ rows use branch A and formula (3.8).

**Verdict on $1.923$ and $1.817$.**  The genuine three-variable form has
thin value $2.116535$ and guarded value $12^{1/3}=2.289428$.  The most
favourable hybrid has thin value $1.923$ (a tie with the 2D barrier) and
guarded value $9^{1/3}=2.080084$.  Even the hybrid does not beat $1.923$:
it ties in the thin, unguarded model and is worse when guarded.  The
genuine form is worse than both.  So the construction does **not** beat
$1.923$ and does **not** reach the $1.817$ guarded floor.  The
small-coefficient anisotropy does not change the leading loss and is
strictly dominated, so it cannot improve these numbers.

---

## 4. The general lower bound: the norm grows with $r$

The following is the requested lower bound.  It is a statement about the
integer resultant, hence rigorous given $f$.

> **Proposition 3 (degree-$k$ coefficient lower bound;
> [elementary]).**  Let $f\in\mathbb Z[T]$ be primitive of degree $d$
> with $f_0,f_d\asymp M^{1+2H}$, and let the mark be
> $P=\sum_{j=0}^{k}a_jT^j$ with box sides $S_j=B^{g_j}$ and
> $g_0\ge1$.  Then for every $j$
> $$
> \Bigl(\mathbb E|F_k|^2\Bigr)^{1/2}
> \ \ge\ \frac{M^{k(1+2H)}S_j^{d}}{\mathrm{poly}(d)} .
> \tag{4.1}
> $$
> Consequently the algebraic loss is at least
> $$
> J_A\ \ge\ \frac{k(1+2H)}{3\kappa b}+\frac{\kappa g}{3},
> \qquad g=\max_jg_j,
> \tag{4.2}
> $$
> and with the genuine power-basis rational value the total loss is
> $$
> J_k\ \ge\ \frac{\kappa g}{3}
> +\frac{k(2+2H)}{3\kappa b}.
> \tag{4.3}
> $$
> For $r=k+1\ge3$ and $g\ge1$ the guarded barrier is therefore
> $$
> c\ \ge\ \bigl(6k(1+H)\bigr)^{1/3}.
> \tag{4.4}
> $$
> The linear-rational hybrid replaces the rational coefficient
> $k(1+2H)$ by $1$, giving the smaller
> $$
> c\ \ge\ \bigl(3(1+k(1+2H))\bigr)^{1/3}.
> \tag{4.5}
> $$
> For $k\ge2$ both are increasing in $k$; the genuine $r=3$ case $k=2$ is
> the smallest three-variable value.  The binary $k=1$ is the
> two-dimensional form and is smaller.

*Proof.*  (4.1) is Corollary 2.  For (4.2), use
$u_A=\log|F_k|/\log B\ge k(1+2H)D^{1/3}/(\kappa b)+\kappa gD^{1/3}$ and
(3.1), with $g=\max_jg_j\ge g_j$ for the chosen $j$.  (4.3) adds the
power-basis rational term $k/(3\kappa b)$ (the rational value is
$M^kB^{g}$).  The supply is $(rg-1)b\ge J_k$; for $k\ge2$ setting $g=1$
and minimizing $b+J_k$ over $b,\kappa$ gives (4.4), exactly as in
Proposition 3 of the barrier note with coefficient $A=k(2+2H)$.  The
hybrid replaces the rational $k$ by $1$, giving $A=1+k(1+2H)$ and (4.5).
$\square$

**Check.**  For $k=1$ (binary, $r=2$) (4.3) is the paper's
$J=\kappa g/3+2/(3\kappa b)$ and the guarded value is the 2D
$1.923$, not (4.4).  For $k=2,H=0$ (4.3) is
$J=\kappa g/3+4/(3\kappa b)$, giving $12^{1/3}=2.289428$ guarded and
$(256/27)^{1/3}=2.116535$ thin.  For $k=3,H=0$ it gives
$18^{1/3}=2.6207$ guarded.  The hybrid gives $9^{1/3}$ at $k=2$ and
$12^{1/3}$ at $k=3$.  For $k\ge2$ the guarded constant increases with
$k$ in both models.

**What (4.1) does and does not say.**  It does not say every mark is
large; a positive-density set can be small on algebraic slices.  It says
the *RMS*, hence a positive fraction, is large, which is enough to bound
the expected number of smooth marks in the box.  It also does not depend
on the relative sizes of the $S_j$: shrinking the higher coefficients
cannot lower the bound coming from $a_0$.  This is the precise sense in
which the third variable is not cheap.

---

## 5. Relation to the dimension and cost notes

1. **The dimension memo's A1 has two halves.**  The width half
   ($\beta=d_f$) survives for a genuine field norm; the coefficient half
   ($M^{1+2H}$) fails by a factor $M^{1+2H}$ already at degree two.  The
   $r=3$ numbers $1.679895/1.817121$ are correct for the ternary A1
   object of `research/terminal-3d-form.md` §3, but that object is not a
   field norm.

2. **The cost note's $h=1/2$ row is the hybrid, and $h_{\rm eff}=1$ is
   the genuine power-basis form.**  With $h=1/2$ the loss is
   $\kappa g/3+3/(3\kappa b)$ for $H=0$, giving $9^{1/3}$ guarded and
   $1.923$ thin; this is the linear-rational hybrid (3.3).  The genuine
   three-variable form has both sides $M^2$, so the total coefficient
   exponent is $4$ at $H=0$, i.e. the effective parameter in
   $J=(2+2h_{\rm eff})/(3\kappa b)+\kappa g/3$ is $h_{\rm eff}=1$; the
   value is $12^{1/3}$ guarded and $2.116535$ thin.  The $h=0$ row
   ($1.817$) is the small-unit form (A6′), not the power basis.

3. **The genuine model is worse.**  If the rational form is also
   quadratic, $G=a-bm-cm^2$, both sides get $M^2$ and the guarded value
   is $12^{1/3}=2.289428$; this is the value in
   `research/terminal-3d-form.md` Proposition 2.  The hybrid's $9^{1/3}$
   is the most favourable normalization; either way the conclusion is
   negative.

4. **The anisotropy is dominated.**  The dimension memo's free-width gain
   comes from taking $g=2/r$.  For the genuine quadratic form the thin
   value is $2.116535$, and the guard $g\ge1$ forces $2.289428$; for the
   hybrid the thin value is $1.923$ (a tie), and the guard forces
   $2.080084$.  The anisotropic $c$-box cannot lower $g$ because the norm
   bound (4.1) uses the $a$-side, which is also the coordinate that must
   exceed $\ell$ for the lattice count.  A rank-3 lattice whose forms
   factor through a binary projection is either a fibre (2D in disguise,
   $1.923$) or an injective lift of effective width $g_s=3g/2$, which
   costs $9^{1/3}=2.080$ (`research/terminal-3d-form.md` §4); it also does
   not improve the floor.

5. **What would restore $1.817$ or $1.6799$.**  A genuine three-dimensional
   coefficient space with coefficient height $M^{1+2H}$ and field
   structure.  The power basis cannot supply it (Lemma 1); a small
   algebraic integer $\varepsilon$ in the third direction can, because
   then the basis $(1,\theta,\varepsilon)$ has Mahler height $M$ rather
   than $M^2$.  This is assumption (A6′) of
   `research/terminal-3d-cost.md`, and it is not proved for the paper's
   field law.  The small *coefficient* $c$ is not a substitute: it is an
   integer multiplying $\theta^2$, and the resultant's coefficient
   $f_d^2$ is unaffected by its size.

6. **The headline is untouched.**  The terminal row is below the r44
   maximum $1.9431416\ldots$, so no change here moves the paper's
   headline.  The note changes only the terminal floor's interpretation.

---

## 6. Reproduction

The constants and the exact coefficient identities were checked with the
script below (Python 3; SymPy for the identities, no repository files
touched).

```python
import sympy as sp

# ---- exact resultant identities ----
T, a, b, c = sp.symbols('T a b c', real=True)
# integer polynomial with f_d = 10^4 and f_0 = 48384
f = sp.expand(10**4 * sp.prod([T - sp.Rational(k, 5) for k in (6, 7, 8, 9)]))
fd = sp.LC(f, T)
P2 = sp.expand(a - b*T - c*T**2)
F2 = sp.expand(sp.resultant(f, P2, T))
F1 = sp.expand(sp.resultant(f, a - b*T, T))
f0 = f.subs(T, 0)
assert f0 == 48384 and fd == 10**4
assert sp.simplify(F2.subs(c, 0)/F1) == fd           # F2(a,b,0) = f_d F1
assert sp.Poly(F2, a).LC() == fd**2                  # [a^d] F2 = f_d^2
assert sp.Poly(F2, b).LC() == fd*f0                  # [b^d] F2 = f_d f_0
assert sp.Poly(F2, c).LC() == f0**2                  # [c^d] F2 = f_0^2

# ---- constants ----
c2   = (64/9)**(1/3)      # 1.9229994270765445  binary 2D / quadratic thin
c6   = 6**(1/3)           # 1.8171205928321397  binary 3D guarded (A1 object)
c3f  = (128/27)**(1/3)    # 1.6798947331931642  binary 3D thin
n9   = 9**(1/3)           # 2.080083823051904   hybrid (linear rational) guarded
n12  = 12**(1/3)          # 2.289428485106664   genuine three-variable guarded
q3f  = (256/27)**(1/3)    # 2.116534735957599   genuine three-variable thin
assert abs(n9 - 2.080083823051904) < 1e-12
assert abs(n12 - 2.289428485106664) < 1e-12
assert n9 > c2 and n12 > c2 and q3f > c2

# ---- guarded equality points ----
# hybrid: J = k g/3 + 1/(k b), g=1, supply 2b = J
b = 3**(-1/3); k = 3**(2/3); J = 2*b
assert abs(k/3 + 1/(k*b) - J) < 1e-12
assert abs(2*b - J) < 1e-12
assert abs(b + J - n9) < 1e-12

# genuine power basis: J = k g/3 + 4/(3 k b), g=1, supply 2b = J
b2 = (4/9)**(1/3); k2 = 12**(1/3); J2 = 2*b2
assert abs(k2/3 + 4/(3*k2*b2) - J2) < 1e-12
assert abs(2*b2 - J2) < 1e-12
assert abs(b2 + J2 - n12) < 1e-12

# r=3 A1 object (not a genuine 3-variable field norm)
print("A1-object r=3:", (128/27)**(1/3), 6**(1/3))
# genuine degree-k mark, r=k+1, H=0
for k in range(2, 6):
    A = 2*k
    print(k, "thin", (64*A/(9*(k+1)))**(1/3), "guarded", (3*A)**(1/3))
```

A direct numerical minimisation of $c=b+J$ under $(3g-1)b\ge J$ and
$g\ge1$ reproduces $9^{1/3}=2.080084$ for the hybrid loss
$J=\kappa g/3+1/(\kappa b)$, and $12^{1/3}=2.289428$ for the genuine
loss $J=\kappa g/3+4/(3\kappa b)$, to $10^{-6}$.  Allowing an
anisotropic $c$-box gives values above $2.11$ for the hybrid and
above $2.29$ for the genuine form, i.e. is strictly dominated.

---

## 7. Status ledger

| Step | Status | Where |
|---|---|---|
| $F_k=f_d^k\prod P(\theta_i)$ and $[a_j^d]F_k=f_d^{k-j}f_0^j$ | **[elementary]** | Lemma 1 |
| $F_2(a,b,0)=f_dF_1(a,b)$ | **[elementary]** | Lemma 1 |
| RMS lower bound (4.1) | **[elementary]** given $f$ | Corollary 2 |
| $S/M\to0$ at the terminal scale; no nonzero integer in $|c|\le S/M$ | **[elementary]** | §2.1 |
| $|F_2(a,b,1)|\asymp M^{2(1+2H)}B^{dg}$ | **[elementary]** / **[heuristic]** for the typical size | §2.1 |
| anisotropic box is dominated | **[elementary]** | §2.2 |
| $\varepsilon$-scaling cannot change $f_d^2$ | **[elementary]** | §2.3 |
| quadratic losses (3.2)–(3.3) | **[heuristic]** (Dickman) | §3.1 |
| $J_k$ and the barrier constants (3.7)–(3.8) | **[elementary]** given the accounting | §3.3 |
| general-$k$ barrier (4.4)–(4.5) | **[elementary]** given (4.1) | Proposition 3 |
| genuine 3D field norm lowers the floor | **false** | this note |
| $1.679895/1.817121$ for a field norm | **requires A6′ or a non-norm object** | §5 |

The load-bearing step is the resultant identity (1.3): the degree-two
homogenization multiplies the binary form by $f_d$, and the factor is
visible at $c=0$.  No choice of a small integer $c$ can remove it.  The
only escape is to change the *basis element* (a small algebraic integer),
which is a different and unproved hypothesis.

---

### Files

* `research/terminal-dimension-barrier.md` — A1, Propositions 1 and 3, the
  free and guarded barriers.
* `research/terminal-3d-form.md` — the ternary A1 object and the
  power-basis quadratic barrier.
* `research/terminal-3d-cost.md` — the $h=1/2$ row and assumption (A6′).
* `research/a1-adversarial.md`, `research/terminal-dimension-exact.md` —
  independent derivations of the power-basis $M^{k(1+2H)}$ exponent and
  the guarded rows $12^{1/3},18^{1/3},\dots$; the present note adds the
  small-coefficient optimisation and the hybrid (linear-rational)
  row $9^{1/3}$.
* `research/coppersmith-mnfs-constant.md` — the $M B^{dg}$ trade-off in the
  same units.
* `research/paper-t3-hybrid-check.md`, `research/r44-box-geometry.md` — why
  the terminal row does not move the headline.
* `/tmp/opencode/paper-t3-310.tex` (read-only) — the terminal-step
  statement and Proposition 4.

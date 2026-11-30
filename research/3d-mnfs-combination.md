# The 3D terminal box and the MNFS fan: joint trade-off and the nondegeneracy obstruction

**Status.** This is a model-relative accounting note. It combines the two
improvements proved/estimated elsewhere in the repository:

* the $r$-dimensional terminal box of `research/terminal-dimension-barrier.md`,
  whose guarded floor is $6^{1/3}=1.817120593$ for $r\ge3$, **conditional on
  A1** (the algebraic norm grows with the field degree, not the box
  dimension) and on A6 (existence of an $r$-variable form with that norm);
* the Coppersmith multiple-number-field sieve (MNFS) fan of
  `research/coppersmith-mnfs-constant.md`, coefficient
  $((92+26\sqrt{13})/27)^{1/3}=1.901883612$.

None of the constants below is a proved factoring bound. The $6^{1/3}$ and
the $1.9018836$ are heuristic NFS estimates inside stated cost models; the
$1.9431417$ r44 coefficient is not used here. The note separates what is
elementary algebra (given the model) from what is a Dickman / independence /
existence assumption. In particular, no constant below is claimed without its
norm and supply assumptions.

**Important reconciliation with the concurrent 3D notes.** The companion
notes `research/terminal-3d-form.md` and `research/terminal-3d-cost.md`
show that the literal A1 coefficient hypothesis is **false for genuine
power-basis field norms**: the natural three-coordinate form has rational
height $M^{r-1}$ and algebraic height $M^{(r-1)(1+2H)}$, so the genuine
$r=3$ guarded value is $12^{1/3}=2.289428$, above the 2D $1.923$. A
ternary form satisfying the literal A1 sizes exists, but for $d_f>3$ it is
not the norm form of a degree-$d_f$ field: it has no prime ideals, no child
labels and no square certification. Its $6^{1/3}$ is an **accounting**
value, not a terminal NFS relation. The present note therefore labels the
A1t model (A1 algebraic size plus a two-variable rational side) as an
**accounting model**; the $1.722207$ and $1.817121$ below are accounting
values for that model, not genuine NFS constants. The best genuine combined
constant in this note is the concrete 2D fan, $1.9018836$.

---

## 0. Units and the two ledgers

### 0.1 The NFS scale

Put
$$
D=\Bigl(\frac{\log N}{\log\log N}\Bigr)^{1/3},\qquad
H=D\log\log N=(\log N)^{1/3}(\log\log N)^{2/3},
$$
so $\log N=D^2H$. Let the field degree be $d=\delta D$ and
$M=\lfloor N^{1/d}\rfloor$, so
$$
\log M=\frac{\log N}{d}=\frac{D H}{\delta}.
$$
A box coordinate of size $e^{vH}$ and a factor-base cutoff $e^{bH}$ are
written $e^{vH}$ and $e^{bH}$; if the cutoff is $B=2^{e_B}$ with
$\log B\sim bH$, the coordinate is $B^{g}$ with $v=gb$. A quantity of
coefficient $x$ is $e^{(x+o(1))H}$.

The MNFS split has a rational cutoff exponent $r$, a per-field algebraic
cutoff $a$, a common upper cutoff $b=\max(r,a)$, and a fan of
$e^{(\eta+o(1))H}$ fields. At the fan optimum $r=b$ and $\eta=b-a$.

### 0.2 Ledger B: the fan ledger

This is the ledger in which $1.9018836$ is derived. Let the box have
dimension $R$ (the letter $r$ of the barrier note is written $R$ here to
avoid a clash with the rational cutoff $r$). Its coordinate scale is
$e^{vH}$, its volume $e^{RvH}$. The rows are

$$
\begin{aligned}
\text{(scan)}\quad & C\ge Rv,\\
\text{(field tests)}\quad & C\ge Rv-s_R+\eta,\\
\text{(sparse solve)}\quad & C\ge 2c,\qquad c=\max(r,a+\eta),\\
\text{(supply)}\quad & Rv\ge a+J,\\
\text{(guard)}\quad & v\ge b\ \text{(full)}\quad\text{or}\quad v\ge a\ \text{(split)},\\
& J=s_R+s_A,\qquad r=b,\qquad \eta=b-a .
\end{aligned}
\tag{0.1}
$$

The column exponent is $c=b$ because $r=b$ and $a+\eta=b$. The "field
tests" row counts the $e^{Rv-s_R+\eta}$ algebraic tests on the rationally
eligible points; the "sparse solve" row is the usual quadratic charge in the
column count. The "supply" row is the net number of relations after the
rational and algebraic smoothness filters and the fan bonus. Explicitly, the
yield is $e^{(Rv-s_R-s_A+\eta)H}$, it must be at least the column exponent
$e^{bH}$, and $\eta=b-a$; hence
$$
Rv-J+\eta\ge b
\iff Rv-J+b-a\ge b
\iff Rv\ge a+J .
\tag{0.2}
$$
This is the MNFS mechanism in one line: the fan bonus $\eta$ cancels the
column exponent $b$ and leaves the algebraic cutoff $a$.

The two guards are different physical conditions. The **full guard**
$v\ge b$ is the barrier note's $g\ge1$ against the common cutoff $b$. The
**split guard** $v\ge a$ is against the algebraic request prime, whose norm
is $e^{aH}<e^{bH}$; it is the guard that the fan's split $a<b$ makes
available.

### 0.3 Ledger A: the raw-draw ledger

The barrier note uses a different functional: the terminal row costs
$C=b+J$ (sieve base plus raw draws), the supply is $(Rg-1)b+\eta\ge J$, and
the guard is $g\ge1$. For the single-field A1 model this gives the known
$1.923$ at $R=2$ and $6^{1/3}$ at $R\ge3$. Ledger A and Ledger B agree at
$R=2$ when $a=b$; they differ once the fan splits $a<b$ or the box is
$R\ge3$. The fan's $1.9018836$ is a Ledger B constant, so the joint
optimization below is done in Ledger B; §6 records the Ledger A check.

---

## 1. The fan at $R=2$: the exact $1.9018836$

Take $R=2$, $a=tb$ with $0<t\le1$, $r=b$, and the two-dimensional box
$v=b$ (the guard is tight). The heights are the standard binary NFS ones:

$$
\text{rational } a-bm:\ \frac1\delta,
\qquad
\text{algebraic } F(a,b):\ \frac1\delta+\delta v
\quad\text{(on the }DH\text{ scale)}.
$$

The Dickman losses are
$$
s_R=\frac{1}{3\delta b},\qquad
s_A=\frac{1/\delta+\delta v}{3a}
=\frac{1}{3\delta a}+\frac{\delta v}{3a},
\qquad J=s_R+s_A.
\tag{1.1}
$$

The supply $2v\ge a+J$ with $2v=C=a+J$ and $b=C/2$, $a=tC/2$ becomes
$$
C\Bigl(1-\frac t2\Bigr)
\ge \frac{2(1+1/t)}{3\delta C}+\frac{2\delta}{3t\cdot2}.
$$
AM–GM over $\delta$ gives
$$
C^3\ge \frac{8(1+t)}{9t^2(1-t/2)^2}.
\tag{1.2}
$$
The right side is minimised at
$$
t_*=\frac{\sqrt{13}-1}{3}=0.8685170918\ldots,
\qquad
C^3=\frac{92+26\sqrt{13}}{27}=6.8794197467\ldots,
$$
so
$$
C_{\rm MNFS}=\Bigl(\frac{92+26\sqrt{13}}{27}\Bigr)^{1/3}
=1.9018836118\ldots .
\tag{1.3}
$$

The equality point is
$$
\delta=1.4017532353,\quad
b=r=0.9509418059,\quad
a=0.8259092118,\quad
\eta=0.1250325942,
$$
$$
s_R=0.2500651883,\quad s_A=0.8259092118,\quad J=1.0759744001.
$$
The rows of (0.1) are: scan $2v=1.9018836=C$; field tests
$2v-s_R+\eta=1.7768510<C$; sparse solve $2b=1.9018836=C$; supply
$a+J=1.9018836=C$; guard $v=b$ tight. Thus the $R=2$ fan has scan, sparse
solve and supply all tight, and the field test slack. The sparse-solve row
is tight at both $R=2$ points and slack at every $R\ge3$ point below.

**Status.** (1.2)–(1.3) are **[elementary]** given (1.1); (1.1) is
**[heuristic]** (Dickman with uniform remainders and independence of the
rational and algebraic events), as in
`research/coppersmith-mnfs-constant.md` §2.3 and §4.

---

## 2. The box at $R\ge3$ and the meaning of A1

### 2.1 The barrier's A1 model

The barrier note assumes (A1):
$$
|F|\asymp M^{1+2H}B^{\beta g},\qquad \beta=d_f=\kappa D^{1/3},
\tag{2.1}
$$
with $\beta$ independent of $R$. In the present units $M^{1+2H}$ is the
coefficient-height factor and $\beta g$ is the degree-width factor. With
$H=0$ for the moment, (2.1) is
$$
|F|\asymp M\,B^{d v},
\tag{2.2}
$$
i.e. the algebraic norm is $M^1B^{dv}$, **independent of the number $R$ of
box coordinates**. The rational side is kept at $a-bm$, height $M^1$.

Under (2.2) the loss is
$$
J=\frac{1}{3\delta b}+\frac{1}{3\delta a}+\frac{\delta v}{3a}
\quad\text{(Ledger B, A1, two-variable rational side)},
\tag{2.3}
$$
and the supply is $Rv\ge a+J$. With the full guard $v\ge b$, the optimum
sets $v=b$ and $a=b$ (the fan is inactive), giving
$$
C=\Bigl(\frac{8R^3}{9(R-1)^2}\Bigr)^{1/3}.
\tag{2.4}
$$
For $R=3$ this is $6^{1/3}=1.817120593$; for $R=4$ it is
$(512/81)^{1/3}=1.848963398$; for $R=5$ it is
$(1000/144)^{1/3}=1.907857071$. The minimum over $R\ge2$ is at $R=3$:
$6^{1/3}$. This is the barrier note's guarded floor for the **A1 accounting
object**, with the fan inactive ($\eta=0$, $a=b$). For a genuine power-basis
field norm the same computation gives $12^{1/3}=2.289428$ instead
(`terminal-3d-form.md` §2.5). (In Ledger A the A1 accounting model gives
$6^{1/3}$ for every $R\ge3$; the difference is the $2b$ versus $b+J$ cost
functional.)

### 2.2 The natural norm form has $M^{R-1}$, not $M^1$

The assumption (2.1) is not what the obvious $R$-variable lift gives. Let
$K=\mathbb Q(\alpha)$, $f(\alpha)=0$, $f(m)\equiv0\pmod N$, and take the
element
$$
\beta(x)=\sum_{i=1}^{R}x_i\alpha^{i-1},\qquad
L(x)=\sum_{i=1}^{R}x_i m^{i-1}.
$$
If $L(x)\equiv0\pmod N$ then $\beta(x)\equiv0\pmod N$, so
$F(x)=\operatorname{Norm}(\beta(x))$ is a valid algebraic side with rational
side $L$. But the conjugates of $\alpha$ have size
$|\alpha_j|\asymp M^{1/d}$, so
$$
|\beta_j|\asymp e^{vH}\max(1,|\alpha_j|^{R-1}),
\qquad
|F|\asymp B^{dv}M^{R-1}.
\tag{2.5}
$$
Equivalently, on the $DH$ scale the algebraic height is
$$
\frac{R-1}{\delta}+\delta v,
\qquad
\text{rational height } \frac{R-1}{\delta}.
\tag{2.6}
$$
So the natural nondegenerate $R$-variable lift has **both** $M$-heights
multiplied by $R-1$. For $R=3$ this is $M^2$; A1 fails by $M^{R-2}$.

The corresponding Ledger B loss is
$$
J=\frac{R-1}{3\delta}\Bigl(\frac1b+\frac1a\Bigr)+\frac{\delta v}{3a}.
\tag{2.7}
$$
With the full guard $v=b$ and $a=b$, (2.7) is
$J=2(R-1)/(3\delta b)+\delta/3$, and the optimum is
$$
C=\Bigl(\frac{8R^3}{9(R-1)}\Bigr)^{1/3}.
\tag{2.8}
$$
For $R=2,3,4,5$ this is $1.922999$, $12^{1/3}=2.289428$,
$(512/27)^{1/3}=2.666667$, $(1000/36)^{1/3}=3.028534$. The constants
**increase** with $R$; the box gain of (2.4) was entirely due to A1
suppressing the $M^{R-1}$ factor. This is the first form of the conflict.

### 2.3 A genuine $R$-dimensional rational side makes it worse

If the box is $R$-dimensional and the rational value is a genuine
$R$-variable linear form $L=\sum x_i m^{i-1}$, the rational height is
$(R-1)/\delta$, not $1/\delta$. Keeping A1 only on the algebraic side gives
$$
J=\frac{R-1}{3\delta b}+\frac{1}{3\delta a}+\frac{\delta v}{3a},
\tag{2.9}
$$
and with the full guard $v=b$, $a=b$,
$$
J=\frac{R}{3\delta b}+\frac{\delta}{3},
\qquad
C=\Bigl(\frac{4R^4}{9(R-1)^2}\Bigr)^{1/3}.
\tag{2.10}
$$
For $R=3$ this is $9^{1/3}=2.080084$; $R=4$ is $2.329548$; $R=5$ is
$2.589360$. Again no gain: the rational height growth eats the box gain.

So the $6^{1/3}$ of §2.1 requires **both** A1 on the algebraic side **and** a
two-variable rational side (height $1/\delta$). That is exactly the hybrid
model used in §4.3. The next section asks whether a genuine 3D rational
form can supply the missing third dimension without paying the height.

---

## 3. Can a 3D rational form coexist with the fan?

### 3.1 The linear-form lift: yes, formally

Let $L_1,L_2$ be linear forms in $R$ variables with $O(1)$ integer
coefficients, for example
$$
L_1=x_1+c_3x_3+\cdots+c_Rx_R,\qquad
L_2=x_2+d_3x_3+\cdots+d_Rx_R,
\qquad c_i,d_i\in\{0,\pm1\}.
$$
For a fan polynomial $f^{(i)}(X,Y)$ with common root $m$ mod $N$
($f^{(i)}(m)\equiv0\pmod N$), put
$$
F^{(i)}(x)=f^{(i)}\bigl(L_1(x),L_2(x)\bigr),
\qquad
G(x)=L_1(x)-m\,L_2(x).
\tag{3.1}
$$
If $G(x)\equiv0\pmod N$, then $L_1\equiv mL_2\pmod N$, hence
$$
F^{(i)}(x)=f^{(i)}(L_1,L_2)\equiv f^{(i)}(mL_2,L_2)
=L_2^{d}f^{(i)}(m)\equiv0\pmod N.
$$
So the relation holds in every fan field, the rational side is the single
linear form $G$, and the algebraic sides are the $F^{(i)}$.

The heights are the standard ones:
$$
|G(x)|\asymp M\,e^{vH},\qquad
|F^{(i)}(x)|\asymp M\,e^{d vH}
$$
because $f^{(i)}$ has coefficients of height $M$ and $L_1,L_2\asymp e^{vH}$.
So the **linear-form lift realises A1 with a genuine $R$-variable rational
form**. This answers the formal part of the question: the fan does not force
$R=2$ by an algebraic identity; a 3D rational form $G=L_1-mL_2$ coexists with
the fan.

### 3.2 The degeneracy: the extra dimensions are repeated values

The catch is that $(L_1,L_2)$ is a map from $R$ coordinates to $2$
coordinates. Its kernel has dimension $R-2$. On a box of side $e^{vH}$, each
value pair $(L_1,L_2)$ has $e^{(R-2)vH}$ preimages, and all of them give
**the same** $G$ and the same $F^{(i)}$. The supply count $e^{Rv-a}$ of
(0.1) counts those preimages as independent trials, but the smoothness
events are perfectly correlated across a fibre. The effective number of
distinct value pairs is only $e^{2vH}$, and the honest supply is
$e^{2v-a}$, not $e^{Rv-a}$.

Thus the linear-form lift is a **degenerate** $R$-dimensional box: it has the
right values and the right heights, but it does not have $R$-dimensional
supply. To get the supply gain one needs the algebraic form to depend on a
third direction in a way that changes the value, not just through the two
linear combinations $L_1,L_2$.

### 3.3 The nondegeneracy obstruction (A6)

A genuine $R$-dimensional lift needs a third basis direction $\theta_3$ in
the order $\mathbb Z[\alpha]$, independent of $1,\alpha$. Write the element
as $\beta=L_1-L_2\alpha+x_3\theta_3+\cdots$. Two things can happen.

* If $\theta_3$ is a **small** algebraic integer (conjugates $O(1)$), the
  algebraic norm stays $M^1B^{dv}$, but its reduction $\theta_3(m)\bmod N$
  is a typical residue of size $\asymp N$. The rational side
  $G=L_1-mL_2+x_3\theta_3(m)$ then has height $N=e^{D^2H}$, which is far
  larger than $M=e^{DH/\delta}$. The rational smoothness loss becomes
  $\asymp D/(3r)$, not $1/(3\delta r)$.
* If $\theta_3$ is chosen so that $\theta_3(m)$ is $O(M)$ (to keep the
  rational height at $M^1$), then $\theta_3$ must involve $\alpha^2$ or a
  larger power, and its conjugates are $\asymp M^{2/d}$ or larger. The
  algebraic norm acquires at least $M^2$, i.e. (2.5) with $R=3$.

The natural basis $\theta_3=\alpha^2$ is the second case at its cheapest:
both heights become $M^2$ (2.6). The linear-form lift is the first case with
$\theta_3$ eliminated: it keeps $M^1$ but is degenerate. There is no known
construction that gives both $M^1$ and nondegeneracy for $R\ge3$. That is
exactly assumption A6 of the barrier note, and it is a genuine arithmetic
obstruction, not a bookkeeping choice.

**The field-norm half of A6.** Even a nondegenerate polynomial form with the
A1 sizes need not be a **field norm**. The companion note
`research/terminal-3d-form.md` §3 constructs a ternary form
$F=F_0+2GR$ that satisfies the literal A1 and A6 size statements, but for
$d_f>3$ it is not the norm form of a degree-$d_f$ field: it has no prime
ideals, no child labels, and no square certification, and a generic ternary
form has a nonlinear congruence $F\equiv0\pmod\ell$ rather than a
degree-one prime ideal. So A6 splits into two statements:

* **(A6-size)** an $R$-variable form with the A1 heights;
* **(A6-field)** the form is a norm from a degree-$d_f$ field with the
  prime-ideal and square structure needed by the descent.

The natural power basis satisfies (A6-field) and fails (A6-size) by
$M^{R-2}$; the ternary object satisfies (A6-size) and fails (A6-field). No
construction in these notes satisfies both for $R\ge3$. This is why the
$6^{1/3}$ and the $1.722207$ below are **accounting** values: they are the
values of the A1t size model, not of a realizable terminal NFS relation.

**Status.** The height computations (2.5)–(2.6) and the two alternatives in
§3.3 are **[elementary]** given the norm/resultant bounds. The statement
that no construction achieves both (A6-size) and (A6-field) is
**[heuristic/open]**; the power-basis failure is **[elementary]**
(`terminal-3d-form.md` Lemma 1), the ternary failure of the field structure
is **[structural]**. What is proved is the trade-off: the natural
nondegenerate lift pays $M^{R-1}$, the degenerate lift pays no height but
has no $R$-dimensional supply, and the ternary A1 object is not a field
norm.

### 3.4 What the fan fixes

The fan does not fix the box dimension at $2$ by a formal identity. It fixes
the **rational side** at two variables $a-bm$: the shared rational value of
the fan is a linear form in the two coordinates $(a,b)$, and the fan's gain
is the cancellation of $\eta$ between the yield and the column count. If one
insists on a genuine $R\ge3$ algebraic side, one must either accept the
$M^{R-1}$ norm (natural field norm, worse) or satisfy both (A6-size) and
(A6-field). The only object found that satisfies (A6-size) is the ternary
form, and it fails (A6-field). So the concrete genuine model is $R=2$ and
§1 is the best. Under the A1t **accounting** model the combined formula of
§4.3 is well defined, and it is reported as an accounting value, not as a
terminal NFS relation.

---

## 4. The joint ledger

We now optimise (0.1) in the three norm models. All use Ledger B, the split
$r=b$, $a=tb$, $\eta=b-a$, and the two guards of (0.1).

### 4.1 The three models

$$
\begin{aligned}
\text{(N) natural:}\quad
J&=\frac{R-1}{3\delta}\Bigl(\frac1b+\frac1a\Bigr)+\frac{\delta v}{3a},\\
\text{(A1g) A1 algebraic, genuine }R\text{-dim rational:}\quad
J&=\frac{R-1}{3\delta b}+\frac{1}{3\delta a}+\frac{\delta v}{3a},\\
\text{(A1t) A1 algebraic, 2D rational }a-bm:\quad
J&=\frac{1}{3\delta}\Bigl(\frac1b+\frac1a\Bigr)+\frac{\delta v}{3a}.
\end{aligned}
\tag{4.1}
$$
Here $s_R$ is respectively $(R-1)/(3\delta b)$, $(R-1)/(3\delta b)$,
$1/(3\delta b)$. The supply is $Rv\ge a+J$, the rows are (0.1), and the
column exponent is $b$.

**Only (N) is a genuine field norm.** The power-basis norm of
`terminal-3d-form.md` has exactly the (N) heights (2.5)–(2.6), and its
$R=3$ guarded value is $12^{1/3}=2.289428$. The models (A1g) and (A1t) keep
the literal A1 size on the algebraic side but are the ternary accounting
object of `terminal-3d-form.md` §3: they are not norm forms with prime
ideals and a square step. The tables below therefore separate the genuine
(N) row from the accounting (A1g)/(A1t) rows.

### 4.2 Full guard $v\ge b$

At the optimum the fan is inactive: $a=b$, $\eta=0$, $v=b$. The constants
are the closed forms of §2:

| model | $R=2$ | $R=3$ | $R=4$ | $R=5$ |
|---|---:|---:|---:|---:|
| N: $\bigl(\frac{8R^3}{9(R-1)}\bigr)^{1/3}$ | 1.922999 | 2.289428 | 2.666667 | 3.028534 |
| A1g: $\bigl(\frac{4R^4}{9(R-1)^2}\bigr)^{1/3}$ | 1.922999 | 2.080084 | 2.329548 | 2.589360 |
| A1t: $\bigl(\frac{8R^3}{9(R-1)^2}\bigr)^{1/3}$ | 1.922999 | **1.817121** | 1.848963 | 1.907857 |

The $R=2$ entry of each row is the single-field common-cutoff value
$(64/9)^{1/3}=1.922999$; the $R=2$ fan improves it to $1.9018836$ (the
sparse-solve row is tight there and $a<b$). For $R\ge3$ the fan is
inactive in all three models. Only the accounting A1t row gives a gain,
and its minimum is at $R=3$: $6^{1/3}=1.817121$. The genuine field-norm
row (N) has no gain; its minimum is the $R=2$ fan.

**Why the fan is inactive.** At $v=b$ and $a=b$, the supply is
$(R-1)b\ge J$. For $R=3$ it is tight; reducing $a$ increases $J$ and the
supply right side $a+J$, so $a<b$ is infeasible. For $R\ge4$ it is slack,
but the cost $C=Rb$ is minimised by lowering $b$ until the supply is tight
again, and at that point $a=b$. Hence the full guard and the split
$a<b$ compete for the same slack, and the guard wins.

### 4.3 Split guard $v\ge a$

Now the incoming prime is the algebraic one, of norm $e^{aH}$, and the box
may be thinner than $b$. This is the guard the fan's split makes available.
The optimiser of (0.1) with all rows gives:

| model | guard | $R=2$ | $R=3$ | $R=4$ | $R=5$ |
|---|---|---:|---:|---:|---:|
| N | split | 1.901884 | 2.169845 | 2.489460 | 2.794821 |
| A1g | split | **1.901884** | 1.912931 | 2.000000 | 2.109961 |
| A1t | split | 1.901884 | **1.722207** | 1.726095 | 1.760627 |

The N and A1g rows are minimised at $R=2$ (the fan), with $R=3$ already
worse. The A1t row is minimised at $R=3$, at $C=1.7222070367$; $R=4$ is
$1.726095$, $R=5$ is $1.760627$, $R=6$ is $1.804011$, $R=8$ is $1.895309$,
$R=10$ is $1.983128$, and the sequence keeps increasing for larger $R$.
The split guard therefore gives an **accounting** combined gain only in the
A1t model, and only at $R=3$. The genuine field-norm row (N) has no gain:
its best value is the $R=2$ fan, $1.9018836$, and its $R=3$ values are
$2.169845$ (split) and $2.289428$ (full).

---

## 5. The split-guard optimum at $R=3$

At the A1t, $R=3$, split-guard point all four active rows are tight:

$$
v=a,\qquad
\eta=b-a=s_R=\frac{1}{3\delta b},\qquad
3v=a+J,\qquad
C=3v.
\tag{5.1}
$$

The equality point is
$$
a=v=\frac C3=0.5740690122\ldots,\quad
b=0.8219462897\ldots,\quad
\delta=1.6360575957\ldots,
$$
$$
t=\frac ab=0.6984264294\ldots,\quad
\eta=s_R=0.2478772774\ldots,
$$
$$
J=2a=1.1481380245\ldots,\quad
s_A=J-s_R=0.9002607470\ldots,
$$
and the cost is
$$
C=1.7222070367\ldots .
\tag{5.2}
$$
The rows are: scan $3v=C$; field tests $3v-s_R+\eta=C$; sparse solve
$2b=1.6438925793<C$ (slack); supply $a+J=C$; guard $v=a$ tight.

The value is characterised exactly. Put $y=C^3$. Then $y$ is the largest
real root of the irreducible cubic
$$
16y^3-24y^2-345y+256=0,
\tag{5.3}
$$
numerically $y=5.1080610372$, so
$$
C=1.7222070367\ldots .
$$
The cubic follows by eliminating $s=b-a$ from the two equations
$$
2as+s^2+\frac{a}{9(a+s)s}=2a^2,
\qquad
2(a+s)=\frac{a(2s+a)}{9(a+s)^2s^2},
\tag{5.4}
$$
the first being the supply/field-test identity and the second the
stationarity condition $\partial/\partial s=0$ at fixed $a$.

The mechanism is the fan's split. The algebraic cutoff $a=0.574$ is below
the rational cutoff $b=0.822$, so the box can be as thin as $v=a$ while
still satisfying the algebraic congruence guard. The fan size is
$\eta=0.248$, and the field-test row is exactly saturated: a larger fan
would exceed the scan budget. The rational height stays $M^1$ (A1t), so the
rational loss $s_R=0.248$ is small. The algebraic loss
$s_A=0.900$ is the dominant term, and the supply is balanced against it by
$J=2a$.

This is the **ternary accounting object** of `terminal-3d-form.md` §3, with
the fan's two-variable rational side. It satisfies the literal A1 size
statement but is not the norm form of a degree-$d_f$ field: there are no
prime ideals, no child labels and no square certification. The value
$1.722207$ is therefore an accounting value for the A1t model, not a
terminal NFS relation. The genuine field-norm model (N) does not have this
point; its split-guard $R=3$ value is $2.169845$.

**Contrast with the paper's thin-box values.** The barrier note's free
$R=3$ **A1/ternary** value $(128/27)^{1/3}=1.679895$ used $v<b$ against the
common cutoff and was rejected because the pointwise lattice count fails
at $g<1$. (The genuine power-basis field norm has thin value
$(256/27)^{1/3}=2.116535$, already above $1.923$; see
`terminal-3d-form.md` §2.4.) The
present $1.722207$ uses $v=a$, i.e. $g=1$ against the **actual algebraic
request prime** $a<b$, not against the common $b$. It is at the boundary of
the pointwise count for the modulus $a$ (main term and error both
$e^{(R-1)a}$), exactly as the barrier's $6^{1/3}$ is at the boundary for
$b$. It therefore needs the same average-supply assumption A3 as the
$6^{1/3}$, not the stronger thin-box equidistribution that the $1.679895$
would need. If one demands a strict margin $v>a$, the infimum (5.2) is
approached but not attained; the constant increases continuously from
$1.722207$.

**Side condition.** This is the value of the **algebraic terminal row**,
because the split guard is taken against the algebraic request prime $a$.
If the same step is entered with a rational request prime (the shared
$a-bm$ side), the guard is $v\ge b$ and the A1t ledger gives
$6^{1/3}=1.817121$ with the fan inactive. A terminal A1t **accounting**
ledger that must service both sides therefore has coefficient at least
$\max(1.722207,1.817121)=1.817121$; the $1.722207$ is the best algebraic-row
accounting value, not the whole ledger's maximum. For the **genuine**
field-norm ledger the corresponding maximum is $2.289428$ (full guard) or
$2.169845$ (split guard), both above $1.9018836$.

---

## 6. Ledger A check, and $m$ shared pairs versus the fan

### 6.1 Ledger A

Replacing the Ledger B cost by the raw-draw cost $C=b+J$ and the supply by
$(Rg-1)b+\eta\ge J$, the same three models give:

| model | $R=2$ | $R=3$ | $R=4$ | $R=5$ |
|---|---:|---:|---:|---:|
| N | 1.922999 | 2.289428 | 2.620741 | 2.884499 |
| A1g | 1.922999 | 2.080084 | 2.289428 | 2.466212 |
| A1t | 1.922999 | **1.817121** | **1.817121** | **1.817121** |

In Ledger A the fan is inactive at every optimum ($a=b$), and the A1t row
reproduces the barrier's $6^{1/3}$ for all $R\ge3$. The split-guard Ledger A
optimisation also returns $a=b$: the raw-draw functional does not have the
$2b$ sparse row that makes the $R=3$ split point in Ledger B. So the
$1.722207$ is specifically a Ledger B (scan/column) phenomenon. Both ledgers
agree that the A1 accounting box plus fan cannot beat $6^{1/3}$ once the fan
is required to be inactive; Ledger B additionally has the active-fan
accounting value $1.722207$.

### 6.2 Fixed $m$ shared pairs

The barrier note's $m$ is a fixed number of rational/algebraic pairs sharing
one box, with all $m$ required smooth. Then $J_m=mJ$, the supply is
$Rv\ge a+mJ$, and the cost scales as
$$
C_m\approx m^{2/3}C_1
\tag{6.1}
$$
in the shared-all semantics. A fixed $m$ is a **penalty**, not a gain. The
MNFS fan is not this parameter: its field count is $e^{\eta H}$, and the
$\eta$ in the yield cancels the $\eta$ in the column count, leaving the
supply $Rv\ge a+J$ independent of $\eta$. The fan's real cost is the
field-test row $C\ge Rv-s_R+\eta$, which caps $\eta$ at $s_R$; at the
$1.722207$ point this cap is exactly saturated. Thus "many shared fields"
in the barrier note and "the $e^{\eta H}$ fan" are different mechanisms:
the first multiplies the smoothness loss, the second cancels at leading
order but pays a field-test budget.

For completeness, the OR semantics of the barrier note (any one pair
smooth) gives no leading-order change: the $\log m$ bonus is cancelled by
the $e^{\log m}$ bookkeeping of the $m$ tests. The same cancellation is what
makes the exponential fan's $\eta$ free at leading order.

---

## 7. Best combined constant and exact assumptions

| Constant | Model and status | $R$ | Fan |
|---|---|---:|---|
| **1.9018836** | **Genuine concrete 2D fan**: standard 2D field norm $MB^{dv}$; no $R\ge3$ A1/A6; either guard | 2 | active, $\eta=0.1250$ |
| 2.169845 | Genuine natural 3D field norm (N), split guard | 3 | active |
| 2.289428 | Genuine natural 3D field norm (N), full guard | 3 | inactive |
| 1.7222070367 | **Accounting** A1t (ternary non-norm object + 2D rational side), split guard, A6-size | 3 | active, $\eta=0.2479$ |
| 1.817120593 | **Accounting** A1t, full guard | 3 | inactive, $\eta=0$ |
| 2.080084 | **Accounting** A1g (A1 algebraic + genuine $R$-dim rational side), full guard | 3 | inactive |

**Reading the table.**

1. The best **genuine** combined constant is the concrete 2D fan,
   $1.9018836$. The genuine 3D field norm is worse: $2.169845$ (split) or
   $2.289428$ (full) at $R=3$, and the enumeration cost of
   `terminal-3d-cost.md` makes it worse still ($2.543809$ line sieve,
   $3.053$ dense). The box does not help a realizable NFS relation.

2. The two improvements **do not multiply or add**. The naive product
   $1.9018836\cdot(6^{1/3}/(64/9)^{1/3})=1.7972$ and the naive sum
   $1.9230-(1.9230-1.8171)-(1.9230-1.9019)=1.7960$ are not attained in any
   genuine model here.

3. The **accounting** A1t model does combine the box and the fan, at
   $1.722207$ (split guard) or $1.817121$ (full guard), below both
   $6^{1/3}$ and $1.9018836$. But the A1t algebraic side is the ternary
   form of `terminal-3d-form.md` §3, which satisfies the literal A1 size
   and fails the field-norm semantics: no prime ideals, no child labels,
   no square certification. These are accounting values, not terminal NFS
   relations.

4. The combination is **conditional on A1 and A6**, and A6 has two halves.
   The natural nondegenerate field norm violates A6-size by $M^{R-2}$ and
   gives $12^{1/3}=2.289428$ at $R=3$. The linear-form lift satisfies A1
   but is degenerate: its extra dimensions repeat values and do not supply
   independent relations. The ternary object satisfies A6-size but fails
   A6-field. No construction here satisfies both for $R\ge3$.

5. The fan does not **formally** fix $R=2$: the 3D rational form
   $G=L_1-mL_2$ of §3.1 exists and satisfies the fan relation. What fails
   is nondegeneracy and field structure, not the algebra. The obstruction
   is the $M$-height/nondegeneracy/field-norm trade-off of §3.3.

6. **Which side is the request prime on?** The $1.722207$ uses the split
   guard $v\ge a$, which is the correct guard when the incoming request
   prime is **algebraic** of norm $e^{aH}$. If the request prime is the
   shared **rational** prime $a-bm$, the guard is $v\ge b$, and the same
   A1t ledger gives $6^{1/3}=1.817121$, with the fan inactive. A full
   terminal ledger that contains both a rational and an algebraic entry
   takes the maximum of the two rows, i.e. $6^{1/3}$; the $1.722207$ is the
   best value of the algebraic row alone. This is the same side distinction
   that makes the r44 rational entry a separate row in
   `research/coppersmith-mnfs-constant.md` §6.

---

## 8. Proved versus heuristic

| Step | Status | Where |
|---|---|---|
| Fan Ledger B rows (0.1) | **[accounting]** | §0.2; `coppersmith-mnfs-constant.md` §1 |
| $J=s_R+s_A$ with $1/3$ conversion | **[heuristic]** (Dickman, uniform remainders) | §1; `coppersmith-mnfs-constant.md` §4 |
| $R=2$ fan optimisation (1.2)–(1.3) | **[elementary]** given the rows | §1 |
| A1 model loss (2.3) and $6^{1/3}$ (2.4) | **[elementary]** given A1 | §2.1 |
| Natural lift heights (2.5)–(2.6) | **[elementary]** (resultant/norm bound) | §2.2 |
| Power-basis A1 failure, $M^{r-1}$ | **[elementary]** upper, **[heuristic]** lower | `terminal-3d-form.md` Lemma 1 |
| Genuine natural 3D guarded value $12^{1/3}$ | **[elementary]** given the accounting | `terminal-3d-form.md` §2.4 |
| Genuine $R$-dim rational height (2.9)–(2.10) | **[elementary]** given A1 | §2.3 |
| Linear-form lift relation (3.1) | **[elementary]** | §3.1 |
| Degeneracy of the linear-form lift | **[elementary]** (rank of $(L_1,L_2)$) | §3.2 |
| Ternary A1 object is not a field norm | **[structural]** | `terminal-3d-form.md` §3.3 |
| Nondegeneracy/field-norm obstruction §3.3 | **[heuristic/open]** = A6 | §3.3 |
| Split-guard optimum (5.2)–(5.4) | **[elementary]** given A1t + rows | §5 |
| Fixed-$m$ penalty (6.1) | **[elementary]** given the shared-all semantics | §6.2 |
| A1 for genuine field norms, $R\ge3$ | **false for power basis** | `terminal-3d-form.md` |
| A6-size $M^1$ + A6-field norm structure | **open; only non-norm object found** | §3.3 |
| Average supply A3 at the boundary $v=a$ | **[accounting] + [heuristic]** | §5 |
| Polynomial existence/height for the fan | **[heuristic]** | `coppersmith-mnfs-constant.md` §4 |
| Rank/dependency and square-root extraction | **[heuristic]** | `coppersmith-mnfs-constant.md` §4 |

**What is actually proved.** Given the Ledger B rows and the stated heights,
the optimisations (1.2), (2.4), (2.8), (2.10), and (5.2)–(5.4) are exact
algebra. The height formulas (2.5) and (3.1) are exact norm/resultant
bounds. The power-basis failure of A1 is an elementary upper bound plus a
heuristic lower bound (`terminal-3d-form.md` Lemma 1). Nothing here is a
lower bound for factoring: the rows are a cost model, and the smoothness
probabilities are Dickman heuristics.

**What is not proved.** A1 for genuine field norms at $R\ge3$ is false for
the power basis, and the only object found that satisfies the literal A1
size is the ternary form that is not a field norm. A6 therefore has two
halves: (A6-size) and (A6-field). No construction here satisfies both for
$R\ge3$. The $1.722207$ is an **accounting** value for the A1t size model
with a non-norm algebraic side; it additionally sits at the boundary $v=a$
of the pointwise lattice count and uses the average-supply assumption A3.
It is not a terminal NFS relation. The best genuine combined constant is
the concrete 2D fan, $1.9018836$. That value is a heuristic NFS estimate;
Lee–Venkatesan give a randomized square-congruence bound at this
coefficient, but the fruitfulness step remains conditional
(`cogentic-mnfs-sign-map.md`).

---

## 9. Reproduction

The constants and equality points were checked with the script below
(Python 3; no repository files touched).

```python
import numpy as np

# (1.3) MNFS
C2 = ((92+26*np.sqrt(13))/27)**(1/3)          # 1.9018836118648392
t  = (np.sqrt(13)-1)/3                        # 0.8685170918
assert abs(C2 - 1.9018836118648392) < 1e-12

# (2.4) A1t full guard
for R in (3,4,5):
    print("A1t full", R, (8*R**3/(9*(R-1)**2))**(1/3))
# (2.8) natural full guard
for R in (3,4,5):
    print("N full", R, (8*R**3/(9*(R-1)))**(1/3))
# (2.10) A1g full guard
for R in (3,4,5):
    print("A1g full", R, (4*R**4/(9*(R-1)**2))**(1/3))

# (5.2)-(5.4) split-guard A1t, R=3
# largest real root of 16 y^3 - 24 y^2 - 345 y + 256
y = max(np.roots([16,-24,-345,256]))
C = y**(1/3)
print("split C", C, "C^3", y)                 # 1.7222070367
# equality point (from the constrained solve)
a, b, d = 0.574069012229016, 0.8219462896690246, 1.6360575956983923
assert abs(3*a - C) < 1e-12                   # C = 3a
assert abs((b-a) - 1/(3*d*b)) < 1e-12         # eta = s_R
assert abs((1/(3*d))*(1/b+1/a)+d/3 - 2*a) < 1e-12  # J = 2a
assert a < b                                  # split guard
assert 2*b < C                                # sparse row slack
print("2b", 2*b, "< C", C)
```

A direct numerical minimization of (0.1) over $(\delta,v,b,t)$ with the
three models of (4.1) and both guards reproduces every table entry to the
displayed precision (the closed forms agree with the optimizer to better
than $10^{-6}$).

---

## 10. Conclusion

1. **The fan and the box are not independent; in the genuine model they
   conflict.** They draw on the same supply/height slack. The fan's
   $1.9018836$ is an $R=2$ field-norm constant; the box's $6^{1/3}$ is an
   A1-size constant whose only realization is a non-norm ternary object.
   The box gain cannot be taken together with the fan's genuine 2D field
   norm; in the accounting A1t model they combine only by saturating four
   rows, and the result is not a terminal NFS relation.

2. **For genuine field norms, the 3D box does not help.** The natural
   power-basis norm has $|G|\asymp M^{R-1}B^g$ and
   $|F|\asymp M^{(R-1)(1+2H)}B^{d_fg}$, so the genuine guarded $R=3$ value
   is $12^{1/3}=2.289428$ (sublattice sieve; worse with line or dense
   sieves, $2.543809$ and $3.053$). This is above the 2D fan
   $1.9018836$. The best **genuine** combined constant is therefore the
   concrete 2D fan, $1.9018836$.

3. **The A1t accounting model does combine the box and the fan**, at
   $$
   C=1.7222070367\ldots,\qquad
   C^3=\text{largest root of }16y^3-24y^2-345y+256=0,
   $$
   at $R=3$, $a=v=C/3$, $b=0.821946$, $\eta=b-a=s_R=0.247877$ (split guard
   $v\ge a$, algebraic request prime). With the full guard $v\ge b$ the
   same model gives $6^{1/3}=1.817121$. Both are below $1.9018836$, but the
   A1t algebraic side is the ternary form that satisfies the literal A1
   size and is **not a field norm** (no prime ideals, no child labels, no
   square certification). These are accounting values, not terminal NFS
   relations.

4. **A6 has two halves.** The natural power basis satisfies (A6-field) and
   fails (A6-size) by $M^{R-2}$. The ternary object satisfies (A6-size) and
   fails (A6-field). No construction here satisfies both for $R\ge3$.

5. **The fan does not formally fix $R=2$.** The 3D rational form
   $L_1-mL_2$ coexists with the fan and keeps $M^1$ heights, but it is
   degenerate: its values factor through two linear forms, so the extra
   dimensions repeat values and do not supply independent relations. A
   genuine $R\ge3$ lift needs a third basis direction, which costs $M^1$ on
   the rational side or $M^2$ on the algebraic side. This is the
   nondegeneracy/field-norm obstruction.

6. **The naive product and sum are not attainable.** The accounting joint
   trade-off is a four-row saturation, not a multiplication; the genuine
   joint trade-off is just the 2D fan.

---

### Files

* `research/terminal-dimension-barrier.md`: the $r$-dimensional terminal
  box, A1/A6, the $6^{1/3}$ floor, the $m$ shared-pair semantics.
* `research/terminal-3d-form.md`: the power-basis coefficient growth
  $M^{r-1}$, the genuine $r=3$ guarded value $12^{1/3}$, and the ternary
  A1 object that is not a field norm.
* `research/terminal-3d-cost.md`: the enumeration costs $12^{1/3}$,
  $2.543809$, $3.053$ for the genuine $r=3$ lattice sieve.
* `research/coppersmith-mnfs-constant.md`: the MNFS fan, the split cutoff,
  the $1.9018836$ derivation and its heuristic status.
* `research/faster-factoring-landscape.md`: the general-`N` landscape and the
  open composition question.
* `research/keybreak-shared-terminal-prebuild.md`: the height-free terminal
  optimum and the $t_*$ derivation.
* `research/cogentic-mnfs-sign-map.md`: the Lee–Venkatesan comparison and
  the square-congruence caveat.

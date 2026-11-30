# Global NFS optimization: one \(L[1/3,c]\) ledger for GNFS, MNFS, rational fans and terminal boxes

**Status.** 30 November 2026. This note builds a single parameterized
\(L_N[1/3,c]\) ledger and optimizes it with high-precision arithmetic. The
constants are heuristic NFS constants, not proved factoring bounds. The
model is per input, from scratch: no shared precomputation, no batch, no
special-form polynomial. Amortized, factory, batch and finite-field
constants are outside its scope.

The headline is:

> **No point of the full per-input ledger has \(c<1.90\).** The global
> infimum is
> \[
> C_0=\left(\frac{92+26\sqrt{13}}{27}\right)^{1/3}
>   =1.9018836118648394162\ldots,
> \]
> the MNFS constant, attained at the Coppersmith split cutoff and a
> single rational side. The binding inequalities are the relation-supply
> inequality and the column/linear-algebra balance; the sieve and the
> sparse solve tie with the supply, and the algebraic-test row is slack.
> Multiple rational sides do not lower \(C_0\). An \(R=3\) terminal box
> lowers the *terminal subledger* to \(6^{1/3}=1.8171205928\ldots\), but
> that subledger is not a full factoring ledger: it omits the mandatory
> relation-collection and linear-algebra rows. If a terminal descent is
> made mandatory in addition to those rows, the required coefficient is
> higher than \(C_0\): with a single rational side it is
> \[
> C_1=\left(\frac{1082+1603\sqrt{13}}{972}\right)^{1/3}
>   =1.9183232609611560234\ldots,
> \]
> and allowing a small rational fan lowers it to
> \[
> C_J=1.9155368925230400\ldots,
> \]
> where the terminal cost and the relation supply/columns tie.  Both are
> still above \(1.90\).
>
> The only *admissible* sub-\(1.90\) number in the terminal model is the
> guarded \(R=3\) terminal-only value \(6^{1/3}\). The unguarded thin-box values
> \((128/27)^{1/3}=1.6798947\ldots\) and \((32/9)^{1/3}=1.5262856\ldots\)
> violate the pointwise box count and are not admissible.

**Answer to the search.**  If "feasible point" means a point of the full
per-input ledger, there is **none** with \(c<1.90\); the best is
\(C_0=1.9018836119\ldots\).  If the terminal descent is mandatory, the
best is the joint rational-fan/terminal value \(C_J=1.9155368925\ldots\),
also above \(1.90\).  If "feasible point" means any point of the terminal
subledger, there is exactly one family below \(1.90\): the guarded
\(R=3\) value \(6^{1/3}=1.8171205928\ldots\), under the open existence
assumption (A6).  That is a descent-box price, not a factoring constant.

The rest of the note states the model, derives the exact constants, gives
the equality points and row tables, and records exactly which guard
forbids a smaller number.

## 0. What is optimized

There are two blocks.

1. **Relation block (mandatory).** A rational side or sides, an algebraic
   fan, the sieve, the algebraic tests, the columns and the sparse solve.
   This is the block that turns an NFS relation collector into a factoring
   ledger.
2. **Terminal block (optional).** A descent box of dimension \(R\), width
   exponent \(g\), \(m\) rational/algebraic pairs and Gaussian coefficient
   \(h\). GNFS and MNFS do not need it; a KeyBreak/r44-style descent does.

A model point contains the relation block, and may contain the terminal
block. Formally, a point is
\((\sigma,\eta,\delta,r,v,a,R,g,m,h,\varepsilon)\) with
\(\varepsilon\in\{0,1\}\); it is feasible when (1.2) holds and, if
\(\varepsilon=1\), the terminal inequalities (3.2) also hold. Its
coefficient is the maximum of the rows of the blocks it contains. The
terminal-only system is a **subledger**, not a model point: it prices one
descent box, not the \(e^{s}\) relations needed for the matrix. This is the
distinction that keeps the terminal gain from being mistaken for a
factoring constant.

The parameters are:

| symbol | meaning |
|---|---|
| \(b\) | common base/sieve scale, \(B=e^{bH}\) |
| \(r\) | rational-side cutoff exponent |
| \(v\) | sieve-box exponent |
| \(a\) | per-field algebraic cutoff exponent |
| \(\delta\) | field-degree coefficient of the relation block, \(d=\delta D\) |
| \(\kappa\) | field-degree coefficient of the terminal block; \(\kappa=\delta\) in the shared variant |
| \(\sigma\) | log number of rational sides; the count is \(e^{\sigma H}\) |
| \(\eta\) | log number of algebraic fields per rational side |
| \(R\) | terminal box dimension, \(R=2\) or \(3\) |
| \(g\) | terminal box width exponent, side \(B^{g}\) |
| \(m\) | number of rational/algebraic pairs in the terminal box |
| \(h\) | terminal Gaussian coefficient exponent |
| \(C\) | the coefficient \(c\) in \(L_N[1/3,c]\) |

Write
\[
H=\Lambda(N)=(\log N)^{1/3}(\log\log N)^{2/3},\qquad
D=\left(\frac{\log N}{\log\log N}\right)^{1/3},
\]
so \(H=D\log\log N\), and \(B=e^{bH}\).  The degree is \(d=\delta D\), so
\(\log M\sim \delta^{-1}DH\) with \(M=\lfloor N^{1/d}\rfloor\).

## 1. Relation block

### 1.1 Rows

Let \(s_R\) and \(s_A\) be the rational and per-field algebraic smoothness
losses in \(H\)-units.  With the Dickman estimate and the standard
\(u\log u\) linearization,
\[
s_R=\frac{1}{3\delta r},\qquad
s_A=\frac{1/\delta+\delta v}{3a}.
\tag{1.1}
\]
The latter contains the algebraic height \(1/\delta+\delta v\): the
coefficient height contributes \(1/\delta\) and the box contributes
\(\delta v\), while the rational box contribution is lower order on the
\(DH\) scale and drops out.

Let \(\sigma\ge0\) be the log number of rational sides.  Each side has its
own factor base and its own sieve, so:

* the scan costs \(e^{(2v+\sigma)H}\);
* the rational columns have exponent \(r+\sigma\);
* an algebraic fan of \(e^{\eta H}\) fields **per rational side** has
  \(e^{(\sigma+\eta)H}\) fields in total, so the algebraic columns have
  exponent \(a+\sigma+\eta\);
* the test row is \(e^{(2v+\sigma-s_R+\eta)H}\);
* the yield is \(e^{(2v+\sigma-s_R+\eta-s_A)H}\);
* the column exponent is
  \[
  s=\max(r+\sigma,\;a+\sigma+\eta)
   =\sigma+\max(r,a+\eta).
  \]

The relation block is
\[
\begin{aligned}
\text{(scan)}\quad &2v+\sigma\le C,\\
\text{(test)}\quad &2v+\sigma-s_R+\eta\le C,\\
\text{(columns)}\quad &2\max(r+\sigma,a+\sigma+\eta)\le C,\\
\text{(supply)}\quad &2v+\sigma-s_R+\eta-s_A\ge \max(r+\sigma,a+\sigma+\eta).
\end{aligned}
\tag{1.2}
\]
The last row is the relation-supply inequality: after the losses and the
field tests, enough relations must remain to fill the columns.  The
\(\sigma\) in the algebraic column count is the guard that a shared
algebraic fan cannot evade: distinct rational roots \(m_i\) need distinct
fields, since a degree-\(d\) field has at most \(d=e^{o(H)}\) roots
modulo \(N\).  We return to this in §2.

### 1.2 GNFS and MNFS as specializations

Set \(\sigma=0\).

* **GNFS.**  \(\eta=0\), \(r=a=v=C/2\).  The supply (1.2) becomes
  \(s_R+s_A\le C/2\).  Substituting (1.1) with \(a=v=C/2\) and minimizing
  over \(\delta\) gives
  \[
  C^3\ge \frac{64}{9},\qquad C\ge \left(\frac{64}{9}\right)^{1/3}
  =1.9229994270765445\ldots
  \tag{1.3}
  \]
  at \(r=v=C/2\), \(\delta=2/\sqrt C\).
* **MNFS.**  \(r=v=C/2\), \(a=tC/2\) with \(0<t\le1\), and
  \(\eta=r-a=(1-t)C/2\).  The column row is \(s=r=C/2\), so the supply
  reduces to
  \[
  a+s_R+s_A\le C. \tag{1.4}
  \]
  The test row is \(C-s_R+\eta<C\) at the optimum, so it is slack.

### 1.3 The exact MNFS constant

Write \(r=v=C/2\), \(a=tC/2\).  From (1.4) and (1.1),
\[
C\left(1-\frac t2\right)
\ge \frac{2(1+1/t)}{3\delta C}+\frac{\delta}{3t}.
\]
AM–GM over \(\delta\) gives
\[
C\left(1-\frac t2\right)
\ge \frac{2\sqrt2}{3}\frac{\sqrt{1+t}}{t\sqrt C},
\]
hence
\[
C^3\ge \frac{8(1+t)}{9t^2(1-t/2)^2}. \tag{1.5}
\]
The right side is minimized at
\[
t_*=\frac{\sqrt{13}-1}{3}=0.8685170918\ldots,
\]
where
\[
C_0^3=\frac{92+26\sqrt{13}}{27}=6.8794197467\ldots,
\qquad
C_0=\left(\frac{92+26\sqrt{13}}{27}\right)^{1/3}
=1.9018836118648394162\ldots.
\tag{1.6}
\]
Equivalently \(C_0\) is the positive root of
\[
27C^6-184C^3-12=0. \tag{1.7}
\]
The equality point is
\[
\begin{aligned}
b=r=v&=\frac{C_0}{2}=0.9509418059324197\ldots,\\
a&=\frac{t_*C_0}{2}=0.8259092117797485\ldots,\\
\eta&=b-a=0.1250325941526712\ldots,\\
\delta&=\sqrt{\frac{2(1+t_*)}{C_0}}=1.4017532352541547\ldots,\\
s_R&=\frac{1}{3\delta b}=0.2500651883053424\ldots,\\
s_A&=\frac{1/\delta+\delta b}{3a}=0.8259092117797485\ldots.
\end{aligned}
\tag{1.8}
\]

The rows at this point are:

| row | value |
|---|---:|
| sieve \(2v\) | \(1.9018836118648394\ldots\) |
| sparse solve \(2b\) | \(1.9018836118648394\ldots\) |
| algebraic test \(2v-s_R+\eta\) | \(1.7768510177121682\ldots\) |
| supply \(a+s_R+s_A\) | \(1.9018836118648394\ldots\) |
| column exponent \(b=\max(b,a+\eta)\) | \(0.9509418059324197\ldots\) |

The sieve, the sparse solve and the supply tie.  The test row has slack
\(0.1250325941526712\ldots\).  This is the whole MNFS gain: the shared
rational side lets \(a\) drop below \(b\), while the fan pays the gap
\(\eta=b-a\) on the algebraic side; the effective algebraic base
\(a+\eta=b\) balances the rational base.  The optimizer chooses the
number of algebraic fields \(e^{\eta H}=e^{0.1250325942H}\); it is not a
fixed finite count.

The MNFS submodel, including its equality point, is kernel-checked in
`formal/cogentic/Cogentic/RandomizedFullTableOptimum.lean`
(`pooledHeightFreeFullTableBudget_iff`, `fullTableOptimum_bounds`,
`fullTableOptimum_polynomial_iff`).  That file proves the equivalence
\(C\ge C_0\) for the pooled height-free ledger; it does not prove the
factoring heuristics.

## 2. Multiple rational sides do not lower the constant

The task asks for multiple rational sides.  The honest replicated model is
(1.2): an \(e^{\sigma H}\) rational fan forces an \(e^{(\sigma+\eta)H}\)
algebraic field set, because each rational root needs its own fan.  In
that model the scan row carries \(+\sigma\) and the linear-algebra row
carries \(+2\sigma\) relative to the single-side ledger, so the rational
fan only adds work.

To see the optimization, set the scan and column rows tight:
\[
2v+\sigma=2\max(r+\sigma,a+\sigma+\eta)=C.
\]
Then \(v=(C-\sigma)/2\), \(r\le C/2-\sigma\), and
\(a+\eta\le C/2-\sigma\).  The supply becomes
\[
\frac C2+\eta\ge s_R+s_A, \tag{2.1}
\]
with \(s_R=1/(3\delta r)\) and \(s_A=(1/\delta+\delta v)/(3a)\).  For
\(\sigma>0\), the maxima of \(r\) and \(a\) are both smaller by \(\sigma\);
\(s_R\) rises, and although \(v\) falls (which lowers \(s_A\)), the net
effect is that (2.1) becomes harder.  A high-precision scan in
\((\delta,\eta)\) at fixed \(\sigma\) confirms the minimum is at
\(\sigma=0\).  The thresholds are (the \(\sigma=0\) row is exact; the
others are grid upper bounds):

| \(\sigma\) | best \(C\) |
|---:|---:|
| \(0\) | \(1.9018836118\ldots\) |
| \(0.01\) | \(1.9134386\ldots\) |
| \(0.02\) | \(1.9250052\ldots\) |
| \(0.05\) | \(1.9597703\ldots\) |
| \(0.10\) | \(>2\) |

So the relation-block infimum is at the boundary \(\sigma=0\), the MNFS
point (1.8).  Adding rational sides is not a route below \(1.90\).  In
the combined mandatory-terminal ledger of §4.2 a small rational fan can
lower the *maximum* by trading a higher \(C_{\text{rel}}\) for a lower
terminal cost; that joint value is \(1.9155369\ldots\), still not below
\(1.90\).

**A cautionary shortcut.**  If one *pretends* the same \(e^{\eta H}\)
algebraic fields can be reused for all \(e^{\sigma H}\) rational sides,
the algebraic column exponent is undercounted by \(\sigma\) and the
linear-algebra row is undercharged.  The optimizer then returns
\(1.9010629009\ldots\) (the positive root of
\(1296z^3-8676z^2-1556z-81=0\) for \(z=C^3\)).  That number is not
admissible for distinct roots \(m_i\): a degree-\(d\) field has at most
\(d=e^{o(H)}\) roots modulo \(N\), so an \(e^{\sigma H}\) rational fan
needs a separate algebraic fan unless \(\sigma=o(1)\).  The replicated
model gives \(1.9018836\ldots\), and we use that number.  This is exactly
the kind of guard the task asks not to drop.

## 3. Terminal block

The terminal block is the \(R\)-dimensional box of
`research/terminal-dimension-barrier.md`.  A request prime is
\(\ell\asymp B\); the box has width \(B^{g}\) in each of \(R\) coordinates,
one congruence modulo \(\ell\), and \(m\) rational/algebraic pairs.  With
Gaussian coefficient \(h\ge0\), the per-point loss is
\[
J_m=m\left(\frac{\kappa g}{3}+\frac{2(1+h)}{3\kappa b_t}\right),
\tag{3.1}
\]
where \(\kappa\) is the field-degree coefficient.  The supply and
raw-draw rows are
\[
(Rg-1)b_t\ge J_m,\qquad C_t\ge b_t+J_m. \tag{3.2}
\]
The pointwise box guard is \(g\ge1\) (Lemma 2 of the terminal note): for
\(g<1\) the count \(B^{Rg-1}\) is not justified for an individual request
prime; it can be zero even when the average count exceeds one.  The
guarded values below are infima: at \(g=1\) they are boundary equality
points, and for \(g>1\) the constant is larger.

The constants, with \(h=0\), \(m=1\), \(\rho=\kappa_\beta/\kappa=1\)
(the paper's norm growth, algebraic norm governed by the field degree and
not by the box dimension):

| terminal subledger | exact | decimal |
|---|---:|---:|
| \(R=2\), guard \(g\ge1\) | \((64/9)^{1/3}\) | \(1.9229994270765445\ldots\) |
| \(R\ge3\), guard \(g\ge1\) | \(6^{1/3}\) | \(1.8171205928321397\ldots\) |
| \(R=3\), free width \(g=2/3\) | \((128/27)^{1/3}\) | \(1.6798947331931642\ldots\) **invalid** |
| \(R=4\), free width \(g=1/2\) | \((32/9)^{1/3}\) | \(1.5262856567377758\ldots\) **invalid** |

Under \(g\ge1\) the dimension gain saturates at \(R=3\): every \(R\ge3\)
has the same \(6^{1/3}\) value, because the optimum is \(g=1\) and the
supply \((R-1)b_t\ge J_m\) is slack for \(R>3\).  Only the free-width
\(g=2/R<1\) values improve with \(R\), and those are the invalid ones.
For \(h>0\) every entry in the table is multiplied by \((1+h)^{1/3}\);
the main comparison uses \(h=0\).

The guarded \(R=3\) equality point is
\[
\kappa=6^{1/3},\quad b_t=\kappa/3,\quad J_m=2\kappa/3,\quad g=1,
\quad C_t=\kappa=6^{1/3}.
\tag{3.3}
\]
The supply is tight: \((3\cdot1-1)b_t=2\kappa/3=J_m\).  The \(R=2\)
equality point is \(b_t=J_m=C_t/2\), \(\kappa=2/\sqrt{C_t}\), \(g=1\).

Multiple pairs do not help.  Separate boxes leave the maximum unchanged;
a shared box with all \(m\) pairs smooth multiplies the constant by
\(m^{2/3}\); the any-one-smooth (OR) semantics leaves the leading order
unchanged.  With the guard, for \(m=1,2,3\):

| \(R\) | \(m=1\) | \(m=2\) | \(m=3\) |
|---:|---:|---:|---:|
| \(2\) | \(1.922999\) | \(3.052571\) | \(4.000000\) |
| \(\ge3\) | \(1.817121\) | \(2.884499\) | \(3.779763\) |

The existence of a genuine \(R\ge3\) terminal form with the required
vanishing modulo \(N\), coefficient scale \(M^{1+2h}\), and norm
\(M^{1+2h}B^{dg}\) is **assumption (A6)** of the terminal note.  The paper
constructs only the binary \(R=2\) form.  Thus \(6^{1/3}\) is a valid
*subledger* constant under (A6), not a realized general-\(N\) algorithm.

## 4. The combined ledger

### 4.1 Terminal optional (the model's global best)

The relation block is mandatory; the terminal block is optional.  At the
MNFS point (1.8), price the terminal block with the same factor base
\(b=b_0\) and the same field degree \(\kappa=\delta_0\).  For \(R=3\),
\(g=1\), \(m=1\), \(h=0\),
\[
J=\frac{\delta_0}{3}+\frac{2}{3\delta_0 b_0}
 =0.9673814550287363\ldots,
\qquad
C_t=b_0+J=1.9183232609611560\ldots.
\tag{4.1}
\]
The terminal supply is slack:
\[
(3\cdot1-1)b_0-J=0.9345021568361031\ldots>0.
\]
Since \(C_t>C_0\), the terminal block does not lower the maximum: if it
is included, it becomes the maximum at \(1.9183233\ldots\); if it is
optional, the optimizer omits it.  The terminal *supply* inequality is
slack, but the terminal *cost* row is above \(C_0\).  The relation block
remains binding, and the global best is
\[
\boxed{C_0=1.9018836118648394\ldots}.
\tag{4.2}
\]
Because the relation block is mandatory and its infimum is \(C_0\), this
is also a lower bound for **every** full model point, with or without a
terminal block.  The terminal variants below can only raise the maximum;
they cannot go below \(C_0\).  This is the structural reason no full
model point reaches \(1.90\).

If the terminal degree is allowed to be independent of \(\delta_0\), the
terminal cost is slightly lower,
\[
J'=\frac{2}{3}\sqrt{\frac{2}{b_0}}=0.9668225438434268\ldots,
\qquad
C_t'=1.9177643497758465\ldots,
\]
still above \(C_0\).  Either way the terminal block is not selected.

If the terminal child cutoff is allowed to differ from the relation base,
the terminal block can be optimized at its own \(b_t\) to \(6^{1/3}\)
(\(R=3\), \(g=1\), under (A6)).  The max is then
\(\max(C_0,6^{1/3})=C_0\), so decoupling does not create a sub-\(1.90\)
full point either.  Coupling \(b_t=b\) is the conservative choice and is
the one used for the mandatory-terminal number below.

### 4.2 Terminal mandatory (a descent-based variant)

If the algorithm must also perform the terminal descent, the cost is
\(\max(C_{\text{rel}},C_t)\).  There are two cases.

**Single rational side.**  The relation supply forces \(b\ge b_0\):
single-side MNFS is the relation-block minimum (§1.3), and at \(b<b_0\)
its supply cannot fill the columns.  The terminal cost \(b+J(b)\) is
increasing for \(b\ge b_0\) (its derivative is
\(1-2/(3\delta_0b^2)\approx0.47>0\)), so the minimum is at \(b=b_0\).
With the shared degree \(\kappa=\delta_0\),
\[
\boxed{
C_1=b_0+\frac{\delta_0}{3}+\frac{2}{3\delta_0 b_0}
=\left(\frac{1082+1603\sqrt{13}}{972}\right)^{1/3}
=1.9183232609611560234\ldots.
}
\tag{4.3}
\]
The exact form follows from (1.6) and (1.8); equivalently \(C_1\) is the
positive root of
\[
3888C^6-8656C^3-132651=0. \tag{4.4}
\]
The rows at \(b=b_0\), \(\delta=\delta_0\) are:

| row | value |
|---|---:|
| relation scan / sparse solve \(2b_0\) | \(1.9018836118648394\ldots\) |
| relation supply \(a+s_R+s_A\) | \(1.9018836118648394\ldots\) |
| relation column \(b_0\) | \(0.9509418059324197\ldots\) |
| terminal supply \(2b_0-J\) | \(0.9345021568361031\ldots\) (slack) |
| terminal cost \(b_0+J\) | \(1.9183232609611560\ldots\) (maximum) |

The binding inequalities are:

* the MNFS relation supply, which forces \(b\ge b_0\);
* the terminal raw-draw row \(C\ge b+J\), tight at \(b=b_0\).

The terminal supply is slack by \(0.9345\ldots\).  The relation scan and
sparse solve are at \(1.9018836\ldots<C_1\).  If the terminal degree is
independent, replace \(C_1\) by \(C_1'=1.9177643497758465\ldots\); the
same two inequalities bind, and the conclusion \(C_1'>1.90\) is unchanged.

**Rational fan allowed.**  A small rational fan changes the trade-off:
it permits \(b<b_0\) at the price of a larger \(C_{\text{rel}}\), and the
lower \(b\) makes the terminal cost smaller.  The combined optimum is
where the two rows tie, \(C_{\text{rel}}=C_t=C_J\).  Put
\[
\begin{aligned}
C&=b+\frac{\delta}{3}+\frac{2}{3\delta b},\\
\sigma&=\frac{\delta}{6}+\frac{1}{3\delta b}-\frac{b}{2},\\
a^2&=\frac{1/\delta+\delta(b+\sigma/2)}{3},\\
2b+\sigma-2a&=\frac{1}{3\delta b}.
\end{aligned}
\tag{4.5}
\]
The first line is \(C_t=C\); the second is \(C=2(b+\sigma)\) with the
terminal equality; the third is the supply optimum \(a=s_A\); the fourth
is the supply equality with \(\eta=b-a\).  These are the equality
constraints of the joint optimum; \(C\) is then minimized over the
one-parameter family they leave, with the stationarity condition along
that family.  A high-precision numerical minimization gives
\[
\begin{aligned}
b&=0.9462418817698744\ldots, &
\delta&=1.4359323572894374\ldots,\\
a&=0.8293424411015256\ldots, &
\sigma&=0.0115265644916456\ldots,\\
\eta&=b-a=0.1168994406683488\ldots, &
C_J&=1.9155368925230400\ldots.
\end{aligned}
\tag{4.6}
\]
The rows at this point are:

| row | value |
|---|---:|
| relation scan \(2v+\sigma\) | \(1.9155368925230400\ldots\) |
| relation columns \(2(b+\sigma)\) | \(1.9155368925230400\ldots\) |
| relation columns \(2(a+\sigma+\eta)\) | \(1.9155368925230400\ldots\) |
| relation supply / column | \(0.9577684462615200\ldots\) |
| relation test \(2v+\sigma-s_R+\eta\) | \(1.7871108873630456\ldots\) (slack \(0.1284260052\ldots\)) |
| terminal cost \(b+\delta/3+2/(3\delta b)\) | \(1.9155368925230400\ldots\) |
| terminal supply \(2b-J\) | \(0.9231887527865831\ldots\) (slack) |

The binding rows are the relation supply/columns and the terminal cost;
the relation test and the terminal supply are slack.  Thus the joint
mandatory-terminal optimum with the shared degree is
\[
C_J=1.9155368925230400\ldots,
\tag{4.7}
\]
below the single-side \(C_1=1.9183233\ldots\) but still above \(C_0\)
and \(1.90\).  The value is algebraic (the system (4.5) is algebraic);
we quote it to high precision rather than as a simple radical.  The
single-side \(C_1\) is the \(\sigma=0\) special case where the relation
block cannot go below \(b_0\), so the two rows do not tie.

If the \(R=3\) form is not assumed (only the realized \(R=2\) terminal
form is allowed), the terminal supply at \(b_0\) fails:
\(b_0<J=0.9673814550\ldots\).  The smallest feasible \(b\) is the \(R=2\)
value \(b=(64/9)^{1/3}/2=0.9614997\ldots\), and the mandatory-terminal
ledger has \(C=1.9229994270\ldots\).

### 4.3 Strategy table

| strategy | terminal block | best \(C\) | binding row |
|---|---:|---:|---|
| GNFS | absent | \(1.9229994271\) | supply + \(2b\) |
| MNFS | absent | \(1.9018836119\) | supply + \(2b\) + columns |
| MNFS + rational fan (replicated) | absent | \(1.9018836119\) | same; \(\sigma=0\) optimal |
| MNFS + \(R=3\) terminal | optional | \(1.9018836119\) | relation supply; terminal not selected |
| MNFS + \(R=3\) terminal | mandatory, single side, shared \(\kappa\) | \(1.9183232610\) | terminal cost + \(b\ge b_0\); terminal supply slack |
| MNFS + \(R=3\) terminal | mandatory, single side, independent \(\kappa\) | \(1.9177643498\) | terminal cost + \(b\ge b_0\); terminal supply slack |
| MNFS + rational fan + \(R=3\) terminal | mandatory, joint optimum, shared \(\kappa\) | \(1.9155368925\) | relation supply/columns + terminal cost |
| \(R=2\) terminal only | only | \(1.9229994271\) | terminal supply + cost |
| \(R=3\) terminal only, (A6), \(g\ge1\) | only | \(1.8171205928\) | terminal supply + \(g=1\) |
| \(R=3\) terminal only, free width | only | \(1.6798947332\) | **invalid**: \(g<1\) |
| \(R=3\) terminal only, \(m=2\) | only | \(2.8844991406\) | worse |
| \(R=3\) terminal only, \(m=3\) | only | \(3.7797631497\) | worse |

The only admissible entry below \(1.90\) is the terminal-only \(R=3\)
subledger; the free-width rows are below \(1.90\) but invalid.  The
\(R=3\) subledger is not a point of the full model: it has no relation
collection, no column matrix and no sparse solve, and it prices one
descent box rather than the \(e^{s}\) relations needed for a dependency.
It also requires
(A6).  Using it as the relation source would multiply the cost by the
column count and lose the gain.

## 5. Exact exclusion of \(C<1.90\)

The MNFS lower bound (1.5)–(1.7) is exact.  Put
\[
q(z)=27z^2-184z-12,
\]
so \(C_0^3\) is the positive root \(z_*=(92+26\sqrt{13})/27
=6.8794197467\ldots\).  At \(z=1.90^3=6859/1000\),
\[
q\left(\frac{6859}{1000}\right)
=-\frac{3817213}{10^6}<0.
\]
On \(z\ge6.859\), \(q'(z)=54z-184>0\), so the positive root satisfies
\(z_*>6.859\).  Hence
\[
C_0>1.90,
\qquad
C_0-1.90=0.0018836118648394\ldots.
\tag{5.1}
\]
(The cubic \(1296z^3-8676z^2-1556z-81=0\) used in §2 belongs to the
inadmissible shared-fan shortcut, not to \(C_0\).)
For the mandatory-terminal ledger, \(C_1^3=(1082+1603\sqrt{13})/972
=7.0593607968\ldots>6.859=1.90^3\), so \(C_1>1.90\) as well.  The joint
rational-fan value is \(C_J=1.9155368925\ldots>1.90\) by an even wider
margin.  The terminal-only \(6^{1/3}\) is below \(1.90\), but it is
excluded from the full model for the reasons in §4.3.

**Which inequality forbids below \(1.90\).**  For the global best \(C_0\)
it is the relation-supply inequality
\[
a+s_R+s_A\le 2v
\]
(equivalently the pooled form
\(\max(r,a+\eta)+s_R+s_A\le 2v+\eta\)), combined with the column row
\(2\max(r,a+\eta)\le C\) and the scan row \(2v\le C\).  At the equality
point all three tie; the AM–GM chain (1.5) then gives
\(C^3\ge(92+26\sqrt{13})/27>1.90^3\).  The algebraic-test row is slack;
making smoothness tests cheaper does not help.  For the single-side
mandatory-terminal ledger \(C_1\), the forbidding inequality is the
terminal raw-draw row \(C\ge b+J\) together with \(b\ge b_0\); the
terminal supply is slack.  For the joint \(C_J\), the relation
supply/columns and the terminal cost both bind.

**What would be needed to go below \(1.90\).**  For the global best \(C_0\)
the gap is \(0.00188\); for the mandatory-terminal \(C_J\) it is
\(0.01554\).  Within this model, one would need one of:

1. a sparse linear-algebra exponent \(\omega<2\), since the sparse solve
   \(2s\) ties with the sieve at the optimum; a model calculation in
   `research/sub-190-survey.md` gives about \(1.86\) at
   \(\omega\approx1.67\);
2. an output-sensitive enumeration of rational-smooth pairs cheaper than
   the box scan, which would lower the \(2v\) row;
3. a realized \(R\ge3\) terminal form that can also serve as the relation
   collector without paying the column count — not supplied by the
   terminal-only subledger.

The r44 auxiliary/timer rows are orthogonal.  Their known values are all
above \(1.94314\) (the second residual timer is
\(1.9431416161\ldots\)), so adding them to this ledger can only raise the
maximum; they cannot create a sub-\(1.90\) point.

Likewise, the factory and batch numbers in
`research/sub-190-survey.md` (\(1.6386\) per target after \(2.0069\)
precomputation, \(1.7929\) after a GNFS-run precomputation, \(1.8839\) in
a batch of \(L[0.0213]\) integers) are not per-input points of this
model: they charge shared precomputation or a batch.  They are real
sub-\(1.90\) constants in their own accounting, not counterexamples to the
per-input bound here.

## 6. Assumptions

All of the following are assumptions of the model, not theorems about
factoring.

1. **Dickman smoothness.**  The number of \(B\)-smooth values of size \(X\)
   is \(X\rho(\log X/\log B)\), and \(-\log\rho(u)\sim u\log u\).  The
   \(1/3\) factors in (1.1) are the leading \(u\log u\) terms, using
   \(\log D\sim\frac13\log\log N\) and \(D\log\log N=H\).  Rational and
   algebraic smoothness are independent enough for the product of
   probabilities.
2. **Fan existence and height.**  There are \(e^{\eta H}\) irreducible
   polynomials of degree \(d=\delta D\) with a common root modulo \(N\)
   and coefficient height \(e^{O(DH)}\).  The algebraic norm is unchanged
   by the fan: each field still has height \(1/\delta+\delta v\).
3. **Replicated rational fans.**  An \(e^{\sigma H}\) rational fan uses
   distinct roots \(m_i\) modulo \(N\); each root needs its own algebraic
   fan.  A shared field can serve at most \(d=e^{o(H)}\) roots, so
   \(\sigma>0\) in the leading order costs \(e^{(\sigma+\eta)H}\) fields.
4. **Rank and dependency.**  The algebraic columns from the fan contain
   enough independent parity directions to produce a dependency, and the
   resulting square congruence is nontrivial with non-negligible
   probability.
5. **Terminal norm growth (A1).**  The terminal algebraic norm is
   \(M^{1+2h}B^{dg}\), governed by the field degree and the width, not by
   the box dimension.  With \(\rho=1\), the dimension gain is the one in
   §3.  If the norm grew like the box dimension, the gain would disappear
   (the terminal note's threshold \(\beta\ge(R/2)d\)).
6. **Terminal box guard.**  The pointwise count requires \(g\ge1\).  The
   free-width values with \(g=2/R<1\) are rejected.  The average-over-random
   \(\theta\) count is not used as a pointwise supply statement.
7. **Terminal existence (A6).**  A genuine \(R\ge3\) form with the required
   vanishing, height and norm is assumed only for the \(6^{1/3}\)
   subledger.  The paper constructs \(R=2\); \(R\ge3\) is open.
8. **Multiple pairs.**  A shared terminal box with all \(m\) pairs smooth
   costs \(m^{2/3}\); separate boxes leave the maximum unchanged; the
   any-one-smooth semantics has no leading-order gain.  The best uses
   \(m=1\).
9. **Shared base and degree.**  In the combined ledger the terminal block
   uses the relation base \(b\) and, in the primary variant, the same
   degree \(\delta\).  The independent-\(\kappa\) variant is a relaxation
   and gives the slightly smaller \(C_1'\).
10. **No r44 auxiliary/timer rows.**  They are outside this model.  Their
    known constants are above \(1.943\), so including them cannot lower
    the maximum.
11. **Mandatory relation block.**  A model point must contain the relation
    collection, the column matrix and the sparse solve; the terminal
    block is optional.  The terminal-only system is a subledger, not a
    model point.  This is why the global lower bound is the relation-block
    infimum \(C_0\), not the smaller terminal-only \(6^{1/3}\).

What is proved here is only the algebraic optimization conditional on
these assumptions.  The MNFS submodel's inequalities and the exact
constant \(C_0\) are kernel-checked in the Lean file cited in §1.3.  The
terminal formulas are the model-relative accounting of the terminal note.
No statement in this note is a proved general-integer factoring bound,
and the \(1.8171\) subledger is not a sub-\(1.90\) factoring algorithm.

## 7. High-precision reproduction

The following standard-library `decimal` script reproduces the constants
and the row table.  It uses 80 digits; the exact polynomial and radical
forms are checked separately by the integer certificate in §5.  The joint
value \(C_J\) of §4.2 is the solution of the algebraic system (4.5); a
root-finder on that system reproduces the quoted digits.

```python
from decimal import Decimal as D, getcontext
getcontext().prec = 80

def sqrt(x): return x.sqrt()
def cbrt(x):
    y = D(x) ** (D(1)/D(3))
    for _ in range(30):
        y = (2*y + x/(y*y)) / 3
    return y

r13 = sqrt(D(13))
C0 = cbrt((D(92) + D(26)*r13) / D(27))
z0 = (D(184) + sqrt(D(184*184 + 4*27*12))) / D(54)   # C0^3
t = (r13 - 1) / 3
b = C0/2
a = t*C0/2
delta = sqrt(2*(1+t)/C0)
eta = b - a
sR = 1/(3*delta*b)
sA = (1/delta + delta*b)/(3*a)

print("C0        ", C0)
print("C0^3      ", z0)
print("b, a, eta ", b, a, eta)
print("delta     ", delta)
print("sR, sA    ", sR, sA)
print("scan      ", 2*b)
print("columns   ", 2*b)
print("test      ", 2*b - sR + eta)
print("supply    ", a + sR + sA)

J  = delta/3 + 2/(3*delta*b)
C1 = b + J
print("terminal J", J)
print("C1        ", C1)
print("C1^3      ", C1**3)
print("target    ", (D(1082) + D(1603)*r13) / D(972))
print("term supp ", 2*b - J)

print("R=2 guard ", cbrt(D(64)/9))
print("R=3 guard ", cbrt(D(6)))
print("R=3 free  ", cbrt(D(128)/27))
print("R=4 free  ", cbrt(D(32)/9))

# exact exclusion of C0 < 1.90: q(z)=27z^2-184z-12, z=C^3
num = 27*6859**2 - 184*6859*1000 - 12*1000**2
print("q(1.90^3) numerator", num)
print("C0 - 1.90", C0 - D("1.90"))
```

Output (truncated to the digits used above):

```
C0         1.90188361186483941621457677238121331969038180799486377829183
C0^3       6.87941974674310080078147233163825535564939670073986672335081
b, a, eta  0.950941805932419708107288386190606659845190903997431889145915
           0.82590921177974851687539073498984671360907691453320430764799
           0.125032594152671191231897651200759946236113989464227581497925
delta      1.40175323525415465128698616757817353474592585013795345230014
sR, sA     0.250065188305342382463795302401519892472227978928455162995844
           0.825909211779748516875390734989846713609076914533204307647994
scan       1.90188361186483941621457677238121331969038180799486377829183
columns    1.90188361186483941621457677238121331969038180799486377829183
test       1.77685101771216822498267912118045337345426781853063619679392
supply     1.90188361186483941621457677238121331969038180799486377829182
terminal J 0.967381455028736315356585993995764296526431241236228143425069
C1         1.91832326096115602346387438018637095637162214523366003257098
C1^3       7.05936079688145559348776923020082819119426790933531859976833
target     7.05936079688145559348776923020082819119426790933531859976836
term supp  0.934502156836103100857990778385449023163950566758635634866761
R=2 guard  1.92299942707654450976218441437347945118915900466580077006189
R=3 guard  1.81712059283213965889121175632726050242821046314121967148133
R=3 free   1.67989473319316421968961414303763780076033528626867730677597
R=4 free   1.52628565673777582374405628258623601188787589438390809613207
q(1.90^3)  -3817213
C0 - 1.90  0.00188361186483941621457677238121331969038180799486377829183
```

## References

- `research/coppersmith-mnfs-constant.md`: MNFS derivation, the split
  cutoff, the exact constant \(C_0\), and the \(1.902\) status.
- `research/terminal-dimension-barrier.md`: the \(R\)-dimensional terminal
  box, the surcharge \(J_m\), the box guard \(g\ge1\), the \(6^{1/3}\)
  guarded value, the free-width values, and the multiple-pair semantics.
- `research/faster-factoring-landscape.md`: the known landscape and the
  question of composing MNFS with terminal/descent rows.
- `research/sub-190-survey.md`: per-input, amortized and batch constants;
  the \(\omega<2\) and output-sensitive-enumeration routes.
- `formal/cogentic/Cogentic/RandomizedFullTableOptimum.lean`: kernel-checked
  MNFS full-table optimum \(C_0\) and equality point.
- `/tmp/opencode/t3lean/ledger-r44.py`: the exact rational row/max style
  used for the r44 ledger; the present note follows the same
  row-then-max format with high-precision algebraic constants.

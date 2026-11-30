# Optimizing the MNFS fan over field count, field size and cutoffs

**Status.** This note optimizes the terminal MNFS ledger of
[coppersmith-mnfs-constant.md](coppersmith-mnfs-constant.md) over the fan
exponent \(f=\log k/H\) (so \(k=e^{fH}\) fields), the common degree
\(\delta D\), the box scale \(v\), and the cutoffs \(r,a\). The exact
infimum is unchanged:
\[
C_*=\left(\frac{92+26\sqrt{13}}{27}\right)^{1/3}
   =1.9018836118\ldots .
\]
The free-\(f\) optimization is a theorem *of the charged ledger* and is
Lean-checked as
`Cogentic.Randomized.pooledHeightFreeFullTableBudget_iff`. Finite \(k\)
cannot reach it: any \(f=o(1)\), in particular any fixed finite number of
fields, gives the common-cutoff constant
\((64/9)^{1/3}=1.9229994271\ldots\). The optimal fan is exponential,
\[
k_*=e^{f_*H},\qquad f_*=\frac{C_*(4-\sqrt{13})}{6}
=0.1250325942\ldots .
\]
The fan's *construction* is proved (Fan Factories Lemma 2.2); its
irreducibility and field distinctness, the independence of its smoothness
events, the rank/dependency supply, and square-root extraction are
heuristic, as in standard NFS. Nothing here is a proved lower bound for
factoring, and no claim is made below \(1.90188\).

The companion note
[mnfs-r44-combination.md](mnfs-r44-combination.md) treats the composition of
the MNFS terminal step with the r44 later devices. It reaches the same
\(M(\eta)\) curve and the same \(\eta_*=0.1250326\) optimum, and it shows
that the r44 private/residual/timer rows do not compose below this constant:
with those rows retained the combined coefficient is at least \(1.9431365\)
(the frozen witness is \(1.9431416161\)), and \(1.9018836\) is reached only
by dropping them. This note is the complementary optimization of the terminal
fan itself; it does not change that composition verdict.

## 1. The ledger with a free fan exponent

Write
\[
H=(\log N)^{1/3}(\log\log N)^{2/3},\qquad
D=\left(\frac{\log N}{\log\log N}\right)^{1/3},
\]
so \(H=D\log\log N\), \(DH=L[2/3]\), and \(\log N=D^2H\). Use a box of
coordinate scale \(v\), a rational cutoff \(e^{rH}\), a per-field algebraic
cutoff \(e^{aH}\), a common degree \(d=\delta D\), and coefficient height
\(e^{A\,DH}\) with the GNFS value \(A=1/\delta\). The two ordinary heights
are \(1/\delta\) on the rational side and \(A+\delta v\) on the algebraic
side, so the Dickman losses are
\[
s_R=\frac{1}{3\delta r},\qquad
s_A=\frac{A+\delta v}{3a}=\frac{1/\delta+\delta v}{3a}.
\]

Let the fan have \(k=e^{(f+o(1))H}\) fields, \(f\ge0\). (The companion
[mnfs-r44-combination.md](mnfs-r44-combination.md) writes \(\eta\) for this
exponent and \(\gamma,\beta,\alpha\) for \(a,r,v\); the mapping is
\(f=\eta\), \(a=\gamma\), \(r=\beta\), \(v=\alpha\).) A rational-smooth
pair \((a,b)\), meaning \(a-bm\) is \(e^{rH}\)-smooth, is tested in each
field. The expected number of algebraic relations contributed by one such
pair is
\[
Y_{\rm pair}
 =k\,\rho\!\left(\frac{\log X_A}{\log B_A}\right)
 =e^{(f-s_A+o(1))H},
\qquad
X_A\asymp e^{(1/\delta+\delta v)DH},\quad B_A=e^{aH}.
\tag{1}
\]
There are \(e^{(2v-s_R+o(1))H}\) rationally smooth pairs, so the total
relation supply is
\[
R=e^{(2v-s_R+f-s_A+o(1))H}. \tag{2}
\]
The rational columns are \(e^{rH}\); each field contributes its own
algebraic base \(e^{aH}\), so the total algebraic column count is
\(e^{(a+f)H}\). The column exponent is
\[
c=\max(r,a+f), \tag{3}
\]
and the sparse solve charges \(2c\). The three budget rows and the supply
row are
\[
C\ge 2v, \tag{C1}
\]
\[
C\ge 2v-s_R+f, \tag{C2}
\]
\[
C\ge 2c, \tag{C3}
\]
\[
2v-s_R-s_A+f\ge c. \tag{C4}
\]
Here (C1) is the rational scan, (C2) is the fan test on the rationally
smooth survivors, (C3) is the solve, and (C4) is the relation supply. This
is exactly the pooled ledger of
`PooledHeightFreeFullTableBudget` in
`formal/cogentic/Cogentic/RandomizedFullTableOptimum.lean`, with the
Lean variable `f` equal to our fan exponent.

Two features of (1)–(C4) should be kept separate. The factor \(e^{fH}\) in
(1) is the *multiplicity* of the fan: one rational smooth value is reused
in \(k\) fields. The term \(+f\) in (C2) and the term \(a+f\) in (C3) are the
*cost* of that multiplicity: the fan is tested on the survivors and each
retained field charges its own algebraic base. The whole question is
whether the multiplicity can outrun the cost.

## 2. The fan exponent cancels: exact reduction and optimum

The supply row (C4) is
\[
2v+f\ge \max(r,a+f)+s_R+s_A
       =\max(r-f,a)+s_R+s_A+f,
\]
hence
\[
2v\ge \max(r-f,a)+s_R+s_A\ge a+s_R+s_A. \tag{4}
\]
The fan exponent \(f\) has disappeared from the necessary inequality. Also
\(2v\le C\), so
\[
C\ge a+s_R+s_A. \tag{5}
\]
This is the key structural fact: **the \(+f\) in the yield and the \(+f\)
in the column term \(a+f\) cancel, leaving \(\max(r-f,a)\); the separate
\(+f\) in the algebraic test row (C2) is slack at the optimum.** Adding
fields does not change the necessary inequality (4); it only helps satisfy
the actual supply (C4), and the cheapest way to do that is to take the
largest admissible \(f\).

To extract the constant from (5), use \(r\le C/2\) from (C3) and replace
\(s_R\) by its lower bound at \(r=C/2\). For the algebraic side, put
\[
g(v)=2v-s_A(v)=2v-\frac{1/\delta+\delta v}{3a}.
\]
If \(\delta\ge6a\), then \(s_A(v)\ge2v\) and (4) is impossible; so
\(\delta<6a\) and \(g'(v)=2-\delta/(3a)>0\). Since \(v\le C/2\), (4) gives
\[
a+s_R\le 2v-s_A(v)=g(v)\le g(C/2)=C-s_A(C/2),
\]
and \(s_R\ge 2/(3\delta C)\). Therefore
\[
C\ge a+\frac{2}{3\delta C}
      +\frac{1/\delta+\delta C/2}{3a}. \tag{6}
\]
Writing \(a=tC/2\) with \(0<t\le1\), multiplying (6) by \(3a\), and applying
AM–GM to \((1+2a/C)/\delta+\delta C/2\) gives
\[
9a^2(C-a)^2\ge 2C(1+t),
\]
i.e.
\[
C^3\ge F(t):=\frac{8(1+t)}{9t^2(1-t/2)^2}. \tag{7}
\]

The exact one-variable minimization is the Lean theorem
`fullTable_ratio_minimum`: for \(0\le t\le1\),
\[
8(1+t)\le \frac{92+26\sqrt{13}}{27}\,
          9t^2(1-t/2)^2, \tag{8}
\]
with equality if and only if
\[
t_*=\frac{\sqrt{13}-1}{3}=0.8685170918\ldots .
\]
Indeed
\[
8(1+t)-\frac{92+26\sqrt{13}}{27}9t^2(1-t/2)^2
 =(t-t_*)^2B(t),
\]
\[
B(t)=\sqrt{13}+7+\frac{56+17\sqrt{13}}{6}t
     +\frac{46+13\sqrt{13}}{6}t(1-t)>0
\quad(0\le t\le1).
\]
Consequently
\[
C\ge C_*=\left(\frac{92+26\sqrt{13}}{27}\right)^{1/3}
=1.9018836118\ldots . \tag{9}
\]

The equality configuration is
\[
r=v=\frac{C_*}{2},\qquad
a=\frac{t_*C_*}{2}=\frac{C_*(\sqrt{13}-1)}{6},\qquad
f_*=r-a=\frac{C_*(4-\sqrt{13})}{6},
\]
that is,
\[
f_*=\frac{C_*(4-\sqrt{13})}{6}=0.1250325942\ldots,
\qquad
\delta_*=\sqrt{\frac{2(1+t_*)}{C_*}}
=\sqrt{\frac{2(2+\sqrt{13})}{3C_*}}
=1.4017532353\ldots .
\]
The values are
\[
a_*=s_A=0.8259092118\ldots,\quad
r_*=v_*=0.9509418059\ldots,
\]
\[
f_*=0.1250325942\ldots\ \ (\text{the }\eta\text{ of the source note}),\quad
s_R=0.2500651883\ldots=2f_*,
\]
and the four rows are
\[
\underbrace{2v}_{1.9018836}
=\underbrace{2r}_{1.9018836}=C_*,
\qquad
\underbrace{2v-s_R+f}_{1.7768510}=C_*-f_*,
\qquad
\underbrace{2v-s_R-s_A+f}_{0.9509418}=r_*.
\]
Thus the scan and the solve bind at \(C_*\), the algebraic tests are slack
by \(f_*=0.1250326\), and the supply is exactly the column exponent \(r_*\).
The per-field relation count is
\[
2v-s_R-s_A=a_*=0.8259092118\ldots,
\]
so each field produces exactly as many relations as its own algebraic base;
the shared rational base is matched by the fan surplus. This is why the
accounting is so tight at \(C_*\).

Conversely, for every \(\varepsilon>0\) the tuple above with \(C=C_*+\varepsilon\)
is feasible in the relaxed ledger, so the infimum is exactly \(C_*\). The
Lean theorem `pooledHeightFreeFullTableBudget_iff` proves both directions
for arbitrary \(f\ge0\): every fan has \(C\ge C_*\), and \(C_*\) is
approached with \(f=r-a\). This is a statement about the charged ledger,
not about factoring.

### 2.1 Why no other split helps

The inequality (4), and hence (9), holds for every \(r,a,f,\delta,v\)
obeying the ledger. So no cutoff split can go below \(C_*\). The only
equality case is the one displayed above: \(r=v=C/2\), \(\delta=\delta_*\),
\(a=t_*C/2\), and \(f=r-a\). In particular:

- \(f>r-a\) forces \(a+f>r\), so \(c=a+f\) and (C3) charges
  \(2(a+f)>2r=C\), which is strictly worse. Equivalently, the column row
  caps \(f\le r-a\).
- \(f<r-a\) leaves \(c=r\) but makes (C4) require
  \(r+s_R+s_A-f\le 2v\le C\). At the equality parameters and \(C=C_*\)
  this fails unless \(f\ge s_R+s_A-C_*/2=f_*=r-a\). So the fan must be at
  least \(e^{f_*H}\).
- \(a>a_*\) lowers \(s_A\) but raises \(c\), and the AM–GM balance is lost;
  \(a<a_*\) raises \(s_A\) faster than it lowers the column charge.
- \(r<C/2\) raises \(s_R\) with no compensating gain; \(v<C/2\) raises the
  supply requirement relative to the scan.

## 3. Finite \(k\), and the exact \(C(f)\) curve

For a finite number of fields, \(k=O(1)\), the fan exponent is
\(f=(\log k)/H=o(1)\). Then (C4) with \(c=r\) becomes, to leading order,
\[
r+s_R+s_A\le 2v\le C.
\]
For \(a\le r\), moving \(a\) up to \(r\) lowers \(s_A\) and does not raise
\(\max(r,a)\). For \(a>r\), the budget \(2a\le C\) already exceeds \(2r\),
and the minimum is again at \(a=r\). So the optimum has \(a=r\), and the
ledger reduces to the common-cutoff GNFS model with \(b=r\). The standard
AM–GM of
[coppersmith-mnfs-constant.md](coppersmith-mnfs-constant.md) §2.2 then gives
\[
C^3\ge \frac{64}{9},\qquad
C\ge \left(\frac{64}{9}\right)^{1/3}=1.9229994271\ldots . \tag{10}
\]
So **no finite \(k\) lowers \(1.9018836\); it returns the GNFS constant
\(1.923\).** More generally any \(k=e^{o(H)}\) has the same limit.

The exact interpolation is obtained by fixing \(f\) and optimizing the
ledger. At the optimum \(r=v=C/2\), \(a=r-f=C/2-f\), and the supply is
tight:
\[
\frac C2=s_R+s_A-f.
\]
Put
\[
t=\frac{2a}{C}=1-\frac{2f}{C},\qquad 0<t\le1.
\]
Then \(f=C(1-t)/2\), and the same AM–GM as in §2 gives
\[
C^3=F(t)=\frac{32(1+t)}{9t^2(2-t)^2},
\qquad
f=C(f)\,\frac{1-t}{2}. \tag{11}
\]
(Equivalently \(C^3=64(1-f/C)/[9(1-4f^2/C^2)^2]\).) The map
\(t\mapsto f\) is a decreasing bijection from \((0,1]\) onto \([0,\infty)\)
(it tends to infinity as \(t\to0^+\)), so (11) defines a unique \(C(f)\) for
every \(f\ge0\). The function
\(C(f)\) is U-shaped: it decreases from
\((64/9)^{1/3}\) at \(f=0\) to its minimum \(C_*\) at
\[
f_*=\frac{C_*(1-t_*)}{2}
   =\frac{C_*(4-\sqrt{13})}{6}=0.1250325942\ldots,
\]
and then increases. Numerically:

| \(f\) | \(t\) | \(C(f)\) |
|---:|---:|---:|
| 0 | 1 | 1.9229994271 |
| 0.02 | 0.9791323706 | 1.9168444679 |
| 0.05 | 0.9476319043 | 1.9095596018 |
| 0.08 | 0.9159955524 | 1.9046610580 |
| 0.10 | 0.8948886451 | 1.9027440018 |
| 0.12 | 0.8738116249 | 1.9019184604 |
| **0.1250325942** | **0.8685170918** | **1.9018836119** |
| 0.13 | 0.8632958648 | 1.9019175940 |
| 0.15 | 0.8423329170 | 1.9027433903 |
| 0.20 | 0.7905374996 | 1.9096496947 |
| 0.25 | 0.7400499812 | 1.9234466776 |

Near \(f=0\) the curve has the exact expansion
\[
C(f)=\left(\frac{64}{9}\right)^{1/3}
     -\frac f3+\frac{11}{18}3^{2/3}f^2+O(f^3). \tag{12}
\]
For \(k\) fields, \(f=(\log k)/H\), so
\[
C=\left(\frac{64}{9}\right)^{1/3}
  -\frac{\log k}{3H}+O\!\left(\frac{(\log k)^2}{H^2}\right).
\]
The first \(e\)-fold of fields buys only \(1/(3H)\) in the coefficient.
A fixed improvement \(\epsilon\) therefore needs
\(\log k=\Theta(H)\), i.e. \(k=e^{\Theta(H)}\); a polynomial or any
subexponential fan has constant \(1.923\). Since \(k\) is an integer, one
takes \(k=\lceil e^{f_*H}\rceil\); the induced change in \(f\) is
\(O(e^{-f_*H})\), hence in \(C\) is \(O(e^{-2f_*H})\), far below the
\(O(1/H)\) terms of §6.

## 4. Field sizes and heterogeneous fans

The rational side is shared, so the fan uses one \(m\); in the normalized
ledger there is also one degree \(d=\delta D\), so \(\delta\) and \(v\)
are common. Only the per-field cutoffs \(a_i\) and the group counts
\(e^{f_iH}\) vary in this section.
Write \(K=(1/\delta+\delta v)/3\), so
\[
s_{A,i}=s_A(a_i)=\frac{K}{a_i}.
\]
Let \(c\) be the exponent of the total algebraic column count, so
\[
a_i+f_i\le c\quad\hbox{for every }i, \tag{13}
\]
(if the rational exponent \(r\) exceeds \(c\), the supply row is only
stronger, so using \(c\) is a valid relaxation).
and let
\[
Y=\operatorname{logsumexp}_i\bigl(f_i-s_A(a_i)\bigr)
\]
be the exponent of the total algebraic yield. Then
\[
Y\le c+\operatorname{logsumexp}_i\bigl(-a_i-s_A(a_i)\bigr)
 \le c-\min_i\bigl(a_i+s_A(a_i)\bigr). \tag{14}
\]
Let \(i_*\) attain the minimum and put \(a_*=a_{i_*}\). The supply row is
\(2v-s_R+Y\ge c\), so
\[
2v\ge s_R+c-Y\ge s_R+a_*+s_A(a_*). \tag{15}
\]
But (15) is exactly the supply inequality of a single homogeneous field
with cutoff \(a_*\). Applying the universal bound of §2 to that field
gives \(C\ge C_*\). Hence **no heterogeneous fan, no cluster of cutoffs,
and no unequal field sizes can beat the homogeneous fan.** Equality in
(14) requires all fields to sit at the same \(a_*=\sqrt K\) (where
\(s_A(a_*)=a_*\)) and all counts to saturate \(a_*+f_i=c\); that is the
homogeneous optimum of §2. A two-tier fan, or a "cloud" of cheaper fields
under a large-cutoff field, is strictly dominated: the cloud adds columns
or contributes a yield below the best single cutoff.

Unequal degrees are outside the normalized ledger of §1, which uses one
\(m\), one \(d=\delta D\), and one rational side. Two remarks suffice for
the present question. If each degree group pays for its own rational table,
the total cost is the maximum over the groups, so the best group alone
dominates and no gain is possible. If all groups share one \(m\), the
height \(A=\log m/(DH)\) is common and the bookkeeping changes; that
generalized model is not needed here and is not claimed to give a lower
bound. In the shared-\(m\), common-degree model of §1, the optimization
over the field size is the one displayed in §2, with
\(\delta_*=\sqrt{2(2+\sqrt{13})/(3C_*)}\).

## 5. Generation, testing, and the polynomial count

The ledger above treats the fan as free except for the \(+f\) rows. This
section checks that the generation and testing costs really are absorbed.

### 5.1 The polynomial box is large enough

A degree-\(d\) polynomial of coefficient height \(e^{A\,DH}\) has
\((d+1)\) coefficients, and the condition \(F(m)\equiv0\pmod N\) cuts the
count by \(N=e^{D^2H}\). Heuristically (equidistribution of \(F(m)\) mod
\(N\)),
\[
\#\{F:\deg F\le d,\ \|F\|_\infty\le e^{A\,DH},\ F(m)\equiv0\!\!\pmod N\}
 \approx \frac{(2e^{A\,DH})^{d+1}}{N}
 =e^{\,[(\delta D+1)A-D]DH+o(DH)}. \tag{16}
\]
At the GNFS height \(A=1/\delta\) this is
\[
e^{\,DH/\delta+o(DH)}=e^{\,(D/\delta)H(1+o(1))}, \tag{17}
\]
which is vastly larger than the fan size \(e^{fH}=e^{0.125H}\), because
\(D/\delta\to\infty\). The fan is therefore a fraction
\[
e^{-(D/\delta-f)H(1+o(1))}
\]
of the available polynomial box. So no height inflation is needed at
leading order, and the leading coefficient \(A=1/\delta\) is unchanged.
(The exact base-\(m\) height is
\(1/\delta-1/(\delta^2D)+O(1/D^2)\), i.e. slightly *below* \(1/\delta\);
this is a lower-order effect only.)

The *proved* explicit construction of
[mnfs-r44-combination.md](mnfs-r44-combination.md) §2.1 (Fan Factories
Lemma 2.2) is \(F^{(j)}=F_0+j(x-m)\), \(1\le j\le k\), with coefficient
bound \((k+1)m\). The fan index therefore inflates the height by a factor
\(k=e^{fH}\): it adds \(\log k=fH\) to \(\log\|F^{(j)}\|\), i.e.
\[
\Delta A=\frac{fH}{DH}=\frac fD
\]
on the \(DH\) scale. This is \(o(1)\) in \(A\), but its effect on the
smoothness loss is
\[
\Delta s_A H=\frac{\Delta A}{3a}H
=\frac{f}{3aD}H
=\frac{f}{3a}\log\log N
=0.0504626\ldots\,\log\log N . \tag{17a}
\]
So the explicit fan *does* add a positive lower-order term of order
\(\log\log N\) to the exponent, with the numerical coefficient
\(f_*/(3a_*)=0.0504626\ldots\). It does not add a positive constant. The
varying heights do not destroy the leading multiplicity \(k\): the yield is
\[
e^{-s_A H}\sum_{j=1}^{k}j^{-1/(3aD)}
=e^{-s_A H}k^{\,1-1/(3aD)}(1+o(1)),
\]
so the \(k\) factor survives at leading order and the height variation
contributes exactly the penalty (17a). The counting bound (16)–(17) shows
that the height-\(m\) box already contains
\(e^{(D/\delta)H}\gg e^{fH}\) polynomials, so a lattice selection can
plausibly avoid even this lower-order term; that selection is heuristic.
The proved construction is sufficient for the leading coefficient either
way.

### 5.2 Generation cost

The base polynomial \(F_0\) with \(F_0(m)=N\) is obtained by base-\(m\)
expansion in \(e^{o(H)}\) bit operations. The explicit construction
\(F^{(j)}=F_0+j(x-m)\) needs no lattice search: it is \(e^{fH}\) polynomial
additions, each \(O(d)\) coefficient operations on \(O(DH)\)-bit numbers,
hence \(e^{fH+o(H)}\) in total. If one instead enumerates the lattice
\(\{F:\deg F\le d,\ F(m)\equiv0\pmod N\}\), LLL costs
\(\operatorname{poly}(d)(d\,DH)^{1+o(1)}=e^{o(H)}\), and enumerating the
\(e^{fH}\) short combinations costs \(O(d^2)\) arithmetic operations per
polynomial, hence \(e^{o(H)}\) per polynomial. In either case the total is
\[
e^{fH+o(H)}. \tag{18}
\]
Since the test row is \(e^{(2v-s_R+f)H}=e^{1.7768510H}\) at the optimum
and \(2v-s_R=1.6518184>0\), the generation cost is dominated by the test
row and adds nothing to the leading exponent.

### 5.3 Testing cost

For each of the \(e^{(2v-s_R)H}\) rationally smooth pairs one must test the
\(e^{fH}\) algebraic norms. Sieving the survivor set for a field and a prime
\(p\le e^{aH}\) costs \(O(1)\) per hit plus the root precomputation
\(\operatorname{poly}(\log p)=e^{o(H)}\). The number of (field, prime)
pairs is \(e^{(a+f)H}\), so root precomputation costs
\[
e^{(a+f)H+o(H)}=e^{cH+o(H)}\le e^{CH+o(H)}.
\]
The sieving itself costs
\[
e^{(2v-s_R+f)H}\sum_{p\le e^{aH}}\frac1p
 =e^{(2v-s_R+f)H+O(\log H)}. \tag{19}
\]
At the optimum this is \(e^{(C_*-f_*)H+O(\log H)}
=e^{1.7768510H+O(\log H)}\), strictly below the scan \(e^{C_*H}\).
The fan does not introduce a new per-test smoothness oracle: it multiplies
the number of calls to whatever oracle the single-field model uses by
\(e^{fH}\), which is exactly the \(+f\) in (C2). If the single-field model
absorbs that oracle in its scan (as the standard NFS accounting does), so
does the fan; the fan's own cost is the root precomputation and the
survivor sieving above, both within the ledger.

### 5.4 Yield per rational-smooth pair

At the optimum (1) gives
\[
Y_{\rm pair}=e^{(f_*-s_A)H}
 =e^{(0.1250325942-0.8259092118)H}
 =e^{-0.7008766176\,H}.
\]
So the fan does **not** make a typical rational-smooth pair productive; the
per-pair yield is exponentially small. What it does is multiply the
\(e^{1.6518184H}\) rational survivors by \(e^{0.8259092H}\) algebraic
relations per field and \(e^{0.1250326H}\) fields, giving the aggregate
\[
R=e^{(2v-s_R+f_*-s_A)H}=e^{0.9509418H}=e^{r_*H}.
\]
The gain is entirely in the aggregate: the algebraic cutoff can be lowered
from \(r_*=0.95094\) to \(a_*=0.82591\), which is affordable only because
the rational side is shared and the fan supplies the multiplicity.

## 6. Lower-order terms: no positive constant

The question is whether the \(e^{fH}\) count or the generation cost adds a
term \(\epsilon H\) with fixed \(\epsilon>0\), i.e. raises the effective
coefficient above \(C_*\). It does not. The exact statements are:

1. **The count is already in the ledger and is slack.** The \(+f\) in the
   yield and the \(+f\) in the column term \(a+f\) cancel in (4); the
   separate \(+f\) in the test row (C2) is what remains. At the optimum the
   test row is \(C_*-f_*\), below the scan by \(f_*=0.1250326\). A fan of
   size \(e^{fH}\) is admissible for every \(f\le s_R=0.2500652\); the
   optimum uses only half of that slack.
2. **Generation is dominated.** By (18) generation costs
   \(e^{fH+o(H)}\), and the test row costs \(e^{(2v-s_R+f)H}\) with
   \(2v-s_R=1.6518184>0\). Generation is smaller by
   \(e^{-1.6518184H}\).
3. **The polynomial box has room, and the explicit construction's height
   factor is lower order.** By (17) the height-\(1/\delta\) box has
   \(e^{(D/\delta)H}\) polynomials, while the fan needs \(e^{fH}\). The
   ratio is \(e^{-(D/\delta-f)H}=e^{-\Theta(DH)}\), so a selection inside
   the box needs no height inflation at leading order. The *proved*
   explicit construction \(F^{(j)}=F_0+j(x-m)\) does inflate the height by
   the factor \(k=e^{fH}\); by (17a) this contributes
   \(\Delta s_A H=fH/(3aD)=O(H/D)=O(\log\log N)\) to the exponent. This is
   a positive lower-order term, and it is the precise sense in which the
   \(e^{fH}\) count appears in the exponent: it adds \(O(\log\log N)\),
   not \(\epsilon H\).
4. **The remaining lower-order terms are \(o(H)\).** The sieve harmonic
   sum contributes \(O(\log H)=O(\log\log N)\); the Dickman prefactor
   contributes \(O(D)=o(H)\) because \(D/H=(\log\log N)^{-2/3}\to0\); the
   root precomputation is \(e^{cH+o(H)}\); LLL and coefficient arithmetic
   are \(e^{o(H)}\).
5. **Constant factors become \(1/H\).** The row/column balance is short by
   a constant factor: at \(C_*\) the supply is \(e^{rH}\), while the columns
   are \(e^{rH}\) rational plus \(e^{(a+f)H}=e^{rH}\) algebraic, i.e.
   \(2e^{rH}\). A row surplus requires increasing the box by
   \(\varepsilon\) with \(e^{\varepsilon H}>2\), i.e.
   \(\varepsilon>\log2/H\). The sparse solve on a matrix of dimension
   \(2e^{rH}\) costs \(4e^{2rH}=e^{C_*H+\log4}\), i.e. another
   \(\log4/H\). Integer ceilings, root choices, and retry factors are
   likewise \(e^{O(1)}=e^{o(H)}\).

Therefore the cost is
\[
e^{\,C_*H+O(\log\log N)}, \tag{20}
\]
not \(e^{(C_*+\epsilon)H}\) for any fixed \(\epsilon>0\). The coefficient
\(C_{\rm eff}=\limsup \log(\mathrm{cost})/H\) is \(C_*\). The infimum is not
attained at \(C_*\) because of the constant-factor row surplus, but for
every \(\varepsilon>0\) the budget \(C_*+\varepsilon\) is feasible; hence
the coefficient, as an infimum, is exactly \(C_*\).

In one sentence: **the \(e^{fH}\) polynomial count and the field-generation
cost add no positive constant to the \(L[1/3]\) coefficient; they are
already charged by the \(+f\) rows, the generation is dominated by the
sieve, and the only residual effects are \(O(\log\log N)\) in the exponent
or \(O(1/H)\) in the coefficient.**

## 7. Exact summary

The leading constant:
\[
C_*^3=\frac{92+26\sqrt{13}}{27}=6.8794197467\ldots,
\qquad
C_*=1.9018836118\ldots,
\]
and \(C_*\) is the unique nonnegative root of
\[
27C^6-184C^3-12=0.
\]
The optimal parameters:
\[
t_*=\frac{\sqrt{13}-1}{3}=0.8685170918\ldots,
\]
\[
a_*=\frac{C_*(\sqrt{13}-1)}{6}=0.8259092118\ldots,
\quad
r_*=v_*=\frac{C_*}{2}=0.9509418059\ldots,
\]
\[
f_*=\frac{C_*(4-\sqrt{13})}{6}=0.1250325942\ldots,
\quad
\delta_*=\sqrt{\frac{2(2+\sqrt{13})}{3C_*}}=1.4017532353\ldots,
\]
\[
s_R=2f_*=0.2500651883\ldots,\qquad
s_A=a_*=0.8259092118\ldots .
\]
The identities
\[
s_R=2f_*,\quad s_A=a_*=r_*-f_*,\quad
2v-s_R+f_*=C_*-f_*,\quad
2v-s_R-s_A+f_*=r_*
\]
are exact consequences of \(a_*=\sqrt K\) and \(t_*\).

Summary table:

| Quantity | Value | Role |
|---|---:|---|
| \(C_*\) | 1.9018836119 | infimum of the free-\(f\) ledger |
| \((64/9)^{1/3}\) | 1.9229994271 | finite \(k\), common cutoff |
| \(f_*\) | 0.1250325942 | optimal fan exponent, \(k_*=e^{f_*H}\) |
| \(a_*\) | 0.8259092118 | per-field algebraic cutoff |
| \(r_*=v_*\) | 0.9509418059 | rational cutoff and box scale |
| \(\delta_*\) | 1.4017532353 | optimal degree \(d=\delta_*D\) |
| \(s_R\) | 0.2500651883 | rational Dickman loss |
| \(s_A\) | 0.8259092118 | per-field algebraic loss |
| tests | 1.7768510177 | \(C_*-f_*\), slack |
| relations | 0.9509418059 | \(r_*\), equal to \(c\) |
| per-pair yield | \(-0.7008766176\) | exponent \(f_*-s_A\) |

## 8. Proved versus heuristic

**Proved in the charged ledger (some Lean-checked).**

- The cancellation (4): the fan exponent drops out of the necessary supply
  inequality. Elementary; the same reduction is used in
  `pooledHeightFreeFullTableBudget_iff`.
- The universal lower bound \(C\ge C_*\) for the homogeneous ledger, every
  \(f\ge0\), every cutoff split, and every \(\delta,v\). The Lean theorem is
  `Cogentic.Randomized.pooledHeightFreeFullTableBudget_iff` (with
  `heightFreeFullTableBudget_lower` and
  `normalized_full_table_cube`). The heterogeneous extension is the
  elementary concentration lemma (13)–(15).
- The exact minimization (8) and the value \(C_*^3=(92+26\sqrt{13})/27\):
  `fullTable_ratio_minimum`, `fullTableOptimum_cube`,
  `fullTableOptimum_polynomial_iff`, `fullTableOptimum_bounds`.
- The infinite family \(C(f)\) of (11), its minimum at \(f_*\), and the
  expansion (12): elementary calculus.
- The finite-\(k\) limit (10), \((64/9)^{1/3}\): the standard common-cutoff
  AM–GM; model-relative.
- The concentration lemma (13)–(15): heterogeneous fans reduce to a
  homogeneous necessary condition. Elementary.
- The explicit fan construction \(F^{(j)}=F_0+j(x-m)\), \(1\le j\le k\):
  \(k\) distinct degree-\(d\) polynomials with \(F^{(j)}(m)=N\), pairwise
  coprime, and coefficient height at most \((k+1)m\). This is Fan Factories
  Lemma 2.2, recorded in
  [mnfs-r44-combination.md](mnfs-r44-combination.md) §2.1; it is
  unconditional.

**Heuristic.**

- Irreducibility of the constructed \(F^{(j)}\) and distinctness of their
  number fields. The construction (common root, pairwise coprimality,
  coefficient bound) is proved; irreducibility and field distinctness are
  not. The count formula (16)–(17) is the equidistribution heuristic that
  makes the fan size plausible inside the height box.
- The independence of algebraic smoothness across the fan, and the product
  form (1) for the per-pair yield. This is assumption H1 of the NFS
  analysis.
- The rank/dependency supply, the nontriviality of the sign map, and the
  success probability of extraction. These are H3-type assumptions; the
  arithmetic condition is analyzed in
  [cogentic-mnfs-sign-map.md](cogentic-mnfs-sign-map.md), but the nonzero
  sign image is not proved for the acquired relations.
- The Dickman estimates and the \(1/3\) conversion \(D\log\log N=H\).
- The entire ledger is a charged cost model, not a RAM lower bound. In
  particular, the constant \(1.9018836\) is not a proved lower bound for
  factoring, and no claim is made below it.

Lee–Venkatesan give a randomized multiple-polynomial
square-congruence analysis at this coefficient (Theorem 2.1 for GNFS,
Remarks 2.7 and 4.4 for MNFS); the passage to a nontrivial factor remains
conditional (their Conjecture 7.1). See
[coppersmith-mnfs-constant.md](coppersmith-mnfs-constant.md) §4 and
[cogentic-mnfs-sign-map.md](cogentic-mnfs-sign-map.md).

## 9. Consequences

Within this ledger, the scan row \(2v\) and the solve row \(2c\) both bind
at \(C_*\), while the algebraic-test row is slack by \(f_*=0.1250326\).
Therefore:

- More fields do not help below \(f_*\); beyond \(f_*\) they raise the
  column charge and the cost.
- Cheaper smoothness tests do not help: the test row is already below the
  scan.
- A different cutoff split does not help: the exact infimum over all splits
  is \(C_*\), with equality in the relaxed ledger only at the displayed
  parameters.
- To go below \(C_*\) one must change a binding row: the rational scan
  \(2v\), the sparse solve \(2c\), or the shared-rational-table accounting.
  Sparse linear algebra with exponent \(\omega<2\), or an output-sensitive
  enumeration of rational-smooth pairs, are the natural candidates. This
  matches the survey's conclusion in
  [sub-190-survey.md](sub-190-survey.md) §2.2.

The constant \(1.9018836\) is therefore stable under the fan optimization:
it is not a finite-\(k\) artifact, not a bad cutoff split, and not a
hidden generation cost. It is the exact infimum of the terminal MNFS
ledger, conditional on the standard NFS heuristics.

The r44 composition question is separate. With the r44 private, residual,
and timer rows retained,
[mnfs-r44-combination.md](mnfs-r44-combination.md) shows that the combined
coefficient is at least \(1.9431365\) (frozen witness \(1.9431416161\)), so
the fan optimization here does not move that headline; \(1.9018836\) is
reached only by dropping those rows.

## References

- D. Coppersmith, *Modifications to the number field sieve*, J. Cryptology
  **6** (1993), 169–180. DOI 10.1007/BF00198464.
- J. Lee and R. Venkatesan, *Rigorous analysis of a randomised number field
  sieve*, J. Number Theory **187** (2018), 92–159; arXiv:1805.08873.
  Theorem 2.1, Remarks 2.7 and 4.4, Conjecture 7.1.
- The Lean ledger:
  `formal/cogentic/Cogentic/RandomizedFullTableOptimum.lean`
  (`fullTable_ratio_minimum`, `heightFreeFullTableBudget_iff`,
  `pooledHeightFreeFullTableBudget_iff`, `fullTableOptimum_polynomial_iff`).
- Research notes:
  [mnfs-r44-combination.md](mnfs-r44-combination.md) (the same \(M(\eta)\)
  curve, the explicit fan construction of Lemma 2.2, and the r44
  composition verdict),
  [coppersmith-mnfs-constant.md](coppersmith-mnfs-constant.md) (the
  \(1.902\) derivation and the r44 comparison),
  [cogentic-mnfs-sign-map.md](cogentic-mnfs-sign-map.md) (sign map and
  Lee–Venkatesan comparison),
  [keybreak-shared-terminal-prebuild.md](keybreak-shared-terminal-prebuild.md)
  (height-free terminal optimum and the \(t_*\) derivation),
  [sub-190-survey.md](sub-190-survey.md) (landscape and the binding rows).
- Fan Factories working paper (2026), for the amortized fan-factory
  variants; not used for the single-input constant here.

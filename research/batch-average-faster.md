# Batch and average-case faster factoring: the factory constant, special forms, and size-only advice

**Status and scope.** This note separates four things that are often conflated:
a single general input from scratch, a non-uniform algorithm with size-only
advice, a batch of same-size inputs, and a special-form input. All constants
below are heuristic \(L_N[1/3,c]\) estimates under the standard NFS
smoothness, independence and dependency heuristics. They are not deterministic
worst-case bounds. The \(1.6386\) figure is a per-target exponent *after* a
size-only precomputation or inside a large batch; it is **not** a per-input
worst-case bound. The only proved general bound remains the Lenstra--Pomerance
randomized expected \(L[1/2,1]\)-type bound; the claimed 2026 \(L[1/3,105]\)
result is unverified. No claim below \(1.5263\) for general \(N\) is made
here.

The main conclusions are:

1. Coppersmith's factory has exact constants
   \[
   c_{\rm pre}=\left(\frac{12+5\sqrt6}{3}\right)^{1/3}=2.0068500867\ldots,
   \qquad
   c_{\rm target}=\left(\frac{20+8\sqrt6}{9}\right)^{1/3}
   =1.6385862342\ldots,
   \]
   with \(c_{\rm pre}/c_{\rm target}=\sqrt{3/2}\). After
   \(L^{0.3682638525\ldots}\) same-size inputs the precomputation is
   amortized to the per-target floor.
2. The per-target floor is a joint **table/testing/linear-algebra** floor.
   The matrix dimension is \(L^{0.819293\ldots}\), so sparse linear algebra
   costs \(L^{1.638586\ldots}\); the table scan and the algebraic testing
   needed to supply the matrix tie at the same exponent. Free algebraic
   smoothness testing alone would still leave the linear algebra at
   \(1.638586\).
3. r44, its private ECM screen, auxiliary ideal banks and timers are
   terminal/descent devices. They do not change the factory's relation table
   or matrix dimension. In a factory the most generous r44 sharing still
   gives \(t_{\rm r44}\ge2(7/12)^{1/3}=1.6710993\ldots\); the frozen
   schedule gives \(1.7594702\ldots\); charging the auxiliary bank per
   target gives \(\ge1.9229994\). All are above \(1.6385862\). They do not
   lower \(1.639\).
4. SNFS at \(c_{\rm SNFS}=(32/9)^{1/3}=1.5262856567\ldots\) applies only to
   special-form \(N\). The set of \(N\le X\) with a degree-\(d\ge2\),
   height-\(X^{o(1)}\) polynomial representation (a superset of the
   \(1.5263\) SNFS regime) has size at most \(X^{1/2+o(1)}\). Its density is
   zero, and the average over uniform \(N\) remains the generic
   \(1.9229994\) (GNFS) or \(1.9018836\) (MNFS), not
   \(1.5263\). A positive-density special subset would still not lower the
   average exponent; to bring the average down to \(1.5263\), its complement
   would need density below \(L^{-0.397+o(1)}\).
5. A size-only advice table is reusable across all inputs of that size. The
   correct accounting is
   \[
   \text{one input: }L^{\max(s,t)},\qquad
   M=L^\mu\text{ inputs: }L^{\max(s-\mu,t)},
   \]
   where \(L^s\) is the precomputation and \(L^t\) the per-input cost. The
   factory has \((s,t)=(2.0068501,1.6385862)\). The \(1.6386\) is the
   non-uniform per-input heuristic bound with advice free; the uniform
   one-input cost is \(L^{2.0068501}\), worse than both MNFS and GNFS.

---

## 1. The four settings

### 1.1 Single input, uniform

The algorithm receives \(N\) and nothing else. The whole cost, including any
precomputation, is charged to \(N\). The best known heuristic constants are
\[
c_{\rm GNFS}=\left(\frac{64}{9}\right)^{1/3}=1.9229994271\ldots,
\qquad
c_{\rm MNFS}=\left(\frac{92+26\sqrt{13}}{27}\right)^{1/3}
=1.9018836119\ldots .
\]
These are already averages over the smoothness of the NFS relations; they are
not deterministic worst-case bounds. See `coppersmith-mnfs-constant.md` for
the ledger and the Lee--Venkatesan proof status.

### 1.2 Factory / non-uniform advice

A table depending only on the **size** of \(N\), not on \(N\)'s arithmetic, is
precomputed once. The per-input algorithm reads the table and does the
\(N\)-specific work. In complexity language this is non-uniform advice for the
input length. In the NFS factory the advice is the rational-smooth table
\(T=\{(a,b):a-bm\text{ is }B_1\text{-smooth}\}\), where \(m\) depends only on
the bit length. The table is reused for every \(N\) in the size range
\(m^d\le N<m^{d+1}\), which covers all \(N\) of that bit length.

### 1.3 Batch

Many same-size inputs are factored together. Work can be shared dynamically
without storing a complete table (Bernstein--Lange batch NFS), or a table can
be built once and reused (factory). The batch per-input exponent is an
amortized statement over the batch size, not a per-input worst-case bound.
Batch NFS's headline \(1.704\) is an **area--time** cost, not serial RAM time;
it is not comparable to the factory's RAM exponent.

### 1.4 Special form

\(N\) has a known low-height polynomial representation \(N=f(m)\), e.g. a
Mersenne, Fermat or Cunningham number, or a cyclotomic value \(\Phi_k(a)\)
with small \(a\). This gives SNFS at \(1.5262856567\ldots\), but only on a thin
set. It is a different input promise, not a general algorithm.

### 1.5 Three different averages

The word "average" appears in three inequivalent senses below:

1. **Average over a uniform input \(N\).** This is the ensemble relevant to
   "all inputs of a given size." SNFS is thin here, so the average stays at
   the generic \(1.9230\)/\(1.9019\).
2. **Average over the algorithm's smoothness randomness for a fixed \(N\).**
   This is what the NFS heuristic constants \(1.9230\), \(1.9019\), \(1.5263\)
   already are. They are not deterministic worst-case bounds.
3. **Average over a batch sharing size-only advice.** This is the amortized
   factory constant \(1.6386\), with the precomputation divided by the number
   of inputs. It is a statement about the batch, not about the input
   distribution.

The three averages can coexist in one algorithm, but their constants must
not be interchanged. In particular, the batch average \(1.6386\) does not
imply a per-input average of \(1.6386\) for a single input, and the special-form
average \(1.5263\) does not imply a uniform-input average below \(1.9230\).

---

## 2. Coppersmith's factorization factory

### 2.1 Notation and the reused data

Write
\[
H=(\log N)^{1/3}(\log\log N)^{2/3},\qquad
L[c]=e^{(c+o(1))H},\qquad
D=\left(\frac{\log N}{\log\log N}\right)^{1/3},
\]
so \(H=D\log\log N\) and \(L[c]=e^{cH+o(H)}\).

Fix a size class and an integer
\[
m=L^{\alpha D}=e^{(\alpha+o(1))D H}
\]
with \(\alpha>0\). The degree is
\[
d=\frac{D}{\alpha}+o(D).
\]
For every \(N\) with \(m^d\le N<m^{d+1}\), the base-\(m\) expansion gives a
monic polynomial \(f_N\) of degree \(d\) with
\[
f_N(m)=N,\qquad f_N(x)=x^d+c_{d-1}x^{d-1}+\cdots+c_0,
\quad 0\le c_i<m.
\]
The element \(\alpha_N\) is a root of \(f_N\), and
\(a-bm\equiv a-b\alpha_N\pmod N\).

The reusable object is the **rational table**. Choose a box
\(|a|,|b|\le L^\beta\) and a rational smoothness bound \(B_1=L^\delta\).
Define
\[
T=\{(a,b):\ |a|,|b|\le L^\beta,\ \gcd(a,b)=1,\ a-bm
\text{ is }B_1\text{-smooth}\}.
\]
The table depends on \(m\), hence only on the size class. It does **not**
depend on \(N\). The per-input object \(f_N\), the algebraic norms
\(f_N(a,b)\), the algebraic factor base and the linear-algebra matrix all
depend on \(N\) and cannot be reused.

This is the entire factory idea: share the rational side, which depends only
on size; pay separately for the algebraic side, which depends on \(N\).

### 2.2 The ledger

The rational value \(a-bm\) has size about \(m=L^{\alpha D}\). With cutoff
\(L^\delta\), the Dickman parameter is
\[
u=\frac{\log m}{\log L^\delta}=\frac{\alpha D}{\delta},
\qquad
u\log u=\frac{\alpha}{3\delta}H+o(H).
\]
Hence the rational smoothness probability is \(L^{-\alpha/(3\delta)}\), and
the table size is
\[
|T|=L^{\gamma},\qquad
\gamma=2\beta-\frac{\alpha}{3\delta}. \tag{2.1}
\]
The precomputation sieves the \(L^{2\beta}\) pairs of the box for rational
smoothness, at cost
\[
c_{\rm pre}=2\beta. \tag{2.2}
\]

For a target \(N\), the per-input work has two rows.

* **Algebraic testing.** Test the stored pairs for smoothness of
  \(f_N(a,b)\) with respect to an algebraic bound. The algebraic norm of
  \(a-b\alpha_N\) is of size \(L^{(\alpha+\beta/\alpha)D}\) (the coefficient
  height \(m=L^{\alpha D}\) contributes the \(\alpha\) term, the degree
  \(d=D/\alpha\) and box \(L^\beta\) contribute \(\beta/\alpha\)). With
  cutoff \(L^\delta\), the smoothness loss is
  \[
  \theta=\frac{\alpha+\beta/\alpha}{3\delta}. \tag{2.3}
  \]
  To obtain the \(L^\delta\) relations required by the matrix, one expects
  to test
  \[
  L^{\delta+\theta} \tag{2.4}
  \]
  stored pairs. Scanning the whole table would cost \(L^\gamma\), which is
  an upper bound; at the quoted optimum \(\delta+\theta=\gamma\), so the
  expected testing cost and the table size tie.
* **Linear algebra.** The matrix has dimension \(L^\delta\), so sparse linear
  algebra costs
  \[
  c_{\rm LA}=2\delta. \tag{2.5}
  \]

Thus
\[
c_{\rm target}=\max(\gamma,\delta+\theta,2\delta). \tag{2.6}
\]
The relation supply requires
\[
\gamma\ge\delta+\theta, \tag{2.7}
\]
i.e. the table must be at least as large as the expected number of tests
needed to find \(L^\delta\) relations. At the quoted optimum
\(\gamma=\delta+\theta=2\delta\), so all three rows tie.

### 2.3 The exact optimum

Coppersmith's optimization gives the closed forms
\[
c_{\rm target}
=\left(\frac{20+8\sqrt6}{9}\right)^{1/3}
=1.6385862342\ldots,
\qquad
c_{\rm pre}
=\left(\frac{12+5\sqrt6}{3}\right)^{1/3}
=2.0068500867\ldots .
\]
Lenstra's survey records exactly these two expressions;
the Fan Factories paper quotes the rounded pair
\((c_{\rm pre},c_{\rm target})\approx(2.0069,1.6386)\) and proves that
\(1.6386\) is the floor of the analyzed single-polynomial factory model at
precomputation \(2.0069\).

The corresponding parameters are
\[
\delta=\frac{c_{\rm target}}{2}=0.8192931171\ldots,\qquad
\beta=\frac{c_{\rm pre}}{2}=1.0034250434\ldots,
\]
\[
\alpha=6\delta^2\left(\sqrt{\frac32}-1\right)
=0.9051481189\ldots .
\]
The ratio is exactly
\[
\frac{c_{\rm pre}}{c_{\rm target}}
=\frac{\beta}{\delta}
=\sqrt{\frac32}=1.2247448714\ldots . \tag{2.11}
\]
The table exponent is
\[
\gamma=2\beta-\frac{\alpha}{3\delta}
=1.6385862342\ldots=2\delta=c_{\rm target}, \tag{2.8}
\]
and the algebraic smoothness loss is
\[
\theta=\frac{\alpha+\beta/\alpha}{3\delta}
=0.8192931171\ldots=\delta. \tag{2.9}
\]
So the table, the expected testing and the linear algebra all tie:
\[
\gamma=\delta+\theta=2\delta=c_{\rm target}. \tag{2.10}
\]
Equivalently, the table has \(L^{2\delta}\) entries, the square of the matrix
dimension \(L^\delta\).

The ledger at the quoted point is:

| row | exponent | value |
|---|---:|---:|
| rational sieve box | \(2\beta\) | \(2.0068500867\) |
| stored rational table | \(\gamma=2\beta-\alpha/(3\delta)\) | \(1.6385862342\) |
| algebraic testing (expected) | \(\delta+\theta\) | \(1.6385862342\) |
| sparse linear algebra | \(2\delta\) | \(1.6385862342\) |
| per-target maximum | \(\max(\gamma,\delta+\theta,2\delta)\) | \(1.6385862342\) |
| precompute minus per-target | \(2\beta-2\delta\) | \(0.3682638525\) |
| table slack | \(\gamma-(\delta+\theta)\) | \(0\) |

The precompute excess \(2\beta-2\delta=0.3682638525\ldots\) is exactly the
rational smoothness loss \(\alpha/(3\delta)\). It is the amortization
threshold, not a table slack. At leading order the table's expected yield is
exactly the \(L^\delta\) relations the matrix needs; there is no spare
rational table.

**Consistency derivation of the closed forms.** The quoted optimum satisfies
the model relations (2.8)--(2.9) and the ratio (2.11),
\[
r=\frac{\beta}{\delta}=\sqrt{\frac32}.
\]
From (2.8),
\[
\alpha=3\delta(2\beta-2\delta)=6\delta^2(r-1).
\]
From (2.9) and \(\theta=\delta\),
\[
3\delta^2=\alpha+\frac{\beta}{\alpha}
=6\delta^2(r-1)+\frac{r}{6\delta(r-1)}.
\]
Hence
\[
3\delta^2(3-2r)=\frac{r}{6\delta(r-1)},
\qquad
\delta^3=\frac{r}{18(r-1)(3-2r)}.
\]
With \(r=\sqrt{3/2}=\sqrt6/2\), this simplifies to
\[
c_{\rm target}^3=(2\delta)^3=\frac{20+8\sqrt6}{9},
\qquad
c_{\rm pre}^3=r^3c_{\rm target}^3=\frac{12+5\sqrt6}{3}.
\]
So the exact closed forms are reproduced by the model relations (2.8)--(2.9)
and the ratio (2.11). This is a reconstruction, not a proof that no other
parameter tuple is better; the optimality of the tuple is Coppersmith's, and
the Fan Factories paper proves the floor inside its stated model. The
companion note `factory-batch-r44.md` derives the same point from the
equivalent equation \(2\sqrt{\delta}+1/(6\delta)=3\delta^2\), with
\(\delta=0.8192931171\ldots\).

### 2.4 What is actually being paid for

At the quoted point:

* The **table** has \(L^{1.638586}\) entries. It is the size-only advice.
* The **rational sieve** costs \(L^{2.006850}\), because only a fraction
  \(L^{-\alpha/(3\delta)}=L^{-0.368264}\) of the box is rationally smooth.
* The **per-target algebraic testing** needs about \(L^{1.638586}\) tests
  to obtain the \(L^{0.819293}\) relations required by the matrix.
* The **per-target linear algebra** costs \(L^{1.638586}\), because the
  matrix dimension is \(L^{0.819293}\) and sparse linear algebra is
  quadratic in the dimension.
* The **per-target maximum** is therefore \(L^{1.638586}\), with the table,
  testing and linear algebra all tied.

This is the key to the r44/ECM question in §2.6: ECM is already at
\(L^{o(1)}\) per test, so its own cost cannot be reduced by a subexponential
factor. Even a free algebraic smoothness oracle would leave the linear
algebra at \(2\delta=L^{1.638586}\). The factory floor is not an ECM floor;
it is a joint table/testing/linear-algebra floor.

### 2.5 Amortization: how many integers are needed

Let \(s=c_{\rm pre}\), \(t=c_{\rm target}\), and let \(M=L^\mu\) be the number
of same-size inputs sharing the table. Since \(L\)-costs add by max,
\[
\text{total}(M)=L^s+M L^t=L^{\max(s,\mu+t)}, \tag{2.12}
\]
and the amortized per-input cost is
\[
A(\mu)=L^{\max(s-\mu,t)}. \tag{2.13}
\]
The factory has
\[
s=2.0068500867\ldots,\qquad
t=1.6385862342\ldots,\qquad
s-t=0.3682638525\ldots .
\]
Hence:

| goal | threshold \(\mu\) | \(M=L^\mu\) | leading-order \(M\) at 1024 bits |
|---|---:|---:|---:|
| beat GNFS per input on average | \(s-c_{\rm GNFS}=0.0838507\) | \(L^{0.0838507}\) | \(\approx 14\) |
| beat MNFS per input on average | \(s-c_{\rm MNFS}=0.1049665\) | \(L^{0.1049665}\) | \(\approx 27\) |
| reach the factory floor \(1.6385862\) | \(s-t=0.3682639\) | \(L^{0.3682639}\) | \(\approx 1.0\times 10^5\) |
| make the total batch cheaper than MNFS | same as \(0.1049665\) | \(L^{0.1049665}\) | \(\approx 27\) |

The 1024-bit counts use \(H\approx 31.27\) and set the \(o(1)\) term to zero;
they are leading-order illustrations, not runtime predictions. The exact
asymptotic statements are the exponents.

At \(\mu=s-t\), the total cost is \(L^s=L^{2.006850}\), and the average is
\(L^t=L^{1.638586}\). For \(\mu<s-t\), the average is \(L^{s-\mu}\), i.e. the
precomputation is still being paid down. For \(\mu\ge s-t\), the average
stays at \(L^t\); adding more inputs does not lower the exponent further.

**Uniform versus non-uniform.** The \(1.6386\) is the per-target exponent
when the table is free advice. In the uniform model, one input must build the
table, so the one-input cost is
\[
L^{\max(s,t)}=L^{2.0068500867},
\]
which is worse than MNFS \(L^{1.9018836}\) and GNFS \(L^{1.9229994}\). The
\(1.6386\) is therefore not a uniform per-input worst-case bound; it is an
amortized/non-uniform bound.
This is the main caveat of the whole factory line.

### 2.6 Do r44, ECM, auxiliary banks or timers lower \(1.639\)?

**ECM: no exponent gain.** ECM is already the per-test primitive in the
factory. A smoothness test on a number of size \(L^{O(1)}\) costs
\(L^{o(1)}\) because ECM's \(L[1/2]\)-type cost is below the \(L[1/3]\)
scale. The factory's algebraic testing row is \(L^{1.638586}\), tied with
the table and the linear algebra. Improving ECM, even to a hypothetical
\(O(1)\)-per-test oracle, changes only the \(o(1)\) and leaves the table and
linear algebra at \(1.638586\). ECM is necessary to make the testing row as
small as \(1.638586\); a slower smoothness test would make it larger. But a
faster ECM cannot lower the maximum, because the table and linear algebra
already tie it.

**r44: no.** The r44 ledger is a single-field, shared-base terminal/descent
model. Its per-input coefficient is the conditional \(1.9431417\), and its
box-only floor is \(1.9431411646\ldots\). More directly, the companion note
`factory-batch-r44.md` puts the r44 box inside a Coppersmith-style factory
and obtains three model-relative lower bounds:

| r44 factory reading | per-target \(t\) | vs \(1.6385862\) |
|---|---:|---:|
| maximal rational sharing (box + LA only) | \(\ge 2(7/12)^{1/3}=1.6710993\ldots\) | \(+0.032513\) |
| frozen r44 schedule (box + harvest + timers) | \(1.7594702\ldots\) | \(+0.120884\) |
| auxiliary ideal bank charged per target | \(\ge (64/9)^{1/3}=1.9229994\ldots\) | \(+0.284413\) |

All three are above Coppersmith's \(1.6385862\). The maximal-sharing point
has precomputation \(s=1.9496159\), lower than Coppersmith's \(2.0068501\),
but its per-target \(1.6710993\) is higher; the frozen schedule has
\(s=2.1236574\), worse in both. The reason is structural: the 38 auxiliary
ideal levels are sequential cleanups in the target's algebraic field, not a
fan of algebraic polynomials; the timers price private residual coordinates;
the ECM private screen is a per-target descent device. A factory shares the
rational table, but these rows remain per target. They are orthogonal to the
factory's \(\gamma\) and \(\delta\), and even the most generous r44 sharing
leaves \(1.6710993>1.6385862\). Composing r44 with the factory does not
lower the Coppersmith floor in these models; it raises it.

**Auxiliary ideal banks: no.** The factory's matrix dimension is the number
of factor-base columns \(L^\delta\). Auxiliary ideals are extra algebraic
levels used in the descent; they add per-target levels, not remove factor-base
columns. There is no argument that they reduce \(\delta\). A device that
reduced \(\delta\) would reduce \(2\delta\) and hence the factory constant,
but nothing in the r44 auxiliary-bank line does that.

**Timers/shared-base timers: no.** They reduce the cost of private residual
coordinates. They do not change the public rational table, the algebraic
factor base, or the matrix dimension. They are terminal-stage devices.

**MNFS/fan: no at the factory floor.** The Fan Factories paper proves that
for precomputation \(c\ge c_{\rm tr}=(2401/324)^{1/3}=1.9496158636\ldots\),
one polynomial per target is optimal and the per-target exponent falls to the
factory floor \(1.6385862\) at \(c=2.0068501\). The fan adds nothing in this
regime. With a smaller budget of one GNFS run, the fan gives
\(F(1.9229994)\approx1.7929\), which is above \(1.6386\). The fan converts a
*small* precomputation into a per-target saving; at the factory floor the
algebraic bound is already saturated, so extra fields do not help.

**Batch NFS: different metric.** Batch NFS removes the table and factors a
batch of \(L^{0.5}\) same-size integers with area \(L^{1.181}\), total time
\(L^{1.022}\), and area--time \(L^{1.704}\) per key. This is an AT product,
not serial RAM time. It is not a serial \(1.704\) per-input bound and does not
lower the RAM factory constant.

**What would lower \(1.6386\).** In the factory ledger, the only levers are:
(i) a smaller matrix dimension \(\delta\), which would require a smaller
factor base at the same smoothness yield; (ii) a faster sparse linear
algebra than the standard quadratic \(L^{2\delta}\); or (iii) sharing the
algebraic side across inputs, which is impossible for general \(N\) because
\(f_N\) depends on \(N\). The r44/ECM/auxiliary line does none of these. A
future device that reduces \(\delta\) or the linear-algebra exponent would
change the constant; nothing in the current repo does.

---

## 3. Special forms: SNFS \(1.5263\) and its density

### 3.1 The hypothesis and the constant

SNFS applies when there is a polynomial \(f\in\mathbb Z[x]\) of degree
\(d\ge2\), coefficient height \(A=N^{o(1)}\), and an integer
\(m\asymp N^{1/d}\) with
\[
f(m)=N
\]
(or \(N\mid f(m)\) with cofactor \(N^{o(1)}\)). The algebraic norm of
\(a-b\alpha\) is then governed by the small coefficient height rather than by
\(m\), so the \(1/\delta\) term in the GNFS ledger is absent. The terminal
ledger gives
\[
c_{\rm SNFS}=\left(\frac{32}{9}\right)^{1/3}
=1.5262856567\ldots . \tag{3.1}
\]
This is the classical SNFS constant. It is heuristic, but the special-form
relation supply is much better understood than the general case. Examples:
Mersenne/Fermat/Cunningham numbers \(a^e\pm b\), and cyclotomic values
\(\Phi_k(a)\) with small \(a\). Other special-form rows, such as the
one-sided index NFS at \(1.526\) for a flat index-form family and \(1.211\)
for a contrived \(p^2q\) family (`sub-190-survey.md` §8.4), are likewise
input promises, not general-\(N\) algorithms.

The essential hypothesis is the **small coefficient height**. For a general
\(N\), the base-\(m\) polynomial has coefficients of size about \(m=N^{1/d}\);
that height factor returns the GNFS ledger and \(1.9229994\). General \(N\)
cannot be given an SNFS-height polynomial without special structure.

### 3.2 Counting: SNFS-eligible integers have density zero

Fix \(d\ge2\) and \(A\ge1\). Let
\[
\mathcal S_{d,A}(X)=\{N\le X:\ \exists f\in\mathbb Z[x],\
\deg f=d,\ \|f\|_\infty\le A,\ \exists m\in\mathbb Z,\ f(m)=N\}.
\]
There are at most \((2A+1)^{d+1}\) polynomials. For each polynomial, the
leading coefficient is a nonzero integer, so for \(|m|\ge2Ad\),
\(|f(m)|\ge |m|^d/2\); hence there are at most \(O(X^{1/d}+Ad)\) integers
\(m\) with \(|f(m)|\le X\). Thus
\[
\#\mathcal S_{d,A}(X)
\le (2A+1)^{d+1}\left(X^{1/d}+Ad\right)
=O\left(A^{d+1}X^{1/d}+A^{d+2}d\right). \tag{3.2}
\]
For \(A=X^{o(1)}\) this is
\[
\#\mathcal S_{d,A}(X)=X^{1/d+o(1)}. \tag{3.3}
\]
Summing over \(d\ge2\), the \(d=2\) term dominates:
\[
\#\{N\le X:\ N\text{ has an SNFS representation of degree }d\ge2
\text{ and height }X^{o(1)}\}
\le X^{1/2+o(1)}. \tag{3.4}
\]
This is \(o(X)\): the density is zero. The \(d=2\) term is the largest in
this bound: there are \(A^{3+o(1)}\) quadratic forms and each has at most
\(X^{1/2+o(1)}\) values.

Several remarks pin down the scope.

* **Divisors with a small cofactor do not change the count.** If
  \(N\mid f(m)\) and the cofactor is \(N^{o(1)}\), then
  \(f(m)\le X^{1+o(1)}\). Each value has \(X^{o(1)}\) divisors, so (3.4) is
  multiplied by \(X^{o(1)}\). The density is still zero. This covers the
  usual SNFS promise "\(N\) is a divisor of a Cunningham-type value."

* **Degree 1 is trivial and gives no SNFS gain.** Every \(N\) is
  \(f(m)=m-1\) or \(m+1\), but the algebraic field is \(\mathbb Q\), the
  norm is linear of size \(N\), and the \(1.5263\) constant does not apply.
  The positive-density degree-1 representations are not a fast path.
* **Cyclotomic values are thin.** For \(N=\Phi_k(m)\le X\) with \(m\ge3\),
  \(\Phi_k(m)\ge(m-1)^{\varphi(k)}\), so
  \(\varphi(k)\le\log X/\log(m-1)\le\log_2 X\). The case \(m=2\)
  contributes only \(X^{o(1)}\) values. Hence only
  \(k\le O(\log^2 X)\) matter, and for each \(k\) there are
  \(O(X^{1/\varphi(k)})\) values. The terms with \(\varphi(k)=2\)
  (\(k=3,4,6\)) dominate:
  \[
  \#\{N=\Phi_k(m)\le X:\ k\ge3\}\le X^{1/2+o(1)}. \tag{3.5}
  \]
  The cases \(k=1,2\) are the degree-1 representations
  \(\Phi_1(m)=m-1\), \(\Phi_2(m)=m+1\); they cover all \(N\) but give no SNFS
  gain. If \(N\) is allowed to be a divisor of \(\Phi_k(m)\) with cofactor
  \(N^{o(1)}\), multiply by the \(X^{o(1)}\) divisor count; the density is
  still zero.
* **Growing degree does not help.** If \(d\) grows with \(X\), the count
  (3.2) is dominated by the smallest degrees \(d=2,3,\ldots\); the union over
  all \(d\ge2\) is still \(X^{1/2+o(1)}\) for height \(X^{o(1)}\). The number
  of polynomials \(A^{d+1}\) grows, but the number of values per polynomial
  \(X^{1/d}\) shrinks faster.
* **Allowing height \(X^\epsilon\) covers more but loses the SNFS
  constant.** With coefficient height \(A=X^\epsilon\), (3.2) gives
  \(X^{\epsilon(d+1)+1/d+o(1)}\); optimizing over \(d\) gives
  \(X^{2\sqrt\epsilon+\epsilon+o(1)}\), which is still \(o(X)\) for
  \(\epsilon<(\sqrt2-1)^2=0.17157\ldots\). But \(A=X^\epsilon\) is not the
  SNFS small-height regime: the coefficient term is no longer \(N^{o(1)}\) on
  the \(DH\) scale, and the constant degrades toward GNFS. There is no known
  positive-density family that keeps the full \(1.5263\) constant.
* **Products of special numbers are not automatically special.** A number
  that happens to be a product of two SNFS-eligible numbers does not thereby
  have a small-height polynomial representation of its own. Without the
  factors, the product structure does not trigger SNFS; with the factors, the
  factorization is already known. The fast path is a property of \(N\)'s
  representation, not of its unknown factorization.

### 3.3 Worst-case and average-case constants

The counting bound gives a sharp separation:

| input ensemble | constant | reason |
|---|---:|---|
| worst case over all \(N\le X\) | \(1.9229994\) (GNFS) or \(1.9018836\) (MNFS) | there exist \(N\) outside the thin SNFS set |
| uniform random \(N\le X\) | \(1.9229994\) (GNFS) or \(1.9018836\) (MNFS) | the SNFS set has density \(X^{-1/2+o(1)}\) |
| ensemble supported on SNFS forms | \(1.5262857\) | the representation is part of the input promise |
| mixture with special weight \(w\) | \(1.9229994\) for any fixed \(w\in(0,1)\) | the generic term dominates |

More quantitatively, for a single input from scratch, if an algorithm uses
SNFS on the special set and GNFS elsewhere, the average cost over uniform
\(N\in[X,2X]\) is
\[
(1-X^{-1/2+o(1)})L^{1.9229994+o(1)}
+X^{-1/2+o(1)}L^{1.5262857+o(1)}
=L^{1.9229994+o(1)}.
\]
The special term is smaller than the generic term by a super-polynomial
factor, because \(X^{-1/2}=L^{-D^2/2}\) and \(D^2\to\infty\). The \(o(1)\) in
the exponent absorbs the density loss.

For a general mixture with special weight \(w\) (possibly depending on \(X\)),
the average exponent is
\[
\max\left(1.5262857+\frac{\log w}{\log L},\
1.9229994+\frac{\log(1-w)}{\log L}\right). \tag{3.6}
\]
Thus a fixed positive \(w\) does not lower the average exponent: the generic
term still dominates. To bring the average all the way down to
\(1.5262857\), the special weight must be
\[
w=1-L^{-\delta+o(1)},\qquad
\delta\ge1.9229994-1.5262857=0.3967137. \tag{3.7}
\]
In other words, the generic complement must be smaller than
\(L^{-0.3967137+o(1)}\). The SNFS set has
\[
w\le X^{-1/2+o(1)}=L^{-D^2/2+o(1)},
\]
so its complement is \(1-o(1)\), vastly larger than \(L^{-0.3967}\). Thus
the SNFS set cannot lower the average exponent; it is thin, not dense. This
is the precise sense in which "positive density" would not be enough: one
needs density \(1-L^{-0.3967+o(1)}\), and the special set is nowhere near
that.

The same logic applies to the batch/factory setting with a different
ensemble: there the average is over the number of inputs sharing the advice,
not over the arithmetic of \(N\). Under the standard random-polynomial
heuristic, a factory can give \(1.6386\) per input for a typical input of the
size class once the advice is free, because the advice is correct for the
whole class. That is a non-uniform/heuristic statement, not an average over a
special subset of inputs and not a deterministic every-\(N\) bound.

A batch drawn entirely from a special family is yet another ensemble: there
SNFS gives \(1.5263\) to every input, and a special-form factory could share
more. That is a promise about the batch, not a uniform average over all
\(N\) of the size. The density result says that such a batch cannot be a
positive fraction of all same-size inputs.

### 3.4 The repo's cyclotomic-supply research

The note `cyclotomic-supply.md` proves a complementary obstruction for
public cyclotomic preprocessing. For a fixed list of polynomial exponents
\(P_1,\ldots,P_s\) and cyclotomic indices \(k_1,\ldots,k_m\), a fraction at
least \(1-\epsilon\) of balanced prime pairs \(X<p,q\le2X\) satisfies
\[
\gcd(\Phi_{k_j}(t),P_i(pq))\le C
\quad\text{for all }i,j,\ t\in\{p,q\}.
\]
Consequently each residual
\(\Phi_{k_j}(t)/\gcd(\Phi_{k_j}(t),P_i(N))\) has size
\(\gg N^{\varphi(k_j)/2}\). The result also covers lists whose degree and
content grow polynomially in the bit length, and even
\(K=X^{o(1)}\) simultaneously growing cyclotomic indices: on a fraction
tending to one, every residual retains a prime factor exceeding any
prescribed \(Y_0=X^{o(1)}\). So a public cyclotomic schedule cannot supply a
small residual or a smooth order multiple for typical balanced \(N\).

This is not the same statement as (3.4)–(3.5), but it points the same way:

* The SNFS/cyclotomic fast path requires \(N\) itself to be a special value,
  not merely to have factors whose cyclotomic orders are accessible. The
  density count (3.5) says such \(N\) are thin.
* The supply research says that even if one tries to construct cyclotomic
  advice from the public input \(N\), the typical residual at the factors is
  large. It rules out a cheap public cyclotomic supply of the kind used by
  the deterministic splitting algorithms; it does not create a positive-density
  SNFS family.
* The repo's average-case cyclotomic splitting results
  (`average-cyclotomic-splitting.md`) give polynomial average-time splitting
  from a **supplied** multiple of \(\Phi_k(p)\). They are average-input
  results with an oracle/supplied value, not a sub-\(1.9\) factoring
  algorithm and not an SNFS coverage theorem. Obtaining the multiple is
  outside the bit bound.

So the cyclotomic-supply line is relevant as an obstruction to one possible
"public advice" route, but the direct reason SNFS does not improve the
average case is the counting bound (3.4).

---

## 4. Preprocessing for all inputs of a given size

### 4.1 The advice model

Let \(s\) be the precomputation exponent and \(t\) the per-input exponent.
For \(M=L^\mu\) inputs of the same size:
\[
\text{total}=L^{\max(s,\mu+t)},\qquad
\text{average per input}=L^{\max(s-\mu,t)}. \tag{4.1}
\]
The one-input cost is \(L^{\max(s,t)}\). If \(s\le t\), the precomputation is
free in the exponent and the per-input cost is \(L^t\). If \(s>t\), the
amortization threshold is
\[
\mu_0=s-t, \tag{4.2}
\]
and the average is \(L^{s-\mu}\) for \(\mu<\mu_0\), \(L^t\) for
\(\mu\ge\mu_0\).

This is the general form of the factory/batch trade-off. The factory is the
case
\[
s=2.0068500867,\qquad t=1.6385862342,\qquad \mu_0=0.3682638525.
\]
The Fan factory is a curve \(t=F(s)\): with \(s=1.9229994\) (one GNFS run),
\(t\approx1.7929\), so \(\mu_0\approx0.1301\). With
\(s\ge c_{\rm tr}=1.9496159\), the optimal fan collapses to one polynomial
and \(t=F_1(s)\) falls to \(1.6385862\) at \(s=2.0068501\).

### 4.2 What can be reused, and what cannot

The factory's reusable data are exactly the size-only objects:

| object | depends on | reusable across \(N\) of the size class? |
|---|---|---|
| \(m\), the rational polynomial \(x-m\) | size | yes |
| rational table \(T=\{(a,b):a-bm\text{ smooth}\}\) | size | yes |
| rational factor base \(B_1=L^\delta\) | size | yes |
| base-\(m\) polynomial \(f_N\) | \(N\) | no |
| algebraic norms \(f_N(a,b)\) | \(N\) | no |
| algebraic factor base | \(N\) | no |
| linear-algebra matrix | \(N\) | no |

This table is the conceptual boundary. The rational side is shared; the
algebraic side and the matrix are not. The factory's per-target exponent is
the maximum of the table/testing row (which uses the shared rational data but
per-input algebraic tests) and the per-input linear-algebra row. At the
optimum all three tie at \(1.6386\). To go below it one would need to share
algebraic work across \(N\), which is impossible for general \(N\) because
\(f_N\) changes with \(N\), or reduce the matrix dimension, or use a faster
sparse solve; no current device does any of these.

### 4.3 Space, advice length, and the AT model

The factory table has \(L^{1.638586}\) entries, so the advice length is
\(L^{1.638586+o(1)}\). The precomputation time is \(L^{2.006850+o(1)}\). The
per-input time is \(L^{1.638586+o(1)}\) (table/testing and linear algebra),
and the table/testing row is \(L^{1.638586+o(1)}\) as well. Even in the
non-uniform model where the advice is free, the table is a huge space object;
the algorithm is not low-space.

In the area--time model the table storage is expensive. Bernstein--Lange's
batch NFS avoids the table and processes a batch of \(L^{0.5}\) same-size
integers with circuit area \(L^{1.181}\), total time \(L^{1.022}\), and
area--time \(L^{1.704}\) per key. This is a different metric. The factory's
\(1.6386\) is serial RAM time with a stored table; the batch NFS \(1.704\) is
AT per key. Neither dominates the other in all models, and the two numbers
should not be compared directly.

### 4.4 Amortized versus worst-case: the claim ledger

The following table states exactly what each number is and is not.

| claim | model | scope | status |
|---|---|---|---|
| \(L^{1.6385862}\) per input | non-uniform RAM, advice free | typical \(N\) of one size class, heuristic | factory floor; not uniform worst case |
| \(L^{2.0068501}\) for one input | uniform RAM, advice charged | one general \(N\) | worse than MNFS; the true one-input factory cost |
| \(L^{\max(2.0068501-\mu,1.6385862)}\) per input | uniform RAM, \(M=L^\mu\) inputs | batch/factory | amortized; not a per-input bound for \(\mu<\mu_0\) |
| \(L^{1.7929}\) per input after \(L^{1.923}\) | non-uniform/amortized | many same-size \(N\) | Fan factory, working paper |
| \(L^{1.8839}\) per input at \(\mu=0.0213\) | batch RAM, no precomputation | batch of \(L^{0.0213}\) | Fan batch NFS, working paper |
| \(L^{1.704}\) per key | area--time | batch of \(L^{0.5}\) | batch NFS; not serial RAM |
| \(L^{1.5262857}\) | special-form RAM | \(N\) with known SNFS representation | zero density among all \(N\) |
| \(L^{1.9229994}\) / \(L^{1.9018836}\) | uniform single-input RAM | general \(N\) | heuristic; MNFS best known |

Two cautions:

1. **Do not present \(1.6386\) as a per-input worst-case bound.** In the
   uniform model the single-input cost is \(2.0069\), and the \(1.6386\) is
   only reached after \(L^{0.3683}\) inputs share the table. In the
   non-uniform model the \(1.6386\) is a per-input heuristic bound for
   typical inputs of the size class, assuming the table/advice is correct and
   free.
2. **Do not present \(1.5263\) as an average-case constant for uniform \(N\).**
   The special set has density zero; the average over uniform \(N\) is the
   generic \(1.9230\)/\(1.9019\). The \(1.5263\) is a best-case/conditional
   constant on special-form inputs.

---

## 5. Verdict and exact constants

### 5.1 Batch/average landscape

| method | constant | precompute / batch | model | scope |
|---|---:|---:|---|---|
| GNFS | \(1.9229994\) | none | RAM, one input | general \(N\) |
| MNFS | \(1.9018836\) | none | RAM, one input | general \(N\) |
| Coppersmith factory | \(1.6385862\) | \(2.0068501\) | non-uniform/amortized RAM | general \(N\), same size |
| r44 factory (max rational sharing) | \(\ge1.6710993\) | \(1.9496159\) | non-uniform/amortized RAM | general \(N\), same size |
| Fan factory (one GNFS run) | \(\approx1.7929\) | \(1.9229994\) | non-uniform/amortized RAM | general \(N\), same size |
| Fan batch NFS | \(1.8839\) at \(\mu=0.0213\) | none, batch \(L^{0.0213}\) | batch RAM | general \(N\), same size |
| Batch NFS | \(1.704\) | none, batch \(L^{0.5}\) | area--time | general \(N\), same size |
| SNFS | \(1.5262857\) | none | RAM, one input | special-form \(N\) only |
| r44 terminal model | \(1.9431417\) | none | conditional single-input | general \(N\), not competitive |

The best known batch/average **RAM** constant in this landscape is
\(1.6385862\), the factory floor. It is not known to be a lower bound for all
algorithms; it is the floor of the analyzed single-polynomial factory model
and the batch mode of the Fan Factories paper. The only general
framework lower bound in the repo's survey is the Zhu--Lv--Liu
\(1.5262857\) floor for the standard NFS/tower framework; the factory is
above it, so there is a gap between \(1.5263\) and \(1.6386\) that no known
batch algorithm reaches for general \(N\).

### 5.2 What would be needed to lower \(1.6386\)

Three possible routes, none currently realized:

1. **Smaller matrix dimension \(\delta\).** The linear-algebra row is
   \(2\delta\). A device that reduces the factor base or the number of
   independent columns while preserving the relation yield would lower the
   constant. The r44 auxiliary banks add levels, not remove columns; the
   class-group transport line has no proved sub-\(J\) replacement.
2. **Faster sparse linear algebra.** If the \(L^{2\delta}\) exponent could be
   reduced, the factory floor would drop. The r44/KeyBreak line does not
   contain such an improvement; its \(1.943\) ledger is a terminal/descent
   model, not a sparse-solver advance.
3. **Sharing the algebraic side across inputs.** For general \(N\) this is
   impossible because \(f_N\) depends on \(N\). For special-form families the
   algebraic polynomial is fixed and can be shared, but the family has
   density zero; this is the SNFS/factory-for-special-forms direction, not a
   general-\(N\) route.

ECM improvements alone cannot do it: the testing row ties the table and the
linear algebra at \(1.638586\), and ECM is already \(L^{o(1)}\) per test.
Even a free algebraic smoothness oracle leaves the linear algebra at
\(1.638586\).

### 5.3 What would be needed to cover a positive density with SNFS

A positive-density fast path at \(1.5263\) would require a family
\(\mathcal F\subseteq\mathbb Z\) of density bounded away from zero such that
every \(N\in\mathcal F\) has a small-height polynomial representation of
degree \(d\ge2\). The counting bound (3.4) shows that the set of all such
\(N\) has density at most \(X^{-1/2+o(1)}\), so no such family exists. The
only positive-density representations in the small-height regime are degree 1,
which give no SNFS gain. Cyclotomic values, divisors of cyclotomic values, and
products of special numbers are all thin or do not give a representation of
\(N\) itself.
A positive-density special subset would still not lower the average exponent;
to bring it down to \(1.5263\), the complement would need density below
\(L^{-0.3967+o(1)}\), and the SNFS set is far from that.

The honest summary is:

* **Batch/factory:** \(1.6385862\) per target after \(L^{2.0068501}\)
  precomputation, or after a batch of \(L^{0.3682639}\) same-size integers.
  This is the best known batch/average RAM constant, and it is amortized/non-uniform,
  not a per-input worst-case bound.
* **Special form:** \(1.5262857\) on SNFS-eligible \(N\), a zero-density set.
  The worst-case and uniform-average constants remain \(1.9229994\) (GNFS)
  or \(1.9018836\) (MNFS).
* **r44/ECM/auxiliary devices:** no reduction of \(1.6385862\). The binding
  rows are the table/testing and linear algebra, all at \(2\delta=1.6385862\);
  ECM is already \(L^{o(1)}\) per test. In a factory the most generous r44
  sharing gives \(t_{\rm r44}\ge1.6710993\), the frozen schedule
  \(1.7594702\), and the bank-per-target reading \(\ge1.9229994\); all are
  above \(1.6385862\).

---

## References

* D. Coppersmith, *Modifications to the number field sieve*, J. Cryptology
  **6** (1993), 169--180. DOI 10.1007/BF00198464.
* A. K. Lenstra, *General purpose integer factoring*, ePrint 2017/1087,
  §5.5.4. Records the closed forms
  \(((20+8\sqrt6)/9)^{1/3}\) and \(((12+5\sqrt6)/3)^{1/3}\).
* D. J. Bernstein and T. Lange, *Batch NFS*, SAC 2014, ePrint 2014/921.
  Precomputation \(L^{2.006}\), per-target \(L^{1.638}\), amortization over
  more than \(L^{0.368}\) inputs; AT exponent \(1.704\).
* K. Dvijotham, N. Heninger, O. Jones, P. Kohli, B. Kozlovskii,
  S. Kushagra, C. Pabbaraju, R. Stanforth, A. Thakurta, E. Thomé,
  N. Tomasev, A. Z. Wagner, *Fan Factories: Multiple Number Fields in
  Factorization Factories and Batch NFS*, Google DeepMind working paper,
  5 November 2026.
  [PDF](https://storage.googleapis.com/deepmind-media/papers/Fan_Factories_Multiple_Number_Fields_in_Factorization_Factories_and_Batch_NFS.pdf).
  Factory floor \(1.6386\) at \(2.0069\); one-GNFS-run fan \(1.7929\);
  batch mode \(1.8839\) at \(\mu=0.0213\), floor at \(\mu\approx0.3683\).
* J. Lee and R. Venkatesan, *Rigorous analysis of a randomised number field
  sieve*, J. Number Theory **187** (2018), 92--159; arXiv:1805.08873.
  Theorem 2.1 and Remarks 2.7, 4.4.
* C. Pomerance, *A Tale of Two Sieves*, Notices Amer. Math. Soc. **43**
  (1996), 1473--1485.
* Repo notes:
  `coppersmith-mnfs-constant.md` (SNFS/MNFS ledger and proof status),
  `faster-factoring-landscape.md` (landscape table),
  `sub-190-survey.md` (batch/factory survey and model taxonomy),
  `cyclotomic-supply.md` (fixed-list and growing-index cyclotomic
  obstructions),
  `average-cyclotomic-splitting.md` (average-time splitting from a supplied
  multiple),
  `r44-box-geometry.md`, `r44-timer-variants.md` and `r44-sharp-cap.md`
  (r44 terminal ledger),
  `factory-batch-r44.md` (r44-in-factory lower bounds
  \(1.6710993\), \(1.7594702\), \(\ge1.9229994\)),
  `cogentic-mnfs-sign-map.md` (Fan Factories model and sign map).

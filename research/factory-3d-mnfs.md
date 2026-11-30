# Reusing an MNFS rational table or a 3D terminal table in a factorization factory

**Status and scope.** This is an amortized batch/factory cost-model note, in the
same sense as [`batch-average-faster.md`](batch-average-faster.md) and
[`factory-batch-r44.md`](factory-batch-r44.md). It is **not** a per-input upper
bound, **not** a per-input lower bound, and **not** a Theorem-1-style statement.
All constants are heuristic \(L_N[1/3,c]\) exponents under the standard NFS
smoothness, independence and dependency heuristics. The \(1.638586\) figure is
a per-target exponent *after* a size-only precomputation or inside a batch; one
input from scratch costs \(L^{2.006850}\), worse than MNFS. The \(1.817121\)
figure is the conditional accounting value of the ternary object in
[`terminal-dimension-barrier.md`](terminal-dimension-barrier.md); per
[`terminal-3d-form.md`](terminal-3d-form.md) and
[`terminal-3d-cost.md`](terminal-3d-cost.md) it is **not** a genuine 3D field
norm, and the genuine 3D values are larger (\(2.080084\) or \(2.289428\)).

The note answers four questions. It reuses exactly the rational-side survivors
of Coppersmith's factory; that is the same table the Fan Factories paper calls
the shared rational side. It derives the precomputation, per-target,
amortization and storage for that table and for a hypothetical 3D terminal
table, and it separates the answers from any per-input worst-case claim.

## Verdict

1. **MNFS rational table: the factory already is the fan.**
   The stored object is
   \(T=\{(a,b):|a|,|b|\le A,\ \gcd(a,b)=1,\ a-bm\ \text{is}\ B_1\text{-smooth}\}\),
   with \(m\) a function of the bit length only. This is precisely the dataset
   reused in the Fan Factories fan factory. The fan gives a one-parameter curve
   \((s,t)=(c,F(c))\):
   \[
   F(1.901884)=1.901884,\quad
   F(1.923)=1.792884,\quad
   F(1.94)=1.713276,\quad
   F(2.006850)=1.638586.
   \]
2. **MNFS does not lower \(1.638586\).** At the Coppersmith floor the fan
   saturates: \(c\ge c_{\rm tr}=(2401/324)^{1/3}\) makes one polynomial per
   target optimal, \(\tau=0\). The fan lowers the per-target cost at a *smaller*
   precomputation; it does not move the floor.
3. **The precomputation is amortizable, but only to \(t\), not below it.**
   For \(M=L^\mu\) same-size targets,
   \[
   A(\mu)=\max(s-\mu,t),\qquad \mu_0=s-t.
   \]
   Coppersmith: \(s=2.006850\), \(t=1.638586\), \(\mu_0=0.368264\). A
   one-GNFS-run fan: \(s=1.923\), \(t=1.792884\), \(\mu_0=0.130116\).
4. **3D terminal table: no reduction and no cross-target amortization.**
   The terminal box is attached to a request prime \(\ell\) and to the target's
   own field \(f_N\); its survivors are target-tagged. The only size-only part
   is the geometry/sieve template, which has exponent \(0\). Hence there is no
   positive-exponent shareable terminal table to amortize. As a ledger row, the
   conditional \(1.817121\) is above \(1.638586\); the genuine 3D values
   \(2.080084\) (injective rank-3 lift) and \(2.289428\) (guarded field norm)
   are further above. Imposing such a row cannot lower \(1.639\); at budgets
   where it binds it *raises* the per-target to at least \(1.817\).
5. **The optimal amortized constant is \(c_B(\mu)\), the lower envelope of the
   factory curves \(\max(c-\mu,F(c))\).** It is \(1.638586\) for
   \(\mu\ge0.368264\), and \(1.901884\) at \(\mu=0\). The MNFS table and the Coppersmith table are the
   same amortization model. The 3D terminal contributes no point to the
   envelope.

---

## 1. Units and the two candidate reused objects

Write
\[
H=(\log N)^{1/3}(\log\log N)^{2/3},\qquad
L[c]=e^{(c+o(1))H},\qquad
D=\left(\frac{\log N}{\log\log N}\right)^{1/3},
\]
so \(H=D\log\log N\). For a batch of \(M=L^\mu\) targets of one bit length,
define \(s\) by "precomputation \(L^s\)" and \(t\) by "per-target \(L^t\)".
Then
\[
\text{total}=L^{\max(s,\mu+t)},\qquad
\text{per-target}=L^{\max(s-\mu,t)}. \tag{1.1}
\]
The break-even batch size is
\[
\mu_0=s-t,\qquad K_0=L^{s-t}. \tag{1.2}
\]
This is the standard factory arithmetic; see
[`batch-average-faster.md`](batch-average-faster.md) §2.5, §4.1 and
[`cogentic-mnfs-sign-map.md`](cogentic-mnfs-sign-map.md).

For a table to be reusable across targets, it must depend only on the bit
length \(n\), not on the arithmetic of \(N\). The two candidate objects differ
sharply on this test:

| object | depends on | reusable across \(N\) of one size? |
|---|---|---|
| rational polynomial \(x-m\), \(m=\lfloor 2^{(n-1)/d}\rfloor\) | \(n,d\) | yes |
| rational survivors \(T=\{(a,b):a-bm\text{ smooth}\}\) | \(n,d\) | yes |
| rational factor base \(B_1\) | \(n,d\) | yes |
| fan \(f^{(j)}=f_N+j(x-m)\) | \(N\) | no |
| algebraic norms, algebraic factor base | \(N\) | no |
| linear-algebra matrix | \(N\) | no |
| terminal box at request prime \(\ell\) | \(N,\ell\), field | no |
| terminal survivors | \(N,\ell\), field | no |

The factory boundary is exactly this line: the rational side is shared, the
algebraic side and the matrix are per target. The MNFS fan lives on the
per-target side. The 3D terminal table lives on the per-target side as well.

**Notation warning.** This note follows the Fan Factories paper:
\(\delta\) is the degree constant \(d=\delta D\), \(\alpha\) the sieve exponent
\(A=L^\alpha\), \(\beta\) the rational-bound exponent \(B_1=L^\beta\), and
\(\gamma\) the algebraic-bound exponent \(B_2=L^\gamma\), with
\(\tau=\beta-\gamma\). The sibling notes
[`batch-average-faster.md`](batch-average-faster.md) and
[`factory-batch-r44.md`](factory-batch-r44.md) use \(\delta\) for the
rational-bound exponent and \(\beta\) for the sieve exponent. The numerical
points are identical; only the letters differ.

---

## 2. Reusing the MNFS rational table

### 2.1 The shared table

Fix a size class and
\[
m=\left\lfloor 2^{(n-1)/d}\right\rfloor,\qquad d=\delta D .
\]
Every \(N\in[2^{n-1},2^n)\) with \(\gcd(m,N)=1\) has a base-\(m\) expansion of
degree \(d\),
\[
N=f_N(m),\qquad f_N(x)=x^d+c_{d-1}x^{d-1}+\cdots+c_0,\quad 0\le c_i<m .
\]
The fan is
\[
f^{(j)}(x)=f_N(x)+j(x-m),\qquad j=1,\dots,L^\tau,\qquad \tau=\beta-\gamma\ge0 .
\]
Each \(f^{(j)}\) has the same root \(m\bmod N\) and degree \(d\); the coefficient
height is \(O(m)\), so the per-field algebraic norm is unchanged from the
single-polynomial case. The fan is a relation-supply device, not a smaller
norm.

The stored table is
\[
T=\{(a,b):\ |a|,|b|\le A=L^\alpha,\ \gcd(a,b)=1,\ a-bm\ \text{is}\ B_1=L^\beta
\text{-smooth}\}. \tag{2.1}
\]
It depends on \(n,d,\alpha,\beta\), not on \(N\). This is exactly the table a
Coppersmith factory stores and exactly the shared rational side of MNFS.

### 2.2 Ledger

The rational value \(a-bm\) has size \(L_N[2/3,1/\delta]\). Its smoothness loss
is \(1/(3\delta\beta)\), so the table size is
\[
|T|=L^{\varphi},\qquad \varphi=2\alpha-\frac{1}{3\delta\beta}. \tag{2.2}
\]
The precomputation sieves \(L^{2\alpha}\) pairs, hence
\[
s=2\alpha. \tag{2.3}
\]

For each target, test the stored pairs in each of the \(L^\tau\) fields. The
algebraic norm of \(a-b\theta_j\) has size \(L_N[2/3,\sigma]\) with
\[
\sigma=\frac1\delta+\delta\alpha. \tag{2.4}
\]
With algebraic cutoff \(B_2=L^\gamma\), the smoothness loss per field is
\(\sigma/(3\gamma)\). To obtain \(L^\beta\) relations, the expected testing
work is
\[
\beta+\frac{\sigma}{3\gamma}. \tag{2.5}
\]
Sparse linear algebra on a matrix of dimension \(L^\beta\) costs
\[
2\beta. \tag{2.6}
\]
Thus
\[
t=\max\left(2\beta,\ \beta+\frac{\sigma}{3\gamma}\right), \tag{2.7}
\]
and the relation supply needs
\[
2\alpha-\frac{1}{3\delta\beta}\ \ge\ \gamma+\frac{\sigma}{3\gamma}. \tag{Y}
\]
The first term of (Y) is the table yield at the rational cutoff; the right side
is the per-field algebraic supply plus the effective algebraic column charge.
For \(\gamma=\beta\) this is the single-polynomial factory; for \(\gamma<\beta\)
it is the fan.

### 2.3 The Coppersmith floor, in closed form

At the floor, testing saturates the linear algebra,
\(\beta+\sigma/(3\beta)=2\beta\), so
\[
\sigma=3\beta^2,\qquad 2\alpha=2\beta+\frac{1}{3\delta\beta}. \tag{2.8}
\]
Eliminating \(\alpha\),
\[
\frac1\delta+\delta\beta+\frac{1}{6\beta}=3\beta^2. \tag{2.9}
\]
Multiply by \(\delta\):
\[
\beta\delta^2+\left(\frac{1}{6\beta}-3\beta^2\right)\delta+1=0. \tag{2.10}
\]
The smallest feasible \(\beta\) occurs when this quadratic in \(\delta\) has a
double root:
\[
\left(3\beta^2-\frac{1}{6\beta}\right)^2=4\beta. \tag{2.11}
\]
Put \(y=\beta^3\). Then \((18y-1)^2=144y\), i.e.
\[
324y^2-180y+1=0,\qquad
y=\frac{5\pm2\sqrt6}{18}. \tag{2.12}
\]
The feasible (larger) root gives
\[
\beta_*=\left(\frac{5+2\sqrt6}{18}\right)^{1/3}=0.8192931171\ldots,
\]
\[
\delta_*=\frac{3\beta_*^2-1/(6\beta_*)}{2\beta_*}=1.1047915574\ldots,
\qquad
\alpha_*=\beta_*+\frac{1}{6\delta_*\beta_*}=1.0034250434\ldots .
\]
Therefore
\[
\boxed{\;
t_*=2\beta_*=\left(\frac{20+8\sqrt6}{9}\right)^{1/3}=1.6385862342\ldots,
\qquad
s_*=2\alpha_*=\left(\frac{12+5\sqrt6}{3}\right)^{1/3}=2.0068500867\ldots
\;}
\tag{2.13}
\]
and
\[
\frac{s_*}{t_*}=\sqrt{\frac32},\qquad
\mu_0=s_*-t_*=0.3682638525\ldots . \tag{2.14}
\]
At this point the table, the expected testing and the linear algebra all tie:
\[
\varphi=t_*,\qquad
\beta_*+\frac{\sigma_*}{3\beta_*}=2\beta_*=t_*,\qquad
\sigma_*=3\beta_*^2 .
\]
The derivation is the same as in
[`batch-average-faster.md`](batch-average-faster.md) §2.3 and
[`factory-batch-r44.md`](factory-batch-r44.md) §2.2; the closed form
\(((20+8\sqrt6)/9)^{1/3}\) is Coppersmith's, recorded by Lenstra's survey.

### 2.4 The fan curve and its saturation

For a precomputation budget \(c\), put \(\alpha=c/2\). For fixed \(\delta\),
minimise \(\gamma+\sigma/(3\gamma)\) over \(0<\gamma\le\beta\). The AM–GM point
is
\[
\gamma_*=\sqrt{\frac{\sigma}{3}}. \tag{2.15}
\]
There are two regimes.

**Regime I (fan active, \(c<c_{\rm tr}\)).** \(\gamma_*<\beta\). The yield is
tight at \(2\alpha-1/(3\delta\beta)=2\gamma_*\), so
\[
\beta=\frac{1}{3\delta(2\alpha-2\gamma_*)},\qquad
\tau=\beta-\gamma_*>0,\qquad t=2\beta. \tag{2.16}
\]
Minimise \(2\beta\) over \(\delta\).

**Regime II (saturated, \(c\ge c_{\rm tr}\)).** \(\gamma=\beta\). The yield is
\[
2\alpha-\frac{1}{3\delta\beta}\ \ge\ \beta+\frac{\sigma}{3\beta},
\]
i.e.
\[
\beta^2-2\alpha\beta+\frac{2}{3\delta}+\frac{\delta\alpha}{3}\le0, \tag{2.17}
\]
so the minimal feasible \(\beta\) is the lower root
\[
\beta=\alpha-\sqrt{\alpha^2-\frac{2}{3\delta}-\frac{\delta\alpha}{3}}.
\tag{2.18}
\]
Here \(\tau=0\) and \(t=2\beta\). The transition is
\[
c_{\rm tr}=\left(\frac{2401}{324}\right)^{1/3}=1.9496158636\ldots,
\qquad
F(c_{\rm tr})=\left(\frac{14}{3}\right)^{1/3}=1.6710993117\ldots .
\tag{2.19}
\]
The fan decreases continuously from \(F(c_{\rm MNFS})=c_{\rm MNFS}\) to
\(F(c_{\rm tr})=(14/3)^{1/3}\), then follows the single-polynomial curve to the
floor \(1.638586\) at \(c_*=2.006850\).

The numerical values used below are:

| budget \(c\) | regime | fan size \(\tau\) | per-target \(F(c)\) | storage \(2\gamma_*\) | \(\mu_0=c-F(c)\) |
|---:|---|---:|---:|---:|---:|
| \(1.901884\) | I | \(0.125033\) | \(1.901884\) | \(1.651818\) | \(0\) |
| \(1.910000\) | I | \(0.101751\) | \(1.858558\) | \(1.655056\) | \(0.051442\) |
| \(1.923000\) | I | \(0.066304\) | \(1.792884\) | \(1.660277\) | \(0.130116\) |
| \(1.930000\) | I | \(0.048090\) | \(1.759286\) | \(1.663106\) | \(0.170714\) |
| \(1.940000\) | I | \(0.023054\) | \(1.713276\) | \(1.667169\) | \(0.226724\) |
| \(1.949616\) | II | \(0\) | \(1.671099\) | \(1.671099\) | \(0.278517\) |
| \(2.006850\) | II | \(0\) | \(1.638586\) | \(1.638586\) | \(0.368264\) |

The storage column is the number of pairs, \(L^{2\gamma_*}\); see §5 for the bit
accounting. At the floor the fan has shrunk to one polynomial, which is the
paper's Theorem 3.3(b): for \(c\ge c_{\rm tr}\), one polynomial per target is
optimal.

**Consequence for the task's question.** The MNFS improvement is a
*precomputation trade-off*, not a new floor. It lowers the per-target cost when
the available precomputation is between \(c_{\rm MNFS}\) and \(c_{\rm tr}\):
the headline is \(F(1.923)=1.792884\) at a budget of one GNFS run. It cannot
lower \(1.638586\), because at the floor \(\gamma=\beta\) and the fan has
already collapsed. Equivalently, \(F(c)\ge1.638586\) for every \(c\), with
equality only at \(c\ge2.006850\).

---

## 3. Precomputation, per-integer cost, amortization and storage

### 3.1 The amortized constant

For a chosen precomputation exponent \(s\) and per-target exponent \(t\), the
per-target cost of a batch of \(M=L^\mu\) same-size targets is
\[
A(\mu)=\max(s-\mu,t). \tag{3.1}
\]
For the fan family, \(s=c\) and \(t=F(c)\), so
\[
A_c(\mu)=\max(c-\mu,\ F(c)),\qquad \mu_0(c)=c-F(c). \tag{3.2}
\]
The lower envelope over all budgets is the batch curve
\[
c_B(\mu)=\min_{c}\ \max(c-\mu,\ F(c)). \tag{3.3}
\]
This is the Fan Factories batch-mode theorem; the minimum is attained where
\(c-\mu=F(c)\) while the fan is active, then on the single-polynomial curve,
and is constant at \(1.638586\) for \(\mu\ge0.368264\).

### 3.2 Scheme table

| scheme | \(s\) | \(t\) | \(\mu_0=s-t\) | storage | \(A(\mu)\) |
|---|---:|---:|---:|---|---|
| MNFS, no sharing | \(0\) | \(1.901884\) | \(0\) | \(0\) | \(1.901884\) |
| Fan, budget \(c_{\rm MNFS}\) | \(1.901884\) | \(1.901884\) | \(0\) | \(L^{1.651818}\) pairs | \(1.901884\) |
| Fan, one GNFS run | \(1.923000\) | \(1.792884\) | \(0.130116\) | \(L^{1.660277}\) pairs | \(\max(1.923-\mu,1.792884)\) |
| Fan, budget \(1.94\) | \(1.940000\) | \(1.713276\) | \(0.226724\) | \(L^{1.667169}\) pairs | \(\max(1.94-\mu,1.713276)\) |
| Fan, budget \(c_{\rm tr}\) | \(1.949616\) | \(1.671099\) | \(0.278517\) | \(L^{1.671099}\) pairs | \(\max(1.949616-\mu,1.671099)\) |
| Coppersmith factory | \(2.006850\) | \(1.638586\) | \(0.368264\) | \(L^{1.638586}\) pairs | \(\max(2.00685-\mu,1.638586)\) |
| 3D terminal, hypothetical | \(s_3\) | \(\ge1.817121\) | \(s_3-t_3\) | target-tagged | \(\ge1.817121\); no gain |
| Batch, no stored table | \(0\) | \(c_B(\mu)\) | \(0\) | \(0\) | \(c_B(\mu)\) |

The first six rows use the same rational table; only the fan size and the
cutoffs differ. The last two rows are discussed in §3.3 and §4.

### 3.3 Batch mode without a stored table

If the targets are available together, the rational survivors can be streamed
in chunks instead of stored. The RAM exponent is the same as (3.3); the
storage is only the working matrix, \(L^\beta\). The paper's batch curve is:

| \(\mu\) | \(c_B(\mu)\) |
|---:|---:|
| \(0\) | \(1.901884\) |
| \(0.0213\) | \(1.8839\) |
| \(0.1000\) | \(1.8180\) |
| \(0.1301\) | \(1.7929\) |
| \(0.2785\) | \(1.6711\) |
| \(0.3683\) | \(1.638586\) |
| \(\ge0.3683\) | \(1.638586\) |

The transition at \(\mu=0.278517\) is the same \(c_{\rm tr}\) point: for
\(\mu>0.278517\) the optimal budget is in the saturated regime, so the
single-polynomial curve is used. The gain of batch mode over MNFS is at most
\(0.0180\), at \(\mu\approx0.0213\) — the paper's Theorem 3.4. It is small
because the batch curve is already close to MNFS at the left end and to the
floor at the right end.

### 3.4 Which scheme for which batch size

The total cost is \(L^{\max(s,\mu+t)}\). Comparing the one-GNFS-run fan with the
Coppersmith factory,
\[
\max(1.923,\ \mu+1.792884)
\quad\text{vs.}\quad
\max(2.006850,\ \mu+1.638586).
\]
The crossover is
\[
\mu=2.006850-1.792884=0.213966. \tag{3.4}
\]
For batches smaller than \(L^{0.214}\) the one-GNFS-run fan has the lower
*total* cost; for larger batches the Coppersmith factory wins. The per-target
lower envelope is always \(c_B(\mu)\).

The other two thresholds are:

* to beat MNFS on average with the fan at \(s=1.923\), need
  \(\mu>1.923-1.901884=0.021116\), i.e. about \(2\)–\(3\) targets at 1024 bits
  (the paper's "three or more integers");
* to beat MNFS on average with the Coppersmith factory, need
  \(\mu>2.006850-1.901884=0.104966\), i.e. about \(27\) targets at 1024 bits.

### 3.5 Concrete leading-order counts

Using \(H\approx31.27\) at 1024 bits and \(H\approx42.13\) at 2048 bits, and
setting the \(o(1)\) term to zero:

| threshold | exponent \(\mu\) | \(M\) at 1024 bits | \(M\) at 2048 bits |
|---|---:|---:|---:|
| fan beats MNFS | \(0.021116\) | \(1.9\) | \(2.4\) |
| Coppersmith beats MNFS | \(0.104966\) | \(26.6\) | \(83.3\) |
| fully amortize the one-GNFS fan | \(0.130116\) | \(58.5\) | \(240\) |
| fan/Coppersmith total-cost crossover | \(0.213966\) | \(805\) | \(8220\) |
| reach the floor \(1.638586\) | \(0.368264\) | \(1.0\times10^5\) | \(5.5\times10^6\) |

These are leading-order illustrations, not runtime predictions. The exact
asymptotic statements are the exponents.

---

## 4. Reusing a 3D terminal precomputation

### 4.1 What a terminal table would contain

A terminal step at a request prime \(\ell\asymp B\) for a target \(N\) consists
of:

* the target field \(F=\mathbb Q(\theta)\), where \(f_N(\theta)=0\);
* the request prime \(\ell\) (or the corresponding prime ideal), produced by
  the target's parent level;
* the lattice
  \[
  L_\ell=\{(a,b,c)\in\mathbb Z^3:\ a-bm-cm^2\equiv0\pmod\ell\};
  \]
* the box \([-S,S]^3\), \(S=B^g\);
* the lattice points whose norm is \(B\)-smooth.

The field \(f_N\), the request prime \(\ell\), and the lattice \(L_\ell\) all
depend on the target. There are \(B^{1+o(1)}\) request primes per target. The
only \(N\)-independent data are the dimension \(r=3\), the guard \(g=1+o(1)\),
and the enumeration template; these have exponent \(0\) in \(H\).

### 4.2 It is not shareable across targets

A table keyed by \((n,f_N,\ell)\) is target-tagged. For a second target \(N'\)
the field is \(f_{N'}\ne f_N\), and even for the same numerical \(\ell\) the
root and the lattice differ; the smoothness values differ. So the reuse factor
is \(1\), not \(L^\mu\). The "precomputation" is just the first target's
terminal work, and building it again for each target gives
\[
\text{total}=M\cdot L^{\max(s_3,t_3)},
\]
not \(L^{s_3}+M L^{t_3}\). There is no positive-exponent advice to amortize.

This is the same structural point as
[`factory-batch-r44.md`](factory-batch-r44.md) §3: the r44 auxiliary ideal
bank, timers and ECM screen are target-specific descent devices, not rational
side data. Moving from the 2D r44 box to a 3D box does not change the
dependence on \(N\); it changes only the per-box constant.

### 4.3 The \(1.817\) value and the genuine 3D values

The landscape note records \(1.817121\) as the conditional 3D terminal value
from [`terminal-dimension-barrier.md`](terminal-dimension-barrier.md). That
value is the guarded accounting constant of the **ternary homogeneous form**
\(F=F_0+2GR\) with \(F_0(r,s,q)=N\), which satisfies assumption (A1) but, for
\(d_f>3\), is not the norm form of a degree-\(d_f\) field. It has no prime
ideals, no child labels and no square certification
([`terminal-3d-form.md`](terminal-3d-form.md) §3.3,
[`terminal-3d-cost.md`](terminal-3d-cost.md) §6). It is an accounting object,
not a terminal NFS relation source.

The genuine 3D values are larger:

| object | value | status |
|---|---:|---|
| 2D terminal (paper) | \(1.922999\) | genuine, source |
| ternary accounting object, guarded | \(1.817121\) | conditional, not a norm |
| ternary accounting object, thin box | \(1.679895\) | conditional, thin-box count fails |
| injective rank-3 binary lift | \(2.080084\) | genuine, but effective width \(g_s=3g/2\) |
| genuine 3D field norm, guarded | \(2.289428\) | genuine, power-basis \(k=2\) |
| genuine 3D field norm, line sieve | \(2.543809\) | genuine, enumeration raises it |
| genuine 3D field norm, dense sieve | \(3.053\) | genuine, enumeration raises it |
| genuine 4D field norm, guarded | \(2.620741\) | genuine, \([6(r-1)]^{1/3}\) |
| genuine 5D field norm, guarded | \(2.884499\) | genuine, \([6(r-1)]^{1/3}\) |

So the premise "the 3D terminal is \(1.817\)" is itself the most favorable
*conditional* reading. The best genuine 3D construction is \(2.080084\); the
genuine field norm is \(2.289428\). Both are far above the factory floor
\(1.638586\). The only sub-\(1.639\) members of the dimension ladder are the
free-width \(r\ge4\) abstract values (\(1.526286\) at \(r=4\), \(1.416878\) at
\(r=5\), and lower beyond); all require the thin-box pointwise count that
fails for individual lattices, and none is a 3D terminal.

A numerical coincidence worth recording: the r44 maximal-sharing point of
[`factory-batch-r44.md`](factory-batch-r44.md) §4.1 lands exactly on this
transition. With \(b=(7/12)^{1/3}\), its \(s=7b/3=(2401/324)^{1/3}=c_{\rm tr}\)
and its \(t=2b=(14/3)^{1/3}=F(c_{\rm tr})\). Thus the most generous r44 box
sharing sits at the fan's saturation point, which is why its
\(t=1.671099\) is above Coppersmith's \(1.638586\) and cannot be improved by
"more sharing".

### 4.4 Does the 3D terminal lower \(1.639\)?

No, on either reading.

**Reading A: the terminal row is part of the same per-target ledger.** Then the
per-target exponent is
\[
\max(F(c),\ t_3),\qquad t_3\ge1.817121.
\]
Since \(F(c)\) decreases from \(1.901884\) to \(1.638586\), there is a
\(c^\dagger\approx1.918\) with \(F(c^\dagger)=1.817121\) (for larger \(t_3\)
there is no such \(c^\dagger\) and the row binds everywhere). For
\(c<c^\dagger\) the terminal row is slack; for \(c>c^\dagger\) it binds and
the per-target constant is \(t_3\ge1.817121\), which is *worse* than
\(1.638586\). In particular, at the Coppersmith budget the row would force
\(1.817121\), not \(1.638586\). Imposing the row cannot lower the floor; it
replaces the floor with a larger constant.

**Reading B: the terminal row is outside the Fan Factories accounting.** The
Fan Factories model prices the sieve, the smoothness tests and the linear
algebra; the terminal descent is not one of its rows (the model treats the
remaining NFS steps as lower-order or outside the accounting). In that accounting
the 3D terminal is simply not a term in \(F(c)\), so it cannot lower \(F(c)\)
either. A legitimate composition would have to re-derive the terminal row at
the factory parameters and prove that the resulting row is below \(1.638586\);
the available 3D values are all above it.

The reason the two numbers should not be combined by a naive max is that they
are model-relative bars in different accountings. The \(1.639\) floor is a
joint table/testing/linear-algebra floor at matrix dimension
\(L^{0.819293}\); the \(1.817\) bar is a terminal-only bar with its own box,
guard and norm-growth assumption. Taking a maximum across the two models is not
a composition of algorithms.

### 4.5 Can its precomputation be amortized?

No. The object to be reused would have to be size-only. The terminal table is
indexed by the target's field and request primes, so it is not. If one
hypothetically grants a size-only terminal table with precompute \(s_3\) and
per-target \(t_3\), the amortized constant is
\[
A_3(\mu)=\max(s_3-\mu,\ t_3,\ F(c))\ \ge\ t_3\ \ge\ 1.817121\ >\ 1.638586.
\]
So even the most generous hypothetical amortization cannot reach \(1.639\); it
is dominated by the plain Coppersmith table at large batches and by the fan at
small budgets. This is the formal reason the 3D terminal does not appear in
the lower envelope \(c_B(\mu)\).

---

## 5. Exact reused data and storage

### 5.1 The rational table

For a fixed bit length \(n\):

* \(d=\delta D\), \(m=\lfloor 2^{(n-1)/d}\rfloor\);
* \(A=L^\alpha\), \(B_1=L^\beta\);
* \(T=\{(a,b):|a|,|b|\le A,\ \gcd(a,b)=1,\ a-bm\text{ is }B_1\text{-smooth}\}\);
* optionally, for each \((a,b)\in T\), the sparse factorization of \(a-bm\)
  over the primes \(\le B_1\).

This is the entire size-only advice. The per-target objects are \(f_N\), the
fan \(f^{(j)}\), the algebraic norms, the algebraic factor base, the matrix,
the dependencies and the square roots. They are rebuilt or recomputed for each
target.

### 5.2 Storage accounting: pairs versus exponent vectors

The table has
\[
|T|=L^{\varphi},\qquad
\varphi=2\alpha-\frac{1}{3\delta\beta}=2\gamma_* . \tag{5.1}
\]
At the one-GNFS-run budget \(c=1.923\), \(\varphi=1.660277\); at the floor,
\(\varphi=1.638586\). Each pair \((a,b)\) has \(|a|,|b|\le L^\alpha\), so each
coordinate takes \(O(\alpha H)=L^{o(1)}\) bits, and each pair takes
\(L^{o(1)}\) bits. A sparse factorization of \(a-bm\) has \(O(H)\) prime
factors with multiplicity, so it is also \(L^{o(1)}\) entries per pair. Hence
the stored advice is
\[
L^{\varphi+o(1)}\ \text{bits}, \tag{5.2}
\]
which is the paper's "\(L^{1.6603}\) pairs" at the one-GNFS budget.

Storing a **dense** exponent vector over all \(\pi(B_1)=L^\beta\) rational
primes would instead cost
\[
L^{\varphi+\beta}\ \text{bits}, \tag{5.3}
\]
i.e. \(L^{2.556719}\) at \(c=1.923\) and \(L^{2.457879}\) at the floor. The
\(L^{1.6603}\) figure counts pairs, not dense vectors; implementations should
store the pairs and recover the sparse factorizations, or store the sparse
vectors. The batch mode stores no table at all: it streams the survivors and
keeps only the \(L^\beta\) matrix.

The working matrix has dimension \(L^\beta\): \(L^{0.896442}\) at \(c=1.923\)
and \(L^{0.819293}\) at the floor. This is the per-target memory; the table is
the shared memory.

### 5.3 The 3D terminal table

At \(g=1+o(1)\), a terminal box contains
\[
N=|L_\ell\cap[-S,S]^3|=\frac{S^3}{\ell}+O(S^2)\asymp B^2
\]
lattice points. Enumerating or storing one box costs \(L^{2b}\) entries before
the smoothness filter (the survivors are a subset), with \(b\) the terminal
cutoff exponent: \(2b=1.526286\) for the
genuine 3D field norm (\(b=(4/9)^{1/3}\)) and \(2b=1.211414\) for the ternary
accounting object (\(b=(2/9)^{1/3}\)). But there are \(B^{1+o(1)}\) request
primes per target, and the box is per request and per target. This is
per-target enumeration work, not size-only advice. It cannot be lifted into a
factory table.

---

## 6. Separation from per-input worst-case bounds

The following table states exactly what each number is and is not.

| claim | model | scope | status |
|---|---|---|---|
| \(L^{1.638586}\) per target | non-uniform RAM, advice free | every \(N\) of one size class, heuristically | factory floor; not uniform worst case |
| \(L^{2.006850}\) for one input | uniform RAM, advice charged | one general \(N\) | worse than MNFS; the true one-input factory cost |
| \(L^{\max(2.006850-\mu,1.638586)}\) | uniform RAM, \(M=L^\mu\) inputs | batch/factory | amortized; not a per-input bound |
| \(L^{1.792884}\) per target after \(L^{1.923}\) | non-uniform/amortized | many same-size \(N\) | Fan factory |
| \(L^{1.8839}\) per target at \(\mu=0.0213\) | batch RAM, no precomputation | batch of \(L^{0.0213}\) | Fan batch NFS |
| \(L^{1.817121}\) | conditional terminal accounting | ternary object, not a field norm | **not** a factory improvement |
| \(L^{2.080084}\) / \(L^{2.289428}\) | genuine 3D terminal | one target's terminal row | above \(1.638586\) |
| \(L^{1.901884}\) / \(L^{1.922999}\) | uniform single-input RAM | general \(N\) | heuristic; MNFS / GNFS |

Four cautions:

1. **No per-input worst-case claim.** \(A(\mu)\) is an average over
   \(L^\mu\) same-size targets and charges the precomputation to the batch. In
   the uniform model the one-input cost is \(L^{2.006850}\), worse than MNFS;
   the \(1.638586\) is reached only after \(L^{0.368264}\) targets share the
   table.
2. **No lower bound for factoring.** The constants are optima of a cost model.
   The \(1.923\) terminal barrier is itself model-relative. Nothing here
   excludes a different algorithm below \(1.638586\).
3. **The 3D premise is conditional.** \(1.817121\) is an accounting value for a
   non-norm ternary object. The genuine 3D constructions are \(2.080084\) and
   \(2.289428\), both above the factory floor. The thin 4D \(1.526286\) is an
   abstract A1 value that fails its pointwise count.
4. **Heuristics.** The fan and factory constants assume the standard NFS
   smoothness and independence heuristics (H1) and the dependency/fruitfulness
   heuristic (H3). The sign-map calculation in
   [`cogentic-mnfs-sign-map.md`](cogentic-mnfs-sign-map.md) identifies an
   arithmetic condition for the fruitfulness step; its nonzero image on the
   acquired relations remains to be proved. Lee--Venkatesan give a randomized
   square-congruence bound, not an unconditional factoring bound.

**What would actually lower \(1.638586\).** Within the factory ledger, the only
levers are: (i) a smaller matrix-dimension exponent (written \(\beta\) here,
\(\delta\) in [`batch-average-faster.md`](batch-average-faster.md)), which would
require a smaller factor base at the same smoothness yield; (ii) a faster
sparse linear algebra than \(L^{2\beta}\); (iii) sharing the algebraic side
across targets, which is impossible for general \(N\) because \(f_N\) changes
with \(N\). The MNFS fan does not do (iii) either: it shares the *rational*
side and fans the algebraic side, but each field's norm is unchanged. The 3D
terminal does none of the three: it is a terminal-descent device
and is target-tagged. This matches
[`batch-average-faster.md`](batch-average-faster.md) §5.2 and
[`factory-batch-r44.md`](factory-batch-r44.md) §5.

---

## 7. Reproduction

The floor and the fan curve were checked with the script below (Python 3; no
repository files touched). It reproduces the exact floor, the paper's
\(1.7929\) at a one-GNFS budget, the transition \(c_{\rm tr}\), and the
amortization thresholds.

```python
import math

# Fan Factories notation: delta = degree, alpha = sieve,
# beta = rational bound, gamma = algebraic bound.
b = ((5 + 2*math.sqrt(6))/18)**(1/3)          # beta*
d = (3*b*b - 1/(6*b))/(2*b)                   # delta*
a = b + 1/(6*d*b)                             # alpha*
s, t = 2*a, 2*b
assert abs(t**3 - (20 + 8*math.sqrt(6))/9) < 1e-12
assert abs(s**3 - (12 + 5*math.sqrt(6))/3) < 1e-12
assert abs(s/t - math.sqrt(1.5)) < 1e-12
print("floor: beta=%.10f delta=%.10f alpha=%.10f" % (b, d, a))
print("       s=%.10f t=%.10f mu0=%.10f" % (s, t, s-t))

def beta_min(c, dl):
    al = c/2
    sig = 1/dl + dl*al
    g = math.sqrt(sig/3)
    if al <= g:
        return float('inf')
    return max(g, 1/(3*dl*(2*al - 2*g)))

def F(c):
    lo, hi = math.log(0.3), math.log(4.0)
    gr = (math.sqrt(5) - 1)/2
    for _ in range(120):
        m1 = hi - gr*(hi - lo); m2 = lo + gr*(hi - lo)
        if beta_min(c, math.exp(m1)) < beta_min(c, math.exp(m2)):
            hi = m2
        else:
            lo = m1
    return 2*beta_min(c, math.exp((lo + hi)/2))

for c in [1.9018836118, 1.91, 1.923, 1.94, 1.9496158636, 2.0068500867]:
    print("F(%.10f) = %.10f" % (c, F(c)))
ctr = (2401/324)**(1/3)
assert abs(F(ctr) - (14/3)**(1/3)) < 1e-9
print("ctr = %.10f, F(ctr) = %.10f" % (ctr, F(ctr)))

def cB(mu):
    best = (float('inf'), 0.0)
    for i in range(801):
        c = 1.9018836118 + (2.05 - 1.9018836118)*i/800
        v = max(c - mu, F(c))
        if v < best[0]:
            best = (v, c)
    return best

for mu in [0, 0.0213, 0.1, 0.130116, 0.278517, 0.368264, 0.4]:
    v, c = cB(mu)
    print("mu=%.6f  cB=%.6f  (at c=%.6f)" % (mu, v, c))

for H in [31.27, 42.13]:
    print("H=%.2f: K(fan@GNFS)=%.1f  K(floor)=%.3g  "
          "K(cop-beats-MNFS)=%.1f  K(fan-beats-MNFS)=%.2f  "
          "K(crossover)=%.1f" % (
          H, math.exp(0.130116*H), math.exp(0.368264*H),
          math.exp(0.1049665*H), math.exp(0.0211164*H),
          math.exp(0.213966*H)))
```

The genuine 3D constants are checked in
[`terminal-3d-cost.md`](terminal-3d-cost.md) §9:

```python
b0 = (4/9)**(1/3); J = 2*b0
assert abs(12**(1/3)/3 + 4/(3*12**(1/3)*b0) - J) < 1e-12
assert abs(3*b0 - 12**(1/3)) < 1e-12          # c = 2.289428
b1 = (2/9)**(1/3)
assert abs(6**(1/3)/3 + 2/(3*6**(1/3)*b1) - 2*b1) < 1e-12
assert abs(3*b1 - 6**(1/3)) < 1e-12           # c = 1.817121
```

---

## References

* D. Coppersmith, *Modifications to the number field sieve*, J. Cryptology
  **6** (1993), 169--180. DOI 10.1007/BF00198464. MNFS \(1.9019\); factory
  \(2.0069\)/\(1.6386\).
* A. K. Lenstra, *General purpose integer factoring*, ePrint 2017/1087,
  §5.5.4. Records \(((20+8\sqrt6)/9)^{1/3}\) and \(((12+5\sqrt6)/3)^{1/3}\).
* D. J. Bernstein and T. Lange, *Batch NFS*, SAC 2014, ePrint 2014/921.
  Factory precomputation \(L^{2.006}\), per-target \(L^{1.638}\), amortization
  over \(L^{0.368}\) inputs; area--time \(1.704\).
* K. Dvijotham, N. Heninger, O. Jones, P. Kohli, B. Kozlovskii,
  S. Kushagra, C. Pabbaraju, R. Stanforth, A. Thakurta, E. Thomé,
  N. Tomasev, A. Z. Wagner, *Fan Factories: Multiple Number Fields in
  Factorization Factories and Batch NFS*, Google DeepMind working paper,
  5 November 2026.
  [PDF](https://storage.googleapis.com/deepmind-media/papers/Fan_Factories_Multiple_Number_Fields_in_Factorization_Factories_and_Batch_NFS.pdf).
  Factory floor \(1.6386\) at \(2.0069\); fan \(1.7929\) at one GNFS run;
  \(c_{\rm tr}=1.9496\); batch \(1.8839\) at \(\mu=0.0213\).
* J. Lee and R. Venkatesan, *Rigorous analysis of a randomised number field
  sieve*, J. Number Theory **187** (2018), 92--159; arXiv:1805.08873.
  Theorem 2.1, Theorem 2.3, Remarks 2.7 and 4.4.
* Repo notes: [`faster-factoring-landscape.md`](faster-factoring-landscape.md)
  (landscape table), [`batch-average-faster.md`](batch-average-faster.md)
  (factory closed forms and amortization), [`factory-batch-r44.md`](factory-batch-r44.md)
  (r44 factory), [`sub-190-survey.md`](sub-190-survey.md) (survey),
  [`coppersmith-mnfs-constant.md`](coppersmith-mnfs-constant.md) (MNFS ledger),
  [`cogentic-mnfs-sign-map.md`](cogentic-mnfs-sign-map.md) (amortized model and
  sign map), [`keybreak-shared-terminal-prebuild.md`](keybreak-shared-terminal-prebuild.md)
  (single-input shared terminal table),
  [`terminal-dimension-barrier.md`](terminal-dimension-barrier.md) (dimension
  accounting), [`terminal-3d-form.md`](terminal-3d-form.md) and
  [`terminal-3d-cost.md`](terminal-3d-cost.md) (the \(1.817\) object and the
  genuine 3D values), [`terminal-4d-5d.md`](terminal-4d-5d.md) (4D/5D).
* Concurrent sibling notes on the same composition:
  [`3d-mnfs-combination.md`](3d-mnfs-combination.md) (joint 3D/MNFS trade-off)
  and [`3d-algorithm-synthesis.md`](3d-algorithm-synthesis.md) (end-to-end 3D
  candidate and the A1 obstruction). They agree that the \(1.817\) value is
  conditional on a non-norm object and that the genuine 3D form is \(2.289428\).

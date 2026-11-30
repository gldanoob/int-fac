# MNFS relation collection plus the r44 later devices: can the constant drop below 1.9019?

**Verdict.** No. The MNFS fan lowers the *relation-collection / terminal* row to
the heuristic coefficient

\[
c_{\rm MNFS}=\left(\frac{92+26\sqrt{13}}{27}\right)^{1/3}=1.9018836118\ldots,
\]

but the four r44 later devices (ECM private screen, 38 auxiliary ideal banks,
timed residual calls, shared-base two-timer) are **algebraic/private-side,
field-local** rows. In the combined ledger they are either

* **subsumed** by the fan's relation supply (and then the algorithm is plain
  MNFS, not a combination), or
* **additive** with the fan exponent \(\eta=0.1250326\ldots\), because the
  fan's fields have disjoint factor bases and the private/ideal work must be
  repeated in each field.

In the concrete r44 ledger the largest non-box row is the **second residual
timer**

\[
S=\frac{893139415465061059536399992763884381}
        {459636810853649745130291200000000000}
  =1.9431416161083763\ldots .
\]

Replacing the whole 38-box auxiliary row by an arbitrarily cheap MNFS terminal
row can therefore buy at most

\[
\frac{19431417}{10^7}-S=8.3891624\cdot10^{-8}
\]

in the frozen ledger, not \(0.0413\). The best published r44 timer variant
lowers the lane to \(1.94314031\) (a gain of \(1.39\cdot10^{-6}\)), and the
r44 model exclusion is \(1.9431365\); all three values are above \(1.9019\).
With the r44 non-box rows retained the combined coefficient is therefore one
of these timer values (in the frozen ledger the binding row is the second
residual timer), or \(S+\eta=2.0681742\ldots\) if the device is replicated in
every fan field. The only way to report \(1.9018836\) is to discard the r44
non-box structure and use ordinary MNFS extraction, which is not a
combination.

All MNFS constants below are **heuristic** (Dickman smoothness, independence,
rank/fruitfulness). The r44 numbers are **conditional/ledger** statements, not
lower bounds for factoring. The r44 two-timer exclusion at \(1.9431365\) is a
proved *model-relative* lower bound for that timer class. No bound is claimed
without the relation-supply heuristic.

---

## 1. Units and the two ledgers

Write

\[
H=\Lambda(N)=(\log N)^{1/3}(\log\log N)^{2/3},\qquad
D=\left(\frac{\log N}{\log\log N}\right)^{1/3},
\]

so that \(\log N=D^2H\) and \(H=D\log\log N\). A coefficient \(c\) means a
factor \(\exp((c+o(1))H)=L_N[1/3,c]\).

The MNFS parameters are

\[
d=\delta D,\quad
A=L[\alpha],\quad
B_1=L[\beta],\quad
B_2=L[\gamma],\quad
r=L[\eta],\quad
0<\gamma\le\beta\le2\alpha,\quad
\eta=\beta-\gamma .
\]

Here \(A\) is the sieve box, \(B_1\) the rational smoothness bound, \(B_2\) the
per-field algebraic bound, and \(r\) the number of algebraic polynomials in the
fan (the task's \(k\); \(k=r=L[\eta]\)). Put

\[
\sigma:=\frac1\delta+\delta\alpha .
\]

The r44 ledger uses the same \(H\)-units. Its rows are coefficients of
\(H\); its parameters are \(b=.85058\), \(k=1.00508\), \(t=.73778\),
\(\xi=10^{-8}\), with the 38-level auxiliary bank and the two residual timers.
The r44 cap is \(19431417/10^7=1.9431417\).

---

## 2. The MNFS trade-off

### 2.1 The fan and its norms (proved construction)

Take the base-\(m\) expansion \(N=\sum_{k=0}^{d}c_k m^k\), \(0\le c_k<m\), put
\(f_N(x)=\sum c_kx^k\), and for \(j=1,\ldots,r\) put

\[
f^{(j)}(x)=f_N(x)+j(x-m).
\]

Then \(f^{(j)}(m)=N\equiv0\pmod N\), the \(f^{(j)}\) have degree \(d\) and are
pairwise coprime, and their coefficients are bounded by \((r+1)m\). This is
Lemma 2.2 of the Fan Factories paper; the construction and the coefficient
bound are unconditional. (The paper's fan is exactly Coppersmith's
construction.)

For \(|a|,|b|\le A\),

\[
|a-bm|\le L_N[2/3,1/\delta],\qquad
|F^{(j)}(a,b)|\le L_N[2/3,\sigma],
\qquad \sigma=\frac1\delta+\delta\alpha .
\]

The fan index \(j\le r=L[\eta]\) contributes only
\(\log r=\eta H=o(DH)\) to the norm, hence only \(L_N[2/3,o(1)]\). This is
the key point: **adding fields does not increase the individual algebraic norm
at the \(L[1/3]\) scale.** The factor \(1/\delta\) is the coefficient height
\(m\), and \(\delta\alpha\) is the \(d\)-fold sieve growth \(A^d\).

### 2.2 Smoothness and relation yield (heuristic H1)

By the Dickman/Canfield–Erdős–Pomerance estimate, a number of size
\(L_N[2/3,s]\) is \(L[g]\)-smooth with probability

\[
L\left[-\frac{s}{3g}\right].
\]

Thus

\[
P_r=L\left[-\frac{1}{3\delta\beta}\right],\qquad
P_a=L\left[-\frac{\sigma}{3\gamma}\right].
\]

The rational survivors after sieving the box \(A^2=L[2\alpha]\) are

\[
|T|=L\left[2\alpha-\frac{1}{3\delta\beta}\right].
\]

A pair in \(T\) is tested in each of the \(r=L[\eta]\) fields. Under the
independence heuristic across the rational side and the fan fields, the
probability that at least one algebraic norm is \(B_2\)-smooth is

\[
\min\left(1,\;rP_a\right)
=L\left[\min\left(0,\;\eta-\frac{\sigma}{3\gamma}\right)\right].
\]

So the **relation yield per rational-smooth pair** is

\[
Y_{\rm rel}
=L\left[-\frac{1}{3\delta\beta}
+\min\left(0,\eta-\frac{\sigma}{3\gamma}\right)\right].
\]

At the optimum \(\eta<\sigma/(3\gamma)\), so the min is the second term and
\(Y_{\rm rel}=L[-\frac{1}{3\delta\beta}+\eta-\frac{\sigma}{3\gamma}]\).
This is the entire MNFS supply gain: one rational smooth value is recycled
across \(L[\eta]\) algebraic fields, and the per-field smoothness loss
\(\sigma/(3\gamma)\) is paid only once per field, not per rational pair.

### 2.3 The cost rows and the yield condition

The matrix has dimension \(L[\beta]\): the rational primes up to \(B_1\)
contribute \(L[\beta]\) columns, and the prime ideals up to \(B_2\) in each of
the \(r=L[\eta]\) fields contribute \(L[\eta]L[\gamma]=L[\beta]\) columns;
their sum is still \(L[\beta]\). Per field we need \(L[\gamma]\)
relations. Collecting them requires

\[
\frac{L[\gamma]}{P_a}=L\left[\gamma+\frac{\sigma}{3\gamma}\right]
\]

tests in that field. The same pool \(T\) is used in every field, so the supply
condition is that \(T\) contains at least this many pairs:

\[
\boxed{\;2\alpha-\frac{1}{3\delta\beta}
\;\ge\;\gamma+\frac{\sigma}{3\gamma}\;}
\tag{Y}
\]

The total testing *work* across the \(L[\eta]\) fields is

\[
L\left[\eta+\gamma+\frac{\sigma}{3\gamma}\right]
=L\left[\beta+\frac{\sigma}{3\gamma}\right],
\]

which is a separate cost row, not the supply condition (Y). The three
per-target cost rows are

\[
R_{\rm scan}=2\alpha,\qquad
R_{\rm test}=\beta+\frac{\sigma}{3\gamma},\qquad
R_{\rm linalg}=2\beta .
\tag{2.1}
\]

The scan is the shared rational sieve/table (paid once per target when there is
no precomputation); the test row is the total algebraic testing across the fan;
the linear-algebra row is one sparse solve on the \(L[\beta]\)-dimensional
matrix. Hence

\[
C_{\rm NFS}
=\max\{2\alpha,\;2\beta,\;\beta+\sigma/(3\gamma)\}
\tag{2.2}
\]

subject to (Y) and \(0<\gamma\le\beta\le2\alpha\). This is exactly
Proposition 3.1 of the Fan Factories paper (with precomputation exponent
\(2\alpha\)).

For fixed \(\delta,\alpha\), the right side of (Y) is
\(\gamma+\sigma/(3\gamma)\), minimized at

\[
\gamma_*=\sqrt{\sigma/3},
\]

with value \(2\gamma_*\). At that point
\(R_{\rm test}=\beta+\gamma_*\le2\beta\). Thus the max is
\(\max(2\alpha,2\beta)\), and the yield is

\[
2\alpha-\frac{1}{3\delta\beta}\ge2\sqrt{\sigma/3}.
\tag{2.3}
\]

### 2.4 Optimization (elementary algebra; heuristic input)

Balance the scan and the linear algebra, \(2\alpha=2\beta=C\). Put
\(t=\gamma/(C/2)\in(0,1]\), so \(\alpha=\beta=C/2\),
\(\gamma=tC/2\), and \(\sigma=1/\delta+\delta C/2\). The yield (Y) becomes

\[
C\left(1-\frac t2\right)
\ge
\frac{2(1+1/t)}{3\delta C}+\frac{\delta}{3t}.
\]

AM–GM over \(\delta\) gives

\[
C\left(1-\frac t2\right)
\ge
\frac{2\sqrt2}{3t}\sqrt{\frac{1+t}{C}},
\]

hence

\[
C^3\ge
\frac{8(1+t)}{9t^2(1-t/2)^2}.
\tag{2.4}
\]

The logarithmic derivative of the right side has the sign of
\(3t^2+2t-4\). The minimum is at

\[
t_*=\frac{\sqrt{13}-1}{3}=0.8685170918\ldots,
\]

where

\[
C^3=\frac{92+26\sqrt{13}}{27}=6.8794197467\ldots,
\qquad
C_{\rm MNFS}=1.9018836118\ldots .
\]

At the optimum,

\[
\begin{aligned}
&\alpha=\beta=\frac{C}{2}=0.9509418059\ldots,\\
&\gamma_*=a=\frac{t_*C}{2}=0.8259092118\ldots,\\
&\eta=r-a=\frac{C}{2}-a=0.1250325942\ldots,\\
&\delta=\sqrt{\frac{2(1+t_*)}{C}}=1.4017532353\ldots,\\
&\sigma=\frac1\delta+\delta\frac C2=2.0463780783\ldots,\\
&R_{\rm scan}=R_{\rm linalg}=1.9018836118\ldots,\\
&R_{\rm test}=\beta+\gamma_*=1.7768510\ldots,\\
&s_R=\frac{1}{3\delta(C/2)}=0.2500651883\ldots,\\
&s_A=\frac{\sigma}{3a}=0.8259092118\ldots=a .
\end{aligned}
\]

The yield (Y) is tight: \(2\alpha-s_R=a+s_A\). This is the standard
\(1.9019\) point. In the terminal-ledger notation of
`research/coppersmith-mnfs-constant.md`, \(r=a_{\rm old}=C/2\),
\(a=\gamma_*\), \(f=\eta\), and the same \(t_*\) appears.

**Status.** The algebra (2.3)–(2.4) is elementary. The inputs are the
Dickman estimate, independence across the rational side and fan fields, the
existence of the fan, and the rank/fruitfulness of the algebraic columns.
These are H1–H3 of the Fan Factories paper and are not proved. Lee and
Venkatesan prove a randomized square-congruence at this constant under their
assumptions; the nontrivial-factor step is conditional. This is **not** a
proved factoring bound.

---

## 3. The r44 rows in the same units

### 3.1 Row inventory

The frozen r44 ledger (`/tmp/opencode/t3lean/ledger-r44.py`,
`round_forty_four`) prints the following rows (decimals rounded for display;
the ledger uses exact rationals).

| r44 row | coefficient | role |
|---|---:|---|
| 38 ideal boxes + rational entry (39 rows) | \(1.9431417\) | single-field auxiliary ideal bank |
| box-only floor \(\mathrm{pad}+J_\xi\) | \(1.9431411646483521\) | best possible box row at the r44 base |
| raw near | \(1.9431411013921693\) | algebraic norm testing |
| recognition near | \(1.9431407295462377\) | algebraic recognition |
| recognition top | \(1.9431369239149934\) | algebraic recognition |
| shape draws | \(1.9431334355462244\) | private-coordinate screening |
| first lower harvest | \(1.9431374157204986\) | ordered residual bookkeeping |
| second lower harvest | \(1.9431372690351998\) | ordered residual bookkeeping |
| first residual | \(1.9431415386942787\) | first timed residual call |
| **second residual** | \(\mathbf{1.9431416161083763}\) | second timed residual call |
| admissions | \(0.85058001\) | private admission |
| trial division and setup | \(0.85058\) | setup |
| retained signs | \(0.85058\) | setup |
| expanded signs | \(1.70116\) | setup |
| assembly | \(1.70116\) | extraction |
| dependence | \(1.70116\) | linear algebra |
| products and root upper | \(1.7511941176\) | extraction |
| small-divisor split batch | \(1.4829378\) | split race |
| r44 model exclusion | \(1.9431365\) | two-timer class floor |
| r44 cap | \(1.9431417\) | rounded headline |

Two exact identities matter.

### 3.2 The box identity and the 1.923 floor (elementary)

For the r44 bank, with \(J\) the per-level excess and
\(\xi=10^{-8}\),

\[
\text{row}=b+2\xi+\alpha_{\rm aux}+\rho_{\rm aux}=b+2\xi+J,
\qquad
\alpha_{\rm aux}=\frac{3J}{4},\quad \rho_{\rm aux}=\frac{J}{4}.
\]

Here \(\alpha_{\rm aux},\rho_{\rm aux}\) are the r44 bank's local algebraic and
rational parts; they are not the MNFS parameters \(\alpha,\beta,\gamma\).

The first box has child \(y=1\), width

\[
g_1=\frac{9}{8}bJ^2,
\]

and the advance condition is

\[
2g_1-\frac{J+3\xi}{b}>1
\iff
\frac94 b^2J^2-J-b-3\xi>0 .
\]

With \(s=b+J\), \(u=bJ\), this gives \((9/4)u^2>s\) and, since
\(s^2\ge4u\),

\[
s^2\ge4u>\frac83\sqrt{s}
\Longrightarrow
s\ge\left(\frac{64}{9}\right)^{1/3}
=1.9229994270\ldots .
\]

Equality is at \(b=J=s/2=0.9615\ldots\). This is exactly the
single-field, common-cutoff GNFS terminal floor. The r44 base
\(b=.85058\) is pinned by the other rows, so the box-only floor is
\(1.9431411646\ldots\), above the absolute \(1.923\) floor. The important
point for composition is:

> **The 38-level bank is a single-field terminal device whose best possible
> coefficient is \(1.923\). It cannot reach \(1.9019\) by itself.** The
> \(1.9019\) value requires the different terminal device: a fan of
> \(L[\eta]\) fields with decoupled cutoffs \(a<r\), not 38 sequential ideal
> levels.

This is an elementary consequence of the box accounting, given the r44 bank
model.

### 3.3 The binding row is the second residual timer (model-relative)

The box floor \(1.9431411646\) is below the cap, and the second residual timer
is above it:

\[
1.9431411646<1.9431416161<1.9431417 .
\]

The r44-box-geometry note proves that the second residual is independent of
the box geometry: the boxes can be lowered to their floor \(J_\xi\), but the
ledger maximum is then still the second residual \(S\). The audited two-timer
exclusion at

\[
c=1.9431365
\]

shows that every schedule in the r44 shared-base two-timer class has budget
strictly above that value. The concrete r44 witness has
\(S=1.9431416161\ldots\), above the class floor, and the box geometry cannot
lower \(S\). Hence any combined algorithm retaining the timer class has
coefficient at least

\[
1.9431365
\tag{3.1}
\]

(and the concrete witness at least \(S=1.9431416161\ldots\)). This is the
strongest quantitative obstruction. Even if the relation-collection row were
made free, the r44 timer class keeps the combined coefficient above
\(1.9431365\), which is \(0.0412529\ldots\) above \(1.9018836\).

---

## 4. Composition: which rows are subsumed, which are additive

### 4.1 Subsumed rows

The following r44 rows have an MNFS counterpart and are **replaced**, not
added:

* **The 38 ideal boxes and the rational entry.** These are the single-field
  terminal/auxiliary bank. In MNFS the rational side \(x-m\) is the shared
  table and the algebraic side is the fan; the counterpart is the triple
  \(R_{\rm scan},R_{\rm test},R_{\rm linalg}\) plus (Y). The box row is not
  charged again.
* **raw near, recognition near, recognition top.** These are algebraic
  smoothness/recognition tests. Their MNFS counterpart is
  \(R_{\rm test}=1.7768510\ldots\), which is below every one of them
  (\(1.9431\ldots\)). They are subsumed by the fan test.
* **assembly, dependence, products and root upper, retained/expanded signs.**
  These are extraction/linear-algebra rows. Their values
  (\(1.70116,1.70116,1.75119,\ldots\)) are below \(1.9018836\), so even if
  charged separately they do not bind. The MNFS linear algebra is \(2\beta\);
  the r44 dependence row is smaller.

The r44 **cap row** \(1.9431417\) is therefore not a lower bound on the
combined maximum: it is the box row, and the box row is exactly what the fan
replaces. Replacing it by \(1.9018836\) leaves the other rows.

### 4.2 Additive rows

The following r44 rows have **no MNFS counterpart**:

* **ECM private screen / private-coordinate screening** (shape draws,
  admissions, the ordered private rows);
* **timed residual calls** (first residual, second residual, first and second
  lower harvest);
* **the shared-base two-timer** itself (the schedule that produces the
  residual rows);
* **the auxiliary ideal bank** if it is retained as a separate same-field
  descent rather than replaced by the fan.

These rows act on the algebraic/private side of a *single* field. In a fan of
\(r=L[\eta]\) fields:

* the factor bases are disjoint (Lemma 2.2: the \(f^{(j)}\) are pairwise
  coprime), so the auxiliary ideals of field \(j\) are not ideals of field
  \(j'\);
* the private coordinates and residual calls are field-local;
* the shared base \(b\) of the two-timer schedule is shared between the two
  residual coordinates of one field, not between different fields.

If the device is executed in each field, its row gains \(\eta\):

\[
B_{\rm r44}\longmapsto B_{\rm r44}+\eta,
\qquad \eta=0.1250325942\ldots .
\]

This is a **lower bound** on the replication cost: it counts only the leading
fan multiplicity. Any additional incompatibility (for example a main-field
discriminant) can only make the row larger. If the device is executed only
once (for one distinguished field), it is still paid once at
\(B_{\rm r44}\), and it still binds if \(B_{\rm r44}>C_{\rm MNFS}\).

### 4.3 The combined ledger and its optimization

Let

\[
B=\max\{\text{r44 non-box rows}\}
\]

**if the r44 non-box structure is retained**. At the frozen r44 parameters
\(B=S=1.9431416161\ldots\); the model-relative lower bound is
\(B\ge1.9431365\). There are three cases:

* **retained and paid once:** the r44 term is \(B\);
* **retained and executed in every fan field:** the r44 term is
  \(B+\eta\) (\(\varepsilon=1\));
* **subsumed/dropped:** the r44 term is absent.

The combined coefficient in the retained cases is

\[
C_{\rm comb}(\varepsilon)
=
\min_{\delta,\alpha,\beta,\gamma}
\max\left\{
2\alpha,\;
2\beta,\;
\beta+\frac{\sigma}{3\gamma},\;
B+\varepsilon\eta
\right\}
\tag{4.1}
\]

subject to (Y), \(0<\gamma\le\beta\le2\alpha\), \(\eta=\beta-\gamma\),
with \(\varepsilon=0\) for "paid once" and \(\varepsilon=1\) for "per fan
field". Let \(M(\eta)\) be the minimum of the first three rows. From §2,
\(M(0)=1.9229994\ldots\) (GNFS) and
\(M(\eta_*)=1.9018836\ldots\), and \(M\) is decreasing on
\([0,\eta_*]\). Representative values on the balanced family
\(\alpha=\beta=C/2\), \(\gamma=\beta-\eta\), optimizing \(\delta\), are:

| \(\eta\) | \(0\) | \(0.02\) | \(0.05\) | \(0.08\) | \(0.10\) | \(0.1250326\) | \(0.13\) |
|---|---:|---:|---:|---:|---:|---:|---:|
| \(M(\eta)\) | 1.9229994 | 1.9168445 | 1.9095596 | 1.9046611 | 1.9027440 | 1.9018836 | 1.9019176 |

The minimum is at \(\eta_*\); pushing \(\eta\) beyond it raises the row again.
Since

\[
M(\eta)\le1.923<B
\qquad(0\le\eta\le\eta_*),
\]

the maximum in (4.1) is \(B+\varepsilon\eta\), and:

* \(\varepsilon=0\): \(C_{\rm comb}=B=1.9431416161\ldots\).
* \(\varepsilon=1\): \(C_{\rm comb}=B+\eta\), minimized at \(\eta=0\)
  because \(B+\eta\) is increasing. At \(\eta=0\) the fan has one field, so
  \(M(0)=1.923<B\), and the maximum is again \(B\). Thus
  \(C_{\rm comb}=B\) even in the per-field case; any genuine fan \(\eta>0\)
  gives \(B+\eta>B\).

If the r44 non-box structure is dropped, the term \(B+\varepsilon\eta\) is
absent and \(C_{\rm comb}=M(\eta_*)=1.9018836\ldots\). That is the plain MNFS
algorithm, not a combination.

The combined optimum with the r44 ledger retained is therefore

\[
\boxed{\;C_{\rm comb}=1.9431416161\ldots\;}
\]

at the frozen r44 parameters, with binding row the **second residual timer**.
(The best published timer variant lowers this to \(1.94314031\); the r44
model floor is \(1.9431365\). None is below \(1.9019\).) The fan is switched
off at the optimum: the MNFS gain \(0.0211\) is smaller than the per-field
replication tax \(0.1250\), and even at zero tax the timer row is above the
fan row.

The only way to obtain \(1.9018836\) is to remove \(B\) from the ledger, i.e.
to drop the r44 private/residual/timer structure and use ordinary MNFS
extraction. That is not a combination of the devices; it is MNFS alone.

### 4.4 Candidate constants

| Model | Coefficient | Binding row | Status |
|---|---:|---|---|
| MNFS alone (r44 non-box rows dropped) | \(1.9018836118\) | \(R_{\rm scan}=R_{\rm linalg}=2\alpha=2\beta\) | heuristic; needs H1–H3 |
| frozen r44 boxes replaced by MNFS, timers paid once | \(1.9431416161\) | second residual timer \(S\) | conditional r44 ledger + heuristic fan |
| best r44 timer variant, boxes replaced by MNFS | \(1.94314031\) | first lower harvest / raw near | conditional r44 ledger + heuristic fan |
| r44 timers replicated per fan field | \(2.0681742103\) | \(S+\eta\) | conditional + elementary replication |
| r44 frozen cap (no combination) | \(1.9431417\) | 39 box rows | conditional r44 ledger |
| r44 model exclusion | \(>1.9431365\) | two-timer class | proved model-relative |

The MNFS gain over GNFS is

\[
1.9229994271-1.9018836118=0.0211158152\ldots,
\]

while the timer gap to MNFS is

\[
S-1.9018836118=0.0412580042\ldots,
\]

and the per-field fan tax is \(\eta=0.1250325942\ldots\). The gain is about
half the timer gap and about one sixth of the tax. The fan cannot move the
headline.

**Remark (the paper's MNFS track).** The existing compatibility note
`research/coppersmith-mnfs-constant.md` records the paper's own MNFS-track
comparison with every old-row charge kept: the one-field floor is about
\(1.94643\) and the several-field floor about \(1.94637\), a gain of at most
\(4\cdot10^{-4}\) (the rounded floors differ by \(6\cdot10^{-5}\)). The r44
later devices lower that old-row floor to \(S=1.9431416161\) (and the best
timer lane to \(1.9431403\)), but not to \(1.9019\). Our row accounting gives
the same picture: the fan changes the terminal/relation row, the old/private
rows remain, and the ledger maximum is the latter.

---

## 5. Why the devices do not compose: the obstructions

### 5.1 A fixed 38-level bank is not a fan (elementary counting)

MNFS needs \(r=L[\eta]\) polynomials, with \(\eta=0.1250326\ldots\), i.e.
\(\exp((0.125+o(1))H)\) fields. The r44 bank has 38 (or 40) levels, a fixed
integer independent of \(N\). A fixed integer is \(L[o(1)]\), so its effective
fan exponent is zero. Reinterpreting the 38 levels as 38 Coppersmith fields
gives \(r=38=L[o(1)]\), not \(L[\eta]\), and the MNFS yield gain disappears.

Conversely, realizing a real fan of \(L[\eta]\) fields requires \(L[\eta]\)
copies of the same-field bank (or an equivalent device in each field), which
is exactly the \(+ \eta\) row. The two sides cannot both be avoided:

* 38 banks as the fan: fan too small, no \(1.9019\);
* \(L[\eta]\) fields with banks: \(+ \eta\), coefficient \(2.068\ldots\).

This is the cleanest obstruction and it is purely counting.

### 5.2 The fan fields have disjoint ideal structure (proved)

The fan polynomials \(f^{(j)}\) are pairwise coprime. Coppersmith's
construction keeps the factor bases **disjoint by field label**: the matrix has
separate columns for the ideals of each fan field, and there is no certified
cross-field ideal transport. Even if two fan fields happened to be isomorphic,
the ledger would still have to provide the isomorphism and move the ideals
explicitly; the fan construction provides neither. The r44 38 objects are
**levels of one auxiliary ideal descent in one field**, not 38 fields
(`research/coppersmith-mnfs-constant.md`, §6; `research/r44-class-group-transport.md`, §1).
An ideal or residual in field \(j\) cannot discharge a relation in field
\(j'\). The only object shared across the fan is the rational side \(x-m\),
and that is already the MNFS \(R_{\rm scan}\) row.

Therefore the ECM screen, the residual calls, and the bank are field-local.
There is no cross-field sharing that could avoid the \(+ \eta\) replication.

### 5.3 Auxiliary field versus main field (elementary discriminant comparison)

The r44 bank is an auxiliary field of degree

\[
d_{\rm aux}=\frac{\kappa H}{\log\log N},\qquad \kappa\approx1.4348,
\]

so \(\log|\Delta_{K_{\rm aux}}|=O(H)\). The fan fields are the main NFS fields
of degree \(d=\delta D\), with

\[
\log|\Delta_{K_{\rm fan}}|=\Theta(D^2H),
\qquad
\frac{\log|\Delta_{K_{\rm fan}}|}{H}=D^2\to\infty .
\]

Ideal/class-group operations that cost \(L[1/3]\) in the auxiliary field
acquire a diverging factor \(D^2\) in a fan field; the r44 bank's per-level
cost model is not valid there. This is the same scope warning as
`research/r44-class-group-transport.md` §2: the \(e^{\Theta(H)}\) discriminant
model is an extra hypothesis, and the main NFS field does not satisfy it.
Transplanting the bank into every fan field is therefore not a like-for-like
replication; it can only be worse than the \(+ \eta\) count.

### 5.4 The timer row is independent of the box row (proved model-relative)

The second residual timer \(S\) is a non-box row. The r44-box-geometry note
shows the boxes can be driven to their first-box floor \(J_\xi\) without
lowering \(S\); the ledger maximum is then still \(S\). MNFS changes the
relation-collection/terminal row, not the private residual coordinates. Hence
replacing the box row by \(1.9019\) cannot lower the maximum below \(S\).
The audited two-timer exclusion at \(1.9431365\) makes this quantitative: the
timer class cannot go below \(1.9431365\), which is \(0.04125\ldots\) above
MNFS.

### 5.5 The shared-base two-timer is a within-field device (elementary)

In r44 the two timers share the base \(b\) between the two residual
coordinates of the **same** field. The fan's fields have disjoint ideals, so
there is no cross-field base to share. The base value \(b\) can be the same
numerical parameter in every field, but the two timed calls are field-local
work. The two-timer optimization and its exclusion are per field; the fan
multiplies the work by \(L[\eta]\). This is not a shared-base saving across
the fan.

### 5.6 ECM scope (heuristic complexity comparison)

ECM is a factor-finding method, not a full smoothness test. On a residual of
fixed level \(y=O(1)\) (the r44 levels are \(\le2^{20}\), a constant), its cost
is \(\exp(o(H))\) and it does not change the \(L[1/3]\) exponent. On a single
full algebraic norm of size \(L_N[2/3,\sigma]\), the standard ECM estimate for
a worst-case factor of size \(X\) gives

\[
\exp\left(\sqrt{2\log X\log\log X}\right)
=L\left[\sqrt{\frac{4\sigma}{3}}\right]
=1.6517\ldots
\]

in the exponent, which is below the total NFS exponent \(1.9019\) but must be
paid for every norm. The relation collection needs \(L[\beta]\) norms, and
testing each one individually by ECM costs

\[
L\left[\beta+\sqrt{\frac{4\sigma}{3}}\right]
=L[2.6026\ldots],
\]

which is worse than the batched sieve \(L[2\alpha]=L[1.9019\ldots]\). So ECM
cannot replace the fan's algebraic smoothness test; it is a residual/private
device, it remains field-local, and its row is the r44 residual row, which is
above MNFS. This is a heuristic complexity comparison, not a theorem about
every implementation.

### 5.7 The max argument (elementary)

The r44 headline is a maximum over rows. Replacing one row by a cheaper row
cannot lower the maximum below the largest other row. This is the same
row-swap argument as `research/paper-t3-hybrid-check.md`. Here the largest
other row is the second residual timer \(S\), so the maximum is at least \(S\)
regardless of how cheap the MNFS box row becomes. The fan can only buy the
gap from the r44 cap to \(S\), which is \(8.389\cdot10^{-8}\).

---

## 6. Assumptions and proof status

### 6.1 What is proved, conditional, or heuristic

| Step | Status |
|---|---|
| Fan construction \(f^{(j)}=f_N+j(x-m)\), common root, pairwise coprimality, coefficient bound | **proved** (Fan Factories Lemma 2.2) |
| Norm bounds \(L_N[2/3,1/\delta]\), \(L_N[2/3,\sigma]\) | **proved** for the fan, given the height model |
| Dickman smoothness probabilities and independence across rational/fan fields (H1) | **heuristic** |
| Relation supply/rank and nontrivial square congruence (H3) | **heuristic/conditional**; Lee–Venkatesan give the square-congruence part under their assumptions, fruitfulness conditional |
| MNFS optimization \(C^3=8(1+t)/(9t^2(1-t/2)^2)\), \(t_*=(\sqrt{13}-1)/3\) | **elementary algebra** |
| \(c_{\rm MNFS}=1.9018836118\ldots\) | **heuristic** (not a proved factoring bound) |
| r44 box identity and the AM–GM floor \(1.9229994\) | **elementary** given the r44 box accounting |
| r44 second residual \(S=1.9431416161\ldots\) | **conditional/ledger** (exact finite certificate) |
| r44 two-timer exclusion \(1.9431365\) | **proved model-relative** for the stated two-timer class; not a factoring lower bound |
| Fan-size counting \(38=L[o(1)]\ne L[\eta]\) | **elementary** |
| Disjoint fan fields, no cross-field ideal sharing | **proved** (pairwise coprime fan) |
| Auxiliary vs main discriminant \(O(H)\) vs \(D^2H\) | **elementary** given the field degrees; the bank cost model is conditional |
| ECM residual cost \(\exp(o(H))\) | **heuristic** (standard ECM complexity) |
| Combined constant: \(>1.9431365\), best witness \(1.94314031\), frozen \(S=1.9431416161\); or \(2.0681742\) per fan field | **conditional on the r44 model + heuristic fan**; not a proved bound |

### 6.2 Exact assumptions for the combined claim

1. **Fan assumptions (MNFS).** H1: the rational and algebraic norms in the
   sieve region are smooth with the Dickman probabilities and the events are
   independent across the rational side and the fan fields. H2: the standard
   RAM cost model, batch smoothness testing, and sparse Wiedemann at
   \(L[2\beta]\). H3: the algebraic columns have enough independent parity
   directions, and each dependency yields a nontrivial factor with probability
   at least \(1/2\). Without H1 and H3, \(1.9018836\) is not a bound.
2. **Fan construction.** The base-\(m\) expansion and
   \(f^{(j)}=f_N+j(x-m)\) of Lemma 2.2, with \(r=L[\eta]\) and coefficient
   height \((r+1)m\). The norm bounds use \(j\le r=L[\eta]\), whose
   contribution is \(L_N[2/3,o(1)]\).
3. **r44 model.** The frozen r44 ledger's parameters, the 38-level
   same-field auxiliary bank, the rational entry, the ordered residual stops,
   the shared-base two-timer, and the audited exclusion \((120)\)–\((122)\).
   The second residual \(S\) is a row; the ledger maximum is a maximum.
4. **Composition assumption.** The r44 private/ideal/timer devices are
   field-local. If a device is executed in each fan field, its leading cost is
   at least \(B+\eta\); if it is executed once, it is at least \(B\). The
   \(+ \eta\) is a lower bound on the replication cost, not an upper bound.
5. **Auxiliary field.** The r44 bank's field has \(\log|\Delta|=O(H)\). If the
   bank is instead placed in a main fan field, the discriminant factor
   \(D^2\) makes the row larger; the \(+ \eta\) bound still applies a
   fortiori.
6. **No hidden sharing.** The rational side \(x-m\) is the only object shared
   across the fan. The algebraic bases, private coordinates, and residual
   calls are disjoint. If a future device shares them across fields, the
   \(\varepsilon=1\) case would need a new proof; nothing in the r44 ledger or
   the fan construction does this.

---

## 7. What would change the answer

To obtain a combined coefficient below \(1.9018836\), one would need one of:

1. **A timer row below \(1.9018836\).** The r44 two-timer exclusion forbids
   this within its class: the class floor is \(1.9431365\). A new timer model
   would need a new exclusion and a new per-level transport priced below
   \(1.9018836\). The r44-class-group note shows the plausible class-group
   transports are below \(J=1.09256\) only under an unproved norm-windowed
   short-product theorem, and even then the rational entry and the timer rows
   must also be lowered.
2. **Cross-field sharing of the private/ideal work.** The fan's disjoint
   factor bases make this impossible for ideals. A device that shares a
   *rational* private structure across fields would be a different algorithm;
   the r44 devices are algebraic/private-side.
3. **A terminal device that is not the 38-level bank.** MNFS itself is such a
   device (the fan with decoupled cutoffs). It gives \(1.9018836\) if the r44
   non-box rows are dropped. Combining it with the r44 rows does not lower the
   maximum because the r44 rows are already above it.

The honest conclusion is:

> **The r44 later devices and MNFS do not compose to a smaller constant.** The
> best combined coefficient with the r44 ledger retained is the second residual
> timer, \(1.9431416161\ldots\) (or \(2.0681742\ldots\) if the device is
> replicated per fan field). The MNFS coefficient \(1.9018836\ldots\) is
> reachable only by discarding the r44 non-box structure. No bound below
> \(1.923\) is claimed here without the relation-supply heuristic.

---

## 8. Reproduction

The MNFS constants and the combined comparisons can be checked with:

```python
import math

s13 = math.sqrt(13)
C = ((92 + 26*s13) / 27) ** (1/3)          # 1.9018836118...
t = (s13 - 1) / 3                           # 0.8685170918...
r = C / 2
a = t * C / 2
eta = r - a                                 # 0.1250325942...
delta = math.sqrt(2 * (1 + t) / C)          # 1.4017532353...
sigma = 1/delta + delta * r                 # 2.0463780783...
assert abs(C**3 - (92 + 26*s13)/27) < 1e-12
assert abs(a - math.sqrt(sigma/3)) < 1e-12

S = 1.9431416161083763                      # r44 second residual
cap = 1.9431417                             # r44 frozen cap
E = 1.9431365                               # r44 model exclusion
assert S - C > 0.041
assert cap - S < 1e-7
assert S + eta > 2.06
```

The r44 row values are printed by

```python
# import the frozen ledger without running __main__
# and call round_forty_four(), or call one_bank_witness with the
# parameters in research/r44-box-geometry.md §5.
```

The exact r44 ledger identities (cap ties, second residual, box floor,
two-timer exclusion) are in `/tmp/opencode/t3lean/ledger-r44.py`,
`Round44.lean`, `research/r44-box-geometry.md`,
`research/r44-sharp-cap.md` and `research/r44-timer-variants.md`.

---

## References

- D. Coppersmith, *Modifications to the number field sieve*, J. Cryptology
  **6** (1993), 169–180.
- Fan Factories: *Multiple Number Fields in Factorization Factories and Batch
  NFS*, Working Paper, 5 November 2026 (Lemma 2.2, Proposition 3.1,
  Theorem 3.3; H1–H3).
- J. Lee and R. Venkatesan, *Rigorous analysis of a randomised number field
  sieve*, J. Number Theory **187** (2018), 92–159; arXiv:1805.08873.
- `research/coppersmith-mnfs-constant.md` (MNFS constant in \(L[1/3,c]\)
  units; compatibility discussion).
- `research/keybreak-shared-terminal-prebuild.md` (terminal-ledger derivation
  of the same constant).
- `research/r44-box-geometry.md`, `research/r44-sharp-cap.md`,
  `research/r44-timer-variants.md`, `research/r44-class-group-transport.md`
  (r44 row identities, box floor, timer exclusion, auxiliary-field scope).
- `research/paper-t3-hybrid-check.md` (row-swap/max argument).

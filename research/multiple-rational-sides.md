# Multiple rational sides in NFS: relation yield and the \(L[1/3,c]\) constant

**Status.** This note analyzes NFS relation sources with several rational linear
forms \(a-bm_i\) and/or several rational–algebraic pairs. The verdict is:

* **No rational-side fan lowers the \(L[1/3,c]\) constant.** The best case is the
  single-rational-side value, and with the algebraic MNFS fan that value is
  \(1.9018836\ldots\). Distinct small roots with \(k\ge2\) force a coefficient-
  height penalty and give \(c\ge 2.1908\ldots\) even with the fan; a product of
  rational forms is worse; separate pairs are governed by the terminal-pair
  barrier and do not lower the constant.
* **Several lifts of the same root modulo \(N\)** are not an \(L[1/3]\) source at
  all: their rational values differ by multiples of \(bN\), so their smoothness
  probability is \(e^{-\Theta(D)H}\), not \(e^{-O(H)}\).
* **The rational fan does not compose with the MNFS fan to give a gain.** A
  rational fan of size \(e^{\theta H}\) adds \(\theta\) to the relation supply
  and \(\theta\) to the scan cost, so \(\theta\) cancels. The algebraic fan
  survives because each number field contributes its own prime-ideal base; the
  rational forms all live in the one field \(\mathbb Q\) and share one base.
* **The 3D box is a terminal-row device, not a relation-source improvement.**
  It can lower the terminal row (to \(6^{1/3}=1.817121\) in the guarded common-
  cutoff accounting, or lower with decoupled cutoffs), but the full coefficient
  is a maximum over rows. While the relation-collection row is \(1.9019\), a
  cheaper terminal row does not lower the maximum. Multiple rational sides do
  not change this.

The 2D barrier \(1.923\) is therefore not beaten by any rational-side variant.
In this integer-NFS setting, the algebraic MNFS fan remains the only known fan
that lowers the relation-source constant, and it does so only to \(1.9019\),
still above \(1.90\).

**Labels used below.**

* **[proved]** or **[elementary]** — written out and proved here, or an immediate
  consequence of the displayed algebra.
* **[accounting]** — an axiom of the cost model, not a theorem about factoring.
* **[heuristic]** — a probabilistic, uniformity, or lattice-distribution
  assertion not proved here (and not proved in the NFS literature).
* **[open]** — a construction or existence statement that is not known.

---

## 1. The single rational side and the ledger

Put
\[
D=\left(\frac{\log N}{\log\log N}\right)^{1/3},\qquad
H=D\log\log N,\qquad
L[c]=e^{(c+o(1))H}.
\]
Let \(d=\delta D\) be the algebraic degree, \(m\approx N^{1/d}\) the radix, and
\(f\in\mathbb Z[x]\) a degree-\(d\) polynomial with
\[
f(m)\equiv 0\pmod N.
\]
Write \(B=e^{rH}\) for the rational cutoff and \(B_a=e^{aH}\) for the algebraic
cutoff. Let the relation box be a set of \(e^{(2v+o(1))H}\) pairs \((a,b)\) with
\(|a|,|b|\le e^{vH}\). (The same accounting is used for the terminal step in
`coppersmith-mnfs-constant.md`; here it is the relation-collection box.) The two
numbers tested are
\[
R(a,b)=a-bm,\qquad A(a,b)=b^d f(a/b).
\]
Here and below \(f(a,b)\) is shorthand for the homogenization \(b^df(a/b)\).
Their sizes are
\[
|R(a,b)|=e^{(1/\delta+o(1))DH},\qquad
|A(a,b)|=e^{(A+\delta v+o(1))DH},
\]
where \(A\) is the coefficient height of \(f\) on the \(DH\) scale. For the
ordinary GNFS construction \(A=1/\delta\); for a small-coefficient SNFS
polynomial \(A=0\).

The Dickman losses are
\[
s_R=\frac{1}{3\delta r},\qquad
s_A=\frac{A+\delta v}{3a}. \tag{1.1}
\]
The derivation is the standard \(u\log u\) conversion: for a number of height
\(x\) on the \(DH\) scale and cutoff exponent \(y\), \(u=xD/y\) and
\(u\log u=(x/(3y)+o(1))H\). The rational value has \(x=1/\delta\) and the
algebraic value has \(x=A+\delta v\). **[heuristic]**

A box point produces a relation with probability
\[
P_{\rm point}=e^{-(s_R+s_A+o(1))H}. \tag{1.2}
\]
The box contains \(e^{(2v+o(1))H}\) points, so its raw relation yield is
\[
e^{(2v-s_R-s_A+o(1))H}. \tag{1.3}
\]

Let \(c\) be the column exponent: the number of independent factor-base columns
is \(e^{(c+o(1))H}\). The sparse solve charges \(2c\), and the scan charges
\(2v\). Thus a budget \(C\) must satisfy
\[
C\ge \max\{2v,\;2c\}, \tag{1.4}
\]
and the supply must satisfy
\[
2v-s_R-s_A\ge c. \tag{1.5}
\]
At the symmetric optimum \(v=r=a=C/2\), \(c=C/2\), and (1.5) becomes
\[
\frac C2\ge \frac{1}{3\delta(C/2)}
+\frac{1/\delta+\delta(C/2)}{3(C/2)}.
\]
AM–GM over \(\delta\) gives
\[
C^3\ge \frac{64}{9},\qquad
C_{\rm GNFS}=\left(\frac{64}{9}\right)^{1/3}
=1.9229994271\ldots. \tag{1.6}
\]
This is the 2D single-field, common-cutoff constant. It is both the heuristic
GNFS constant and the paper's model-relative terminal-step barrier; it is not a
lower bound for factoring. **[heuristic for the smoothness; accounting for the
barrier]**

The MNFS fan replaces one algebraic field by \(e^{(\eta+o(1))H}\) fields, all
with the common root \(m\). The rational value is shared. A relation needs the
rational value smooth and *some* field smooth. The yield gains \(e^{\eta H}\),
the algebraic bases cost \(a+\eta\), and the scan gains \(\eta\) only on
rationally eligible points. With
\[
c=\max(r,a+\eta),\qquad r=C/2,\qquad a+\eta=C/2,
\]
the supply (1.5) becomes
\[
2v-s_R-s_A+\eta\ge c
\iff
C-a\ge s_R+s_A. \tag{1.7}
\]
Putting \(a=tC/2\) and minimizing over \(\delta\) gives
\[
C^3\ge \frac{8(1+t)}{9t^2(1-t/2)^2}, \tag{1.8}
\]
whose minimum is at \(t_*=(\sqrt{13}-1)/3\):
\[
C_{\rm MNFS}
=\left(\frac{92+26\sqrt{13}}{27}\right)^{1/3}
=1.9018836118\ldots. \tag{1.9}
\]
**[heuristic]** This is the benchmark for everything below.

### 1.1 The structural point

The rational side is the field \(\mathbb Q\). It has one ring of integers
\(\mathbb Z\), one set of rational primes, and therefore **one factor base**.
Several rational linear forms do not create several rational prime bases. The
algebraic side is different: each number field \(\mathbb Q(\alpha_i)\) has its
own prime ideals above the rational primes, so \(e^{\eta H}\) fields contribute
\(e^{(a+\eta)H}\) *distinct* columns.

This asymmetry is the whole story. A fan whose members share a base can multiply
the supply, but it must also multiply the work of detecting which member is
smooth. A fan whose members have disjoint bases can additionally multiply the
column count, and this is what lets MNFS lower the per-member cutoff without
lowering the total column exponent. The rational side can never do the latter.

---

## 2. Four readings of “multiple rational sides”

The phrase can mean at least four inequivalent things. They are separated here
because they give different answers.

| Reading | Definition | Algebraic side | Status |
|---|---|---|---|
| **A. Same root mod \(N\)** | \(m_i=m+Nt_i\), \(t_i\in\mathbb Z\) | one \(f\), one root \(m\) | not \(L[1/3]\) |
| **B. Distinct small roots** | \(m_1,\dots,m_k\) distinct, \(|m_i|\le N^{1/d+o(1)}\) | one \(f\) with \(k\) prescribed roots | height penalty \(k/\delta\) |
| **C. Product / all-smooth** | require \(\prod_i(a-bm_i)\) smooth | one \(f\) containing all roots | product of \(k\) copies of \(\mathbb Q\), worse |
| **D. Multiple pairs** | each pair has its own \(m_i\) and \(f_i\) | \(k\) independent fields | terminal-pair barrier |

Reading A is the literal “several linear forms sharing a common root modulo
\(N\).” Reading B is the natural way to make the norms small. Reading C is what
happens if one multiplies the forms to combine them. Reading D is the “and/or
multiple rational–algebraic pairs” part of the task. A fifth reading, in which
each form uses a different pair \((a_i,b_i)\), is just repeated sampling of the
same rational side; it changes the number of trials, not the per-trial
smoothness law or the factor base.

---

## 3. Reading A: several lifts of the same root

Let
\[
m_i=m+Nt_i,\qquad t_i\in\mathbb Z.
\]
All the linear forms \(a-bm_i\) have the same root \(m\) modulo \(N\). For
\(b\ne0\),
\[
a-bm_i=(a-bm)-bNt_i.
\]

> **Lemma 1 (norm blow-up). [elementary]**
> If \(t_i\ne0\), \(b\ne0\), and \(a-bm_i\ne0\), then for all sufficiently
> large \(N\)
> \[
> |a-bm_i|\ge \tfrac12 N|t_i|.
> \]
> Consequently
> \[
> \log|a-bm_i|\ge \log N-O(1)=D^2H-O(1).
> \]

*Proof.* The box gives
\(|a-bm|\le |a|+|b||m|\le e^{(v+o(1))H}N^{1/d}
=e^{(D/\delta+o(1))H}=e^{o(D)H}\), while \(N=e^{D^2H}\). Hence
\(|bNt_i|\ge N\) dominates \(|a-bm|\) for large \(N\). \(\square\)

For any \(L[1/3]\)-scale cutoff \(B=e^{rH}\) with \(r=O(1)\), the Dickman
parameter is
\[
u_i=\frac{\log|a-bm_i|}{\log B}
\ge \frac{D^2}{r}(1-o(1)).
\]
Since \(\log u_i\sim 2\log D\sim \frac23\log\log N\), the Dickman estimate gives
\[
\rho(u_i)=\exp\!\left(-\left(\frac{2D}{3r}+o(D)\right)H\right)
=e^{-\Theta(D)H}. \tag{3.1}
\]
**[heuristic]** (Dickman). This is vastly smaller than any \(e^{-O(H)}\). The
\(k\)-form yield per box point is at most
\[
k\,e^{-\Theta(D)H}=e^{-\Theta(D)H},
\]
because \(k=e^{o(D)}\) for any polynomial or even \(e^{o(DH)}\) fan. There is no
relation supply at the \(L[1/3]\) scale.

**Collapse.** The only member with \(t_i=0\) is the standard rational side
\(a-bm\). Every \(t_i\ne0\) member is exponentially unlikely to be smooth. Thus
the “fan” collapses to the single standard rational side. The values with
\(t_i\ne0\) are not merely unhelpful; they are outside the \(L[1/3]\) model.

The slice \(b=0\) does not rescue the construction: it has \(e^{vH}\) points out
of \(e^{2vH}\), a loss \(e^{-vH}\), and the algebraic norm \(f(a,0)=c_da^d\) is
still of degree \(d\). There is no fan on that slice either.

**Terminal-row version.** The same lemma applies to a terminal request: several
lifts of the terminal root differ by multiples of \(N\), so only one can have an
\(L[1/3]\)-sized value. Multiple rational sides do not help the terminal row
either.

---

## 4. Reading B: distinct small roots, one algebraic field

Now let \(m_1,\dots,m_k\) be distinct integers with
\(|m_i|\le N^{1/d+o(1)}\), and let \(f\) be a degree-\(d\) polynomial with
\[
f(m_i)\equiv 0\pmod N,\qquad i=1,\dots,k. \tag{4.1}
\]
This is the only way to have several \(L[1/3]\)-sized rational values for the
same algebraic field.

### 4.1 The coefficient-height penalty

> **Lemma 2 (height inflation). [heuristic; matching upper bound proved]**
> For generic \(N\) and generic distinct \(m_i\), any nonzero coefficient vector
> of \(f\) satisfying (4.1) has height at least
> \[
> N^{k/(d+1)-o(1)}.
> \]
> On the \(DH\) scale this is
> \[
> A\ge \frac{k}{\delta}-o(1). \tag{4.2}
> \]

*Sketch.* The coefficient lattice
\[
\Lambda=\left\{c\in\mathbb Z^{d+1}:
\sum_{j=0}^d c_jm_i^j\equiv0\pmod N,\ i=1,\dots,k\right\}
\]
is the kernel of evaluation at the \(k\) points. For distinct \(m_i\) the
Vandermonde submatrix is invertible modulo \(N\) unless a difference
\(m_i-m_j\) shares a factor with \(N\); in that case the gcd already factors
\(N\). Otherwise the evaluation is surjective and
\([\mathbb Z^{d+1}:\Lambda]=N^k\). The Gaussian/lattice heuristic then gives a
shortest vector of height \(N^{k/(d+1)}\). Minkowski proves the matching upper
bound \(N^{k/(d+1)+o(1)}\), so the standard construction can attain the bound.
The lower bound for *every* polynomial is the heuristic step; a special
small-height polynomial vanishing at all \(k\) points would be a strong
Diophantine coincidence. Irreducibility of the selected polynomial is part of
the standard polynomial-selection heuristic and is not addressed by the lattice
count. \(\square\)

The standard NFS case is \(k=1\), where \(A=1/\delta\). For \(k\ge2\) the height
is inflated by \((k-1)/\delta\) on the \(DH\) scale. This is an \(O(1)\) increase
in the \(L[1/3]\) constant, not an \(L[2/3]\) blow-up: the height is an
\(L[2/3]\) quantity, and the smoothness loss converts a constant multiple of it
into an \(O(1)\) coefficient. This is the same conversion that distinguishes
GNFS (\(A=1/\delta\)) from SNFS (\(A=0\)).

### 4.2 Norms, losses, and per-point yield

With (4.2), the two norms are
\[
|R_i|=|a-bm_i|=e^{(1/\delta+o(1))DH},
\qquad
|A|=|f(a,b)|=e^{(k/\delta+\delta v+o(1))DH}. \tag{4.3}
\]
The losses are
\[
s_R=\frac{1}{3\delta r},\qquad
s_A=\frac{k/\delta+\delta v}{3a}. \tag{4.4}
\]
A point is useful if *some* rational form is smooth and the algebraic norm is
smooth. The probability that some \(R_i\) is smooth is
\[
1-(1-e^{-s_RH})^k
=\min(1,k e^{-s_RH})(1+o(1)).
\]
For \(k\le d+1=\delta D+1\) we have \(\log k=o(H)\), so
\[
P_{\rm point}
=\bigl(k e^{-s_RH}\bigr)e^{-s_AH}
=e^{-(s_R+s_A+o(1))H}. \tag{4.5}
\]
The box yield is therefore
\[
e^{(2v-s_R-s_A+o(1))H}. \tag{4.6}
\]
If one hypothetically had \(k=e^{\theta H}\) forms with per-form height
\(1/\delta\), the factor would be \(e^{\theta H}\) and the scan would also gain
\(\theta\), cancelling as in §7. But in Reading B the height penalty is
\(k/\delta\); for \(k=e^{\theta H}\) that is exponential in \(H\), so the
realized distinct-root fan is polynomial in size and \(\theta=o(1)\). The
height-free exponential fan is only the best-case accounting of §7, not a
realizable Reading-B source.

**Columns.** The \(k\) rational forms share the same rational prime base
\(e^{rH}\). The algebraic side is one field, with base \(e^{aH}\). Hence
\[
c=\max(r,a). \tag{4.7}
\]
The supply condition is
\[
2v-s_R-s_A+\theta\ge c, \tag{4.8}
\]
with \(\theta=o(1)\) for polynomial \(k\).

### 4.3 The constant

First take the symmetric no-fan point \(v=r=a=C/2\), \(c=C/2\). Then (4.8)
reads
\[
\frac C2\ge
\frac{1}{3\delta(C/2)}
+\frac{k/\delta+\delta(C/2)}{3(C/2)}.
\]
AM–GM over \(\delta\) gives
\[
C^3\ge \frac{32(k+1)}{9}. \tag{4.9}
\]
For \(k=1\) this is \(64/9=1.9230\). For \(k=2\) it is
\((96/9)^{1/3}=2.2012848\ldots\), and for \(k=3\)
\((128/9)^{1/3}=2.4228275\ldots\).

Now allow the MNFS algebraic fan: \(e^{\eta H}\) fields with per-field cutoff
\(a\), \(c=\max(r,a+\eta)\), \(r=C/2\), \(a+\eta=C/2\). The supply (4.8)
becomes
\[
C-a\ge s_R+s_A
=\frac{1}{3\delta(C/2)}
+\frac{k/\delta+\delta(C/2)}{3a}. \tag{4.10}
\]
Put \(a=tC/2\). Then
\[
C\left(1-\frac t2\right)
\ge \frac{2}{3C\delta}\left(1+\frac kt\right)
+\frac{\delta}{3t}.
\]
AM–GM over \(\delta\) gives
\[
C^3\ge
\frac{8(t+k)}{9t^2(1-t/2)^2}. \tag{4.11}
\]
For \(k=1\), (4.11) is exactly the MNFS expression (1.8). For \(k>1\), the
minimizer solves
\[
\frac{1}{t+k}-\frac{2}{t}+\frac{1}{1-t/2}=0.
\]
The numerical values are:

| \(k\) | \(t_*\) | \(C_k\) | \(\delta\) | \(a\) | \(\eta\) | \(s_R\) | \(s_A\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 0.868517 | **1.901884** | 1.401753 | 0.825909 | 0.125033 | 0.250065 | 0.825909 |
| 2 | 0.914855 | **2.190861** | 1.631233 | 1.002160 | 0.093271 | 0.186543 | 1.002158 |
| 3 | 0.936750 | **2.416438** | 1.805078 | 1.131799 | 0.076420 | 0.152840 | 1.131799 |
| 4 | 0.949619 | **2.605527** | 1.949185 | 1.237129 | 0.065634 | 0.131268 | 1.237129 |

At each optimum \(s_A=a\), and the supply is saturated:
\(C-s_R-s_A+\eta=c\). These are **[heuristic]** optimizations under (4.4) and
(4.2). The table shows the point plainly: the fan improves \(k=2\) from
\(2.2013\) to \(2.1909\), but it cannot come close to \(1.9019\). The height
penalty \(k/\delta\) grows like \(k^{2/3}\) after the degree is re-optimized,
while the fan's benefit is only the small \(t\)-shift.

> **Lemma 3 (no rational fan in Reading B). [heuristic]**
> For every fixed \(k\ge2\), \(C_k\ge2.19\). In particular no Reading-B
> variant with distinct small roots reaches \(1.923\), let alone \(1.90\).

For \(k=1\), Reading B is the ordinary MNFS fan and gives \(1.9019\). So the
only non-worse case is the single rational side.

---

## 5. Reading C: the product of the rational forms

Suppose one multiplies the \(k\) linear forms and requires the product
\[
P(a,b)=\prod_{i=1}^k(a-bm_i)
\]
to be \(B\)-smooth. This is a homogeneous polynomial of degree \(k\) in
\((a,b)\), i.e. a **degree-\(k\) polynomial side**. It is not a single degree-1
rational side; it is the product of \(k\) copies of \(\mathbb Q\), and the
smoothness of the product means that all \(k\) linear values are smooth.

If \(P\) is \(B\)-smooth, then every factor \(a-bm_i\) is \(B\)-smooth: any prime
divisor of a factor divides the product. Hence the rational smoothness
probability is
\[
\prod_{i=1}^k e^{-s_RH}=e^{-k s_RH}, \tag{5.1}
\]
not \(k e^{-s_RH}\). The rational norm is
\[
|P(a,b)|=\prod_i|a-bm_i|
=e^{(k/\delta+o(1))DH}. \tag{5.2}
\]
For the congruence to close, all \(k\) roots must be roots of the same algebraic
polynomial \(f\), so the algebraic height is again at least \(k/\delta\).
The losses are
\[
s_R^{(k)}=k s_R=\frac{k}{3\delta r},\qquad
s_A=\frac{k/\delta+\delta v}{3a}. \tag{5.3}
\]
The supply condition is
\[
2v-k s_R-s_A\ge c. \tag{5.4}
\]
This is strictly stronger than Reading B for \(k\ge2\). The estimate grants
the \(k\) copies one shared rational base; if their bases are counted
separately, the column exponent is \(kr\), which is worse. The symmetric point
\(v=r=a=C/2\) gives
\[
\frac C2\ge
\frac{k}{3\delta(C/2)}
+\frac{k/\delta+\delta(C/2)}{3(C/2)},
\]
and AM–GM gives
\[
C^3\ge \frac{64}{9}k. \tag{5.5}
\]
For \(k=2\) this is \((128/9)^{1/3}=2.4228275\ldots\); for \(k=3\) it is
\(2.7734451\ldots\). The fan cannot repair the doubled rational loss. Since the
Reading-C supply (5.4) is stronger than the Reading-B supply for the same
parameters, the optimized Reading-C constant is at least the Reading-B constant
\(C_k\); the symmetric value (5.5) is a concrete upper bound on that optimum.
In particular it is already \(2.4228\ldots\) at \(k=2\) before any fan is
applied. **[heuristic]**

**Collapse.** Reading C is the “higher-degree polynomial side” variant of NFS:
a degree-\(k\) polynomial (here split into \(k\) linear factors) paired with a
degree-\(d\) algebraic polynomial. It is a product of \(k\) copies of
\(\mathbb Q\), not a single rational side. The map
\[
(a,b)\longmapsto P(a,b)=\prod_{i=1}^k(a-bm_i)
\]
is a degree-\(k\) homogeneous form with integer coefficients, and its value is
the product of the \(k\) prescribed linear values. Conversely, a degree-\(k\)
polynomial form that splits into the linear factors \(a-bm_i\) imposes the same
smoothness condition. Hence the two descriptions are equivalent. The product
smoothness condition is also the all-smooth shared-box condition of the
terminal-pair barrier, where \(m\) pairs must all be smooth and the constant is
raised by \(m^{2/3}\). Here the same phenomenon appears on the product side.
It is not a new source of relations, and it is strictly worse than the single
rational side.

---

## 6. Reading D: multiple rational–algebraic pairs

Now each rational form \(a-bm_i\) is paired with its own algebraic field
\(\mathbb Q(\alpha_i)\), \(f_i(m_i)\equiv0\pmod N\). This avoids the height
penalty of Reading B, because each \(f_i\) has only one prescribed root and
height \(1/\delta\). But the rational values are different, so there is no
shared rational table. The source is a set of \(m\) independent NFS pairs.

The terminal-dimension barrier classifies the three possible semantics. In its
notation, with \(m\) pairs, box dimension \(r\), and one-pair constant \(c_1\):

1. **Separate boxes.** The ledger is a maximum over rows:
   \[
   c\ge\max_{1\le i\le m}c_i.
   \]
   Adding pairs cannot lower a maximum. This is the rigorous no-go. The
   one-pair constant is \(1.923\) (or \(1.9019\) with an MNFS fan), so the
   result is unchanged. **[elementary given the accounting]**

2. **Shared box, all \(m\) pairs smooth.** The per-point loss is \(m(s_R+s_A)\).
   The barrier gives
   \[
   c\ge m^{2/3}c_1 \quad\text{(free width)},\qquad
   c\ge m^{2/3}\cdot 6^{1/3}\quad\text{(3D guarded)}.
   \]
   For \(m=2\) this is \(3.052571\) in 2D (free) or \(2.884499\) in 3D
   (guarded); for \(m=3\), \(4\) or \(3.779763\). Sharing a box is the worst
   semantics. **[elementary given the accounting]**

3. **Shared box, any one pair smooth (OR).** The per-point probability is
   \(\approx m e^{-(s_R+s_A)H}\). The \(m\) tests needed to find the smooth pair
   cost \(m\), so the discount \(\log m\) is exactly offset. For
   \(m=e^{\mu H}\) the discount \(\mu\) cancels against the bookkeeping \(\mu\).
   There is no leading-order change. **[accounting; heuristic for the
   independence of the \(m\) tests]**

In supply form the three readings are
\[
\text{separate: } 2v_i-s_R-s_A\ge c_i,\qquad
\text{all: } 2v-m(s_R+s_A)\ge c,\qquad
\text{OR: } 2v-s_R-s_A+\log m\ge c.
\]
In the OR case the scan is \(2v+\log m\), so the \(\log m\) cancels exactly as
in §7. Thus multiple rational–algebraic pairs never lower the barrier: separate
pairs leave it unchanged, shared-and-all raises it by \(m^{2/3}\), and any-one
leaves it unchanged. This is the same conclusion as the terminal-dimension
barrier §5, and it is independent of the rational-side question.

---

## 7. Why the rational fan cancels and the algebraic fan does not

This section makes the central structural statement quantitative. Let there be
\(e^{\theta H}\) rational forms with shared rational cutoff \(r\), and
\(e^{\eta H}\) algebraic fields with per-field cutoff \(a\). Let the box be
\(e^{2v}\) points. The rational forms are granted the single-side height
\(1/\delta\), i.e. **no height penalty**. This is the most favorable possible
accounting for a rational fan: a realized Reading-B fan with \(e^{\theta H}\)
distinct roots would have height \(e^{\theta H}/\delta\) by Lemma 2, which is
outside the \(L[1/3]\) model for constant \(\theta>0\). So the lemma below is a
best-case upper bound on what a rational fan could do.

* Rational per-form loss \(s_R=1/(3\delta r)\); if \(\theta<s_R\), the OR factor
  is \(e^{\theta H}\), otherwise the rational side is free.
* Algebraic per-field loss \(s_A=(A+\delta v)/(3a)\); if \(\eta<s_A\), the OR
  factor is \(e^{\eta H}\).
* Rational columns: one shared base \(e^{rH}\). Algebraic columns: one base per
  field, total \(e^{(a+\eta)H}\). Hence
  \[
  c=\max(r,a+\eta). \tag{7.1}
  \]
* Scan cost: \(e^{2v+\theta}\) rational tests; the algebraic tests are done only
  on rationally eligible points, at cost \(e^{2v+\theta-s_R+\eta}\). This is the
  standard per-form test charge; a batch smoothness test that examines
  \(e^{\theta H}\) forms in subexponential time would be a separate algorithmic
  advance and is not assumed here.
* Supply:
  \[
  2v+\theta+\eta-s_R-s_A\ge c. \tag{7.2}
  \]

At the optimum the scan is tight: \(2v+\theta=C\), so \(2v=C-\theta\).
Substituting into (7.2),
\[
C+\eta-s_R-s_A\ge c. \tag{7.3}
\]
**The rational fan exponent \(\theta\) has disappeared.** It cancels exactly
between the supply gain \(+\theta\) and the scan cost \(+\theta\). If
\(\theta\ge s_R\), the rational side is free but the scan still pays \(\theta\);
(7.3) becomes \(C-\theta+\eta-s_A\ge c\), which is worse for \(\theta>0\). Hence
the optimal rational fan size is \(\theta=0\).

The algebraic fan does not cancel completely because \(c\) contains
\(a+\eta\). Setting \(c=C/2\) and \(a+\eta=C/2\) turns (7.3) into
\[
C-a\ge s_R+s_A. \tag{7.4}
\]
The fan has lowered the per-field algebraic cutoff from \(C/2\) to
\(a=C/2-\eta\) while keeping the total column exponent at \(C/2\). The loss
\(s_A\) is evaluated at the lower cutoff, and that is the MNFS gain. The
rational side has no analogous move: its column exponent is \(r\), and lowering
\(r\) lowers the base itself. If the rational forms had disjoint bases, the
column exponent would be \(r+\theta\), and the same cancellation would occur
against the column term; either way there is no gain.

> **Cancellation lemma. [elementary given the accounting]**
> In the ledger (7.1)–(7.3), the rational fan size \(\theta\) contributes
> identically to supply and scan and cancels. The algebraic fan size \(\eta\)
> survives only through the disjoint algebraic bases \(a+\eta\). Therefore the
> combined optimum has \(\theta=0\) and is exactly the algebraic MNFS source.

**Consequence.** Multiple rational sides do not compose with the MNFS fan to
give a gain. The best combined source is the ordinary MNFS source with
\(\theta=0\), constant \(1.9018836\ldots\). If the rational forms are distinct
roots of the same polynomial, the height penalty of Reading B makes it worse
(\(\ge2.19\)). If they are separate pairs, Reading D applies and the constant is
unchanged at best. There is no third possibility: each rational form must be
paired with some algebraic field, and either the field is shared (height
penalty) or it is not (multiple pairs).

---

## 8. Composition with the 3D box

The 3D box of the terminal-dimension barrier is a **terminal-step** device, not
a relation-collection device. Its guarded common-cutoff constant is
\[
c_{\ge3}\ge 6^{1/3}=1.8171205928\ldots, \tag{8.1}
\]
and the unguarded thin-box values are
\((128/27)^{1/3}=1.6798947\ldots\) (\(r=3\)) and
\((32/9)^{1/3}=1.5262857\ldots\) (\(r=4\)). The thin-box values rely on a
pointwise lattice count that fails when the box side is smaller than the
request prime; they are not available without a new thin-box equidistribution.
The existence of an explicit \(r\ge3\) terminal form with the required norm
growth is **[open]**. These are terminal-row constants. **[accounting given
(A1)–(A6), heuristic for smoothness, open for existence]**

The full coefficient of an algorithm is a maximum over its rows:
\[
C_{\rm total}=\max\{C_{\rm rel},C_{\rm term},C_{\rm private},\dots\}. \tag{8.2}
\]
Lowering \(C_{\rm term}\) to \(1.817\) or \(1.679\) does not lower the maximum
while \(C_{\rm rel}=1.9019\). This is the same point made in the terminal-
dimension barrier §8 and in the hybrid check: a cheaper terminal row cannot
undercut a maximum whose other rows are larger.

Multiple rational sides affect \(C_{\rm rel}\), not \(C_{\rm term}\). They do
not change the terminal box dimension, the terminal norm growth, or the number
of terminal pairs. By §7 they do not lower \(C_{\rm rel}\) either. Therefore:

* **With the MNFS fan:** the rational fan cancels; the combined relation source
  is exactly MNFS at \(1.9019\). Distinct-root variants are worse. No gain.
* **With the 3D box:** the devices are orthogonal. The 3D box can lower
  \(C_{\rm term}\) but not \(C_{\rm rel}\). The overall maximum stays at
  \(1.9019\) until the relation-collection row is also lowered. Multiple
  rational sides do not lower that row. No overall gain below \(1.90\).

If one asks separately whether the *algebraic* MNFS fan composes with the 3D
box, the answer in the accounting is that it can lower the terminal row, but
the relation-collection row remains the binding one. For instance, the
relation-collection ledger with an \(R\)-dimensional box, a per-field algebraic
cutoff \(a=tC/2\), rational cutoff \(r=v=C/R\) (the box guard \(g\ge1\)), and an
algebraic fan \(\eta=C/2-a\) gives
\[
C^3\ge
\frac{8(Rt+2)}{9Rt^2(1-t/2)^2}. \tag{8.3}
\]
For \(R=2\), (8.3) is the MNFS expression (1.8). For \(R=3\), its minimum is
\(C=1.7802560\ldots\) at \(t=0.838221\), \(a=0.746\), \(\eta=0.144\),
\(\delta=1.950\). But this is a **relation-collection accounting with a
3D box**, not the terminal 3D form; the existence of the required \(R\)-variable
relation form is as open as (A6), and the value is not an overall algorithm
constant. It is recorded only to show that the algebraic fan, not the rational
fan, is what moves this row. Multiple rational sides add nothing to it: the
rational fan cancels by §7, and distinct roots inflate the height by Lemma 2.

**Verdict on composition.** Multiple rational sides do not compose with either
device to produce a constant below \(1.90\). With the MNFS fan they are at best
redundant (\(\theta=0\), \(1.9019\)); with the 3D box they are orthogonal and
leave the binding relation-collection row unchanged.

---

## 9. Verdict and proof-status ledger

### 9.1 Constants

| Variant | Constant \(c\) | Model / status |
|---|---:|---|
| Single rational side, one field, common cutoff | \((64/9)^{1/3}=1.9229994\) | GNFS / 2D barrier; heuristic; barrier accounting |
| MNFS algebraic fan | \(((92+26\sqrt{13})/27)^{1/3}=1.9018836\) | heuristic; best single-input relation source |
| Reading A: same root mod \(N\) | no \(L[1/3]\) constant | values \(e^{\Theta(D)H}\)-large; collapse to one side |
| Reading B: \(k=2\) distinct roots + fan | \(2.1908608\) | heuristic (Lemma 2 + Dickman) |
| Reading B: \(k=3\) distinct roots + fan | \(2.4164383\) | heuristic |
| Reading B: \(k=2\), no fan | \(2.2012848\) | heuristic |
| Reading C: product, \(k=2\) | \(\ge2.1908608\); symmetric point \((128/9)^{1/3}=2.4228275\) | heuristic; at least Reading B |
| Reading D: separate pairs / OR | \(\ge1.9229994\) (or \(1.9019\) with fan) | barrier; no lowering |
| Reading D: shared all \(m=2\), 2D | \(3.0525713\) | barrier; worse |
| Reading D: shared all \(m=2\), 3D guarded | \(24^{1/3}=2.8844991\) | barrier; worse |
| 3D terminal box, guarded common cutoff | \(6^{1/3}=1.8171206\) | terminal row only; conditional/open |
| 3D terminal box, thin (unguarded) | \((128/27)^{1/3}=1.6798947\) | pointwise count fails; open |
| 4D terminal box, thin | \((32/9)^{1/3}=1.5262857\) | pointwise count fails; open |

### 9.2 Main verdict

1. **No multiple-rational-side variant lowers the constant below \(1.90\).**
   Reading A is not an \(L[1/3]\) source. Reading B is \(\ge2.19\) for \(k\ge2\).
   Reading C is worse. Reading D is unchanged or worse. The only \(1.9019\) case
   is the single rational side with the algebraic MNFS fan.

2. **The 2D barrier \(1.923\) is not beaten by rational sides.** The natural
   rational-side variants are either outside the model or above \(2.19\). The
   MNFS fan beats \(1.923\) at \(1.9019\), but that is an algebraic-side
   mechanism, not a rational-side one. The barrier's accounting has one
   algebraic norm per rational point and a common cutoff; the fan changes the
   algebraic column exponent to \(a+\eta\), so it is a different model, not a
   counterexample to the barrier.

3. **The rational fan cannot compose with the MNFS fan for a gain.** The
   cancellation lemma (§7) is exact in the accounting: \(\theta\) cancels
   between supply and scan. The algebraic fan survives because its bases are
   disjoint. The rational side has one base, \(\mathbb Q\).

4. **The 3D box is orthogonal and does not change the conclusion.** It is a
   terminal-row improvement. The overall coefficient is a maximum; while the
   relation-collection row is \(1.9019\), a terminal row at \(1.817\) (or lower)
   does not lower the maximum. Multiple rational sides do not lower the
   relation-collection row.

### 9.3 Status ledger

| Step | Status | Where |
|---|---|---|
| Norm sizes \(|R|=e^{(1/\delta+o(1))DH}\), \(|A|=e^{(A+\delta v+o(1))DH}\) | **[elementary]** given the NFS construction | §1 |
| Dickman losses \(s_R,s_A\) | **[heuristic]** | §1, (1.1) |
| GNFS \(1.923\) and MNFS \(1.9019\) | **[heuristic]** optimizations | §1, (1.6)–(1.9) |
| Same-root values differ by \(bN\), Lemma 1 | **[elementary]** | §3 |
| Same-root smoothness \(e^{-\Theta(D)H}\) | **[heuristic]** (Dickman) | §3, (3.1) |
| Height inflation \(A\ge k/\delta\), Lemma 2 | **[heuristic]**; Minkowski upper bound proved | §4.1 |
| \(C_k\) formula and table | **[heuristic]** optimization | §4.3, (4.11) |
| Product collapse to degree-\(k\) polynomial side | **[elementary]** algebra | §5 |
| Symmetric product point \(C^3\ge(64/9)k\) | **[heuristic]** | §5, (5.5) |
| Multiple-pair semantics (separate / all / OR) | **[elementary given the accounting]**; OR independence **[heuristic]** | §6 |
| Cancellation lemma | **[elementary given the accounting]** | §7 |
| 3D guarded \(6^{1/3}\), thin \(1.6799\) | **[accounting]** + **[heuristic]**; existence **[open]** | §8 |
| Overall maximum argument | **[accounting]** | §8, (8.2) |

### 9.4 What would be needed to change the verdict

* **Disjoint rational bases.** A rational-side fan would need several distinct
  factor bases in \(\mathbb Q\). There is only one. A degree-\(>1\) “rational”
  field is an algebraic field, i.e. MNFS, not a rational side.
* **A shrinking rational norm.** SNFS achieves \(A=0\) on the algebraic side
  because the polynomial has small coefficients. A general \(N\) has no such
  rational-side shrinking: the rational value is \(a-bm\) with
  \(m\approx N^{1/d}\), so its height is \(1/\delta\) on the \(DH\) scale.
* **A height-free multi-root family.** To avoid the \(k/\delta\) penalty, one
  would need \(k\) distinct small roots with a polynomial of height \(1/\delta\).
  The congruence lattice has index \(N^k\); this is the lattice-heuristic
  obstruction of Lemma 2. No construction is known for general \(N\).
* **A new rank/supply argument.** Even if a multi-root family existed, the
  combined source would still have to beat the cancellation lemma and the
  multiple-pair barrier. Nothing in the present accounting does.

---

## 10. Reproduction

The constants and equality points were checked with the script below (Python 3;
no repository files touched).

```python
import math
from scipy.optimize import minimize_scalar

# MNFS with k prescribed roots: C^3 >= 8(t+k)/(9 t^2 (1-t/2)^2)
for k in (1, 2, 3, 4):
    f = lambda t: 8*(t+k)/(9*t*t*(1-t/2)**2)
    r = minimize_scalar(f, bounds=(1e-9, 1), method='bounded')
    t = r.x; C = r.fun**(1/3)
    delta = math.sqrt(2*(t+k)/C)
    a = t*C/2; rr = C/2; eta = rr - a
    sR = 1/(3*delta*rr)
    sA = (k/delta + delta*C/2)/(3*a)
    # equality checks
    lhs = C*(1-t/2)
    rhs = (2/(3*C*delta))*(1+k/t) + delta/(3*t)
    assert abs(lhs-rhs) < 1e-12
    assert abs(C - sR - sA + eta - rr) < 1e-12
    print(k, t, C, delta, a, eta, sR, sA)

# symmetric values
print((64/9)**(1/3), ((92+26*math.sqrt(13))/27)**(1/3))
print((32*3/9)**(1/3), (32*4/9)**(1/3))      # k=2,3 no fan
print((64*2/9)**(1/3), (64*3/9)**(1/3))      # product k=2,3 symmetric
print(6**(1/3), (128/27)**(1/3), (32/9)**(1/3))
print(2**(2/3)*(64/9)**(1/3), 24**(1/3), 54**(1/3))

# 3D relation-collection accounting: C^3 >= 8(R t+2)/(9 R t^2 (1-t/2)^2)
for R in (2, 3):
    f = lambda t: 8*(R*t+2)/(9*R*t*t*(1-t/2)**2)
    r = minimize_scalar(f, bounds=(1e-9, 1), method='bounded')
    print(R, r.x, r.fun**(1/3))
```

The k=1 line reproduces \(1.9018836118\ldots\), the k=2 line
\(2.1908607844\ldots\), and the k=3 line \(2.4164382759\ldots\). The symmetric
k=2,3 values are \(2.2012848\ldots\) and \(2.4228275\ldots\). The 3D guarded
value is \(1.8171205928\ldots\); the 3D thin value is
\(1.6798947332\ldots\). The \(R=3\) relation-collection accounting gives
\(1.7802560\ldots\), recorded only as a side remark in §8.

---

## References

* D. Coppersmith, *Modifications to the number field sieve*, J. Cryptology
  **6** (1993), 169–180. DOI 10.1007/BF00198464. Multiple algebraic fields with
  a shared rational side; the \(1.9019\) constant.
* J. P. Buhler, H. W. Lenstra, Jr., and C. Pomerance, *Factoring integers with
  the number field sieve*, Lecture Notes in Math. **1554** (1993), 50–94.
  GNFS and the \(1.923\) heuristic.
* R. Barbulescu and C. Pierrot, *The multiple number field sieve for medium- and
  high-characteristic finite fields*, LMS J. Comput. Math. **17** (2014),
  230–246. The \(((92+26\sqrt{13})/27)^{1/3}\) constant and the shared-root
  construction.
* J. Lee and R. Venkatesan, *Rigorous analysis of a randomised number field
  sieve*, J. Number Theory **187** (2018), 92–159; arXiv:1805.08873. Theorem
  2.1 and Remarks 2.7, 4.4: randomized square-congruence bounds at
  \(1.923\) and \(1.9019\). These are congruence-phase bounds, not
  unconditional factoring bounds.
* This repository: `research/coppersmith-mnfs-constant.md` for the
  \(1.9019\) derivation and the \(t_*\) optimum;
  `research/terminal-dimension-barrier.md` for the \(1.923\) barrier, the
  higher-dimensional box, and the multiple-pair semantics;
  `research/faster-factoring-landscape.md` and
  `research/sub-190-search.md` for the literature landscape.

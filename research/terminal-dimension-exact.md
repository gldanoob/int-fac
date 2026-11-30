# The \(r\)-dimensional terminal step: exact count, height guard, and the \(S^r\) enumeration cost

This note redoes the \(r\)-dimensional terminal optimization of
`research/terminal-dimension-barrier.md` for \(r=3,4,5,6\), using the
genuine power-basis / mark forms of `research/terminal-3d-form.md` and
`research/terminal-4d-5d.md`, the exact lattice count with its
\(O(S^{r-1})\) boundary term, the box/height/area guards, and the
enumeration cost of the \(S^r\) ambient box.

**Verdict.**  The memo's guarded floor \(6^{1/3}=1.817121\) is the
floor of the *non-norm* accounting object that satisfies A1 with
coefficient exponent \(1\).  For a genuine degree-\(d\) field norm
evaluated on a degree-\(k=r-1\) mark, the coefficients carry
\(M^{r-1}\), and the guarded floors are

\[
\boxed{
\begin{aligned}
r=3:\quad &12^{1/3}=2.289428485\ldots,\\
r=4:\quad &18^{1/3}=2.620741394\ldots,\\
r=5:\quad &24^{1/3}=2.884499141\ldots,\\
r=6:\quad &30^{1/3}=3.107232506\ldots .
\end{aligned}}
\tag{0.1}
\]

These are the **sublattice-sieve** values (the best enumeration).  With
the literal \(S^r\) dense ambient enumeration the values are
\(3.052571,3.333333,3.634241,3.914868\), still increasing.  The line
sieve lies between them.  If the task's "\(S^r\) enumeration cost" is
read as requiring the dense ambient sieve, use the third column; the
ranking and the \(r=3\) optimum are unchanged.  In every model the
constants are strictly increasing in \(r\): **no \(r>3\) beats
\(r=3\)**, and \(r=3\) is the best dimension for a genuine field norm.  The binding obstruction is
the coefficient/rational height \(M^{r-1}\), not the enumeration; the
box guard \(g=1\) is active for every \(r\ge3\).  The exact count and
its boundary term make the \(g=1\) values infima for a general box and
exact for the aligned box; they do not change the leading constants.

The memo's \(6^{1/3}\) is **confirmed** as a statement about the
abstract A1 accounting (with coefficient exponent \(1\)) and
**refuted** as a statement about genuine \(r\ge3\) field norms.  The
\(r=2\) row remains the paper's [source] \((64/9)^{1/3}=1.922999\).
The terminal row is not the binding row of the r44 headline.

All constants are model-relative, not lower bounds for factoring.

---

## 0. Sources and status labels

The load-bearing inputs are:

* the exact count \(N(S)=S^r/\ell+O(S^{r-1})\) of
  `terminal-dimension-barrier.md`, Lemma 2;
* the power-basis growth of `terminal-3d-form.md`, Lemma 1, and
  `terminal-4d-5d.md`, §2;
* the explicit enumeration models of `terminal-3d-cost.md`, §3.

Labels:

* **[source]** — from `paper-t3-310.tex`, the dimension memo or the
  form memos;
* **[elementary]** — proved here or in the cited note;
* **[algorithmic]** — an operation-count bound for a specified
  enumeration procedure;
* **[accounting]** — a cost-model axiom;
* **[heuristic]** — a Dickman/uniformity/independence assertion not
  proved here;
* **[structural]** — a monotonicity statement for the explicit forms,
  not a classification of all forms.

The point count, the guards, the enumeration counts and the
optimization are elementary or algorithmic.  The Dickman step and the
independence of the rational and algebraic smoothness events are the
usual NFS heuristics.

---

## 1. The genuine form and the height exponent \(k=r-1\)

### 1.1 The power-basis / mark form

Let \(K=\mathbb Q(\theta)\) have degree \(d=d_f\sim\kappa D^{1/3}\), let
\(f\) be its defining polynomial with Mahler measure
\(M(f)\asymp M^{1+2H}\), and let
\[
P(X)=\sum_{i=0}^{k}c_iX^i,\qquad |c_i|\le B^g,\qquad k=r-1 .
\tag{1.1}
\]
The rational value and the algebraic norm are
\[
G_k=Q^kP(r_0/Q)=\sum_{i=0}^k c_i\,r_0^iQ^{k-i},
\qquad
N=\operatorname{Res}(f,P)=a_d^k\prod_{j=1}^dP(\theta_j),
\tag{1.2}
\]
with \(r_0,Q\asymp M\).  The box dimension is \(r=k+1\).  The binary
paper case is \(k=1,r=2\).

> **Lemma 1 (power-basis growth; [elementary] upper bound, [heuristic]
> lower bound; `terminal-3d-form.md`, Lemma 1 and
> `terminal-4d-5d.md`, §2.2).**  For a typical point with \(c_k\ne0\),
> \[
> |G_k|\asymp M^kB^g,\qquad
> |N|\asymp M^{k(1+2H)}B^{dg}.
> \tag{1.3}
> \]
> The \(B\)-exponent is the field degree \(d\), independently of \(r\).
> The coefficient exponent is \(k=r-1\), not \(1\).

The upper bound is the Mahler inequality
\(|\operatorname{Res}(f,P)|\le M(f)^kM(P)^d\); the lower bound is the
Gaussian field law made sharp up to \(e^{o(H)}\).  The \(B\)-exponent
being \(d\) is homogeneity, not an assumption.  The failure of A1 is
entirely in the coefficient: each extra power of \(\theta\) multiplies
the rational value by \(M\) and the algebraic coefficient by
\(M^{1+2H}\).  Since \(\log M\sim\kappa^{-1}D^{1/3}\Lambda\) while
\(\log B=O(\Lambda)\), the extra \(M\) cannot be absorbed by shrinking
the box.

For \(k=1\) this is the paper's binary form:
\(|G|\asymp M^{1+o(1)}\), \(|F|\asymp M^{1+2H}B^{dg}\).  For \(k=2\)
(the genuine three-dimensional case) it is
\(|G|\asymp M^2B^g\), \(|F|\asymp M^{2(1+2H)}B^{dg}\).

### 1.2 The smoothness loss \(J_k\)

For a value of size \(e^{U\Lambda}\), Dickman gives
\[
-\log\rho_{\rm Dick}(U)=(U\log U+O(U))\Lambda .
\tag{1.4}
\]
Every \(U\) here is \(\Theta(D^{1/3})\), and
\(D^{1/3}\log D\sim\Lambda\), so the losses add linearly.  The rational
factor \(M^k\) contributes \(k/(3\kappa b)\), the algebraic factor
\(M^{k(1+2H)}\) contributes \(k(1+2H)/(3\kappa b)\), and the width
\(B^{dg}\) contributes \(\kappa g/3\).  Hence
\[
J_k=\frac{\kappa g}{3}+\frac{2k(1+H)}{3\kappa b},
\qquad k=r-1 .
\tag{1.5}
\]
For \(k=1\) this is the memo's
\(J=\kappa g/3+2(1+H)/(3\kappa b)\).  For \(k=2\) it is
\(\kappa g/3+4(1+H)/(3\kappa b)\).  The only change is
\(2(1+H)\mapsto 2k(1+H)\): the height is raised to the \(k\)-th power.
**[heuristic]** (Dickman with uniformity; the linearization is the same
as in the dimension memo).

Equivalently, \(J_k\) is the memo's \(J\) with the effective height
\[
1+H_k=k(1+H),\qquad H_k=k-1+kH .
\tag{1.6}
\]

### 1.3 The non-norm ternary object

The dimension memo's \(6^{1/3}\) is the \(k=1\) value of (1.5), not the
genuine \(r\ge3\) value.  An explicit A1-satisfying ternary object is
\[
F=F_0+2GR,\qquad G(X,Y,Z)=qX-rY-sZ,
\tag{1.7}
\]
with \(F_0(r,s,q)=N\) and \(\|F_0\|_\infty=O(M)\).  It has
\(|G|\asymp M^{1+o(1)}\), \(|F|\asymp M^{1+2H}B^{dg}\), so \(J\) is the
memo's \(k=1\) loss and the guarded constant is \(6^{1/3}\).  But for
\(d_f>3\) this \(F\) is not the norm form of a degree-\(d_f\) field: it
has no prime ideals, no child labels and no square certification.  It
is an accounting object, not a terminal NFS relation
(**[structural]**; `terminal-3d-form.md`, §3.3).  The genuine
power-basis form has \(k=r-1\), and that is the form priced below.

---

## 2. The exact count and the guards

### 2.1 The point-count theorem

> **Lemma 2 (exact count; [elementary]).**  Let \(\ell\) be prime,
> \(\theta\in(\mathbb Z/\ell)^r\) with some coordinate
> \(\theta_i\not\equiv0\pmod\ell\), and \(S\ge1\).  The number of
> \(x\in[1,S]^r\) with \(\theta\cdot x\equiv0\pmod\ell\) is
> \[
> N(S)=\frac{S^r}{\ell}+O(S^{r-1}).
> \tag{2.1}
> \]

*Proof.*  Permute coordinates so that \(\theta_r\not\equiv0\).  For each
of the \(S^{r-1}\) tuples \((x_1,\dots,x_{r-1})\) the congruence
determines one residue class \(x_r\bmod\ell\); the interval \([1,S]\)
contains \(S/\ell+O(1)\) integers of that class.  Summing gives (2.1).
\(\square\)

For a centred box \([-S,S]^r\), replace \(S\) by \(2S+1\); the leading
term is unchanged and the error is still \(O(S^{r-1})\).

### 2.2 The box guard

Put \(S=B^g\), \(\ell=B^{1+o(1)}\).  Then
\[
\frac{N(S)}{S^r}
=\frac1\ell\left(1+O(B^{1-g})\right).
\tag{2.2}
\]
The main term dominates the error for a general box when
\(S/\ell=B^{g-1}\to\infty\), i.e. \(g>1\) (or
\((g-1)b\Lambda\to\infty\)).  At \(g=1\) the main term and the error
are both \(\Theta(S^{r-1})\) in the worst case; for \(S<\ell\) the count
can be zero.

The aligned box \(S=\ell\) is exact: \([1,\ell]\) contains exactly one
representative of every residue class, so
\[
N(\ell)=\ell^{r-1}=S^{r-1}
\tag{2.3}
\]
for every nonzero \(\theta\).  Thus \(g=1\) is admissible for the
aligned box; for a general box, the strict condition
\[
\text{(G}_{\rm box}^{\rm strict}\text{)}\qquad
g>1\quad\text{or}\quad (g-1)b\Lambda\to\infty
\tag{2.4}
\]
makes the error relative and changes the exponent by \(o(1)\).  We use
the task's guard \(g\ge1\) and report the \(g=1\) boundary constants,
noting that a general box approaches them as \(g\downarrow1\).

### 2.3 The height guard

The coefficient height is \(M^{k(1+2H)}\).  The paper's coefficient-height
bound (G.57) pads the height and does not force a positive lower bound;
the leading guard is
\[
\text{(G}_{\rm height}\text{)}\qquad H\ge0 .
\tag{2.5}
\]
The loss (1.5) is strictly increasing in \(H\).  Hence \(H=0\) is the
best case; any upper height bound is inactive there.  If a model
requires \(H\ge H_0>0\), every constant below is multiplied by
\((1+H_0)^{1/3}\).

### 2.4 The area guard

Each lattice point is jointly smooth with probability
\(e^{-J_k\Lambda+o(\Lambda)}\).  The expected number of usable
relations in the box is
\[
R=N(S)e^{-J_k\Lambda}
=\frac{S^r}{\ell}e^{-J_k\Lambda}
\left(1+O(B^{1-g})\right).
\tag{2.6}
\]
The area guard is \(R\ge1\).  In \(\log_B\) units the leading condition
is
\[
(rg-1)b\ge J_k .
\tag{2.7}
\]
At \(g=1\) this is
\[
k\,b\ge J_k,\qquad k=r-1 .
\tag{2.8}
\]
The \(O(S^{r-1})\) boundary term is the multiplicative
\(1+O(B^{1-g})\); for \(g>1\) it is \(1+o(1)\), and at \(g=1\) the
aligned box is exact by (2.3).  A demand of \(B^{\varepsilon\Lambda}\)
relations replaces \(1\) by \(B^{\varepsilon\Lambda}\), i.e.
\(rg-1\) by \(rg-1-\varepsilon\); the leading constants below are
unchanged at \(\varepsilon=0\).

---

## 3. Enumeration models and the number of points per test

The ambient box has \(S^r\) cells and the lattice has
\(N=S^r/\ell+O(S^{r-1})\) points.  We charge one of three leading
enumeration costs.

### 3.1 Sublattice sieve: \(\delta=0\)

Compute the rank-\((r-1)\) sublattice for each small prime ideal and
enumerate its points directly.  The cost is
\[
C_{\rm sub}=N\,B^{o(1)} .
\tag{3.1}
\]
For \(r=3\), `terminal-3d-cost.md`, §3.1, gives the explicit
\(N\sum_{p\le B}\sum_{\mathfrak q\mid p}1/p\) plus a boundary term
\(O(\sqrt{NB}\,B^{o(1)})=o(N)\); the same argument applies for
\(r\ge3\).  The root/ideal setup is \(B^{1+o(1)}=o(N)\) at \(g=1\).
**[algorithmic]**

### 3.2 Line sieve: \(\delta=1/r\)

A reduced basis has vectors \(\asymp\ell^{1/r}\), so the coefficient
box has side \(L=S/\ell^{1/r}\).  Fixing \(r-1\) coordinates gives
\(L^{r-1}\) lines; for each prime \(p\le B\) a line contains
\(L/p+O(1)\) marked points.  The marking cost is
\[
\pi(B)L^{r-1}+N\log\log B .
\tag{3.2}
\]
At \(g=1\), \(L=B^{(r-1)/r}\) and
\[
\pi(B)L^{r-1}
=B^{1+(r-1)^2/r+o(1)},
\qquad
N=B^{r-1},
\qquad
\frac{\pi(B)L^{r-1}}{N}
=B^{1/r+o(1)},
\tag{3.3}
\]
so the line sieve has
\[
C_{\rm line}=N\,B^{1/r+o(1)} .
\tag{3.4}
\]
For \(r=3\) this is the \(B^{1/3}\) overhead of
`terminal-3d-cost.md`, §3.2.  The boundary term \(O(S^{r-1})\) of the
count is smaller than the line overhead and is absorbed.
**[algorithmic]**

### 3.3 Dense ambient sieve: \(\delta=1\)

Sieve all \(S^r\) cells of the ambient cube.  Then
\[
C_{\rm dense}=S^rB^{o(1)}=N\ell B^{o(1)}=N\,B^{1+o(1)} .
\tag{3.5}
\]
This is the literal "enumeration/testing cost of \(S^r\) points"; it
pays a factor \(\ell\sim B\) over both the point count and the
sublattice sieve.  The \(O(S^{r-1})\) boundary term is lower order than
\(S^r\).  **[algorithmic]**

Write the per-box enumeration exponent as
\[
C_{\rm box}=N\,B^{\delta+o(1)},
\qquad
\delta=\begin{cases}
0,&\text{sublattice},\\
1/r,&\text{line},\\
1,&\text{dense}.
\end{cases}
\tag{3.6}
\]
The smoothness test after the sieve costs \(B^{o(1)}\) per candidate,
hence \(N B^{o(1)}\), and is dominated by the sieve in all three
models.  **[algorithmic/heuristic]** (the false-positive control is the
usual sieve heuristic).

### 3.4 The number of points per smoothness test

Let \(q\) be the number of points tested in one batch.  The expected
number of batches to a usable relation is governed by
\(\pi=(N/S^r)e^{-J_k\Lambda}\); the cost per batch is \(q(1+o(1))\), and
the cost per relation is
\[
C(q)=\frac{q}{1-(1-\pi)^q}(1+o(1)).
\tag{3.7}
\]
For \(q\pi\le1\), \(C(q)\approx1/\pi\); for \(q\pi\ge1\),
\(C(q)\approx q\).  The minimum is the flat value \(1/\pi\) for
\(q\le1/\pi\); \(q_*=1/\pi\) is the largest optimal batch.  Since
\(q_*\) is the expected number of points per relation, the area guard
\(q_*\le S^r\) is exactly \(R\ge1\).  The
leading cost is independent of \(q\); batching only changes lower-order
terms.  If \(q\) counts lattice points rather than box points, replace
\(\pi\) by \(e^{-J_k\Lambda}\); the conclusion is the same.  In the
sieve models the "batch" is a sieve block, and the same accounting gives
the per-relation exponent \(J_k+b\delta\) independently of the block
size.

---

## 4. The optimization

The terminal request prime is \(\ell=B^{1+o(1)}\) and the child cutoff
is \(B=e^{b\Lambda}\); the free cutoff exponent is \(b\).
Set \(g=1\).  The loss (1.5) is increasing in \(g\), and the supply
(2.8) is easiest at the smallest \(g\), so the box guard is active at
\(g=1\).  Without G\(_{\rm box}\), the free-width values
\((128k(1+H)/(9(k+1)))^{1/3}\) would be lower
(`terminal-4d-5d.md`, Proposition B), but the exact count (2.1) does not
justify \(g<1\); the guard is what fixes \(g=1\).  The budget is
\[
c=b+J_k+b\delta=(1+\delta)b+J_k,
\tag{4.1}
\]
with
\[
J_k=\frac{\kappa}{3}+\frac{2k(1+H)}{3\kappa b},
\qquad k=r-1 .
\tag{4.2}
\]
The linear-algebra row is \(2b\); it is below \(c\) in every entry of
the table below and does not bind.

### 4.1 Eliminating \(\kappa\)

For fixed \(b\),
\[
\min_{\kappa>0}J_k
=\frac23\sqrt{\frac{2k(1+H)}{b}}
=:A\,b^{-1/2},
\qquad
A=\frac23\sqrt{2k(1+H)} .
\tag{4.3}
\]
The area guard (2.8) becomes
\[
k b\ge A b^{-1/2}
\iff
b\ge b_{\min}:=\left(\frac{A}{k}\right)^{2/3}
=\left(\frac{8(1+H)}{9k}\right)^{1/3}.
\tag{4.4}
\]
The unconstrained minimizer of \(c\) in \(b\) is
\[
b_*:=\left(\frac{A}{2(1+\delta)}\right)^{2/3}
=\left(\frac{2k(1+H)}{9(1+\delta)^2}\right)^{1/3}.
\tag{4.5}
\]
At \(b_*\), \(J_k=2(1+\delta)b_*\) and
\(c=3(1+\delta)b_*\), so
\[
c_*^3=6k(1+H)(1+\delta).
\tag{4.6}
\]

### 4.2 The two branches

The unconstrained point is feasible iff
\[
b_*\ge b_{\min}
\iff k\ge2(1+\delta).
\tag{4.7}
\]

* **Branch I (supply slack), \(k\ge2(1+\delta)\):**
  \[
  c=\bigl(6k(1+H)(1+\delta)\bigr)^{1/3}.
  \tag{4.8}
  \]

* **Branch II (supply tight), \(k<2(1+\delta)\):**  \(b=b_{\min}\),
  \(J_k=kb\), and
  \[
  c=(k+1+\delta)b_{\min}
  =\left(\frac{(k+1+\delta)^3\,8(1+H)}{9k}\right)^{1/3}.
  \tag{4.9}
  \]

At equality \(k=2(1+\delta)\) the two formulas agree.  At
\(k=1,\delta=0\) (the binary \(r=2\) case) Branch II gives
\((64/9)^{1/3}\), the paper's 2D row; this is the base case of the
family.

### 4.3 Exact constants for \(r=3,4,5,6\)

Take \(H=0\), one pair.  The three enumeration models give the
following exact values.

| \(r\) | \(k=r-1\) | sublattice \(\delta=0\) | line \(\delta=1/r\) | dense \(S^r\), \(\delta=1\) |
|---:|---:|---:|---:|---:|
| 3 | 2 | \(12^{1/3}=2.289428485\) | \((4000/243)^{1/3}=2.543809428\) | \((256/9)^{1/3}=3.052571313\) |
| 4 | 3 | \(18^{1/3}=2.620741394\) | \((45/2)^{1/3}=2.823108087\) | \(10/3=3.333333333\) |
| 5 | 4 | \(24^{1/3}=2.884499141\) | \((144/5)^{1/3}=3.065237730\) | \(48^{1/3}=3.634241186\) |
| 6 | 5 | \(30^{1/3}=3.107232506\) | \(35^{1/3}=3.271066310\) | \(60^{1/3}=3.914867641\) |

The exact forms follow from (4.8) and (4.9).  For the sublattice:

* \(r=3,k=2\): equality in (4.7); \(c=3b_{\min}\), \(b_{\min}=(4/9)^{1/3}\),
  \(\kappa=12^{1/3}\), \(J=2b_{\min}\), supply tight.
* \(r=4,k=3\): Branch I; \(c=18^{1/3}\), \(b=18^{1/3}/3\),
  \(\kappa=18^{1/3}\), \(J=2\kappa/3\), supply slack.
* \(r=5,k=4\): Branch I; \(c=24^{1/3}\), \(b=24^{1/3}/3\),
  \(\kappa=24^{1/3}\), \(J=2\kappa/3\), supply slack.
* \(r=6,k=5\): Branch I; \(c=30^{1/3}\), \(b=30^{1/3}/3\),
  \(\kappa=30^{1/3}\), \(J=2\kappa/3\), supply slack.

For the dense \(S^r\) enumeration:

* \(r=3,k=2\): Branch II; \(b=(4/9)^{1/3}\), \(\kappa=12^{1/3}\),
  \(J=2b\), \(c=4b=(256/9)^{1/3}\), supply tight.
* \(r=4,k=3\): Branch II; \(b=2/3\), \(\kappa=3\), \(J=2\),
  \(c=5b=10/3\), supply tight.
* \(r=5,k=4\): equality in (4.7); \(b=(2/9)^{1/3}\),
  \(\kappa=48^{1/3}\), \(J=4b\), \(c=6b=48^{1/3}\), supply tight.
* \(r=6,k=5\): Branch I; \(b=0.652478\ldots\),
  \(\kappa=60^{1/3}\), \(J=4b\), \(c=6b=60^{1/3}\), supply slack.

The line values interpolate: \(r=3\) is Branch II; \(r\ge4\) is Branch
I, with \(\delta=1/r\).

### 4.4 Binding constraints

| \(r\) | sublattice \(\delta=0\) | line \(\delta=1/r\) | dense \(\delta=1\) |
|---:|---|---|---|
| 3 | supply tight; height | supply tight; height+line | supply tight; height+enumeration |
| 4 | supply slack; height/cost | supply slack; height/cost | supply tight; height+enumeration |
| 5 | supply slack; height/cost | supply slack; height/cost | supply tight (equality); height+enumeration |
| 6 | supply slack; height/cost | supply slack; height/cost | supply slack; height+enumeration/cost |

The box guard \(g=1\) is active in every row.  The height guard
\(H=0\) is active.  The binding obstruction is the coefficient height
\(M^{r-1}\): the sublattice floor grows like \((6(r-1))^{1/3}\), and
the enumeration adds the further factors in (4.8)–(4.9).  The
linear-algebra row \(2b\) is below \(c\) in every entry.

### 4.5 No \(r>3\) beats \(r=3\)

For the sublattice model,
\[
c_r=(6(r-1))^{1/3}\qquad(r\ge3,\ H=0),
\tag{4.10}
\]
which is strictly increasing: \(2.289,2.621,2.884,3.107\) for
\(r=3,4,5,6\).  For the dense \(S^r\) model the values
\(3.053,3.333,3.634,3.915\) are also strictly increasing.  For the line
model the same holds.  Therefore \(r=3\) is the unique best dimension
among \(3,4,5,6\); no \(r>3\) beats it.  The mechanism is (1.3): adding
a coordinate adds one power of \(M\) to both the rational value and the
algebraic coefficient, and \(M\gg B\), so the height loss dominates the
\(B\)-supply gain from the extra dimension.

---

## 5. The memo's \(6^{1/3}\): confirmed and refuted

### 5.1 The A1 accounting

The dimension memo's A1 fixes the coefficient exponent at \(1\):
\[
|G|\asymp M^{1+o(1)},\qquad
|F|\asymp M^{1+2H}B^{dg}.
\tag{5.1}
\]
Then \(J=\kappa g/3+2(1+H)/(3\kappa b)\), and Proposition 3 gives
\[
c\ge\bigl(6(1+H)\bigr)^{1/3}
\tag{5.2}
\]
for every \(r\ge3\) at \(g=1\).  With \(H=0\) this is
\(6^{1/3}=1.817121\).  The memo's saturation claim is **confirmed**
for this abstract accounting.

The ternary object (1.7) realizes (5.1) as an algebraic form, and it
does give \(6^{1/3}\) with the sublattice sieve.  But it is not a field
norm: no prime ideals, no child labels, no square step.  It is an
accounting object, not a terminal NFS relation.

### 5.2 The genuine forms

For the genuine power-basis/mark form, Lemma 1 replaces (5.1) by
\[
|G_k|\asymp M^kB^g,\qquad
|N|\asymp M^{k(1+2H)}B^{dg},
\qquad k=r-1 .
\tag{5.3}
\]
Then \(J_k=\kappa g/3+2k(1+H)/(3\kappa b)\), and the guarded floor is
\[
c\ge\bigl(6k(1+H)\bigr)^{1/3}
=\bigl(6(r-1)(1+H)\bigr)^{1/3}
\tag{5.4}
\]
for \(k\ge2\).  At \(H=0\) this is \(12^{1/3},18^{1/3},24^{1/3},30^{1/3}\)
for \(r=3,4,5,6\).  The memo's \(6^{1/3}\) is the \(k=1\) value; the
exponent \(k=1\) is the binary height exponent, realized by the binary
\(r=2\) form or by the non-norm ternary accounting object, not by a
genuine \(r\ge3\) mark.  The memo's saturation is therefore **refuted**
for genuine forms: the floor is strictly increasing in \(r\), and even
\(r=3\) is above the 2D \(1.922999\).

### 5.3 What the exact count and the guard add

The exact count and the \(g\ge1\) guard do not change the leading
constant (5.4); the correction from \(6^{1/3}\) to the table is the
height exponent \(k=r-1\).  The count and the guard only:

* fix the boundary: at \(g=1\) the aligned box has \(N=\ell^{r-1}\)
  exactly; for a general box the constants are infima as \(g\downarrow1\);
* supply the area guard \(k b\ge J_k\), which is tight for \(r=3\)
  (and for the dense sieve at \(r=3,4,5\)) and slack for larger \(r\);
* add the enumeration terms of (4.8)–(4.9): in Branch I the factor is
  \((1+\delta)^{1/3}\), which is \(1\) for the sublattice,
  \((1+1/r)^{1/3}\) for the line, and \(2^{1/3}\) for the dense \(S^r\)
  enumeration; in Branch II the factor at fixed \(k\) is
  \((k+1+\delta)/(k+1)\).

The \(O(S^{r-1})\) term is the boundary of the count.  At \(g=1\) it is
the same order as the main term for a general box; the aligned box is
exact.  For the dense \(S^r\) enumeration it is lower order than
\(S^r\).  It is not a leading cost in any model.

---

## 6. Height, pairs, and the \(2b\) linear-algebra row

The height scaling is
\[
c_r^*(H)=c_r^*(0)(1+H)^{1/3}.
\tag{6.1}
\]
For example, at \(H=1\), \(m=1\), the sublattice values from (5.4)
are
\(r=3:24^{1/3}=2.884499\),
\(r=4:36^{1/3}=3.301927\),
\(r=5:48^{1/3}=3.634241\),
\(r=6:60^{1/3}=3.914868\).

For \(m\) pairs sharing the box and all required smooth, the loss is
\(mJ_k\) and the constants scale by \(m^{2/3}\), as in the dimension
memo: \(c_r^*(m)=m^{2/3}c_r^*(1)\).  Separate boxes take the maximum
and cannot lower it; OR semantics gives no leading change.

**Separate rational/algebraic cutoffs.**  If the two tests use
\(B_r=e^{b_r\Lambda}\) and \(B_a=e^{b_a\Lambda}\), and
\(b=\max(b_r,b_a)\) is the factor-base/box exponent, the loss is a sum
\(A/b_r+B/b_a\) with \(A,B>0\), decreasing in each cutoff.  For fixed
\(b\) it is minimized by taking both cutoffs equal to \(b\).  Splitting
the cutoff therefore does not lower the leading constant; the single
\(b\) in (1.5) is WLOG.

The sparse linear-algebra row is
\[
\mathrm{LA}=B^{2+o(1)}=e^{2b\Lambda+o(\Lambda)}.
\tag{6.2}
\]
At the sublattice optimum \(2b<c\) in every row:
\(r=3:2b=1.526<c=2.289\);
\(r=4:2b=1.747<c=2.621\);
\(r=5:2b=1.923<c=2.884\);
\(r=6:2b=2.071<c=3.107\).
The dense rows also have \(2b<c\).  The linear algebra is slack; the
binding rows are supply, height and (for the line/dense sieves)
enumeration.

---

## 7. Status ledger

| Step | Status | Where |
|---|---|---|
| exact count \(S^r/\ell+O(S^{r-1})\) | **[elementary]** | Lemma 2 |
| \(g=1\) aligned exact; \(g>1\) general | **[elementary]** | §2.2 |
| power-basis growth (1.3), upper bound | **[elementary]** | `terminal-3d-form.md`, Lemma 1 |
| power-basis growth (1.3), lower bound | **[heuristic]** | `terminal-3d-form.md`, Lemma 1 |
| loss \(J_k=\kappa g/3+2k(1+H)/(3\kappa b)\) | **[heuristic]** | (1.5) |
| sublattice sieve \(\delta=0\) | **[algorithmic]** | §3.1 |
| line sieve \(\delta=1/r\) | **[algorithmic]** | §3.2 |
| dense \(S^r\) sieve \(\delta=1\) | **[algorithmic]** | §3.3 |
| area guard \((rg-1)b\ge J_k\) | **[accounting]** + **[heuristic]** | §2.4 |
| box guard \(g=1\) | **[elementary]** | §4 |
| constants (4.8)–(4.9) | **[elementary]** given the model | §4 |
| \(6^{1/3}\) for the A1/non-norm object | **[accounting/structural]** | §5.1 |
| genuine \(6^{1/3}\) refutation | **[elementary/structural]** | §5.2 |
| existence of a genuine A1 form for \(r\ge3\) | **open** | §5.2 |

The constants are conditional on the power-basis growth (1.3) and the
Dickman heuristic.  They are not lower bounds for factoring.

---

## 8. Reproduction

The following Python script checks the master formula (4.8)–(4.9), the
table of §4.3, the branch conditions, the equality points and the
linear-algebra slack.

```python
import math

def floor_c(k, delta, H=0.0):
    # k = r-1, delta in {0, 1/r, 1}
    if k >= 2*(1+delta) - 1e-15:          # Branch I: supply slack/equality
        return (6*k*(1+H)*(1+delta))**(1/3), "I"
    else:                                  # Branch II: supply tight
        return ((k+1+delta)**3 * 8*(1+H)/(9*k))**(1/3), "II"

print("r  k   sublattice   line        dense")
for r in (3,4,5,6):
    k = r-1
    cs,_ = floor_c(k, 0)
    cl,_ = floor_c(k, 1/r)
    cd,_ = floor_c(k, 1)
    print(r, k, f"{cs:.9f}", f"{cl:.9f}", f"{cd:.9f}")

# exact values
assert abs(floor_c(2,0)[0] - 12**(1/3)) < 1e-12
assert abs(floor_c(3,0)[0] - 18**(1/3)) < 1e-12
assert abs(floor_c(4,0)[0] - 24**(1/3)) < 1e-12
assert abs(floor_c(5,0)[0] - 30**(1/3)) < 1e-12
assert abs(floor_c(2,1/3)[0] - (4000/243)**(1/3)) < 1e-12
assert abs(floor_c(2,1)[0] - (256/9)**(1/3)) < 1e-12
assert abs(floor_c(3,1)[0] - 10/3) < 1e-12

# equality points and LA slack, sublattice
for k in (2,3,4,5):
    H=0.0
    A=(2/3)*math.sqrt(2*k*(1+H))
    if k >= 2:  # sublattice delta=0; equality at k=2
        b=(A/2)**(2/3)
        J=2*b
    c=(6*k)**(1/3)
    assert abs(b + J - c) < 1e-12
    assert 2*b < c
    print("k",k,"b",b,"J",J,"c",c,"LA",2*b)

# dense r=3,4 equality points
for k in (2,3):
    H=0.0; delta=1.0
    A=(2/3)*math.sqrt(2*k*(1+H))
    b=(A/k)**(2/3)
    J=k*b
    c=(k+1+delta)*b
    assert abs(c - ((k+1+delta)**3*8/(9*k))**(1/3)) < 1e-12
    assert abs(k*b-J) < 1e-12
    print("dense k",k,"b",b,"J",J,"c",c,"LA",2*b)
```

The script prints the table of §4.3 and verifies the exact radical
forms, the equality conditions \(J_k=kb\) in Branch II, and
\(2b<c\) for the linear-algebra row.  No repository file other than
this note was modified.

---

### Files

* `research/terminal-dimension-barrier.md` — the \(r\)-dimensional
  accounting, Lemma 2, Propositions 1 and 3, and the \(6^{1/3}\)
  saturation under A1.
* `research/terminal-3d-form.md` — the explicit power-basis form, the
  \(M^{r-1}\) coefficient growth, and the non-norm ternary object.
* `research/terminal-3d-cost.md` — the \(r=3\) enumeration models:
  sublattice \(12^{1/3}\), line \((4000/243)^{1/3}\), dense
  \((256/9)^{1/3}\).
* `research/terminal-4d-5d.md` — the \(r=4,5\) continuation and the
  guarded \((6(r-1))^{1/3}\) floors.
* `paper-t3-310.tex` (read-only) — the 2D terminal row and the
  coefficient-height bound.

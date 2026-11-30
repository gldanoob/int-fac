# The $r=3$ terminal lattice sieve: enumeration cost and the $M^{r-1}$ height barrier

This note prices the $r=3$ terminal box of
`research/terminal-dimension-barrier.md` as a concrete lattice sieve, and
reconciles it with the explicit form of
`research/terminal-3d-form.md`. The dimension memo proves an accounting
floor

$$
c\ge 6^{1/3}=1.8171205928\ldots
\qquad (r\ge3,\ g\ge1,\ \text{one pair},\ H=0)
$$

under A1–A6. The question here is whether the enumeration of the
three-dimensional box, the smoothness tests, the linear algebra and the
terminal recursion preserve that constant, or whether their costs erase the
gain over the two-dimensional $(64/9)^{1/3}=1.922999\ldots$.

**Short answer.** The concurrent memo shows that the *genuine* three-term
field norm does **not** satisfy A1's coefficient half: for the power basis
$\alpha=a-b\theta-c\theta^2$ the sizes are

$$
|G|\asymp M^2B^g,\qquad
|F|\asymp M^{2(1+2H)}B^{d_fg},
\tag{0.1}
$$

so the guarded $r=3$ constant is

$$
12^{1/3}=2.2894284851\ldots,
\tag{0.2}
$$

already above the 2D $1.922999$. The enumeration cost does not create this
barrier and does not remove it:

* with a **sublattice sieve** the constant is $12^{1/3}=2.289428$;
* with the standard **line sieve** it is $(4000/243)^{1/3}=2.543809$;
* with a **dense ambient sieve** it is $(256/9)^{1/3}=3.053$.

The dimension memo's $6^{1/3}=1.817121$ is the constant of a *ternary
accounting object* $F=F_0+2GR$ that satisfies A1 but is not a field norm.
It has no prime ideals, no child labels and no square certification, so it
is not a terminal NFS relation source. For that object the enumeration
analysis does give $1.817121$ (sublattice), $2.019023$ (line) and
$2.422827$ (dense); but the object itself is not realizable.

**Verdict.** $1.817$ does not survive as a genuine $r=3$ terminal lattice
sieve. The corrected constant is $12^{1/3}=2.289428$ with the best
enumeration, $2.543809$ with the line sieve, and $3.053$ with the dense
sieve. The binding row is the coefficient/rational height (the $M^{r-1}$
factor), not the enumeration; the enumeration only makes the constant
larger. The 2D barrier $1.923$ is not beaten.

---

## 0. Conventions and labels

Write

$$
n=\log N,\qquad D=\frac{n}{\log n},\qquad
\Lambda=n^{1/3}(\log n)^{2/3}=D^{1/3}\log D,
$$

so a quantity $e^{x\Lambda}$ has coefficient $x$. Let

$$
\log B=b\Lambda,\qquad d_f=\kappa D^{1/3},\qquad
\log M=\kappa^{-1}D^{1/3}\Lambda .
$$

The terminal step has a request prime $\ell\sim B^{1+o(1)}$, a child cutoff
$B$, and a box of side $S=B^g$ in each coordinate. The dimension memo's
coefficient exponent is written $H$; it is kept here. The paper's 2D form
has $H=0$ and coefficient factor $M^{1+2H}$.

A step is labelled

* **[source]** — from `paper-t3-310.tex`, the dimension memo or the form
  memo;
* **[elementary]** — proved here or in the cited note;
* **[algorithmic]** — an operation-count bound for a specified enumeration
  procedure;
* **[accounting]** — a cost-model axiom;
* **[heuristic]** — a probabilistic, uniformity or number-theoretic
  assertion not proved here;
* **[structural]** — a qualitative obstruction, not a numeric theorem.

The labels are separated in the ledger of §7.

---

## 1. The genuine 3D form and the $M^{r-1}$ barrier

### 1.1 The form

The natural terminal form is the power-basis norm of a quadratic element.
With $\alpha=a-b\theta-c\theta^2$,

$$
G(a,b,c)=a-bm-cm^2,\qquad
F(a,b,c)=\operatorname{Res}_T\bigl(f(T),\,a-bT-cT^2\bigr)
=f_d^2\prod_{i=1}^{d_f}\bigl(a-b\theta_i-c\theta_i^2\bigr),
\tag{1.1}
$$

where $f(T)=f_d\prod(T-\theta_i)$ and $\theta\mapsto m$ is the prescribed
root modulo $N$. This is the object of `terminal-3d-form.md`, §2.

The form memo establishes the following.

> **Lemma 1 (power-basis coefficient growth; [elementary] upper bound,
> [heuristic] lower bound; `terminal-3d-form.md`, Lemma 1).**
> Let $\alpha=\sum_{i=0}^{k}a_i\theta^i$ with $|a_i|\le V=B^g$, and let
> $F_k=\operatorname{Res}_T(f(T),\sum a_iT^i)$. Assume the field polynomial
> has coefficient height $M^{1+2H}$ and $m\asymp M$. Then, for a typical
> point with $a_k\ne0$,
> $$
> |G|\asymp M^kV,\qquad
> |F_k|\asymp M^{k(1+2H)}V^{d_f}.
> \tag{1.2}
> $$
> In particular the box dimension is $r=k+1$, the $B$-exponent of $F_k$ is
> $d_fg$, and the coefficient exponent is $k=r-1$, not $1$.

For $k=1$ this is the paper's 2D form: $|G|\asymp MV$,
$|F|\asymp M^{1+2H}V^{d_f}$. For $k=2$, the genuine 3D case,

$$
|G|\asymp M^2B^g,\qquad
|F|\asymp M^{2(1+2H)}B^{d_fg}.
\tag{1.3}
$$

The failure of A1 is entirely in the coefficient and the rational value:
the $B$-width exponent is still $d_fg$, but each extra power of $\theta$
multiplies the rational value by $M$ and the algebraic coefficient by
$M^{1+2H}$. Since $\log V=O(\Lambda)$ while
$\log M\sim\kappa^{-1}D^{1/3}\Lambda$ with $D^{1/3}\to\infty$, the extra
$M$ cannot be absorbed by shrinking the box.

### 1.2 The loss

Use $u_G=\log|G|/\log B$ and $u_F=\log(|F|/\ell)/\log B$. From (1.3),

$$
u_G=\frac{2D^{1/3}}{\kappa b}+g+o(1),
\qquad
u_F=\frac{2(1+2H)D^{1/3}}{\kappa b}+d_fg+o(1).
\tag{1.4}
$$

Both are $\Theta(D^{1/3})$. Since $-\log\rho(u)\sim u\log u$ and
$\log u\sim\frac13\log D$, the losses add:

$$
J=\frac{\kappa g}{3}
+\frac{2(2+2H)}{3\kappa b}.
\tag{1.5}
$$

The $g$ term in $u_G$ is lower order and is absorbed in the $o(1)$.
**[heuristic]** (Dickman with uniformity; same status as the paper and the
dimension memo).

This is (0.2) of the dimension memo with the coefficient term multiplied by
$k=2$. In the dimension memo's parameterization
$J=\kappa g/3+2(1+h)/(3\kappa b)$, the genuine 3D form has $h=1$ at $H=0$.
The $h=0$ case is the non-norm accounting object of §6, not a field norm.

### 1.3 What the $M^{r-1}$ factor does

At $H=0$, (1.5) is

$$
J=\frac{\kappa g}{3}+\frac{4}{3\kappa b}.
\tag{1.6}
$$

Compare the 2D form, $J=\kappa g/3+2/(3\kappa b)$. The extra $M^2$ doubles
the coefficient term. This is the whole obstruction: the box gains a factor
$B$ in supply from the extra dimension, but the two values grow by $M^2$,
and $M\gg B$. The gain is swamped.

The dimension memo's threshold criterion $\beta\ge(r/2)d_f$ is not the right
invariant here. The genuine field norm has $\beta=d_f$, below the threshold
for $r>2$, yet the barrier does not fall, because the coefficient exponent
$k=r-1$ raises $J$. The note's free-width formula (2.1) with $\rho=1$
assumed the coefficient exponent stayed at $1$; that is exactly what fails.

---

## 2. The lattice and the box

### 2.1 The lattice

The descent congruence is

$$
G(a,b,c)=a-bm-cm^2\equiv0\pmod\ell .
\tag{2.1}
$$

The coefficient of $a$ is $1$, so the vector $(1,-m,-m^2)$ is nonzero modulo
every prime $\ell$. Hence

$$
L_\ell=\{(a,b,c)\in\mathbb Z^3:\ a-bm-cm^2\equiv0\pmod\ell\}
\tag{2.2}
$$

is a rank-three lattice of determinant $\ell$. The box is
$[-S,S]^3$ with $S=B^g$.

> **Lemma 2 (count; [elementary]; Lemma 2 of the dimension memo).** For
> $\ell$ prime and $S\ge1$,
> $$
> N:=|L_\ell\cap[-S,S]^3|=\frac{S^3}{\ell}+O(S^2).
> \tag{2.3}
> $$
> *Proof.* After permuting $(a,b,c)$ assume the coefficient of $c$ in the
> congruence is nonzero modulo $\ell$. For each $(a,b)$ there is then exactly
> one residue of $c\bmod\ell$; the interval $[-S,S]$ contains $S/\ell+O(1)$
> integers of that residue. Sum over the $O(S^2)$ pairs. $\square$

The main term dominates the error exactly when $S\gg\ell$, i.e. $g>1$. At
$g=1$ the two terms are both $\asymp S^2$: the count is known only up to a
constant. This is the box guard. For a guaranteed positive fraction one
takes

$$
g=1+\varepsilon,\qquad \varepsilon=\frac{\log C}{\log B}=o(1),
\tag{2.4}
$$

so that $S/\ell=C$ and $N=(1-o(1))S^3/\ell$. The constants below are
therefore infima as $\varepsilon\to0$, not values attained at $g=1$.

### 2.2 What is a candidate

The ambient box has $S^3$ cells, but only the $N=S^3/\ell+O(S^2)$ lattice
points are candidates. On $L_\ell$ the algebraic form is divisible by
$\ell$, so the smoothness target is $F/\ell$, of size
$M^{2(1+2H)}B^{d_fg}/\ell$. Off $L_\ell$ the value is $F$, of size
$M^{2(1+2H)}B^{d_fg}$, and the point does not give a relation for $\ell$.
Testing all $S^3$ cells therefore wastes a factor $\ell$ and tests the
wrong value. The model below tests only the $N$ lattice points.

### 2.3 Genuine three-dimensionality

The map $(a,b,c)\mapsto(a-bm-cm^2,\ a-b\theta-c\theta^2)$ is injective:
$1,\theta,\theta^2$ are linearly independent over $\mathbb Q$ for
$d_f\ge3$. If the algebraic form depended on only two coordinates, the
third coordinate would parametrise a fibre on which $(G,F)$ is constant,
and a fibre of length $\asymp S$ would contribute one smoothness event, not
$S$. The effective candidate count would then be $S^2/\ell$, not
$S^3/\ell$. The power-basis form is genuinely three-dimensional, so the
supply gain is real; it is the height growth of §1 that costs more than the
gain. **[elementary]**

---

## 3. Enumeration and sieve cost

Let

$$
L=\frac{S}{\ell^{1/3}}
\tag{3.1}
$$

be the side of the coefficient box: a reduced basis of $L_\ell$ has vectors
$\asymp\ell^{1/3}$, and the box of side $S$ becomes a parallelepiped of side
$\asymp L$ in coefficient space. Then $N\asymp L^3=S^3/\ell$.

For each rational prime $p\le B$ and each prime ideal $\mathfrak q\mid p$,
the condition $x\in\mathfrak q$ is a linear congruence
$\psi_{\mathfrak q}(x)\equiv0\pmod p$. The set

$$
\Lambda_{\mathfrak q}=L_\ell\cap\{\psi_{\mathfrak q}\equiv0\pmod p\}
\tag{3.2}
$$

is a two-dimensional sublattice of determinant $\ell p$. There are at most
$d_f$ prime ideals above $p$.

### 3.1 Sublattice sieve

Compute a basis of $\Lambda_{\mathfrak q}$ by linear algebra modulo $p$
(cost $B^{o(1)}$), and enumerate its points in the coefficient
parallelepiped. The number of points is $N/p$, and the boundary term is
$O(\sqrt{N/p}\,B^{o(1)})$. Summed over $p\le B$ and over the
$\le d_f$ prime ideals,

$$
C_{\rm sub}
= N\sum_{p\le B}\sum_{\mathfrak q\mid p}\frac1p
  +O\!\left(\sqrt{NB}\,B^{o(1)}\right)
= N\,B^{o(1)}.
\tag{3.3}
$$

The sum over prime ideals is at most $d_f\sum_{p\le B}1/p$, and at least
$\sum_{p\le B}1/p$; in either case it is $(\log\log B)^{1+o(1)}=B^{o(1)}$.
For $N\ge B$ the boundary term is $o(N)$; at $g=1$, $N\asymp B^2$, so it is
$O(B^{3/2+o(1)})=o(B^2)$. Since $d_f=D^{1/3}=e^{o(\Lambda)}$, this is
$C_{\rm sub}=N B^{o(1)}$. The root/ideal setup costs $B^{1+o(1)}$ per box;
at $g=1$ this is $o(N)=o(B^2)$, and at $g>1$ it is even smaller.
**[algorithmic]**

### 3.2 Line sieve

Fix two coefficient coordinates; the congruence determines the third modulo
$p$. There are $L^2$ lines, and each contains $L/p+O(1)$ marked points.
Thus

$$
C_{\rm line}
=\pi(B)L^2+N\log\log B+o(N)
\tag{3.4}
$$

with $\pi(B)\sim B/\log B$. At $g=1$, $L^2=B^{4/3}$ and

$$
\pi(B)L^2=\frac{B^{7/3}}{\log B}
=N\,B^{1/3+o(1)}.
\tag{3.5}
$$

So the line sieve pays a factor $B^{1/3}$ over the point count. This is the
boundary term of the three-dimensional box: the number of lines is larger
than the number of points per prime by $B^{1/3}$. At $g=1+\varepsilon$ the
ratio is $B^{1/3-\varepsilon}$, so the quoted exponent $1/3$ is the infimum
as $\varepsilon\to0$. **[algorithmic]**

### 3.3 Dense ambient sieve

Sieve all $S^3$ cells of the ambient cube. Then

$$
C_{\rm dense}=S^3B^{o(1)}=N\ell B^{o(1)}=N\,B^{1+o(1)}.
\tag{3.6}
$$

This is the naive three-dimensional sieve; it is a factor $\ell\sim B$ worse
than the point count. **[algorithmic]**

### 3.4 Smoothness test

After the sieve, the cofactor of each candidate is tested by a remaining-log
threshold and, on the good side, by a bounded factorisation. The cost is
$B^{o(1)}$ per candidate, hence $N B^{o(1)}$ per box, which is dominated by
the sieve in all three models. **[algorithmic / heuristic]** (the
false-positive control is the usual sieve heuristic).

### 3.5 The enumeration exponent

Write the per-box cost as

$$
C_{\rm box}=N\,B^{\delta+o(1)},
\qquad
\delta=\begin{cases}
0,&\text{sublattice},\\
1/3,&\text{line},\\
1,&\text{dense}.
\end{cases}
\tag{3.7}
$$

In $\Lambda$ units the overhead is $b\delta$.

---

## 4. Relations, linear algebra, descent

### 4.1 Supply per box

Each lattice point is jointly smooth with probability
$e^{-J\Lambda+o(\Lambda)}$ by §1, independently enough that the expected
number of usable relations in the box is

$$
N\,e^{-J\Lambda}
=\exp\bigl(((3g-1)b-J+o(1))\Lambda\bigr).
\tag{4.1}
$$

One relation is needed per box (the box is attached to one request prime
$\ell$). Hence

$$
(3g-1)b\ge J.
\tag{4.2}
$$

At $g=1+\varepsilon$ this is $(2+3\varepsilon)b\ge J$. A demand of $B^\epsilon$
relations per box replaces the left side by $(3g-1-\epsilon)b$; the
dimension memo's remark applies. In the terminal step the number of requests
is $B^{1+o(1)}$ and one relation per request suffices for the matrix, so
$\epsilon=o(1)$ and the leading constant is unaffected. **[accounting] +
[heuristic]** (independence, A3 of the dimension memo).

### 4.2 Cost per relation and per stage

The expected number of boxes to a relation is
$e^{J\Lambda}/N=e^{(J-(3g-1)b)\Lambda}$. Multiplying by $C_{\rm box}$,

$$
\text{work per relation}
=e^{(J+b\delta)\Lambda+o(\Lambda)}.
\tag{4.3}
$$

The terminal stage needs $B^{1+o(1)}$ relations, one per request prime.
Thus

$$
\text{relation collection}
=e^{(b+J+b\delta)\Lambda+o(\Lambda)}.
\tag{4.4}
$$

**[accounting]** for the $B^{1+o(1)}$ requests; **[algorithmic]** for
(4.3).

### 4.3 Linear algebra

The factor base has $\pi(B)\sim B/\log B$ rational primes and at most
$d_f\pi(B)=B^{1+o(1)}$ algebraic prime ideals, so the matrix has
$B^{1+o(1)}$ columns. Each relation has $O(\log\log(\text{value}))=O(\log
\Lambda)=B^{o(1)}$ prime factors, so the matrix is sparse with
$B^{1+o(1)}$ nonzeros. Wiedemann's algorithm costs $B^{1+o(1)}$ sparse
matrix-vector products, hence

$$
\text{LA}=B^{2+o(1)}=e^{2b\Lambda+o(\Lambda)}.
\tag{4.5}
$$

Dense Gaussian elimination would charge $B^{3+o(1)}=e^{3b\Lambda+o(\Lambda)}$;
this is a valid upper bound but is not the sparse cost. **[algorithmic]**

### 4.4 Descent and terminal recursion

The terminal step is the last level of the descent. Its children are primes
of norm at most $B$, i.e. factor-base elements; they are not descended
further. The parent level produces $B^{1+o(1)}$ request primes, and each
request is one box. The total is (4.4), with no geometric series: the
child cutoff is $B$, and the level above is charged to its own row of the
ledger. If one sums the $O(\log n/\log\log n)$ levels instead of taking a
maximum, each level is at most $e^{c\Lambda}$ and the sum is
$e^{c\Lambda+O(\log\log n)}=e^{c\Lambda+o(\Lambda)}$, so the constant is
unchanged. **[accounting]**

### 4.5 The total

Combining (4.4) and (4.5),

$$
c=\max\bigl(b+J+b\delta,\;2b\bigr),
\qquad
(3g-1)b\ge J,\quad g=1+\varepsilon.
\tag{4.6}
$$

The first entry is relation collection; the second is linear algebra.

---

## 5. Optimization for the genuine form

### 5.1 The smoothness trade-off

For fixed $b$, (1.6) is minimised over $\kappa$ at $\kappa=2/\sqrt b$, where

$$
J_{\min}(b)=\frac{4}{3\sqrt b}.
\tag{5.1}
$$

At the optimum of the $r=3$ problem the supply (4.2) is tight, $J=2b$.
This is exact for $\delta=0$ and is forced for $\delta>0$: the unconstrained
minimiser would have $J=(8/3)b$ (line) or $J=4b$ (dense), both violating
$J\le2b$. Setting $J_{\min}(b)=2b$ gives

$$
b_0=\left(\frac49\right)^{1/3}=0.763142828\ldots,
\qquad
\kappa_0=3b_0=12^{1/3}=2.289428485\ldots,
\qquad
J_0=2b_0.
\tag{5.2}
$$

Then (4.6) evaluates to

$$
c=\begin{cases}
3b_0=12^{1/3}=2.289428485\ldots,&\delta=0,\\[2pt]
\tfrac{10}{3}b_0=\left(\dfrac{4000}{243}\right)^{1/3}=2.543809428\ldots,&\delta=1/3,\\[6pt]
4b_0=\left(\dfrac{256}{9}\right)^{1/3}=3.053\ldots,&\delta=1.
\end{cases}
\tag{5.3}
$$

**[elementary]** given (4.6) and (5.1).

### 5.2 The exact parameters with the sublattice sieve

At $H=0$, $\delta=0$:

$$
b=b_0=\left(\frac49\right)^{1/3}=0.7631428284\ldots,\qquad
\kappa=12^{1/3}=2.2894284851\ldots,
$$
$$
g=1+o(1),\qquad
J=u=\frac{2\cdot12^{1/3}}{3}=1.5262856567\ldots,\qquad
c=12^{1/3}=2.2894284851\ldots.
\tag{5.4}
$$

The box contains $N=S^3/\ell\asymp B^2=e^{J\Lambda}$ lattice points and
contains one relation on average. The linear algebra exponent is
$2b=1.5262856567<c$, so it is slack. The binding rows are relation
collection and supply, both tight:

$$
(3g-1)b=2b=J,\qquad c=b+J=3b.
$$

The coefficient/rational height is what sets $J$. At $\kappa=3b$ and
$H=0$, (1.6) is

$$
J=\frac{\kappa}{3}+\frac{4}{3\kappa b}
=b+\frac{4}{9b^2}=b+b=2b,
$$

because $b^3=4/9$. The two terms $\kappa/3$ and $4/(3\kappa b)$ are equal.
The $4/(3\kappa b)$ term contains both the rational $M^2$ contribution
$2/(3\kappa b)$ and the algebraic $M^{2(1+2H)}$ contribution
$2(1+2H)/(3\kappa b)$; at $H=0$ they add to $4/(3\kappa b)$.

### 5.3 The line sieve

At $H=0$, $\delta=1/3$:

$$
b=b_0=0.7631428284\ldots,\qquad
\kappa=12^{1/3}=2.2894284851\ldots,\qquad
J=1.5262856567\ldots,
$$
$$
c=\frac{10}{3}b_0
=\left(\frac{4000}{243}\right)^{1/3}=2.543809428\ldots.
\tag{5.5}
$$

The supply is still tight, $J=2b$, but the per-relation work is
$J+b/3=1.7807\ldots$, and the enumeration row binds on top of the height
row. The linear algebra $2b=1.5263$ is far below.

### 5.4 The dense ambient sieve

At $H=0$, $\delta=1$:

$$
c=4b_0=\left(\frac{256}{9}\right)^{1/3}=3.053\ldots.
\tag{5.6}
$$

### 5.5 Table

All entries use one pair, $g=1+o(1)$, and the genuine power-basis form
(1.1).

| form | sieve | $c$ | $b$ | $\kappa$ | $J=u$ | LA $2b$ | binding row |
|---|---|---:|---:|---:|---:|---:|---|
| $k=2$ power basis | sublattice | **2.289428** | 0.763143 | 2.289428 | 1.526286 | 1.526286 | coefficient/rational height |
| $k=2$ power basis | line | 2.543809 | 0.763143 | 2.289428 | 1.526286 | 1.526286 | height + enumeration |
| $k=2$ power basis | dense | 3.053 | 0.763143 | 2.289428 | 1.526286 | 1.526286 | height + enumeration |
| rank-3 binary lift | — | 2.080084 | — | — | — | — | effective width $g_s=3g/2$ |

The last row is the injective rank-3 lift of a binary form, which
`terminal-3d-form.md`, §4, reduces to an effective width $g_s=3g/2$ and
therefore $c(1.5)=9^{1/3}=2.080084$. It is still above $1.922999$. For
comparison, the 2D barrier is $(64/9)^{1/3}=1.922999$.

---

## 6. The non-norm ternary accounting object

### 6.1 Where $1.817$ lives

The dimension memo's $6^{1/3}$ is the constant of the ternary form

$$
F=F_0+2GR,\qquad G(X,Y,Z)=qX-rY-sZ,
\tag{6.1}
$$

with $F_0(r,s,q)=N$ and $\|F_0\|_\infty=O(M)$, and $R$ a Gaussian
degree-$(d_f-1)$ form of height $M^{2H}$. Then $F(r,s,q)=N$, and the sizes
are

$$
|G|\asymp MB^g=M^{1+o(1)},\qquad
|F|\asymp M^{1+2H}B^{d_fg}.
\tag{6.2}
$$

This satisfies A1 exactly, and the dimension memo's calculation applies
verbatim: $J=\kappa g/3+2(1+H)/(3\kappa b)$, guarded $c=6^{1/3}$.

### 6.2 It is not a relation source

`terminal-3d-form.md`, §3.3, shows that this $F$ is not, for $d_f>3$, the
norm form of a degree-$d_f$ field extension. A ternary form corresponds to a
quadratic element, which is the $k=2$ case of §1 with coefficient height
$M^2$, not $M$. The object has no number field, no prime ideals, no child
labels and no square certification; the relation identity has no algebraic
cofactor that can be certified. It is an accounting object, not a terminal
NFS relation. **[structural/accounting]**

### 6.3 Enumeration constants for the object

If one nevertheless prices the object, the enumeration analysis of §3
applies with $J=\kappa g/3+2/(3\kappa b)$ (i.e. the dimension memo's
$h=0$). The optimization is exactly §5 with $4/(3\kappa b)$ replaced by
$2/(3\kappa b)$:

$$
b_0=\left(\frac29\right)^{1/3}=0.6057068643\ldots,\qquad
\kappa_0=6^{1/3}=1.8171205928\ldots,
$$
$$
J_0=2b_0=1.2114137286\ldots,
\qquad
c=3b_0=6^{1/3}=1.8171205928\ldots
\tag{6.3}
$$

with the sublattice sieve. The line sieve gives
$(10/9)6^{1/3}=2.0190228809$, and the dense sieve gives
$(128/9)^{1/3}=2.4228274571$. The linear algebra is $2b_0=1.211414$, below
$c$.

These are the exact $1.817$ parameters, but they are conditional on the
non-norm object. They are not a terminal lattice sieve for a genuine field
norm.

### 6.4 Comparison table

| object | sieve | $c$ | status |
|---|---|---:|---|
| genuine $k=2$ norm | sublattice | 2.289428 | real relation source |
| genuine $k=2$ norm | line | 2.543809 | real relation source |
| genuine $k=2$ norm | dense | 3.053 | real relation source |
| rank-3 binary lift | — | 2.080084 | real, but effective width 1.5 |
| ternary $F_0+2GR$ | sublattice | 1.817121 | accounting object, not a norm |
| ternary $F_0+2GR$ | line | 2.019023 | accounting object |
| ternary $F_0+2GR$ | dense | 2.422827 | accounting object |

The smallest genuine value is $2.080084$ (the rank-3 binary lift), and the
smallest genuine *field-norm* value is $2.289428$. Both exceed the 2D
$1.922999$.

---

## 7. Proved versus heuristic

| Step | Status | Where |
|---|---|---|
| power-basis growth (1.2), upper bound | **[elementary]** | `terminal-3d-form.md`, Lemma 1 |
| power-basis growth (1.2), lower bound | **[heuristic]** | `terminal-3d-form.md`, Lemma 1 |
| genuine sizes (1.3) | **[elementary/heuristic]** | §1.1 |
| count $S^3/\ell+O(S^2)$ | **[elementary]** | Lemma 2 |
| guard $g=1+o(1)$ and the infimum | **[elementary]** | §2.1 |
| genuine 3D injectivity | **[elementary]** | §2.3 |
| $J$ decomposition (1.5) | **[heuristic]** (Dickman, linearisation) | §1.2 |
| sublattice-sieve cost $N B^{o(1)}$ | **[algorithmic]** | §3.1 |
| line-sieve cost $N B^{1/3+o(1)}$ | **[algorithmic]** | §3.2 |
| dense-sieve cost $N B^{1+o(1)}$ | **[algorithmic]** | §3.3 |
| supply $(3g-1)b\ge J$ | **[accounting]** + **[heuristic]** | §4.1 |
| work per relation $J+b\delta$ | **[accounting]** + **[algorithmic]** | §4.2 |
| LA $2b$ | **[algorithmic]** | §4.3 |
| $B^{1+o(1)}$ terminal requests | **[accounting]** | §4.4 |
| genuine constants (5.3) | **[elementary]** given (1.5) | §5 |
| ternary object is not a norm | **[structural]** | §6.2 |
| ternary constants (6.3) | **[elementary]** given the object | §6.3 |

**The load-bearing assumption is now the height, not the enumeration.**
The genuine power-basis form has coefficient/rational exponent $k=2$,
which raises $J$ from $2/(3\kappa b)$ to $4/(3\kappa b)$ at $H=0$. This
alone moves the guarded constant from $1.817$ to $2.289$. The enumeration
cost is a second, smaller effect: it is zero for the sublattice sieve,
$b/3$ for the line sieve and $b$ for the dense sieve. The linear algebra
is slack in every case.

**What is not assumed.** The lattice count, the guard, the injectivity, the
sieve operation counts, the linear-algebra exponent and the optimization
are elementary or algorithmic. The Dickman step and the independence of
the rational and algebraic smoothness events are the usual NFS heuristics,
labelled as such. The terminal recursion adds only $e^{o(\Lambda)}$.

---

## 8. Verdict

1. **$1.817$ does not survive as a genuine $r=3$ terminal lattice sieve.**
   The genuine power-basis form has $|G|\asymp M^2B^g$ and
   $|F|\asymp M^{2(1+2H)}B^{d_fg}$. At $H=0$ this gives
   $J=\kappa g/3+4/(3\kappa b)$, and the guarded constant is
   $12^{1/3}=2.289428$, above the 2D $1.922999$.

2. **The exact $2.289$ parameters** are (5.4): $g=1+o(1)$,
   $b=(4/9)^{1/3}=0.763143$, $\kappa=12^{1/3}=2.289428$,
   $J=u=2b=1.526286$, $c=12^{1/3}$, with the sublattice sieve. The box has
   $N\asymp B^2=e^{J\Lambda}$ lattice points and one relation on average;
   the linear algebra is $e^{2b\Lambda}=e^{1.5263\Lambda}$, below the
   relation-collection cost $e^{2.2894\Lambda}$.

3. **Enumeration raises the genuine constant further.** The line sieve
   gives $(4000/243)^{1/3}=2.543809$; the dense ambient sieve gives
   $(256/9)^{1/3}=3.053$. The binding row is the coefficient/rational
   height; the line and dense sieves add the enumeration row on top.

4. **The best genuine alternative is the rank-3 binary lift** at
   $9^{1/3}=2.080084$ (`terminal-3d-form.md`, §4), still above $1.923$.

5. **The $1.817$ parameters exist only for the non-norm ternary object**
   $F=F_0+2GR$: $b=(2/9)^{1/3}=0.605707$, $\kappa=6^{1/3}=1.817121$,
   $J=2b=1.211414$, $c=6^{1/3}$, with the sublattice sieve. The object
   satisfies A1 but has no field, no prime ideals and no square step, so it
   is not a terminal NFS relation. Its line/dense enumeration constants are
   $2.019023$ and $2.422827$.

6. **Relation to the paper's headline.** The terminal row is not the
   binding row of the paper's r44 ledger ($1.9431417$). The corrected
   terminal floor $1.923$ (2D) is below the r44 maximum, so the headline
   does not move. The dimension note's $r\ge3$ gain is an artifact of A1,
   not a realizable NFS improvement.

7. **What would be needed for a genuine 3D gain.** A three-dimensional
   coefficient space whose norm form has coefficient height $M^{1+o(1)}$
   **and** a field structure. The power basis cannot do this: the top
   coefficient of the resultant is $f_0^k$, of size
   $M^{k(1+2H)}$. A genuinely different basis or algebraic object would be
   needed, and no such construction is known here.

---

## 9. Reproduction

The constants and equality points were checked with the script below
(Python 3; no repository files touched).

```python
import math

c2 = (64/9)**(1/3)          # 1.9229994270765445
c6 = 6**(1/3)               # 1.8171205928321397

# Genuine k=2 power-basis form, guarded g=1, sublattice sieve.
b = (4/9)**(1/3); k = 12**(1/3); J = 2*b
assert abs(b*3 - k) < 1e-12
assert abs(k/3 + 4/(3*k*b) - J) < 1e-12
assert abs(2*b - J) < 1e-12                 # supply tight
assert abs(3*b - 12**(1/3)) < 1e-12         # c = 3b
assert 12**(1/3) > c2

# Genuine form, line sieve.
c_line = (10/3)*b
assert abs(c_line - (4000/243)**(1/3)) < 1e-12
assert c_line > 12**(1/3)

# Genuine form, dense sieve.
c_dense = 4*b
assert abs(c_dense - (256/9)**(1/3)) < 1e-12

# Rank-3 binary lift.
g_s = 1.5
c_rank3 = (64*g_s**4/(9*(2*g_s-1)**2))**(1/3)
assert abs(c_rank3 - 9**(1/3)) < 1e-12

# Non-norm ternary accounting object, guarded g=1, sublattice sieve.
b0 = (2/9)**(1/3); k0 = 6**(1/3); J0 = 2*b0
assert abs(k0/3 + 2/(3*k0*b0) - J0) < 1e-12
assert abs(2*b0 - J0) < 1e-12
assert abs(3*b0 - 6**(1/3)) < 1e-12
# Its line and dense constants.
assert abs((10/3)*b0 - (10/9)*6**(1/3)) < 1e-12
assert abs(4*b0 - (128/9)**(1/3)) < 1e-12

print("c2        =", c2)
print("genuine   =", 12**(1/3))
print("line      =", c_line)
print("dense     =", c_dense)
print("rank3     =", c_rank3)
print("ternary   =", 6**(1/3))
print("tern line =", (10/9)*6**(1/3))
print("tern dense=", (128/9)**(1/3))
```

A direct numerical minimisation of $c=b+J+b\delta$ under
$J=J_{\min}(b)$ and $J\le2b$ reproduces the genuine entries
$2.289428$, $2.543809$, $3.053$ and the ternary entries
$1.817121$, $2.019023$, $2.422827$ to $10^{-6}$.

---

### Files

* `research/terminal-3d-form.md` — the explicit power-basis form, Lemma 1,
  the $M^{r-1}$ coefficient growth, and the non-norm ternary object.
* `research/terminal-dimension-barrier.md` — the $r$-dimensional accounting,
  Lemma 2, Propositions 1 and 3.
* `paper-t3-310.tex` (read-only) — Proposition 4 and the terminal ledger.
* `research/coppersmith-mnfs-constant.md` — the $2b$ sparse-solve row and
  the $1.923$ GNFS constant in the same units.
* `research/keybreak-terminal-norm-floor.md` — actual norm heights in the
  ordinary terminal box.

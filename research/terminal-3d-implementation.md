# The $r=3$ terminal box at implementation level: enumeration, boundary, memory and the fate of $6^{1/3}$

This note prices a three-dimensional terminal lattice sieve as an actual
program, not as an asymptotic box.  It is the implementation companion of
`research/terminal-dimension-barrier.md` (the $r$-dimensional accounting)
and of `research/terminal-3d-cost.md` (the companion note written from the
same accounting).  The object is the terminal row of the r44 ledger: a
request prime $\ell\sim B^{1+o(1)}$, a child cutoff $B$, and a box of side
$S=B^g$ on the special-prime lattice.

**Verdict.**

1. The dimension accounting gives $c\ge 6^{1/3}=1.817120593$ for $r=3$,
   $g\ge1$, one pair, $H=0$.  That constant survives the *implementation*
   costs of §5 (sieve updates, ECM, memory, cache) because every one of them
   is $e^{o(\Lambda)}$ per point.  It does **not** survive any of the
   following concrete choices:

   * the natural **coordinate-line** enumeration of the three-dimensional
     box costs an extra $B^{1/3}$ per box, giving
     $$
     c=\frac{10}{9}\,6^{1/3}=2.019022881;
     $$
   * a **genuine three-term form** $1,\alpha,\alpha^2$ has coefficient
     height exponent $h=1/2$, giving
     $$
     c=9^{1/3}=2.080083823
     $$
     even with the optimal point enumeration;
   * the naive **ambient-cube** enumeration gives
     $c=(128/9)^{1/3}=2.422827457$.

2. Only the pair **(point enumeration, small-unit form $h=0$)** beats the
   two-dimensional $ (64/9)^{1/3}=1.922999427$.  The line sieve is
   $2.019$, the generic form is $2.080$, and the dense cube is $2.423$;
   all three erase the gain.  In the line and dense models the gain is
   erased relative to the paper's *two-dimensional accounting floor*, not
   relative to a like-for-like two-dimensional line or dense sieve: the
   matched two-dimensional constants are $2.404$ and $2.884$, so the
   three-dimensional box still wins every matched comparison.  The paper's
   $1.923$ is a point-enumeration bound.

3. Memory, cache and ECM are **constant factors**, not coefficient
   changes.  The full $S^3/\ell$ array has exponent $2b$ at $g=1$, but a
   slab-streamed point sieve needs only $O(B)$ words (the factor base) and
   keeps the $6^{1/3}$ coefficient.  Cache misses are $O(1)$ per mark.  The
   practical crossover is therefore not asymptotic; it is set by the
   constant ratio between the two programs.  At a $10\times$ per-point
   penalty the three-dimensional point sieve overtakes the two-dimensional
   one only near $N\approx 10^{135}$; at $100\times$, near $N\approx10^{665}$.
   That is a statement about constants, not about the coefficient.

Labels are as in the dimension memo: **[source]** (paper or dimension memo),
**[elementary]** (proved here), **[algorithmic]** (operation count for a
specified program), **[accounting]** (cost-model axiom), **[heuristic]**
(unproved uniformity or smoothness assertion).

---

## 0. Conventions

Put
$$
n=\log N,\qquad D=\frac{n}{\log n},\qquad
\Lambda=n^{1/3}(\log n)^{2/3}=D^{1/3}\log D,
$$
so that $e^{x\Lambda}$ has coefficient $x$.  Let
$$
\log B=b\Lambda,\qquad d_f=\kappa D^{1/3},\qquad
\log M=\kappa^{-1}D^{1/3}\Lambda .
$$
The terminal step has request prime $\ell\sim B^{1+o(1)}$, child cutoff $B$,
box side $S=B^g$, and one relation per request.  The algebraic norm is
$$
|F|\asymp M^{1+2h}B^{d_f g},
$$
where $h$ is the coefficient-height exponent (the dimension memo's $H$).
The per-point Dickman loss is
$$
J=\frac{2+2h}{3\kappa b}+\frac{\kappa g}{3}.
\tag{0.1}
$$
At $h=0$ this is the dimension memo's (1.1).  The supply condition is
$$
(rg-1)b\ge J
\tag{0.2}
$$
for box dimension $r$, and the raw-draw accounting gives
$$
c=b+J+\text{(enumeration overhead)}.
\tag{0.3}
$$
For the paper's $r=2$ point enumeration the overhead is zero and
(0.2)--(0.3) reproduce $(64/9)^{1/3}$.

---

## 1. How the r44 ledger charges a two-dimensional box

The r44 terminal boxes are priced in `one_bank_witness`
(`/tmp/opencode/t3lean/ledger-r44.py`) by

```python
joint = cap - b - 2*slack
degree = 4/(3*b*joint)
rational = 1/(3*degree*b)
...
a = (degree*g/3 + rational)/y
assert a + rational == joint
rows[role] = b + 2*slack + a + rational
```

so the row is
$$
\text{raw}=b+2\xi+a+\rho=b+2\xi+J,
\qquad a+\rho=J,
\tag{1.1}
$$
with $a$ the algebraic per-point loss, $\rho$ the rational per-point loss,
and $b$ the factor-base/row exponent.  The ledger's box guards are the
supply condition.  At the first box ($y=1$, debit $1$),
$$
(2g-1)b\ge J+3\xi .
\tag{1.2}
$$
For the r44 parameters
$$
b=\frac{42529}{50000}=0.85058,\quad
J=\frac{13657021}{12500000}=1.09256168,\quad
\text{cap}=\frac{19431417}{10^7}=1.9431417,
$$
the first box has $g=1.1422459$ and
$(2g-1)b=1.09256308\approx J$; the 38 ideal levels plus the rational entry
all tie at the cap.  The r44 point is **not** the barrier equality point
$b=J=(64/9)^{1/3}/2=0.9614997$, $c=1.9229994$: the r44 base is smaller
($b=0.85058$) and its per-level price is larger ($J=1.09256$), because the
other r44 rows force a larger total.

Three features of this charge matter below.

* **It is a point count, not an array.**  The box contains
  $\asymp S^2/\ell=B^{2g-1}$ lattice points; the raw row charges the
  smoothness loss $J$ of those points.  There is no separate line or cube
  term.
* **The per-point cost is $e^{o(\Lambda)}$.**  The paper's cost table states
  that at cutoffs $\log y=O(\Lambda)$ the H.3 smoothness cost is
  $e^{o(\Lambda)}$ per invocation; the sieve's small-prime marking is the
  only per-prime work.  "No raw trial searches the base list"
  (`paper-t3-310.tex`, Local searches and storage).  This is the accounting
  axiom that lets the raw row be $b+J$ rather than $b+J+b$.
* **It is a per-request row.**  The terminal stage has $B^{1+o(1)}$
  request primes; one box per request.  Multiplying the per-box row
  $e^{(J+o(1))\Lambda}$ by $B^{1+o(1)}=e^{(b+o(1))\Lambda}$ gives
  $e^{(b+J)\Lambda}$, which is (0.3) with zero enumeration overhead and is
  the dimension memo's $c=b+J$.

The r44 ledger therefore cannot see a three-dimensional boundary term: it
has no row for line setup, cache traffic or ambient-cube cells.  An
implementation-level audit must add those, and §4 does.

---

## 2. The three-dimensional lattice and the count

Fix a prime ideal $\mathfrak p$ above $\ell$.  Let $u_1,u_2,u_3$ be the
images of $1,\alpha,\beta$ in $\mathcal O_K/\mathfrak p\cong\mathbb F_\ell$
and
$$
\varphi(x)=u_1x_1+u_2x_2+u_3x_3 .
$$
Then
$$
L_\ell=\{x\in\mathbb Z^3:\varphi(x)\equiv0\pmod\ell\}
\tag{2.1}
$$
is a rank-three lattice of determinant $\ell$.  The box is $[-S,S]^3$,
$S=B^g$.  The elementary count is
$$
N:=|L_\ell\cap[-S,S]^3|=\frac{S^3}{\ell}+O(S^2).
\tag{2.2}
$$
The main term dominates the error iff $S\gg\ell$, i.e. $g>1$.  At $g=1$
both terms are $\asymp S^2$ and the count is known only up to a constant.
For a guaranteed positive fraction take
$$
g=1+\varepsilon,\qquad
\varepsilon=\frac{\log C}{\log B}=o(1),
\tag{2.3}
$$
so $S/\ell=C$ and $N=(1-o(1))S^3/\ell$.  All constants below are infima as
$\varepsilon\to0$; the $o(1)$ in (2.2) is absorbed into the
$e^{o(\Lambda)}$ of the cost model.

**Genuine three-dimensionality.**  If $F$ depends on only two of the three
coordinates, the third coordinate parametrizes a fibre on which $(G,F)$ is
constant.  A fibre of length $\asymp S$ then contributes one smoothness
event, not $S$, and the effective candidate count is $S^2/\ell$, not
$S^3/\ell$.  The dimension gain is real only if $F$ depends on all three
coordinates.  The norm form of $a+b\alpha+c\beta$ with $\beta\notin
\operatorname{span}_{\mathbb Q}(1,\alpha)$ satisfies this.

**The prime ideals.**  The algebraic side is a degree-$d_f$ field.  For
each rational prime $p\le B$ there are at most $d_f$ prime ideals
$\mathfrak q\mid p$.  The sieve uses the **degree-one** ideals (the
requests of the descent are degree one); the condition $x\in\mathfrak q$
for such a $\mathfrak q$ is **one linear congruence modulo $p$**, not a
degree-$d_f$ equation in three variables.  Higher-degree ideals are handled
by the cofactor test, not by the marking.  Hence
$$
\Lambda_{\mathfrak q}=L_\ell\cap\{x\in\mathfrak q\}
\tag{2.4}
$$
is a rank-three sublattice of determinant $\ell p$, and there are at most
$d_f$ of them per $p$.  This is the structural reason the three-dimensional
sieve does not pay a factor $p$ for roots, unlike a generic ternary form:
the number of ideals is $d_f$, not $\asymp p$.  The extra dimension is
entirely in the rank of the lattice and in the geometry of the box.

---

## 3. The two values and the height exponent $h$

The rational value has
$$
|G(x)|\asymp M^{1+o(1)},
\tag{3.1}
$$
and the algebraic cofactor has
$$
|F(x)|/\ell\asymp M^{1+2h}B^{d_f g+o(1)}.
\tag{3.2}
$$
The Dickman exponents are
$$
u_R=\frac{D^{1/3}}{\kappa b},\qquad
u_A=(1+2h)u_R+\kappa gD^{1/3}+O(1),
$$
and, since $u=\Theta(D^{1/3})$ and $\log u\sim\frac13\log D$,
$$
J_R=\frac{1}{3\kappa b},\qquad
J_A=\frac{1+2h}{3\kappa b}+\frac{\kappa g}{3},
\qquad
J=J_R+J_A=\frac{2+2h}{3\kappa b}+\frac{\kappa g}{3}.
\tag{3.3}
$$
This is **[heuristic]** (Dickman with uniformity; the addition is the
linearization of $U\log U$ at $U=\Theta(D^{1/3})$, exactly as in the
dimension memo).  The box average differs from the centre by
$e^{o(\Lambda)}$.

### 3.1 The generic form: $h=1/2$

Take $F(a,b,c)=\operatorname{Norm}(a+b\alpha+c\alpha^2)$.  If the roots of
the degree-$d_f$ field polynomial are balanced as in the dimension memo's
A1, the conjugates of $\alpha$ are $\asymp M^{1/d_f}$ and those of
$\alpha^2$ are $\asymp M^{2/d_f}$.  The coefficient of $c^{d_f}$ is
$\operatorname{Norm}(\alpha^2)=M^2$; the coefficient of $a^{d_f}$ is $1$;
every mixed coefficient is a product of $d_f$ conjugates, hence at most
$M^2$.  Therefore the coefficient height is $M^2$ and
$$
1+2h=2,\qquad h=\tfrac12 .
\tag{3.4}
$$
At $|a|,|b|,|c|\le S$ the value is $\asymp M^2S^{d_f}$.  This is
**[elementary]** given the field and the basis.  The three elements
$1,\alpha,\alpha^2$ are linearly independent for $d_f\ge3$, so the form is
genuinely three-dimensional.

### 3.2 The small-unit exception: $h=0$

If the field contains a unit $\varepsilon$ with all conjugates $O(1)$,
take $\beta=\varepsilon$.  The coefficient of $c^{d_f}$ is
$\operatorname{Norm}(\varepsilon)=\pm1$, and every mixed coefficient is a
product of $d_f$ conjugates each of size at most $\max(M^{1/d_f},1)$, hence
$\asymp M$.  Thus
$$
1+2h=1,\qquad h=0,
\tag{3.5}
$$
and the value at the box is $\asymp MS^{d_f}$.

The existence of such a unit is the crux.  The unit group has rank
$r_K=r_1+r_2-1\asymp d_f/2$, and for a random field the regulator is
$\exp(\Theta(d_f))$; Minkowski's second theorem on the log-unit lattice then
gives a unit with $\max_i|\log|\sigma_i(\varepsilon)||=O(1)$.  This is
plausible for a random field and for the KeyBreak field, but the paper does
not prove a regulator estimate.  Record it as:

> **(A6$'$)** The terminal field contains a unit $\varepsilon$, independent
> of $1$ and $\alpha$, with all conjugates $O(1)$.

Status: **[heuristic / assumption]**.  Without it the generic
$1,\alpha,\alpha^2$ form gives (3.4).

### 3.3 Why $h=1/2$ is the generic floor

The ring of integers has covolume $\asymp\sqrt{|\Delta|}$ in the Minkowski
embedding, and $|\Delta|\asymp M^{d_f-1}$ for a polynomial of height $M$
with balanced roots.  Generically the first minimum is $\alpha$ at height
$M^{1/d_f}$; the powers $\alpha^k$ have heights $M^{k/d_f}$.  The
successive-minima picture then leaves no independent integral element of
height strictly between $M^{1/d_f}$ and $M^{2/d_f}$: the next element after
$1,\alpha$ is $\alpha^2$ (or another element of height $M^{2/d_f}$).  A
small unit is precisely the exception that bypasses this gap.  This
paragraph is **[heuristic]** (the precise Minkowski constants are not
needed); (3.4) for the $1,\alpha,\alpha^2$ form itself is **[elementary]**
given the field.

**Consequence.**  The dimension memo's A1 writes $M^{1+2H}$ with $H$ free.
For $r=3$ the natural genuine form has $H=1/2$, not $0$.  The value
$1.817$ is therefore not a property of the three-dimensional box alone; it
is the value at $h=0$, which is an extra assumption about the field.

---

## 4. Enumeration models and their operation counts

Let
$$
L=\frac{S}{\ell^{1/3}}
\tag{4.1}
$$
be the side of the coefficient box: a reduced basis of $L_\ell$ has
vectors $\asymp\ell^{1/3}$, and the box of side $S$ becomes a
parallelepiped of side $\asymp L$ in coefficient space.  Then
$N\asymp L^3=S^3/\ell$.

For each prime ideal $\mathfrak q\mid p$, the sublattice
$\Lambda_{\mathfrak q}$ has determinant $\ell p$.  A reduced basis has
vectors $\asymp(\ell p)^{1/3}$, so the coefficient box of
$\Lambda_{\mathfrak q}$ has side
$$
L_{\mathfrak q}=\frac{S}{(\ell p)^{1/3}}.
\tag{4.2}
$$
The two elementary reciprocal sums used below are, by partial summation
and the prime number theorem,
$$
\sum_{p\le B}\frac1p=\log\log B+O(1),\qquad
\sum_{p\le B}p^{-1/2}\sim\frac{2B^{1/2}}{\log B},\qquad
\sum_{p\le B}p^{-2/3}\sim\frac{3B^{1/3}}{\log B}.
\tag{4.3}
$$

### 4.1 Point enumeration (sublattice sieve): $\delta=0$

Compute a basis of $\Lambda_{\mathfrak q}$ by linear algebra modulo $p$
(cost $B^{o(1)}$ per ideal), and enumerate its points in the coefficient
parallelepiped.  The number of points is $N/p$.  The boundary (the number
of coefficient lines that must be started) is
$$
L_{\mathfrak q}^{\,2}
=\frac{S^2}{(\ell p)^{2/3}}.
\tag{4.4}
$$
Summed over $p\le B$ and over the $\le d_f$ prime ideals,
$$
C_{\rm point}
=N\,d_f\sum_{p\le B}\frac1p
 +O\!\left(d_f\frac{S^2}{\ell^{2/3}}\sum_{p\le B}p^{-2/3}\right)
=N\,d_f\log\log B+O\!\left(d_f\frac{S^2B^{1/3}}{\ell^{2/3}\log B}\right).
\tag{4.5}
$$
At $g=1$, $S=\ell=B$ and the boundary is
$O(d_f B^{5/3}/\log B)=o(N)$ since $N=B^2$.  Since
$d_f=D^{1/3}=e^{o(\Lambda)}$ and $\log\log B=O(\log\Lambda)=o(\Lambda)$,
$$
C_{\rm point}=N\,B^{o(1)}.
\tag{4.6}
$$
The basis computation for all $d_f\pi(B)$ ideals costs
$B^{1+o(1)}=e^{b\Lambda+o(\Lambda)}$, which is part of the ledger's $b$
term; it is $o(N)$ at $g=1$.  **[algorithmic]**

*Remark on the boundary.*  For a rank-three lattice the honest boundary is
the surface count $S^2/(\ell p)^{2/3}$.  A bound of the form
$\sqrt{N/p}=S^{3/2}/(\ell p)^{1/2}$ is a two-dimensional-style estimate and
is smaller by $(S/(\ell p)^{1/3})^{1/2}$; even that optimistic bound is
subleading, so the conclusion (4.6) is unaffected.  The surface count is
used here because it is the one that comes from a nested-loop enumeration.

### 4.2 Coordinate-line sieve: $\delta=1/3$

Fix two coefficient coordinates and let the third vary.  There are
$L^2$ lines, each containing $L/p+O(1)$ marked points for a given prime
ideal.  To find the first marked point on a line costs $O(1)$; the line
must be touched for every prime ideal even when it carries no mark.  Hence
$$
C_{\rm line}
=d_f\pi(B)L^2+N d_f\log\log B+o(N)
=\frac{d_fB}{\log B}\frac{S^2}{\ell^{2/3}}+N d_f\log\log B.
\tag{4.7}
$$
At $g=1$, $L^2=B^{4/3}$, $d_f\pi(B)L^2=d_fB^{7/3}/\log B$, and
$$
C_{\rm line}=N\,B^{1/3+o(1)}
\tag{4.8}
$$
because $d_f=D^{1/3}=e^{o(\Lambda)}$ and does not affect the exponent.
The factor $B^{1/3}$ is the boundary term: the number of lines
$L^2=B^{4/3}$ exceeds the number of points per prime $N/p$ at $p\asymp B$
by $B^{1/3}$.  **[algorithmic]**

In $r$ dimensions the same argument gives
$$
L=\frac{S}{\ell^{1/r}},\qquad
\text{lines}=L^{r-1},\qquad
C_{\rm line}=d_f\pi(B)L^{r-1}+N d_f\log\log B,
\tag{4.9}
$$
and at $g=1$
$$
\frac{d_f\pi(B)L^{r-1}}{N}
=B^{1/r+o(1)}.
\tag{4.10}
$$
So $\delta=1/r$: $\delta=1/2$ in two dimensions and $\delta=1/3$ in three.

### 4.3 Ambient-cube sieve: $\delta=1$

Sieve all $S^3$ cells of the ambient cube.  The cost is
$$
C_{\rm dense}=S^3B^{o(1)}=N\ell B^{o(1)}=N\,B^{1+o(1)}.
\tag{4.11}
$$
This is the naive three-dimensional sieve.  It tests the wrong value off
$L_\ell$: only a point of $L_\ell$ lies in the chosen prime ideal, so only
there is $F/\ell$ the cofactor attached to that request.  It wastes a
factor $\ell\sim B$.  **[algorithmic]**

### 4.4 The 2D matched constants

For comparison, the same three models in two dimensions give
$$
L=\frac{S}{\ell^{1/2}},\qquad
C_{\rm point}=N B^{o(1)},\qquad
C_{\rm line}=N B^{1/2+o(1)},\qquad
C_{\rm dense}=N B^{1+o(1)}.
\tag{4.12}
$$
The $d_f$ factor is present in the two-dimensional line cost as well and is
$e^{o(\Lambda)}$.
The paper's and the r44 ledger's two-dimensional charge is the point model
($\delta=0$).  A like-for-like comparison of an implemented three-dimensional
line sieve must use the two-dimensional line constant $2.404$, not the
point constant $1.923$.

### 4.5 Summary of enumeration exponents

| model | per-box cost ($d_f=e^{o(\Lambda)}$ suppressed) | $\delta$ in $C_{\rm box}=N B^{\delta+o(1)}$ |
|---|---|---:|
| point / sublattice | $N\,d_f\log\log B+o(N)$ | $0$ |
| coordinate-line, $r=3$ | $d_f\pi(B)L^2+N d_f\log\log B$ | $1/3$ |
| coordinate-line, $r=2$ | $d_f\pi(B)L+N d_f\log\log B$ | $1/2$ |
| ambient cube | $S^3=N\ell$ | $1$ |

The overhead in $\Lambda$ units is $b\delta$, because $B^{\delta}=e^{b\delta\Lambda}$.

All per-box costs above are multiplied by the $B^{1+o(1)}$ requests of the
terminal stage; that multiplier is the $b$ term of $c=b+J+b\delta$.  The
factor-base construction $B^{1+o(1)}$ is shared; the basis computations
cost at most $B^{1+o(1)}$ per request (the lattice $L_\ell$ depends on the
request), hence at most $N^{1+o(1)}$ over all requests.  Both are at most
the per-box marking term in the exponent, so they do not add a second $b$.
This is the same bookkeeping as the r44 row (1.1): $b$ is the
row/factor-base exponent, and $J$ is the per-box smoothness loss.

---

## 5. Memory, cache, smoothness testing, and the $O(S^2)$ boundary

This section checks that no per-point or space cost changes the exponent.
It is the part the ledger does not model.

### 5.1 Array size and streaming

The full sieve array has $N=S^3/\ell$ entries.  At $g=1$,
$$
N\asymp B^2=e^{2b\Lambda}.
\tag{5.1}
$$
The two-dimensional array has $B=e^{b\Lambda}$ entries; the
three-dimensional full array is a factor $B$ larger.  If one insists on
holding the full array, the memory exponent is $2b$, which is the supply
exponent $J$ at $g=1$; it is already inside the point-count term of
(4.5), not an extra additive term.

A slab-streamed point sieve does not need the full array.  Process the box
in slabs of $Z$ cells.  For each slab, loop over the $d_f\pi(B)$ prime
ideals, enumerate $\Lambda_{\mathfrak q}\cap\{\text{slab}\}$, and mark.
The per-slab setup is $d_f\pi(B)=B^{1+o(1)}$; the number of slabs is
$N/Z$; the marking work is $N d_f\log\log B$ total.  With the choice
$Z\asymp B$ the setup is
$$
\frac{N}{Z}\,B^{1+o(1)}
=\frac{B^2}{B}\,B^{1+o(1)}
=B^{2+o(1)}=N^{1+o(1)},
\tag{5.2}
$$
which is the **same exponent** as the marking term, not an extra one.  The
memory is then $O(B^{1+o(1)})$ words: the factor-base roots, not the box.
The exponent is $b$, the same as in two dimensions.  A smaller slab of
constant size would make the setup $N B^{1+o(1)}/Z=N B^{1+o(1)}$ and add
$\delta=1$; the choice $Z\gtrsim B$ avoids that.  Thus **space does not
force the $2.423$ dense constant**; it is a constant-factor implementation
choice, not an asymptotic one.  (If one insists on the full array, $Z=N$,
the setup is $B^{1+o(1)}$ and the memory is $N$; the time exponent is still
$2b$.)

### 5.2 Cache behaviour

For each mark, the program does one read-modify-write of the slab array.
The number of marks is $N d_f\log\log B$; the number of cache misses is
$O(1)$ per mark times the miss rate of the access pattern.  The slab is
$B$ words, the **same order as the two-dimensional full array**; it is
larger than any cache, but the enumeration of $\Lambda_{\mathfrak q}$ walks
a reduced basis, so consecutive marks are separated by vectors of length
$\asymp(\ell p)^{1/3}$; on a slab-organized traversal the inner loop is
sequential and the miss rate is $O(1/\text{cache line})$.  The miss
penalty is a constant ($\approx10$--$10^2$ cycles).  Therefore cache
behaviour changes the **constant** in front of $e^{c\Lambda}$, not $c$.
The 3D coefficient-line program is worse: it touches $L^2$ lines per prime,
and that is the arithmetic boundary $\delta=1/3$ of §4.2, not a cache
effect.

### 5.3 Smoothness testing: ECM and trial division

After marking, a point is a candidate if its accumulated log is above a
threshold.  The number of candidates is at most $N$.  The candidate is
$B$-smooth exactly when its cofactor after removing the marked primes is
$1$.  Testing this is a bounded factorization with **cutoff** $B$ (H.3 or
ECM), not a factorization of the full norm: the full norm has log size
$\Theta(D^{2/3}\log n)\gg\Lambda$, but the sieve has already removed every
prime $\le B$, and the remaining question is only whether a prime factor
$\le B$ survives.  ECM on a factor of size at most $B$ has expected cost
$$
\exp\!\left(O\!\left(\sqrt{\log B\log\log B}\right)\right)
=\exp\!\left(O\!\left(\sqrt{\Lambda\log\Lambda}\right)\right)
=e^{o(\Lambda)},
\tag{5.3}
$$
and a run that finds no such factor certifies non-smoothness at the same
cost.  Thus the per-candidate cost is $e^{o(\Lambda)}$ independently of
the full norm size.  The total is at most $N e^{o(\Lambda)}$, which has the
**same exponent** $2b$ as the marking term $N\log\log B$ and therefore does
not change $c$.  **[algorithmic / heuristic]** (the false-positive control
is the usual sieve heuristic).

Trial division by the full factor base would cost $\pi(B)=B^{1+o(1)}$ per
candidate, i.e. $N B^{1+o(1)}$ in total, and would add $\delta=1$.  A sieve
does not do this: the small primes are removed by the marking, and the
surviving cofactor is tested by ECM or by a bounded trial division whose
cutoff is $e^{o(\Lambda)}$.  This is the paper's "no raw trial searches the
base list" rule.  A program that trial-divides every point by every prime
is a trial-division program, not a sieve, and its constant is the dense one
in §6.

### 5.4 The two $O(S^2)$ terms

There are two different boundary terms; they must not be conflated.

* **Count boundary.**  The lattice-point count is
  $S^3/\ell+O(S^2)$.  At $g=1$ the error is the same order as the main
  term, so the supply is known only up to a constant.  This is handled by
  $g=1+\varepsilon$ with $\varepsilon=\log C/\log B=o(1)$; it changes the
  coefficient by $o(1)$ and nothing more.  **[elementary]**
* **Line-setup boundary.**  The coordinate-line program touches $L^2$ lines
  per prime; this is $S^2/\ell^{2/3}$ per prime, not $S^2$.  Summed over
  primes it is the $B^{1/3}$ of (4.8).  The point program's boundary is the
  smaller $S^2/(\ell p)^{2/3}$ per prime, summed to
  $B^{5/3}/\log B=o(N)$.  This is the only boundary term that can change a
  coefficient, and it does so only in the line program.

The literal surface of the cube has $O(S^2)$ points.  It is not the
dominant term in either program: the line program's boundary is
$S^2/\ell^{2/3}$, smaller than $S^2$ by $\ell^{2/3}=B^{2/3}$; the point
program's is smaller still.

---

## 6. Optimization and constants

At $g=1+\varepsilon$ the supply (0.2) is
$$
(3+3\varepsilon-1)b=(2+3\varepsilon)b\ge J,
$$
and in the limit $\varepsilon\to0$,
$$
2b\ge J.
\tag{6.1}
$$
For fixed $b$, (3.3) is minimized over $\kappa$ at
$\kappa=\sqrt{2(1+h)/b}$, where
$$
J_{\min}(b)=\frac23\sqrt{\frac{2(1+h)}{b}}.
\tag{6.2}
$$
At the optimum the supply is tight, $J=2b$: the unconstrained minimizer
would have $J=(8/3)b$ for the line model and $J=4b$ for the dense model,
both violating (6.1).  Setting $J_{\min}(b)=2b$ gives
$$
b_0=\left(\frac{2(1+h)}{9}\right)^{1/3},\qquad
\kappa_0=3b_0=(6(1+h))^{1/3},\qquad
J_0=2b_0.
\tag{6.3}
$$
The total is
$$
c=b+J+b\delta=(3+\delta)b_0
=(3+\delta)\left(\frac{2(1+h)}{9}\right)^{1/3}
=\left(\frac{(3+\delta)^3\,2(1+h)}{9}\right)^{1/3}.
\tag{6.4}
$$
Equivalently,
$$
c=\left(\frac{2(3+\delta)^3(1+h)}{9}\right)^{1/3}.
\tag{6.5}
$$
For the three $\delta$ values:
$$
c=\begin{cases}
(6(1+h))^{1/3}, & \delta=0,\\[2pt]
\left(\dfrac{2000(1+h)}{243}\right)^{1/3}, & \delta=1/3,\\[6pt]
\left(\dfrac{128(1+h)}{9}\right)^{1/3}, & \delta=1.
\end{cases}
\tag{6.6}
$$
The two-dimensional analogue, with supply $b\ge J$ and total
$c=(2+\delta)b_0$, is
$$
c=\left(\frac{8(2+\delta)^3(1+h)}{9}\right)^{1/3},
\qquad
b_0=\left(\frac{8(1+h)}{9}\right)^{1/3}.
\tag{6.7}
$$
At $h=0$ this gives $1.923$ ($\delta=0$), $2.404$ ($\delta=1/2$),
$2.884$ ($\delta=1$).

The linear-algebra row is $2b_0$:
$$
2b_0=\begin{cases}
2(2(1+h)/9)^{1/3}, & r=3,\\[2pt]
2(8(1+h)/9)^{1/3}, & r=2.
\end{cases}
\tag{6.8}
$$
For $h=0$, $r=3$ this is $1.2114<1.8171$; for $h=1/2$ it is
$1.3867<2.0801$.  The sparse solve never binds.  **[algorithmic]**

### 6.1 The constants

All entries use one pair, $\theta=1$, $g=1+o(1)$.

| form | enumeration | $h$ | $c$ | $b$ | $\kappa$ | $J=u$ | LA $2b$ |
|---|---|---:|---:|---:|---:|---:|---:|
| $1,\alpha,\varepsilon$ | point | $0$ | **1.817121** | 0.605707 | 1.817121 | 1.211414 | 1.211414 |
| $1,\alpha,\varepsilon$ | line | $0$ | 2.019023 | 0.605707 | 1.817121 | 1.211414 | 1.211414 |
| $1,\alpha,\varepsilon$ | dense | $0$ | 2.422827 | 0.605707 | 1.817121 | 1.211414 | 1.211414 |
| $1,\alpha,\alpha^2$ | point | $1/2$ | 2.080084 | 0.693361 | 2.080084 | 1.386723 | 1.386723 |
| $1,\alpha,\alpha^2$ | line | $1/2$ | 2.311204 | 0.693361 | 2.080084 | 1.386723 | 1.386723 |
| $1,\alpha,\alpha^2$ | dense | $1/2$ | 2.773445 | 0.693361 | 2.080084 | 1.386723 | 1.386723 |

The two-dimensional point floor is $(64/9)^{1/3}=1.922999$.  The
two-dimensional line and dense floors are $2.403749$ and $2.884499$.

### 6.2 Matched-class comparison

The dimension gain is not a comparison of a three-dimensional line program
with a two-dimensional point program.  Like-for-like:

| enumeration | 2D, $h=0$ | 3D, $h=0$ | 3D gain | 2D, $h=1/2$ | 3D, $h=1/2$ | 3D gain |
|---|---:|---:|---:|---:|---:|---:|
| point | 1.922999 | **1.817121** | 0.105879 | 2.201285 | **2.080084** | 0.121201 |
| line | 2.403749 | **2.019023** | 0.384726 | 2.751606 | **2.311204** | 0.440402 |
| dense | 2.884499 | **2.422827** | 0.461672 | 3.301927 | **2.773445** | 0.528482 |

In every matched class the three-dimensional box wins.  The gain is
*larger* for the worse enumeration models, because the boundary exponent
$1/r$ is smaller in three dimensions and $b_0$ is smaller.  The dimension
gain is therefore robust as a statement about the box; what is not robust
is the absolute value relative to the paper's two-dimensional **point**
floor.

### 6.3 Absolute comparison with the paper

| 3D program | $c$ | vs $1.923$ |
|---|---:|---:|
| point, $h=0$ | 1.817121 | $-0.105879$ (wins) |
| line, $h=0$ | 2.019023 | $+0.096023$ (loses) |
| point, $h=1/2$ | 2.080084 | $+0.157084$ (loses) |
| line, $h=1/2$ | 2.311204 | $+0.388205$ (loses) |
| dense, $h=0$ | 2.422827 | $+0.499828$ (loses) |

Only the first row beats the paper's terminal floor.  The other rows are
the corrected coefficients promised in the verdict: $2.019$ for the natural
line sieve with a small-unit form, $2.080$ for the generic form with the
best sieve, and $2.423$ for the naive ambient cube.

---

## 7. Constant factors, crossover, and what this does not say

### 7.1 The constant-factor crossover

The comparison in §6 is between leading exponents.  The actual work is
$K\,e^{c\Lambda+o(\Lambda)}$ with a program-dependent constant $K$.  The
three-dimensional point program is faster than the two-dimensional point
program when
$$
K_{3}\,e^{1.817121\Lambda}<K_{2}\,e^{1.922999\Lambda},
$$
i.e.
$$
\Lambda>\frac{\log(K_3/K_2)}{0.105879}.
\tag{7.1}
$$
Since $\Lambda=(\log N)^{1/3}(\log\log N)^{2/3}$, this is a large but
finite crossover.  For a constant penalty $K=K_3/K_2$ (per point, memory,
cache or ECM):

| $K$ | $\Lambda$ threshold | $\log N$ | $\log_{10}N$ |
|---:|---:|---:|---:|
| $2$ | 6.5 | 26 | 11 |
| $10$ | 21.8 | 312 | 135 |
| $100$ | 43.5 | $1.5\times10^3$ | 665 |
| $10^3$ | 65.2 | $4.0\times10^3$ | $1.75\times10^3$ |
| $10^6$ | 130.5 | $2.2\times10^4$ | $9.6\times10^3$ |

The memory, cache and ECM constants of §5 are exactly of this kind.  A
$10\times$ penalty puts the crossover near $N\approx10^{135}$; a $100\times$
penalty puts it near $N\approx10^{665}$, which is just above RSA-2048 size
($\log_{10}N\approx617$).  These are **constant-factor** statements: they
do not change $1.817121$.

### 7.2 What the r44 ledger does and does not see

The r44 headline is $1.9431417$, and the terminal row $1.923$ is not the
binding row.  Lowering the terminal row to $1.817$ (point, $h=0$) does not
lower the headline: the maximum is controlled by the r44 auxiliary/timer
rows.  This note therefore does not claim a new factoring constant; it
prices the terminal row only.  The r44 ledger's charge (1.1) is the
two-dimensional point model.  It has no row for the three-dimensional line
boundary, the ambient cube, or the extra coefficient height of a genuine
three-term form; those are outside its accounting.  An
implementation-level claim must add them, and that is what §4--§6 do.

### 7.3 What would restore $1.817$ unconditionally

Both of the following:

* a proof that the terminal field contains a unit with all conjugates
  $O(1)$ (then $h=0$ with the $1,\alpha,\varepsilon$ form); and
* an implementation or proof that the three-dimensional enumeration costs
  $N B^{o(1)}$ per box (the point/sublattice sieve of §4.1).

The line sieve and the generic $\alpha^2$ form are the two concrete
obstructions; either one alone raises the constant above $1.923$.  The
dense cube is worse still.  The dimension gain is real, but it is a
$0.106$ coefficient gain in the best case, and the two obvious
implementation choices each cost more than that.

---

## 8. Reproduction

The constants and equality points were checked with the script below
(Python 3; no repository files touched).

```python
import math
from fractions import Fraction as F

# General guarded constant c = (r+delta) * (8(1+h)/(9(r-1)^2))^(1/3).
def c(r, delta, h):
    return (r + delta) * (8 * (1 + h) / (9 * (r - 1) ** 2)) ** (1 / 3)

c2 = c(2, 0, 0)          # 1.922999427
c6 = c(3, 0, 0)          # 1.817120593
line = c(3, F(1, 3), 0)  # 2.019022881
dense = c(3, 1, 0)       # 2.422827457
hgen = c(3, 0, 0.5)      # 2.080083823
line2 = c(2, F(1, 2), 0) # 2.403749284
dense2 = c(2, 1, 0)      # 2.884499141

assert abs(c2 - (64 / 9) ** (1 / 3)) < 1e-15
assert abs(c6 - 6 ** (1 / 3)) < 1e-15
assert abs(line - (2000 / 243) ** (1 / 3)) < 1e-15
assert abs(dense - (128 / 9) ** (1 / 3)) < 1e-15
assert abs(hgen - 9 ** (1 / 3)) < 1e-15
assert abs(line2 - (125 / 9) ** (1 / 3)) < 1e-15
assert abs(dense2 - 24 ** (1 / 3)) < 1e-15

# The h = 1/2 and matched 2D entries of the tables.
assert abs(c(2, 0, 0.5) - (32 / 3) ** (1 / 3)) < 1e-15
assert abs(c(2, F(1, 2), 0.5) - (125 / 6) ** (1 / 3)) < 1e-15
assert abs(c(2, 1, 0.5) - 36 ** (1 / 3)) < 1e-15
assert abs(c(3, F(1, 3), 0.5) - (1000 / 81) ** (1 / 3)) < 1e-15
assert abs(c(3, 1, 0.5) - (64 / 3) ** (1 / 3)) < 1e-15

# Equality points for the best case (point, h=0).
b = c6 / 3
kappa = c6
J = 2 * c6 / 3
assert abs(b + J - c6) < 1e-15
assert abs(kappa / 3 + 2 / (3 * kappa * b) - J) < 1e-15
assert abs(2 * b - J) < 1e-15
assert abs(2 * b - 1.2114137286) < 1e-9

# Generic form, point enumeration.
Hg = 0.5
bg = (2 * (1 + Hg) / 9) ** (1 / 3)
kg = (6 * (1 + Hg)) ** (1 / 3)
Jg = kg / 3 + 2 * (1 + Hg) / (3 * kg * bg)
assert abs(bg + Jg - 9 ** (1 / 3)) < 1e-15
assert abs(Jg - 2 * bg) < 1e-15

# r44 first box: raw = b + 2 xi + J, and (2g-1)b is approximately J.
b44 = F(42529, 50000)
J44 = F(13657021, 12500000)
xi = F(1, 10 ** 8)
cap = F(19431417, 10 ** 7)
assert b44 + 2 * xi + J44 == cap
g44 = F(71390370354470831601, 62500000000000000000)  # width(1) from the ledger
assert abs(float((2 * g44 - 1) * b44) - float(J44)) < 2e-6

# Crossover Lambda = log(K)/0.105879.
def logN_of_Lam(Lam):
    x = Lam
    for _ in range(100):
        x = (Lam / (math.log(x) ** (2 / 3))) ** 3
    return x

for K in (2, 10, 100, 10 ** 3, 10 ** 6):
    Lam = math.log(K) / (c2 - c6)
    print(K, Lam, logN_of_Lam(Lam))

print("c2", c2, "c6", c6, "line", line, "dense", dense, "hgen", hgen)
```

The closed forms (6.6)--(6.7) give the six entries of the §6.1 table; the
equality points above check the tight-supply condition $J=2b$ at the
optimum.

---

## 9. Status ledger

| Step | Status | Where |
|---|---|---|
| 2D r44 charge $\text{raw}=b+2\xi+J$ | **[source]** | ledger `one_bank_witness`; §1 |
| supply $(2g-1)b\ge J+3\xi$ in the ledger | **[source]** | ledger first-box guards; §1 |
| 3D lattice count $S^3/\ell+O(S^2)$ | **[elementary]** | (2.2) |
| guard $g=1+o(1)$ | **[elementary]** | §2 |
| genuine 3D requires all coordinates | **[elementary]** | §2 |
| $J=(2+2h)/(3\kappa b)+\kappa g/3$ | **[heuristic]** | §3 |
| $h=1/2$ for $1,\alpha,\alpha^2$ | **[elementary]** given the field | §3.1 |
| $h=0$ for $1,\alpha,\varepsilon$ | **[heuristic / A6$'$]** | §3.2 |
| point enumeration $N B^{o(1)}$ | **[algorithmic]** | §4.1 |
| line enumeration $N B^{1/3+o(1)}$ | **[algorithmic]** | §4.2 |
| dense enumeration $N B^{1+o(1)}$ | **[algorithmic]** | §4.3 |
| slab streaming preserves $\delta=0$ | **[algorithmic]** | §5.1 |
| cache is a constant factor | **[algorithmic]** | §5.2 |
| ECM is $e^{o(\Lambda)}$ per candidate | **[algorithmic / heuristic]** | §5.3 |
| count boundary $O(S^2)$ is $o(1)$ in the exponent | **[elementary]** | §5.4 |
| line boundary $L^2$ is the $\delta=1/3$ term | **[elementary/algorithmic]** | §4.2 |
| constants (6.6)--(6.7) | **[elementary]** given the model | §6 |
| LA $2b$ never binds | **[algorithmic]** | §6 |

**The load-bearing assumptions.**  The first is the point enumeration:
it is a genuine program (a basis of each $\Lambda_{\mathfrak q}$ and a
reduced-basis walk), not an idealization.  The second is $h=0$ (A6$'$).
Without it the generic form is $9^{1/3}=2.080$.  The third is the
independence/Dickman package of the dimension memo, which is the usual NFS
heuristic.

**What is not assumed.**  The lattice count, the guard, the enumeration
operation counts, the memory streaming, the linear-algebra exponent and
the optimization are elementary or algorithmic.  The r44 ledger is used
only for the two-dimensional charge (1.1), which is **[source]**.  The
three-dimensional boundary terms are not in the ledger; they are priced
here.

---

### Files

* `research/terminal-dimension-barrier.md` — the $r$-dimensional accounting,
  Lemma 2, Propositions 1 and 3.
* `research/terminal-3d-cost.md` — the companion note; same accounting,
  with the line/point/dense constants $2.019/1.817/2.423$ and the $h=1/2$
  obstruction.  This note adds the two-dimensional matched baselines, the
  correct surface boundary, and the memory/cache/ECM audit.
* `/tmp/opencode/t3lean/ledger-r44.py`, `one_bank_witness` and
  `chain_witness` — the frozen two-dimensional charge (1.1).
* `paper-t3-310.tex` (read-only) — Proposition 4, the terminal-step proof,
  and the "no raw trial searches the base list" rule.

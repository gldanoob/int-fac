# The cubic sieve and algebraic-sieve variants: constants, scales, and obstructions

**Status.** This note reconstructs the \(L[1/3,c]\) constants of the
algebraic-sieve family from the norm/smoothness/yield/linear-algebra
ledger, and separates them from the **cubic sieve**, which is an
\(L[1/2]\)-scale method. The conclusions are:

1. **No known general-\(N\), per-input algebraic sieve has \(c<1.90\).**
   The best is Coppersmith's MNFS at
   \[
   \left(\frac{92+26\sqrt{13}}{27}\right)^{1/3}=1.9018836118\ldots,
   \]
   which misses \(1.90\) by \(0.0018836\). It is **supply-bound**, not
   linear-algebra-bound, so the near miss is structural, not an artefact
   of matrix costs.
2. **The cubic sieve is not an \(L[1/3]\) method.** Its natural scale is
   \[
   L_{1/2}\!\left[\sqrt{2/3}\right]
   =\exp\!\Big((\sqrt{2/3}+o(1))\sqrt{\log N\log\log N}\Big),
   \qquad \sqrt{2/3}=0.8164965809\ldots,
   \]
   and it is conditional on a cubic congruence that is an open problem
   for general \(N\). The numerical constant \(0.816<1.90\) is a
   **scale error** when quoted as an \(L[1/3]\) constant:
   \(L[1/2,0.816]\) is asymptotically much larger than \(L[1/3,1.90]\).
3. **A fixed-degree (in particular cubic, \(d=3\)) algebraic sieve has no
   constant \(L[1/3,c]\) at all.** The rational height is
   \(N^{1/d}=e^{(D/d)DH}\), which grows on the \(DH\) scale when \(d\) is
   fixed; the supply balance forces the budget exponent
   \(C=\Theta(\sqrt D)\to\infty\). The NFS reaches \(L[1/3]\) only by
   letting \(d=\delta D\) grow.
4. **The sub-\(1.90\) numbers in circulation are scope errors**: SNFS
   \(1.526\) and FFS \(1.526\) are special-form/finite-field only;
   factory/batch constants \(1.639\) and \(1.793\) are amortised, not
   per-input; the \(r\ge3\) terminal-box value \(1.817\) is a
   model-relative terminal-step floor, not a realised algorithm.

The note proves the obstructions inside the standard NFS accounting. It
does **not** claim a lower bound for all factoring algorithms; the
statements are about the known algebraic-sieve models and their scopes.

---

## 1. The ledger

### 1.1 Units

Let \(N\) be the integer, \(n=\log N\), and
\[
H=n^{1/3}(\log n)^{2/3},\qquad
D=\left(\frac{n}{\log n}\right)^{1/3},\qquad
L=L_N[1/3,1]=e^H .
\]
Then
\[
n=D^2H,\qquad H=D\log n .
\]
A quantity \(e^{(x+o(1))H}\) has coefficient \(x\); the total running
time is \(e^{(C+o(1))H}\). Heights of the rational value and of the
algebraic norm live on the larger \(DH=L[2/3]\) scale; smoothness losses
live on the \(H\) scale.

### 1.2 Norms

Choose a degree
\[
d=\delta D,\qquad \delta>0,
\]
and a monic polynomial \(f\in\mathbb Z[x]\) of degree \(d\) with a root
\(m\) modulo \(N\), \(f(m)\equiv0\pmod N\), and coefficients of height
\(\asymp m=N^{1/d}\). Then
\[
\log m=\frac{n}{d}=\frac{D^2H}{\delta D}=\frac1\delta\,DH .
\]
For a pair \((a,b)\) in a box
\[
|a|,|b|\le B=e^{vH},
\]
the two numbers tested for smoothness have sizes
\[
|a-bm|\asymp e^{(1/\delta+v/D)DH}\asymp e^{(1/\delta)DH},
\]
because \(v/D=o(1)\), and
\[
|f(a,b)|\asymp m\,B^{d}
=e^{(1/\delta+\delta v)DH}.
\]
On the \(DH\) scale the rational height is \(1/\delta\) and the algebraic
height is
\[
A+\delta v,\qquad A=\frac1\delta \ \text{(general \(N\))},
\qquad A=0\ \text{(SNFS: small coefficients)} .
\]
This \(1/\delta\) term is the entire difference between GNFS and SNFS.

### 1.3 Smoothness

Let the rational cutoff be \(e^{rH}\) and the per-field algebraic cutoff
be \(e^{aH}\). For an integer of size \(e^{Y DH}\) and cutoff \(e^{aH}\),
the Dickman parameter is
\[
u=\frac{Y DH}{aH}=\frac{Y}{a}D,
\]
and
\[
-\log\rho(u)\sim u\log u
\sim \frac{Y}{a}D\log D
=\frac{Y}{3a}D\log n
=\frac{Y}{3a}H,
\]
using \(D\log D\sim\frac13 D\log n=\frac13H\). Thus a height \(Y\) on the
\(DH\) scale costs
\[
s=\frac{Y}{3a}
\]
on the \(H\) scale. In particular
\[
s_R=\frac{1/\delta}{3r}=\frac{1}{3\delta r},
\qquad
s_A=\frac{1/\delta+\delta v}{3a}.
\tag{1.1}
\]

### 1.4 Yield, columns, linear algebra

The box contains
\[
e^{(2v+o(1))H}
\]
pairs. If a relation is accepted when the rational value is
\(e^{rH}\)-smooth and *some* of \(e^{\eta H}\) algebraic fields gives an
\(e^{aH}\)-smooth norm, the expected number of relations is
\[
e^{(2v-s_R-s_A+\eta+o(1))H}.
\tag{1.2}
\]
The rational factor base has \(e^{rH}\) columns. Each field contributes
\(e^{aH}\) algebraic columns, and there are \(e^{\eta H}\) fields, so the
algebraic column exponent is \(a+\eta\). Hence the matrix has
\[
c=\max(r,\;a+\eta)
\tag{1.3}
\]
columns. A sparse dependency costs \(e^{(2c+o(1))H}\) (Wiedemann /
Lanczos; the exponent \(2\) is the standard accounting), and the scan of
the box costs \(e^{(2v+o(1))H}\). Therefore a budget \(C\) must satisfy
\[
C\ge \max(2v,\;2c),
\tag{1.4}
\]
and the relation supply must satisfy
\[
2v-s_R-s_A+\eta\ge c.
\tag{1.5}
\]

### 1.5 The binding row

At the optimum of every variant below, \(v=r=c=C/2\) and the supply
inequality (1.5) is **tight**. The sieve and the linear algebra both
cost exactly the budget \(C\); the relation supply is the row that
determines \(C\). This matters: speeding up linear algebra or sieving
alone cannot lower these constants, because the supply constraint is
independent of those costs. The only ways to lower \(C\) are

* more relations per smoothness test (larger \(\eta\)),
* a smaller norm height (smaller \(A\) or \(\delta v\)),
* a better smoothness law than Dickman, or
* a different problem or scale (special form, finite field, batch, or a
  method whose natural scale is not \(L[1/3]\)).

The rest of the note evaluates each of these.

---

## 2. Calibration: the three \(L[1/3]\) constants

### 2.1 GNFS: \(1.923\)

Set \(\eta=0\), \(r=a=c=C/2\), \(v=C/2\). Then (1.5) is
\[
C-s_R-s_A\ge \frac C2
\quad\Longleftrightarrow\quad
\frac C2\ge \frac{2}{3\delta C}
+\frac{2(1/\delta+\delta C/2)}{3C}.
\]
Multiply by \(C\):
\[
\frac{C^2}{2}\ge \frac{4}{3\delta}+\frac{\delta C}{3}.
\]
For fixed \(C\), the right side is minimized over \(\delta\) by
AM–GM:
\[
\frac{4}{3\delta}+\frac{\delta C}{3}
\ge \frac{4\sqrt C}{3},
\]
with equality at \(\delta=2/\sqrt C\) (equivalently \(\delta=3C/4\) at the
final optimum). Hence
\[
\frac{C^2}{2}\ge \frac{4\sqrt C}{3}
\quad\Longrightarrow\quad
C^3\ge \frac{64}{9},
\]
so
\[
C_{\mathrm{GNFS}}=\left(\frac{64}{9}\right)^{1/3}
=1.9229994271\ldots .
\]
At the optimum \(\delta=1.4422495703\),
\[
s_R=0.2403749284,\qquad s_A=0.7211247852,\qquad
s_R+s_A=0.9614997135=C/2.
\]
The supply is tight; the algebraic norm height
\(1/\delta+\delta C/2\) is the binding quantity.

### 2.2 MNFS: \(1.9018836\)

Coppersmith's modification keeps the single rational side but uses
\(e^{\eta H}\) algebraic polynomials with the same root \(m\). Set
\[
r=v=\frac C2,\qquad a=\frac{tC}{2},\qquad 0<t\le1,\qquad
\eta=r-a=\frac{C(1-t)}2 .
\]
Then \(c=\max(r,a+\eta)=r=C/2\), and (1.5) becomes
\[
C-a\ge s_R+s_A
=\frac{2}{3\delta C}
+\frac{2(1/\delta+\delta C/2)}{3tC}.
\]
That is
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
C^3\ge
\frac{8(1+t)}{9t^2(1-t/2)^2}.
\tag{2.1}
\]
The logarithmic derivative of the right side has the sign of
\(3t^2+2t-4\), so the unique minimum is at
\[
t_*=\frac{\sqrt{13}-1}{3}=0.8685170918\ldots,
\]
where
\[
C_{\mathrm{MNFS}}^3
=\frac{92+26\sqrt{13}}{27}=6.8794197467\ldots,
\qquad
C_{\mathrm{MNFS}}=1.9018836118\ldots .
\]
At the optimum:
\[
r=v=0.9509418059,\quad
a=0.8259092118,\quad
\eta=0.1250325942,
\]
\[
\delta=1.4017532353,\quad
s_R=0.2500651883,\quad
s_A=0.8259092118=a,
\]
and
\[
s_R+s_A=1.0759744001=C-a.
\]
The algebraic supply is exactly tight, and the per-field algebraic
smoothness loss equals the per-field cutoff exponent. This is the
**binding row**: the algebraic column/relation balance. The gap to
\(1.90\) is
\[
C_{\mathrm{MNFS}}-1.90=0.0018836118\ldots .
\]

### 2.3 SNFS: \(1.526\)

For a special-form \(N=f(m)\) with a small-coefficient \(f\), the
algebraic height has no \(1/\delta\) term: \(A=0\). With a common cutoff
\(r=a=v=C/2\),
\[
s_R=\frac{2}{3\delta C},\qquad
s_A=\frac{\delta C/2}{3C/2}=\frac{\delta}{3},
\]
and (1.5) gives
\[
\frac C2\ge \frac{2}{3\delta C}+\frac{\delta}{3}.
\]
AM–GM over \(\delta\):
\[
\frac C2\ge \frac{2\sqrt2}{3\sqrt C}
\quad\Longrightarrow\quad
C^3\ge \frac{32}{9},
\]
so
\[
C_{\mathrm{SNFS}}=\left(\frac{32}{9}\right)^{1/3}
=1.5262856567\ldots,
\]
with \(\delta=1.1447142426\) and
\(s_R=s_A=0.3815714142=C/2\).

The special-form hypothesis is used twice: a small-coefficient \(f\)
with \(f(m)\equiv0\pmod N\), and the resulting absence of the
\(1/\delta\) algebraic height. Neither is available for a general \(N\).

### 2.4 Why this family bottoms out at \(1.9019\)

Within the ledger (1.1)–(1.5):

* \(\eta=0\) is GNFS, \(C\ge1.923\).
* \(\eta>0\) with one rational side is MNFS; the exact one-parameter
  optimisation gives \(C\ge1.9018836\).
* A **rational fan** is impossible. If \(x-m_i\) is a rational
  polynomial with \(m_i\equiv m\pmod N\) and \(|m_i|\le e^{DH/\delta}\),
  then \(m_i\) is the unique representative of its class modulo \(N\) in
  that range, so all \(m_i\) coincide. A rational polynomial with a
  large representative \(m_i=m+kN\) has rational value
  \(a-bm_i\asymp e^{(v+O(1))DH}\), losing the small-height advantage.
  Hence the rational side is unique and the fan can only be algebraic.
* A **two-sided fan** therefore reduces to the one-sided case.
* A **mixed-degree algebraic fan** does not improve the leading
  constant: the per-field height is \(N^{1/d}\), the best degree
  dominates the column/supply balance, and the optimisation over the
  degree returns the single-degree MNFS optimum. This last bullet is a
  heuristic model statement, not a theorem; it is the standard reading
  of the fan construction.
* **Fixed-degree** variants are not in this family at all; they have
  \(C=\Theta(\sqrt D)\) (Section 4.4), which is \(L[1/2]\)-scale.

Thus \(1.9018836\) is the floor of the standard single-rational-side
algebraic-sieve accounting. It is above \(1.90\).

---

## 3. The cubic sieve

### 3.1 The identity

The cubic sieve is due to Reyneri and is described in
Coppersmith–Odlyzko–Schroeppel §7 and Lenstra–Lenstra §4.E. It uses a
cubic congruence
\[
b^3\equiv a^2c\pmod n,\qquad b^3\ne a^2c,
\tag{3.1}
\]
with small \(a,b,c\), and the polynomial identity
\[
(au+b)(av+b)(a(-u-v)+b)
=-a^3uv(u+v)-a^2b(u^2+v^2+uv)+b^3
\]
\[
\equiv a^2\Bigl(-auv(u+v)-b(u^2+v^2+uv)+c\Bigr)\pmod n .
\tag{3.2}
\]
The COS form is the same identity with the roles of the cube and square
interchanged: \(a^3\equiv b^2c\pmod p\) and
\[
(a+ub)(a+vb)(a+wb)\equiv b^2\bigl(c+(uv+uw+vw)a+uvw\,b\bigr),
\]
where \(u+v+w=0\). Either way, a smooth value on the right gives a
relation among the logs of the three linear terms and the factor-base
primes.

The crucial feature is that \(a,b,c\) are **polynomial-size**,
\(\asymp n^{1/3}\), while the box variables \(u,v\) are chosen
subexponentially. Then the right side is
\[
\asymp n^{1/3}\cdot L_{1/2}^{O(\alpha)},
\]
i.e. its logarithm is dominated by \(\frac13\log n\), not by the box.
This is what produces an \(L[1/2]\) method rather than an \(L[1/3]\)
one.

### 3.2 First-principles constant: \(L[1/2,\sqrt{2/3}]\)

Use the \(L[1/2]\) scale
\[
L_{1/2}=\exp\!\bigl(\sqrt{\log n\log\log n}\bigr),
\]
and write the box and the factor-base cutoff as
\[
M=B_0=L_{1/2}^{\beta}.
\]
The number of triples \((u,v,w)\) with \(u+v+w=0\) and
\(|u|,|v|,|w|\le M\) is
\[
M^2=L_{1/2}^{2\beta}.
\]
The smooth value is
\[
R\asymp n^{1/3}L_{1/2}^{3\beta}
\]
(the \(n^{1/3}\) term dominates because
\(\log n\gg\sqrt{\log n\log\log n}\)). Its smoothness over
\(B_0=L_{1/2}^{\beta}\) has
\[
u_s=\frac{\log R}{\log B_0}
=\frac{1}{3\beta}\sqrt{\frac{\log n}{\log\log n}}+O(1),
\]
so
\[
-\log\rho(u_s)\sim u_s\log u_s
\sim \frac{1}{6\beta}\log L_{1/2}.
\]
Thus the relation count is
\[
L_{1/2}^{\,2\beta-1/(6\beta)}.
\]
The unknowns are the \(L_{1/2}^{\beta}\) factor-base primes plus the
\(L_{1/2}^{\beta}\) linear terms \(au+b\), so the column count is
\(L_{1/2}^{\beta}\). The supply condition is
\[
2\beta-\frac{1}{6\beta}\ge \beta
\quad\Longleftrightarrow\quad
\beta^2\ge \frac16
\quad\Longleftrightarrow\quad
\beta\ge \frac1{\sqrt6}.
\]
The running time is the maximum of the scan \(L_{1/2}^{2\beta}\) and the
sparse solve \(L_{1/2}^{2\beta}\), i.e.
\[
C=2\beta,
\]
minimized at \(\beta=1/\sqrt6\):
\[
C_{\mathrm{cubic}}=\frac{2}{\sqrt6}
=\sqrt{\frac23}=0.8164965809\ldots .
\]
At the optimum
\[
\beta=\frac1{\sqrt6}=0.4082482905,\qquad
\text{smoothness loss}=\frac{1}{6\beta}=\frac1{\sqrt6}=\beta,
\]
and the relation exponent is
\(2\beta-1/(6\beta)=\beta\), exactly the column exponent. The binding
row is the **supply/smoothness balance**; the scan and the linear
algebra tie at \(2\beta\).

This is the constant in Odlyzko's survey: the cubic sieve gives
"a discrete logarithm algorithm and a factorization algorithm with
running time \(L(2/3)^{1/2}=L\,0.8164\ldots\)" for the first phase,
conditional on the cubic congruence. The second phase of the discrete
logarithm algorithm is asymptotically as slow as the first, so the total
remains \(L[1/2,\sqrt{2/3}]\). It is an improvement over the linear
sieve's \(L[1/2,1]\) and the basic index calculus's
\(L[1/2,\sqrt{5/2}]=L[1/2,1.581]\), but it is still an \(L[1/2]\)
method; it does not compete with the \(L[1/3]\) NFS for large \(N\).

### 3.3 The open construction

The constant above is conditional on (3.1). Lenstra–Lenstra state the
construction as an **open problem**. In their normalization,
\[
|a|,|b|,|c|\le n^{2\beta^2},\qquad \beta<\tfrac12,
\tag{3.3}
\]
and the congruence \(b^3\equiv a^2c\pmod n\), \(b^3\ne a^2c\), implies
that at least one of \(|a|,|b|,|c|\) is at least \((n/2)^{1/3}\), hence
\[
\beta\ge \sqrt{\frac16-\frac{\log_n2}{6}}
=\frac1{\sqrt6}+o(1).
\tag{3.4}
\]
So the objects are at least cube-root size; they are **not**
\(L[1/3]\)-small. At the boundary \(\beta=1/\sqrt6\) we have
\(2\beta^2=\frac13\), i.e. \(a,b,c\asymp n^{1/3}\), exactly the cubic
sieve, and the constant is \(\sqrt{2/3}\).

For a general \(n\), finding such \(a,b,c\) efficiently is the open
problem. What is known:

* If \(n=b^3-c\) with \(c=O(n^{1/3})\), then \(a=1\),
  \(b^3\equiv c\pmod n\), and (3.1) holds. This is Reyneri's special
  case, "numbers close to perfect cubes."
* The same works for some Cunningham numbers \(y^m\pm1\) with a cubic
  structure; the method "applies only to numbers of a special form,
  including Cunningham numbers."
* For a general composite \(n\), the congruence is not guaranteed, the
  ring \(\mathbb Z/n\mathbb Z\) is not a field, and the relation/rank
  argument is not the same as over \(\mathbb F_p\).

Thus there is no general-\(N\) cubic-sieve algorithm, heuristic or
otherwise. The \(0.816\) is the constant of a **conditional special-form
method**, not of a general factoring algorithm.

### 3.4 Discrete logarithms versus integer factoring

The cubic sieve is primarily a discrete-logarithm algorithm in
\(\mathbb F_p\): it computes the logs of the factor base and the linear
terms, then individual logs. The same identity also yields a factoring
algorithm if the congruence holds modulo a composite \(n\): one collects
relations, forms a square congruence \(x^2\equiv y^2\pmod n\), and takes
a gcd.

Odlyzko's summary is precise: if one can find \(a,b,c=O(p^{1/3+\varepsilon})\)
with \(a^3\equiv b^2c\pmod p\), \(a^3\ne b^2c\), then "one obtains a
discrete logarithm algorithm and a factorization algorithm with running
time \(L(2/3)^{1/2}\)"; and "any algorithm for constructing \(a,b,c\)
satisfying (7.3) would help about equally in factoring integers and
computing discrete logarithms." The primitive is **shared**; it is not a
reduction of factoring to discrete logarithms.

The invalid transfer is the following chain:

> "The cubic sieve solves discrete logarithms in \(L[1/2,0.816]\).
> Discrete logarithms are at least as hard as factoring. Therefore
> factoring general \(N\) is in \(L[1/3,0.816]\), below \(1.90\)."

Every step is wrong or unsupported:

1. **Scale.** The cubic sieve is \(L[1/2,0.816]\), not
   \(L[1/3,0.816]\). These are different asymptotic scales. For
   \(\log N=10^6\), \(L[1/3,1.90]\) has exponent \(1094\), while
   \(L[1/2,0.816]\) has exponent \(3035\); the latter is vastly larger.
   The numerical comparison \(0.816<1.90\) is meaningless across
   scales. (See the table in §3.5.)
2. **Reduction does not change the scale.** The usual heuristic is that
   discrete logarithms are at least as hard as factoring, so a *general*
   DL algorithm would also factor. But a reduction from factoring to DL
   cannot turn an \(L[1/2]\)-scale DL algorithm into an \(L[1/3]\)-scale
   factoring algorithm; the exponent scale is preserved, not improved.
   The cubic sieve's \(L[1/2,\sqrt{2/3}]\) remains \(L[1/2]\) after any
   such reduction.
3. **Construction.** The DL algorithm is itself conditional on
   \(a^3\equiv b^2c\pmod p\) with small \(a,b,c\). For general \(p\)
   this is open; for composite \(N\) it is no better, and the field
   structure is absent.
4. **Generality.** The only unconditional cases are special forms
   (\(N\) close to a cube, some Cunningham numbers). A special-form
   algorithm is not a general-\(N\) algorithm.

### 3.5 The scale error, quantitatively

The following table compares the exponents
\(1.90\,H\) (an \(L[1/3,1.90]\) method) and
\(\sqrt{2/3}\sqrt{n\log n}\) (the cubic sieve), for
\(n=\log N\). The entry is the exponent in the exponential.

| \(\log N\) | \(L[1/3,1.90]\) exponent | \(L[1/2,0.816]\) exponent | difference |
|---:|---:|---:|---:|
| \(10^3\) | 68.91 | 67.86 | \(-1.05\) |
| \(10^4\) | 179.9 | 247.8 | \(+67.9\) |
| \(10^6\) | 1094 | 3035 | \(+1941\) |
| \(10^9\) | \(1.433\cdot10^4\) | \(1.175\cdot10^5\) | \(1.03\cdot10^5\) |

The cubic sieve is slightly cheaper only at toy sizes
(\(\log N\lesssim 1100\)); for cryptographic sizes it is
astronomically worse. The crossover solves
\[
\sqrt{2/3}\sqrt{n\log n}=1.90\,n^{1/3}(\log n)^{2/3}
\quad\Longrightarrow\quad
n\approx\left(\frac{1.90}{\sqrt{2/3}}\right)^6\log n
\approx159\log n,
\]
i.e. \(\log N\approx1100\). This is exactly why quoting \(0.816\) as a
"constant below \(1.90\)" is a scale error: the smaller number belongs
to the larger scale.

### 3.6 Fixed-degree obstruction: why "cubic" cannot be \(L[1/3]\)

The cubic sieve's polynomial factor \(n^{1/3}\) is not an accident. It
is the rational height of a fixed degree-\(3\) algebraic method. For a
fixed degree \(d\), \(m=N^{1/d}\) and
\[
A=\frac{D}{d},\qquad \delta=\frac dD .
\]
With the common cutoff \(r=a=v=C/2\),
\[
s_R=\frac{2D}{3dC},\qquad
s_A=\frac{2D}{3dC}+\frac{d}{3D}
\]
(the last term is the algebraic height \(\delta v=dC/(2D)\) divided by
\(3a\)). The supply (1.5) gives
\[
\frac C2\ge \frac{4D}{3dC}+\frac{d}{3D}
\quad\Longrightarrow\quad
C^2\gtrsim \frac{8D}{3d}
\quad\Longrightarrow\quad
C=\Theta(\sqrt D)\to\infty .
\]
For SNFS (\(A=0\)) the same calculation gives
\(C^2\gtrsim4D/(3d)\), still \(\Theta(\sqrt D)\).

Numerically, for \(d=3\):
\[
C\approx\sqrt{\frac{8D}{9}}
=2.98,\ 9.43,\ 29.81
\quad\text{for }D=10,\ 100,\ 1000,
\]
and the SNFS analogue is \(2.11,6.67,21.08\). These are not constants;
they grow without bound. The runtime is
\[
e^{\Theta(\sqrt D\,H)}
=\exp\bigl(\Theta(\sqrt{\log N\log\log N})\bigr),
\]
which is \(L[1/2,\Theta(1)]\), not \(L[1/3,\text{const}]\).

The NFS escapes this by taking \(d=\delta D\) with \(\delta\) constant,
so the rational height is \(1/\delta\) on the \(DH\) scale and the
\(\sqrt D\) growth is absorbed into the optimization. A fixed cubic
polynomial cannot do that. This is the precise sense in which the
"cubic sieve" is not an \(L[1/3]\) method: it is a fixed-degree method,
and fixed degree is \(L[1/2]\).

(Some secondary accounts attach \(3^{2/3}=2.080\) to a cubic-field
variant. Even taken at face value that is larger than GNFS's \(1.923\),
so it is not a route below \(1.90\). The primary COS/Reyneri analysis
gives \(\sqrt{2/3}\) in the \(L[1/2]\) scale.)

---

## 4. The other algebraic-sieve variants

### 4.1 SNFS: \(1.526\), special form only

Derived in §2.3. The \(1/\delta\) algebraic height is removed by the
small coefficients of \(f\). For a general \(N\), the base-\(m\)
expansion has coefficients \(\asymp m=N^{1/d}\), so the same algorithm
has \(A=1/\delta\) and the constant \(1.923\), not \(1.526\). The SNFS
constant is **not** a general-\(N\) constant.

### 4.2 FFS: \(1.526\), finite fields only

The function field sieve works in \(\mathbb F_{q^n}\) with a polynomial
basis. The algebraic norm is a polynomial of small degree over
\(\mathbb F_q\), so the SNFS-like small-coefficient saving applies and
the heuristic constant is again
\((32/9)^{1/3}=1.526286\ldots\). For \(\mathbb Z/N\mathbb Z\) there is no
polynomial-basis representation with small coefficients; the analogue of
the algebraic norm is the NFS norm with height \(1/\delta\). The
transfer is invalid. (The FFS is a genuine \(L[1/3]\) algorithm, but for
a different problem.)

### 4.3 Factory and batch: \(1.639\) and \(1.793\), amortised

These are real improvements, but not per-input worst-case bounds.

* **Coppersmith's factorization factory**: a precomputation of about
  \(2.007\), then about \(1.639\) per further integer in the batch. For
  one input the cost is the precomputation, not \(1.639\).
* **Fan Factories (2025)**: shared precomputation costing about one
  ordinary factorization (\(1.923\)), then \(1.793\) per target. The
  single-input MNFS benchmark remains \(1.9019\).

The \(1.639\) and \(1.793\) are amortised over many targets; they do not
give a general-\(N\) per-input constant below \(1.90\). For a single
adversarial input, the precomputation is charged.

### 4.4 Pollard's cubic integers: \(L[1/2]\) or worse, special form

Pollard's "factoring with cubic integers" uses the field
\(\mathbb Q(z)\), \(z^3=-k\), for \(n=x^3+k\). The algebraic norm is a
cubic form \(a^3-kb^3\), independent of \(n\); the rational value is
\(a+bx\asymp B n^{1/3}\). Balancing the two gives \(B\asymp n^{1/6}\)
and values \(\asymp n^{1/2}\), so the method is \(L[1/2]\)-scale. It is
a special-form method for \(n=x^3+k\), not a general-\(N\) algorithm,
and it has "never proved to be of more than theoretical interest."

### 4.5 Large-prime, special-\(q\), and lattice variants: \(o(1)\) only

Single/double large-prime variations, special-\(q\) sieving, and the
lattice sieve change the \(o(1)\) in the exponent and the practical
constant; they do not change the leading \(1.923\) or \(1.9019\).
They are not routes below \(1.90\) in the asymptotic accounting.

### 4.6 The \(r\ge3\) terminal box: \(1.817\), model-relative

This is a **terminal-step** device, not a relation-collection algebraic
sieve. In the paper's terminal-step accounting, a box of dimension \(r\)
gives
\[
c\ge\left(\frac{128(1+H)\rho m^2}{9r}\right)^{1/3}.
\]
Under the paper's norm growth (\(\rho=1\)) and the \(g\ge1\) box guard:
\(r=2\) gives \(1.922999\), and \(r\ge3\) saturates at
\[
6^{1/3}=1.8171205928\ldots .
\]
The unguarded \(r=3\) value \((128/27)^{1/3}=1.6798947332\) and the
\(r=4\) value \((32/9)^{1/3}=1.5262856567\) use a thin box where the
point count fails for individual lattices. The existence of an explicit
\(r\ge3\) terminal form with the required norm growth is open; the
result is a statement about the cost model, not a realised algorithm.
The r44 headline \(1.9431417\) is above \(1.923\), and the terminal row
is not its binding row, so lowering the terminal floor does not lower
the headline.

This is not a counterexample to "no general-\(N\) per-input constant
below \(1.90\)": it is a conditional terminal-step floor, with the
realisation and the thin-box supply both open.

---

## 5. Verdict

| Method | Scale | Constant | General \(N\)? | Status |
|---|---|---:|---|---|
| GNFS | \(L[1/3,c]\) | \(1.922999\) | yes | heuristic |
| **MNFS** | \(L[1/3,c]\) | **\(1.901884\)** | **yes** | **heuristic; best per-input known** |
| SNFS | \(L[1/3,c]\) | \(1.526286\) | no (special form) | heuristic |
| FFS | \(L[1/3,c]\) | \(1.526286\) | no (finite fields) | heuristic |
| Cubic sieve | \(L[1/2,c]\) | \(0.816497\) | no (conditional/special form) | open construction |
| Pollard cubic integers | \(L[1/2,c]\) | \(\ge0.816\) | no (\(n=x^3+k\)) | special form |
| Fixed-degree NFS (\(d=3\)) | \(L[1/2,\Theta(1)]\) | no constant (\(C\sim\sqrt D\)) | yes but not \(L[1/3]\) | worse than GNFS |
| Factory | amortised | \(1.639\) | batch only | not per-input |
| Fan Factories | amortised | \(1.793\) | batch only | not per-input |
| \(r\ge3\) terminal box | model | \(1.817\) | open | not realised |
| r44 ledger | \(L[1/3,c]\) | \(1.943142\) | yes | conditional upper bound |

**Answer to the question.** No known general-\(N\), per-input
algebraic-sieve variant gives \(L[1/3,c]\) with \(c<1.90\). The closest
is MNFS at \(1.9018836\), which is supply-bound and misses \(1.90\) by
\(0.0018836\). The cubic sieve is not an \(L[1/3]\) method: it is
\(L[1/2,\sqrt{2/3}]\), conditional on a cubic congruence that is open
for general \(N\), and special-form for the cases where it is known.
The sub-\(1.90\) numbers are all scope or scale errors: SNFS/FFS are
special-form/finite-field, the factory/batch constants are amortised,
and the terminal-box value is a model-relative floor.

**What would be needed for a genuine sub-\(1.90\) general-\(N\)
constant.** One of:

1. a relation source with a larger fan exponent \(\eta\) at the same
   per-field cutoff, i.e. more algebraic polynomials per unit height and
   cost than Coppersmith's construction;
2. a per-field algebraic norm smaller than \(1/\delta+\delta v\) for
   general \(N\) (the SNFS saving, which is special-form only);
3. a smoothness law better than Dickman for the relevant values;
4. a construction of the cubic congruence \(b^3\equiv a^2c\pmod N\) for
   general \(N\) with \(a,b,c\asymp N^{1/3}\)—but even then the cubic
   sieve would be \(L[1/2,0.816]\), not \(L[1/3,0.816]\), and therefore
   asymptotically slower than GNFS;
5. a batch/factory setting, where the per-target cost is amortised over
   a precomputation (not a per-input bound).

None of these is known. The obstruction for the cubic sieve is
particularly clean: its polynomial factor \(N^{1/3}\) forces the
\(L[1/2]\) scale, and its cubic congruence is an open Diophantine
construction.

---

## 6. Reproduction

The constants and equality points were checked with the following
script (Python 3; no repository files touched).

```python
import math
rt = math.sqrt

# GNFS
Cg = (64/9)**(1/3); dg = 3*Cg/4
sRg = 2/(3*dg*Cg); sAg = 2*(1/dg + dg*Cg/2)/(3*Cg)
assert abs(Cg/2 - (sRg+sAg)) < 1e-12
print("GNFS", Cg, dg, sRg, sAg, Cg/2)

# MNFS
t = (rt(13)-1)/3
Cm = ((92+26*rt(13))/27)**(1/3)
dm = rt(2*(1+t)/Cm)
r = Cm/2; a = t*Cm/2; eta = r-a
sRm = 2/(3*dm*Cm); sAm = 2*(1/dm + dm*Cm/2)/(3*t*Cm)
assert abs(Cm-a - (sRm+sAm)) < 1e-12
print("MNFS", t, Cm, dm, r, a, eta, sRm, sAm, Cm-a)
print("gap to 1.90", Cm-1.90)

# SNFS
Cs = (32/9)**(1/3); ds = rt(2/Cs); b = Cs/2
sRs = 1/(3*ds*b); sAs = ds*Cs/2/(3*b)
assert abs(b - (sRs+sAs)) < 1e-12
print("SNFS", Cs, ds, sRs, sAs, b)

# cubic sieve
beta = 1/rt(6); Cc = 2*beta
assert abs(Cc - rt(2/3)) < 1e-15
print("CUBIC", beta, Cc, 1/(6*beta), 2*beta - 1/(6*beta))

# scale comparison
for n in [1e3, 1e4, 1e6, 1e9]:
    H = n**(1/3)*math.log(n)**(2/3)
    E13 = 1.90*H
    E12 = rt(2/3)*math.sqrt(n*math.log(n))
    print("scale", n, E13, E12, E12-E13)

# fixed-degree d=3
for D in [10, 100, 1000]:
    print("fixed d=3, D=", D, rt(8*D/9), rt(4*D/9))
```

The assertions reproduce the four equality points:
GNFS \(s_R+s_A=C/2\), MNFS \(s_R+s_A=C-a\), SNFS
\(s_R+s_A=C/2\), and the cubic sieve
\(2\beta-1/(6\beta)=\beta\).

---

## 7. References

* D. Coppersmith, A. M. Odlyzko, R. Schroeppel, *Discrete logarithms in
  \(GF(p)\)*, Algorithmica **1** (1986), 1–15. (The cubic sieve of
  Reyneri is in §7; the \(L(2/3)^{1/2}=L\,0.8164\ldots\) constant is
  stated there and in Odlyzko's survey.)
* A. M. Odlyzko, *Discrete logarithms in finite fields and their
  cryptographic significance*, Advances in Cryptology — EUROCRYPT '84,
  Lecture Notes in Comput. Sci. **209** (1985), 224–314. (The cubic
  congruence \(a^3\equiv b^2c\pmod p\), the \(L[1/2,\sqrt{2/3}]\)
  constant, and the statement that any construction of \(a,b,c\) helps
  factoring and discrete logarithms about equally.)
* A. K. Lenstra, H. W. Lenstra, Jr., *Algorithms in number theory*,
  Chapter 12 in Handbook of Theoretical Computer Science, Vol. A
  (1990), 673–715. §4.E states the cubic sieve as an open problem:
  \(|a|,|b|,|c|\le n^{2\beta^2}\), \(\beta<1/2\),
  \(b^3\equiv a^2c\pmod n\), and the resulting
  \(L_n[s]\), \(s\ge\sqrt{2/3}\), with \(L_n[\beta]=L_n[1/2,\beta]\).
* J. M. Pollard, *Factoring with cubic integers*, in *The Development
  of the Number Field Sieve*, Lecture Notes in Math. **1554** (1993),
  4–10. (The cubic-field special-form method for \(n=x^3+k\).)
* A. K. Lenstra, H. W. Lenstra, Jr., M. S. Manasse, J. M. Pollard,
  *The number field sieve*, ibid., 11–42. (The \(L[1/3]\) framework and
  the SNFS constant.)
* D. Coppersmith, *Modifications to the number field sieve*,
  J. Cryptology **6** (1993), 169–180. (MNFS;
  \(((92+26\sqrt{13})/27)^{1/3}=1.9018836\ldots\).)
* J. P. Buhler, H. W. Lenstra, Jr., C. Pomerance, *Factoring integers
  with the number field sieve*, Lecture Notes in Math. **1554** (1993),
  50–94. (GNFS \(1.923\), SNFS \(1.526\), and the norm/smoothness
  accounting.)
* J. Lee, R. Venkatesan, *Rigorous analysis of a randomised number
  field sieve*, J. Number Theory **187** (2018), 92–159;
  arXiv:1805.08873. (Randomised square-congruence bounds at \(1.923\)
  and, in Remarks 2.7/4.4, at \(1.9019\); fruitfulness remains
  conditional.)
* Internal: `research/coppersmith-mnfs-constant.md` (full MNFS
  derivation and the \(t_*\) optimization), `research/terminal-dimension-barrier.md`
  (the \(r\ge3\) terminal-box accounting and its open status),
  `research/faster-factoring-landscape.md` (the landscape table and the
  survey request), `research/cogentic-mnfs-sign-map.md` (Fan Factories
  and the single-input MNFS benchmark).

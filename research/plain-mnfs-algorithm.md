# A complete plain MNFS fixed program in \(L[1/3,c]\) units

**Status.** Paper-level algorithm design, not a Lean development and not a
proved factoring bound. This note writes the plain multiple number field
sieve (MNFS) as one fixed program: a shared rational side \(x-m\), a fan
\(f^{(j)}=f_N+j(x-m)\) with a common root modulo \(N\), a rational sieve,
batch algebraic smoothness testing, one binary matrix, Montgomery square
roots, and a gcd. It derives every cost row in \(L_N[1/3,c]\) units and
recovers

\[
C_*=\left(\frac{92+26\sqrt{13}}{27}\right)^{1/3}
   =1.9018836118\ldots .
\]

The derivation is an infimum of the charged ledger under the assumptions
H0–H4 stated in §10. It is not a theorem about factoring.

No r44 auxiliary bank, ECM private screen, residual timer, or shared-base
two-timer is used or charged. Those rows belong to a different, field-local
device; importing them would change the algorithm and is outside this note.
The coefficient below is the standalone plain-MNFS coefficient.

**Main result.** Under H0–H4, the program factors a composite \(N\) in
expected time

\[
T(N)=e^{(C_*+o(1))H}=L_N[1/3,C_*],
\qquad
H=(\log N)^{1/3}(\log\log N)^{2/3},
\]

with the optimal exponents, after the mandatory factor-two surplus (6.2),
attaining the budget
\(C_*+\frac{\log2+\delta_0}{H}+O(1/D)+o(1)\) for any fixed
\(\delta_0>0\). The extra \(\log2/H\) is the two-block column surplus; it is
lower order and does not change the coefficient. The binding rows are the
rational scan \(2v\) and the sparse solve \(2c\), both with coefficient
\(C_*\); the finite scan carries the \(o(1)\) surplus. The algebraic test
row is slack by \(f_*=0.1250326\ldots\).

If a step is removed, the first failing row is identified in §10.2. In the
plain program as specified, there is no coefficient-level failing row. The
only exact-parameter failure is the factor-two row/column count in §9.4,
repaired at cost \(o(1)\) in the coefficient.

---

## 1. Notation and the shape of the ledger

Write

\[
H=(\log N)^{1/3}(\log\log N)^{2/3},
\qquad
D=\left(\frac{\log N}{\log\log N}\right)^{1/3},
\]

so that \(H=D\log\log N\), \(DH=L_N[2/3]\), and \(\log N=D^2H\). A row with
exponent \(x\) means a cost \(e^{(x+o(1))H}=L_N[1/3,x]\). A quantity measured
on the \(DH=L[2/3]\) scale has an ordinary height coefficient; a smoothness
loss is measured on the \(H=L[1/3]\) scale.

The program parameters are:

| Symbol | Meaning | Scale |
|---|---|---|
| \(d=\delta D\) | common degree of the algebraic polynomials | \(D\) |
| \(m\) | common rational root, \(m=\lfloor N^{1/d}\rfloor\) | \(e^{(D/\delta)H}\) |
| \(A=e^{vH}\) | sieve box coordinate bound | \(L[1/3,v]\) |
| \(B_1=e^{rH}\) | rational smoothness bound | \(L[1/3,r]\) |
| \(B_2=e^{aH}\) | per-field algebraic smoothness bound | \(L[1/3,a]\) |
| \(k=e^{fH}\) | number of fields in the fan | \(L[1/3,f]\) |
| \(C\) | budget coefficient of the full sweep | \(L[1/3,C]\) |

The box is

\[
\mathcal B=\{(a,b):\ 1\le b\le A,\ |a|\le A,\ \gcd(a,b)=1\},
\qquad |\mathcal B|=e^{(2v+o(1))H}.
\]

All fields have the same degree \(d\). This is forced by the shared rational
side: the same \(m\) must be a root of every \(f^{(j)}\) modulo \(N\), and the
base-\(m\) construction gives one degree. Different degrees would require
different rational sides and separate tables; the maximum over the groups
then dominates, so a heterogeneous fan cannot improve the coefficient
(§2.4).

The four exponents of interest are \(v,r,a,f\). The column exponent is

\[
c=\max(r,\ a+f).
\]

The two blocks of the matrix are the rational primes up to \(B_1\) and the
algebraic prime ideals up to \(B_2\) in each of the \(k\) fields. At the
optimum \(a+f=r\), so both blocks have exponent \(r\), and
\(c=r\). The sparse solve charges \(2c=2r\). The fan exponent cancels from
the necessary supply inequality, leaving the single budget inequality
\(C\ge a+s_R+s_A\); the full derivation is in §9.

---

## 2. Parameters, field sizes, and the fan exponent

### 2.1 The optimization variables

Let

\[
s_R=\frac{1}{3\delta r},
\qquad
\sigma=\frac1\delta+\delta v,
\qquad
s_A=\frac{\sigma}{3a}
=\frac{1/\delta+\delta v}{3a}.
\]

Here \(s_R\) is the Dickman loss for the rational norm of size
\(L_N[2/3,1/\delta]\) with cutoff \(B_1=e^{rH}\), and \(s_A\) is the per-field
loss for the algebraic norm of size \(L_N[2/3,\sigma]\) with cutoff
\(B_2=e^{aH}\). The \(1/3\) is the standard conversion
\(\log D\sim\frac13\log\log N\), \(D\log\log N=H\).

The relation supply and the three budget rows are

\[
2v-s_R-s_A+f\ge c,
\tag{S}
\]

\[
C\ge 2v,
\qquad
C\ge 2v-s_R+f,
\qquad
C\ge 2c.
\tag{B}
\]

The first is the supply row, the second the rational scan, the third the
batch algebraic test, and the fourth the sparse solve. At the optimum the
fan exponent satisfies \(f=r-a\), so \(c=r\) and the fan's \(+f\) in the
supply cancels the \(+f\) in \(c\). This is the entire MNFS gain.

### 2.2 The optimal tuple

The exact optimization in §9 gives

\[
t_*=\frac{\sqrt{13}-1}{3}=0.8685170918\ldots,
\qquad
a_*=\frac{t_*C_*}{2}=0.8259092118\ldots,
\]

\[
r_*=v_*=\frac{C_*}{2}=0.9509418059\ldots,
\qquad
f_*=r_*-a_*=\frac{C_*(4-\sqrt{13})}{6}=0.1250325942\ldots,
\]

\[
\delta_*=\sqrt{\frac{2(1+t_*)}{C_*}}=1.4017532353\ldots,
\qquad
d_*=\delta_*D.
\]

The derived losses are

\[
s_R=\frac{2}{3\delta_*C_*}=0.2500651883\ldots,
\qquad
s_A=\frac{1/\delta_*+\delta_*C_*/2}{3a_*}=0.8259092118\ldots=a_*.
\]

The exact identities at the optimum are

\[
s_A=a_*,
\qquad
s_R=2f_*,
\qquad
2a_*+f_*=C_*-f_*,
\qquad
2v_*-s_R-s_A+f_*=r_*.
\]

The last says the supply is exactly \(e^{r_*H}\) relations, which is the
column exponent \(c=r_*\); the exact two-block count is discussed in §6.3
and §9.4.

### 2.3 Why \(k\) must be exponential

The fan exponent \(f\) is free in the necessary supply inequality because
\(+f\) in the yield and \(+f\) in the column term cancel. But it is not free
in the actual supply: the fan must produce the \(+f\) relations. The exact
trade-off is

\[
C^3=F(t)=\frac{32(1+t)}{9t^2(2-t)^2},
\qquad
f=C\,\frac{1-t}{2},
\qquad 0<t\le1,
\tag{2.1}
\]

with \(t=2a/C\). The map \(t\mapsto f\) is a decreasing bijection onto
\([0,\infty)\), and \(C(f)\) is U-shaped with minimum \(C_*\) at
\(f=f_*\). For a finite number of fields, \(k=O(1)\), the fan exponent is
\(f=(\log k)/H=o(1)\), and (2.1) gives the common-cutoff value

\[
C(0)=\left(\frac{64}{9}\right)^{1/3}=1.9229994271\ldots .
\]

Thus a polynomial or any subexponential fan has coefficient \(1.923\); a
fixed improvement requires \(\log k=\Theta(H)\), i.e.
\(k=e^{\Theta(H)}\). The optimum is \(k_*=e^{f_*H}\). A table of the
interpolation is:

| \(f\) | \(t\) | \(C(f)\) |
|---:|---:|---:|
| 0 | 1 | 1.9229994271 |
| 0.05 | 0.9476319043 | 1.9095596018 |
| 0.10 | 0.8948886451 | 1.9027440018 |
| 0.12 | 0.8738116249 | 1.9019184604 |
| **0.1250325942** | **0.8685170918** | **1.9018836119** |
| 0.15 | 0.8423329170 | 1.9027433903 |
| 0.20 | 0.7905374996 | 1.9096496947 |

The curve is flat near the minimum, but the minimum is not a finite-\(k\)
artifact: it is the \(f=r-a\) equality point.

### 2.4 Field sizes and heterogeneous fans

All fields have degree \(d=\delta D\). A fan with different degrees would
need different \(m\)'s and different rational tables. If one pays for
separate tables, the total cost is the maximum over the degree groups, and
the best group alone dominates. For a common degree but unequal cutoffs
\(a_i\) and group counts \(e^{f_iH}\), write
\(K=(1/\delta+\delta v)/3\), so \(s_{A,i}=K/a_i\). With
\(Y=\operatorname{logsumexp}_i(f_i-s_{A,i})\) and
\(a_i+f_i\le c\) for every \(i\), the concentration lemma of
`mnfs-k-optimization.md` §4 gives

\[
Y\le c-\min_i(a_i+s_A(a_i))+o(H),
\]

where the \(o(H)\) absorbs the logarithm of the number of distinct cutoffs.
The supply row \(2v-s_R+Y\ge c\) then implies
\(2v\ge s_R+a_*+s_A(a_*)\) for the minimizing \(a_*\), which is the
homogeneous single-cutoff inequality. Hence no heterogeneous fan, cluster
of cutoffs, or unequal field sizes beats the homogeneous fan. The optimum is
all fields at the same \(a_*\), with counts saturating \(a_*+f_i=c\).

The field size itself is \(d=\delta_*D\). The discriminant of a degree-\(d\)
field with coefficient height \(m\) is \(N^{O(1)}\), so field setup is
\(e^{o(H)}\) per field. Rounding \(d\) and \(m\) changes \(\delta\) by
\(O(1/D)=o(1)\); the coefficient is unchanged.

---

## 3. The fan and the two sides

### 3.1 Base-\(m\) polynomial

Choose

\[
m=\left\lfloor N^{1/d}\right\rfloor,
\qquad
N=\sum_{i=0}^{d} c_i m^i,
\qquad 0\le c_i<m.
\]

For large \(N\), \(N/m^d<2\), so \(c_d=1\): the base polynomial

\[
f_N(x)=\sum_{i=0}^{d} c_i x^i
\]

is **monic** of degree \(d\), with \(f_N(m)=N\), and all coefficients
bounded by \(m\). Monicity is a design choice, not an accident: it makes
\(\alpha_j\) an algebraic integer, makes
\(F_j(a,b)=b^d f^{(j)}(a/b)\) the exact norm of \(a-b\alpha_j\), and avoids
an extra leading-coefficient factor in the square-root step. The base-\(m\)
expansion costs \(\operatorname{poly}(\log N)=e^{o(H)}\).

### 3.2 The fan

For \(j=1,\ldots,k\), put

\[
f^{(j)}(x)=f_N(x)+j(x-m).
\]

Then

\[
f^{(j)}(m)=f_N(m)+j(m-m)=N\equiv0\pmod N,
\]

so all \(f^{(j)}\) share the root \(m\) modulo \(N\). Each has degree \(d\)
and leading coefficient \(1\). The coefficient height is at most

\[
(k+1)m,
\]

because the only \(j\)-dependent coefficients are the linear coefficient
\(c_1+j\) and the constant coefficient \(c_0-jm\). For \(j\ne j'\),
\(\gcd(f^{(j)},f^{(j')})\) divides \((j-j')(x-m)\); since
\(f^{(j)}(m)=N\ne0\), \(x-m\) does not divide \(f^{(j)}\), so the gcd is a
constant. Hence the fan is pairwise coprime over \(\mathbb Q\).

If \(f^{(j)}\) is reducible, discard it. The fan size \(k\) in the ledger is
the number of retained irreducible polynomials; generate \(j\) over a range
larger than \(k\) by a constant factor to absorb the discard rate. Under the
standard Hilbert-irreducibility/random-polynomial heuristic, a positive
proportion of the specializations are irreducible, so the retained count is
still \(e^{(f+o(1))H}\). This is H0 in §10; it is not proved effectively.

### 3.3 Norm bounds

For \(|a|,|b|\le A=e^{vH}\),

\[
|a-bm|\le A(1+m)=e^{(1/\delta+o(1))DH},
\]

because \(m=e^{(D/\delta)H}\) dominates \(A=e^{vH}\) on the \(DH\) scale.
Thus the rational height is \(1/\delta\).

For the algebraic side, the term \(F_N(a,b)\) has size at most
\((d+1)m A^d\), and the fan term is
\(j b^{d-1}(a-bm)\), of size at most \(k m A^d\). Hence

\[
|F_j(a,b)|\le (d+1)(k+1)m A^d
=e^{(\sigma+o(1))DH},
\qquad
\sigma=\frac1\delta+\delta v.
\]

The fan index contributes \(\log k=fH=o(DH)\), so it is
\(L_N[2/3,o(1)]\): adding fields does **not** increase the individual
algebraic norm at the \(L[1/3]\) scale. This is the key norm fact. The
factor \(d+1\) and the constants in the coefficient bound are \(e^{o(H)}\)
and do not affect the coefficient.

### 3.4 Cost rows in the construction

The fan generation costs

\[
k\cdot \operatorname{poly}(d,\log N)=e^{(f+o(1))H}=e^{0.1250326\,H},
\]

and the per-field setup (discriminant, order, factorization of the small
primes, character data) costs the same order. The prime-ideal root
precomputation for all \((j,p)\) with \(p\le B_2\) costs

\[
k\,\pi(B_2)\,e^{o(H)}
=e^{(a+f+o(1))H}
=e^{(r+o(1))H}
=e^{0.9509418\,H}.
\]

All three rows are below the scan and the solve. The construction is not a
hidden cost.

---

## 4. The rational side and the scan

### 4.1 Rational sieve

For each prime \(p\le B_1\), the congruence \(a\equiv bm\pmod p\) marks one
residue class in the box. A segmented sieve over \(b=1,\ldots,A\) and
\(|a|\le A\) costs

\[
A^2\sum_{p\le B_1}\frac1p
=e^{2vH+O(\log\log B_1)}
=e^{(2v+o(1))H}.
\tag{4.1}
\]

This is the **scan row** \(2v\). The sieve also factors the surviving
values, because the marks record the prime and its multiplicity. Memory is
\(O(A)\) per segment, not \(O(A^2)\); the scan is time-bound, not
memory-bound.

### 4.2 Rational-smooth pairs

Let

\[
T=\{(a,b)\in\mathcal B:\ a-bm\text{ is }B_1\text{-smooth}\}.
\]

The rational norm has ordinary height \(1/\delta\) on the \(DH\) scale and
cutoff \(r\) on the \(H\) scale, so the Dickman loss is

\[
s_R=\frac{1}{3\delta r}.
\]

Therefore

\[
|T|=|\mathcal B|\,e^{(-s_R+o(1))H}
=e^{(2v-s_R+o(1))H}
=e^{1.6518184\,H}.
\tag{4.2}
\]

The storage row is \(2v-s_R\), below the scan. The rational factorization
of each \(a-bm\) is retained; the sign of \(a-bm\) is a column as well.

The \(A\) factor in \(|a-bm|\le A(1+m)\) is \(e^{vH}\), which is
\(o(DH)\), so it changes \(s_R\) only by \(o(H)\). The dominant height is
\(m=e^{(D/\delta)H}\), as used.

---

## 5. Algebraic smoothness and relation yield

### 5.1 Batch smoothness testing

The algebraic test is the row where an end-to-end design can fail if it is
done naively. The correct primitive is **Bernstein's batch smoothness
test** (the Fan Factories paper uses exactly this):

> Given primes \(P\) and positive integers \(z_1,\ldots,z_K\), let \(n\) be
> the total number of bits of \(\prod_{p\in P}p\) and of the \(z_i\). The
> \(P\)-smooth part of every \(z_i\) can be computed in time
> \(n(\log n)^{O(1)}\).

Apply this to the set of all fan norms

\[
\{|F_j(a,b)|:\ (a,b)\in T,\ 1\le j\le k\},
\qquad
P=\{p\le B_2:\ p\nmid N\}.
\]

There are

\[
K=|T|\,k=e^{(2v-s_R+f+o(1))H}
\]

norms. Each norm has \(O(DH)=e^{o(H)}\) bits: \(\log|F_j|=O(\sigma DH)\)
and \(\log(DH)=O(\log\log N)=o(H)\), so \(DH=e^{o(H)}\) even though
\(DH\gg H\). Hence the total input bit size is

\[
n=e^{(2v-s_R+f+o(1))H}.
\]

The product of the primes up to \(B_2\) has
\(\sum_{p\le B_2}\log_2 p=e^{(a+o(1))H}\) bits. At the optimum
\(a=0.8259<2v-s_R+f=1.7769\), so the prime product is smaller than the
input and does not dominate. Therefore the batch test costs

\[
e^{(2v-s_R+f+o(1))H}
=e^{1.7768510\,H}.
\tag{5.1}
\]

This is the **algebraic test row** \(2v-s_R+f\). It is not
\(2v-s_R+a+f\): the batch algorithm is quasi-linear in the total bit size of
the norms, not in the product of the number of norms and the factor-base
size. The distinction is quantified in §10.2.

The batch test returns the smooth part of each norm. A norm is a relation
precisely when its smooth part equals the norm up to sign. The same
product/remainder tree yields the factorization into primes \(p\le B_2\);
the prime ideal is then determined by the root of \(f^{(j)}\bmod p\) from
the precomputed root table. For \(p\nmid\operatorname{disc}(f^{(j)})\) the
roots are simple and there is at most one prime ideal above \(p\) dividing
\(a-b\alpha_j\); its exponent is the \(p\)-adic valuation divided by the
residue degree. The finitely many primes dividing the discriminant are
handled separately at \(e^{o(H)}\) cost per relation. The extra bookkeeping
is \(e^{o(H)}\) per smooth norm, hence \(e^{(r+o(1))H}\) total, below the
test row.

### 5.2 The affine fan identity

The fan has one additional structural property that is useful for
implementations and for understanding the test row:

\[
F_j(a,b)=F_N(a,b)+j\,(a-bm)\,b^{d-1}
=U+jT,
\]

where \(U=F_N(a,b)\) and \(T=(a-bm)b^{d-1}\) are independent of \(j\).
Thus, for fixed \((a,b)\), the fan norms form an arithmetic progression in
\(j\). For a prime \(p\le B_2\) with \(p\nmid N\):

- if \(p\nmid T\), the congruence \(U+jT\equiv0\pmod p\) has exactly one
  solution \(j\pmod p\);
- if \(p\mid T\), then either \(p\mid(a-bm)\) or \(p\mid b\). In the first
  case \(p\nmid b\) (otherwise \(p\mid a\) and \(\gcd(a,b)>1\)), so
  \(U=F_N(a,b)\equiv b^d f_N(m)=b^dN\not\equiv0\pmod p\) for \(p\nmid N\).
  In the second case \(p\mid b\) and \(p\nmid a\), so the leading term of
  the monic \(F_N\) gives \(U\equiv a^d\not\equiv0\pmod p\). Hence there is
  no solution when \(p\mid T\) and \(p\nmid N\).

So the fan can also be tested by a one-dimensional sieve over \(j\) for each
rational-smooth pair, with at most one solution per prime. The batch test of
§5.1 is the cleaner asymptotic primitive; the affine identity shows why the
fan is compatible with either implementation and why the norm increment is
only \(fH=o(DH)\). It is also the reason the fan must be of the form
\(f_N+j g(x)\) with \(g(m)\equiv0\pmod N\); the specific \(g=x-m\) minimizes
the height.

### 5.3 Relation yield per rational-smooth pair

For \((a,b)\in T\) and a fixed \(j\), the algebraic norm is
\(B_2\)-smooth with probability

\[
P_A=e^{(-s_A+o(1))H}.
\]

The fan has \(k=e^{fH}\) fields, and under the independence heuristic across
fields the expected number of relations contributed by one rational-smooth
pair is

\[
Y_{\rm pair}
=kP_A
=e^{(f-s_A+o(1))H}
=e^{-0.7008766\,H}.
\tag{5.2}
\]

At the optimum this is exponentially small: a typical rational-smooth pair
yields no algebraic relation. The fan does not make a typical pair
productive; it recycles the **shared rational side** across
\(e^{fH}\) fields. The aggregate supply is

\[
R=|T|\,Y_{\rm pair}
=e^{(2v-s_R+f-s_A+o(1))H}
=e^{(r+o(1))H}
=e^{0.9509418\,H}.
\tag{5.3}
\]

Equivalently, the per-field relation count is
\(R/k=e^{(r-f+o(1))H}=e^{(a+o(1))H}\), exactly the per-field algebraic base
size. Each field gets about as many relations as its own algebraic columns;
the rational columns are matched by the total.

### 5.4 The exact relation-supply heuristic

The supply statement used in the ledger is H1 of §10. In exact form:

\[
\Pr[a-bm\text{ is }B_1\text{-smooth}]
=e^{(-s_R+o(1))H},
\tag{5.4}
\]

\[
\Pr[F_j(a,b)\text{ is }B_2\text{-smooth}\mid a-bm\text{ is }B_1\text{-smooth}]
=e^{(-s_A+o(1))H},
\tag{5.5}
\]

and the \(k\) algebraic events are independent enough that, when
\(kP_A=e^{(f-s_A)H}\to0\),

\[
\Pr[\exists j:\ F_j(a,b)\text{ is }B_2\text{-smooth}]
=(1+o(1))\,kP_A.
\tag{5.6}
\]

Finally, the total number of relations concentrates:

\[
R=e^{(2v-s_R+f-s_A+o(1))H},
\qquad
\operatorname{Var}(R)=e^{(2v-s_R+f-s_A+o(1))H}.
\tag{5.7}
\]

The Poisson picture is: for fixed \((a,b)\), the number of smooth fields is
approximately \(\mathrm{Poisson}(kP_A)\); at the optimum the mean is
\(e^{-0.7009H}\ll1\), so almost every relation comes from a distinct
rational-smooth pair. This is important for the rank discussion: repeated
rational parts are rare.

### 5.5 Cost rows in the test stage

The batch test row is (5.1). The root precomputation is
\(e^{(r+o(1))H}\). The relation output and storage are
\(e^{(r+o(1))H}\). The rational table storage is \(e^{(2v-s_R+o(1))H}\).
All are below the scan.

---

## 6. The matrix, rank, and linear algebra

### 6.1 Columns

The matrix \(M\) has one row per relation. Its columns are:

1. the rational primes \(p\le B_1\), plus the sign \(-1\):
   \(e^{(r+o(1))H}\) columns;
2. for each field \(j\), the prime ideals above rational primes
   \(p\le B_2\) (equivalently, the factor-base pairs \((p,r)\) with
   \(f^{(j)}(r)\equiv0\bmod p\)):
   \(e^{(a+o(1))H}\) columns per field, hence
   \(k e^{aH}=e^{(a+f+o(1))H}\) columns;
3. for each field \(j\), sign, unit, and quadratic-character columns:
   \(e^{o(H)}\) per field, hence \(e^{(f+o(1))H}\) columns.

At the optimum \(a+f=r\), so the total column exponent is

\[
c=\max(r,\ a+f,\ f+o(1))=r.
\]

The **number** of columns is, however,

\[
C_{\rm col}
=e^{(r+o(1))H}+e^{(r+o(1))H}+e^{(f+o(1))H}
=2e^{(r+o(1))H}.
\tag{6.1}
\]

The two leading blocks are both of size \(e^{rH}\). This factor two is the
subject of §6.3 and §9.4.

### 6.2 Rows and sparsity

A relation
\((a,b,j)\) contributes the rational factorization of \(a-bm\) and the
algebraic factorization of \(a-b\alpha_j\) in field \(j\); entries in the
other fields are zero. Thus a row has

\[
O\!\left(\frac{\log|F_j|}{\log B_2}\right)
=O(D/a)=e^{o(H)}
\]

nonzero algebraic entries, plus \(O(D/(\delta r))=e^{o(H)}\) rational
entries. The matrix is sparse, with

\[
R\cdot e^{o(H)}=e^{(r+o(1))H}
\]

nonzeros. The sparse representation fits in \(e^{rH+o(H)}\) memory, below
the scan.

The matrix is a bordered block matrix: rows are labeled by their field; the
rational columns are shared; the algebraic columns are block-diagonal by
field. At the optimum the probability that one rational pair produces at
least one relation is \(O(kP_A)=O(e^{-0.7009H})\), and the probability that
it produces two or more is \(O((kP_A)^2)=O(e^{-1.4018H})\). Hence almost
every relation comes from a distinct rational pair, and almost every
relation-producing pair produces exactly one relation. The rational block
therefore has \(e^{rH}\) distinct rows and \(e^{rH}\) columns, and each
algebraic block has \(e^{aH}\) rows and \(e^{aH}\) columns. This is the
structural reason the full-rank heuristic below is plausible.

### 6.3 The factor-two surplus

At the exact optimal tuple, (5.3) gives \(R=e^{(r+o(1))H}\) relations and
(6.1) gives \(2e^{(r+o(1))H}\) columns. A dependency requires

\[
R\ge C_{\rm col}+1.
\]

The exact optimal tuple is therefore short by a factor \(2\). This is the
**first failing row** of the exact ledger, and it is a row/column count,
not a coefficient row. The obstruction is the two-block column count: the
column exponent \(c=r\) is the size of the larger block, but the actual
count is the sum of two blocks of size \(e^{rH}\). With \(e^{rH}\) rows and
\(2e^{rH}\) columns the rank is at most the number of rows; generically the
rows are independent, so there is no left kernel.

The full factor base has \(2e^{rH}\) columns; using all of them is a safe
upper bound. If a fraction \(e^{-o(H)}\) of the columns is unused, the
effective count is still \(2e^{rH}(1-o(1))\); if many columns were unused,
the effective count would be smaller and the required surplus would only
decrease. Thus the factor-two surplus is a sufficient condition.

The repair is to increase the box coordinate slightly. Take

\[
v=\frac{C}{2}+\frac{\log2+\delta_0}{2H}
\tag{6.2}
\]

for a fixed \(\delta_0>0\). Then

\[
R=e^{rH+\log2+\delta_0}=2e^{\delta_0}e^{rH},
\qquad
\frac{R}{C_{\rm col}}=e^{\delta_0}>1.
\]

The scan row becomes

\[
2v=C+\frac{\log2+\delta_0}{H},
\]

and the test row becomes \(C-f+\frac{\log2+\delta_0}{H}\). The coefficient
is unchanged because \((\log2+\delta_0)/H=o(1)\). For any fixed
\(\epsilon>0\), choosing \(\delta_0=\epsilon H\) (or any margin with
\(\delta_0=o(H)\) and \(\delta_0\to\infty\)) gives a budget
\(C_*+\epsilon+o(1)\); hence the infimum is \(C_*\).

The guaranteed nullity after the repair is at least

\[
R-C_{\rm col}-o(C_{\rm col})
=(e^{\delta_0}-1)\,2e^{rH}-o(e^{rH})
=\Theta(e^{rH}),
\]

which is enormous. This is exactly what the rank/fruitfulness assumption
needs.

### 6.4 Rank assumption H3

Let \(M\in\mathbb F_2^{R\times C_{\rm col}}\). The rank assumption is:

\[
\operatorname{rank}_{\mathbb F_2}(M)
=C_{\rm col}-o(C_{\rm col})=(1-o(1))C_{\rm col},
\qquad
\dim\ker M=R-C_{\rm col}+o(C_{\rm col})=\Theta(e^{rH}),
\tag{6.3}
\]

and the sign map

\[
\chi:\ker M\longrightarrow\{\pm1\}^{\omega(N)}
\]

has rank at least \(1\). The map is linear over \(\mathbb F_2\); this is the
calculation of `cogentic-mnfs-sign-map.md`. A uniformly random dependency
then has \(\chi(v)\ne0\) with probability at least \(1/2\), and the
corresponding square congruence gives a proper gcd with probability at
least \(1/2\).

The rank statement is H3, not a theorem. The block structure makes it
plausible: the rational block is a sparse random matrix with distinct rows,
and each algebraic block is a sparse random square matrix of dimension
\(e^{aH}\). The coupling through the shared rational columns is full rank
because there are \(e^{rH}\) distinct rational rows and \(e^{rH}\) rational
columns. Before the surplus, \(R<C_{\rm col}\) and there may be no kernel;
the surplus gives \(R>C_{\rm col}\), hence
\(\dim\ker M\ge R-C_{\rm col}>0\). The rank assumption says the rank is
\(C_{\rm col}-o(C_{\rm col})\), i.e. the nullity is as small as possible,
not larger.
If the sign map had rank \(0\), every dependency would be trivial and no gcd
would split \(N\); this is a genuine failure, not a larger coefficient. If
the sign map has rank at least \(1\), linearity gives a success probability
of at least \(1/2\) per uniformly random dependency.

### 6.5 Sparse linear algebra

Use block Wiedemann or Lanczos over \(\mathbb F_2\). The matrix has
dimension \(C_{\rm col}=e^{(r+o(1))H}\) and \(e^{(r+o(1))H}\) nonzeros. The
solver terminates after \(O(C_{\rm col})\) matrix-vector products and costs

\[
C_{\rm col}\cdot \mathrm{nnz}
=e^{(2r+o(1))H}
=e^{(C_*+o(1))H}.
\tag{6.4}
\]

This is the **linear algebra row** \(2c=2r\). It ties the scan at \(C_*\).
The constant factor \(4\) from the two blocks is \(e^{o(H)}\).

---

## 7. Square-root extraction and the gcd

### 7.1 The multi-field square congruence

For a dependency vector \(v\), let \(S=\{r:v_r=1\}\) be the selected
relations and \(S_j\subseteq S\) the selected relations whose field label is
\(j\). Define

\[
X^2=\prod_{r\in S}(a_r-b_rm),
\qquad
\beta_j^2=\prod_{r\in S_j}(a_r-b_r\alpha_j).
\tag{7.1}
\]

The rational product is a square in \(\mathbb Q\) by the rational columns.
The algebraic product is a square in \(K_j\) by the algebraic columns and the
character columns. Evaluate \(\beta_j\) at \(\alpha_j\mapsto m\):

\[
y_j=\beta_j(m)\pmod N.
\]

Because \(f^{(j)}(m)=N\equiv0\pmod N\), evaluation is a ring homomorphism
\(\mathbb Z[\alpha_j]\to\mathbb Z/N\). Then

\[
y_j^2
\equiv\prod_{r\in S_j}(a_r-b_rm)\pmod N.
\]

Taking the product over \(j\),

\[
\left(\prod_j y_j\right)^2
\equiv\prod_{j}\prod_{r\in S_j}(a_r-b_rm)
=\prod_{r\in S}(a_r-b_rm)
=X^2\pmod N.
\tag{7.2}
\]

Thus \(Y=\prod_j y_j\bmod N\) and \(X\) are two square roots of the same
residue modulo \(N\), and

\[
N\mid (X-Y)(X+Y).
\]

If \(X\not\equiv\pm Y\pmod N\), then \(\gcd(X-Y,N)\) is a proper factor.
This is the exact multi-field square congruence; no cross-field ideal
transport is used, and no field's root has to be a rational square
individually. The product of the individual rational subproducts is the
global square, and the product of the field roots is a square root of it.

### 7.2 The rational root

The rational factorization of each \(a_r-b_rm\) is known from the sieve and
the matrix. The exponent of each rational prime in the selected product is
even. Compute

\[
X=\prod_{p\le B_1}p^{e_p/2}\pmod N,
\]

where \(e_p=\sum_{r\in S}v_p(a_r-b_rm)\). The number of nonzeros is
\(e^{rH+o(H)}\), so the rational root costs \(e^{rH+o(H)}\), below the
binding rows. The sign is handled by the \(-1\) column.

### 7.3 The algebraic roots

For each field \(j\), compute \(\beta_j\) with Montgomery's square-root
algorithm (or the Montgomery–Nguyen variant): use the known ideal
factorization, choose auxiliary primes or prime ideals not dividing \(N\) or
the discriminant, compute the product and its square root modulo those
primes, lift \(p\)-adically to \(O(\log N)\) digits, and reconstruct
\(\beta_j\) modulo \(N\) by CRT. The algorithm is linear in \(|S_j|\) up to
polylogarithmic factors, so its cost is

\[
e^{(a+o(1))H}
\]

with a quasi-linear implementation, or \(e^{(2a+o(1))H}\) with a naive
quadratic one. Summing over \(j\), the conservative row is

\[
\sum_j e^{(2a+o(1))H}
\le k\,e^{(2a+o(1))H}
=e^{(2a+f+o(1))H}
=e^{1.7768510\,H}.
\tag{7.3}
\]

A quasi-linear implementation gives \(e^{(r+o(1))H}=e^{0.9509418H}\). Both
are below \(C_*\).

The characters and units are what make \(\beta_j\) exist as a square in
\(K_j\), not merely a square ideal. The sign/unit columns handle the real
embeddings and the unit group; the quadratic-character columns separate the
\(2\)-torsion of the class group. The number of characters needed is at most
the \(2\)-rank of the class group plus the unit rank, which is \(e^{o(H)}\)
as a count (its logarithm is \(O(\log\log N)\)), and each character costs
\(\operatorname{poly}(\log N)\). The total is \(e^{(r+o(1))H}\), below the
binding rows. This is H4.

Denominators in the square root are cleared. If a denominator is not
invertible modulo \(N\), its gcd with \(N\) is already a proper factor;
otherwise the evaluation is well defined. This is the standard NFS
denominator handling and costs \(e^{o(H)}\).

### 7.4 Evaluation and gcd

Evaluate each \(\beta_j\) at \(m\) modulo \(N\):
\(\operatorname{poly}(d,\log N)=e^{o(H)}\) per field. Form
\(Y=\prod_j y_j\bmod N\), compute \(X\) as in §7.2, and take
\(\gcd(X-Y,N)\). The gcd costs \(\operatorname{poly}(\log N)=e^{o(H)}\).
If the gcd is \(1\) or \(N\), the sign pattern is constant (all \(+\) or all
\(-\)) at every prime factor; try another dependency. Under H3, a fresh
random dependency succeeds with probability at least \(1/2\), so the
expected number of trials is \(O(1)\). Each trial costs the extraction row
(7.3); the total is still below the scan.

---

## 8. Descent, recursion, and termination

### 8.1 No algebraic descent is used

In the NFS discrete-logarithm literature, “descent” usually means a
special-\(q\) descent that expresses a target ideal through prime ideals of
decreasing norm. Plain MNFS for factoring does **not** use such a descent.
The fixed program requires the algebraic norm to be fully \(B_2\)-smooth;
the batch test of §5.1 decides this, and non-smooth norms are discarded.
This is not an omission: it is the supply heuristic (5.5). A descent would
be a different relation source, and its cost is not in the \(1.9019\)
ledger.

### 8.2 Optional large-prime descent

A one- or two-large-prime variation can be added without changing the
coefficient. Allow a residual cofactor \(q\) with
\(B_2<q\le B_2^2\) to be recorded as a partial relation labelled by \(q\).
The batch test already computes the smooth part and the residual cofactor.
The number of partial relations is at most the number of tests
\(e^{(2v-s_R+f)H}\). Build a graph whose vertices are large primes (or
pairs of large primes) and whose edges are partial relations; find cycles or
a spanning forest to eliminate the large-prime labels. The graph has at most
\(e^{(2v-s_R+f)H}\) edges, so the descent/cycle-finding row is at most

\[
2v-s_R+f=1.7768510\ldots,
\]

below the binding rows. It can only increase the supply; it does not change
the constant. If a multi-level special-\(q\) descent is made mandatory for
every non-smooth norm, the first failing row is the descent row; the exact
obstruction is that the \(1.9019\) supply counts only fully
\(B_2\)-smooth norms. That is a stronger algorithm than plain MNFS.

### 8.3 Outer recursion on factors

When a proper factor \(g\) is found, recursively factor \(g\) and \(N/g\).
Termination is immediate: each recursive input is a proper divisor of the
parent, so the recursion tree is finite and has \(O(\log N)\) nodes. The
cost is dominated by the root. If a split is \(N=N_1N_2\) with
\(\theta_i=\log N_i/\log N\), then
\(H(N_i)=(\theta_i+o(1))^{1/3}H(N)\), and the larger child has
\(\theta_{\max}^{1/3}<1\) unless the split is trivial. The sum over the tree
is therefore \(L_N[1/3,C_*]\) times a factor \(e^{o(H)}\). In the worst case
of repeatedly stripping small factors, there are at most \(O(\log N)\)
calls of size close to \(N\), and \(O(\log N)=e^{o(H)}\), so the coefficient
is unchanged.

Base cases are primality testing, perfect-power detection, and trial
division by small primes; all cost \(\operatorname{poly}(\log N)=e^{o(H)}\)
in the heuristic model. The program is Las Vegas: whenever it outputs a
factor, the factor is certified by the gcd.

### 8.4 Retry recursion

If the gcd is trivial, draw another dependency from the same kernel. If the
whole run fails (for example, the sign map is trivial on the sampled
dependencies), restart with a fresh fan (a fresh shift of the \(j\)-range or
a fresh \(m\)). Under H3 each run succeeds with probability at least a
constant, so the expected number of runs is \(O(1)\); the probability of
\(t\) consecutive failures is \(2^{-t}\). The expected total cost is
\(O(1)\) times the single-run cost, hence \(e^{(C_*+o(1))H}\).

### 8.5 The \(p\)-adic lifting is a finite descent

The only other descent-like object is the \(p\)-adic lifting inside the
Montgomery square root. The required precision is \(O(\log N)\) digits;
Newton lifting doubles the precision each step, so it terminates in
\(O(\log\log N)\) steps. Its cost is \(e^{o(H)}\), already charged in the
extraction row (7.3).

---

## 9. The ledger and the constant

### 9.1 The full row table at the optimum

All rows are in \(L_N[1/3,x]\) units. “Binds” means the row equals
\(C_*\); “slack” means it is strictly below.

| Stage / row | Exponent | Value at optimum | Status |
|---|---:|---:|---|
| Preprocessing, primality, base-\(m\) expansion | \(o(1)\) | \(0\) | slack |
| Fan generation, field setup | \(f\) | 0.1250326 | slack |
| Rational prime roots | \(r\) | 0.9509418 | slack |
| **Rational scan / sieve** | \(\mathbf{2v}\) | **1.9018836** | **binds** |
| Rational table storage \(T\) | \(2v-s_R\) | 1.6518184 | slack |
| Algebraic root precomputation | \(r\) | 0.9509418 | slack |
| **Batch algebraic test** | \(2v-s_R+f\) | **1.7768510** | slack |
| Relation output / matrix construction | \(r\) | 0.9509418 | slack |
| **Sparse \(\mathbb F_2\) solve** | \(\mathbf{2c=2r}\) | **1.9018836** | **binds** |
| Kernel extraction | \(r\) | 0.9509418 | slack |
| Square-root extraction (conservative) | \(2a+f\) | 1.7768510 | slack |
| Square-root extraction (quasi-linear) | \(r\) | 0.9509418 | slack |
| GCD, retries | \(o(1)\) | \(0\) | slack |
| Optional large-prime descent | \(\le 2v-s_R+f\) | 1.7768510 | slack |
| Outer factor recursion | \(o(1)\) factor | \(0\) | slack |

The scan and the solve tie at \(C_*\). The scan is the first binding row in
program order. The total running time is the sum of the stage costs; a sum
of \(e^{x_iH}\) terms is \(e^{(\max_i x_i+o(1))H}\), so the coefficient is
the maximum row, not the sum. The test row is slack by

\[
C_*-(2v-s_R+f)=f_*=0.1250326\ldots .
\]

### 9.2 Deriving the constant

At the optimum take \(v=r=C/2\), \(a=tC/2\), and \(f=r-a\).
This is the coefficient optimization; the factor-two surplus of §6.3 is a
lower-order \(O(1/H)\) correction and is restored afterwards. Then \(c=r\),
and the supply row (S) becomes

\[
2v-s_R-s_A+f\ge r
\iff
C\ge a+s_R+s_A.
\]

Substituting

\[
s_R=\frac{1}{3\delta r}=\frac{2}{3\delta C},
\qquad
s_A=\frac{1/\delta+\delta C/2}{3a}
=\frac{2(1/\delta+\delta C/2)}{3tC},
\]

gives

\[
C\left(1-\frac t2\right)
\ge
\frac{2(1+1/t)}{3\delta C}+\frac{\delta}{3t}.
\tag{9.1}
\]

Apply AM–GM to the right side in \(\delta\):

\[
\frac{A}{\delta}+B\delta\ge 2\sqrt{AB},
\qquad
A=\frac{2(1+1/t)}{3C},
\qquad
B=\frac{1}{3t}.
\]

Thus

\[
C\left(1-\frac t2\right)
\ge
\frac{2\sqrt2}{3}\sqrt{\frac{1+t}{t^2C}}.
\]

Squaring,

\[
C^3\ge F(t):=\frac{8(1+t)}{9t^2(1-t/2)^2}.
\tag{9.2}
\]

The logarithmic derivative of \(F\) has the sign of

\[
3t^2+2t-4,
\]

so the minimum is at

\[
t_*=\frac{\sqrt{13}-1}{3}=0.8685170918\ldots .
\]

At \(t_*\), a direct substitution gives

\[
F(t_*)=\frac{92+26\sqrt{13}}{27}=6.8794197467\ldots,
\]

and therefore

\[
C_*=\left(\frac{92+26\sqrt{13}}{27}\right)^{1/3}
=1.9018836118\ldots .
\tag{9.3}
\]

Equivalently, \(C_*\) is the unique nonnegative root of

\[
27C^6-184C^3-12=0.
\]

The equality conditions are

\[
v=r=\frac{C_*}{2},
\qquad
a=\frac{t_*C_*}{2},
\qquad
f=r-a,
\qquad
\delta_*=\sqrt{\frac{2(1+t_*)}{C_*}}.
\]

The AM–GM equality gives \(s_A=a_*\), and the exact identities in §2.2
follow. The supply is tight: \(2v-s_R-s_A+f=r_*\).

### 9.3 Binding rows

The scan \(2v\) and the solve \(2c=2r\) both have coefficient \(C_*\); the
finite scan carries the \(o(1)\) surplus. The test row is
\(C_*-f_*\), the fan generation and field setup rows are \(f_*\), the root
precomputation is \(r_*\), and the extraction row is at most \(C_*-f_*\).
Hence:

- the **binding rows** are the rational scan and the sparse solve;
- the **first binding row** is the scan;
- the **slack row** is the algebraic test, by \(f_*=0.1250326\);
- the **supply row** is \(r_*=C_*/2\), but the exact column count is
  \(2e^{r_*H}\), which is the factor-two issue below.

### 9.4 The exact tuple is short by a factor two

At the exact tuple, the supply is \(e^{r_*H}\) rows and the matrix has
\(2e^{r_*H}\) columns. The first failing row is the row/column count (the
supply row, or equivalently the existence of a kernel at the linear-algebra
stage). The exact obstruction is the two-block column count: the column
exponent \(c=r_*\) is the size of the larger block, but the actual count is
the sum of two blocks of size \(e^{r_*H}\). With \(e^{r_*H}\) rows and
\(2e^{r_*H}\) columns the rank is at most the number of rows; generically
the rows are independent, so there is no left kernel. A factor-two surplus
makes the row count exceed the column count and guarantees a left kernel.

The repair (6.2) is

\[
v=\frac{C_*}{2}+\frac{\log2+\delta_0}{2H}
\]

for fixed \(\delta_0>0\). This raises the scan to
\(C_*+(\log2+\delta_0)/H\), gives
\(R/C_{\rm col}=e^{\delta_0}>1\), and leaves the coefficient at \(C_*\).
The finite budget at the optimal exponents, after this surplus, is therefore

\[
C_*+\frac{\log2+\delta_0}{H}+O(1/D)+o(1),
\]

which is \(C_*+o(1)\). There is **no coefficient-level correction** to
\(1.9018836\). If a numerical finite-\(N\) budget is quoted, the correction
is \(O(1/H)+O(1/D)+o(1)\); if an \(L[1/3,c]\) coefficient is quoted, it is
exactly \(C_*\).

### 9.5 What the constant is not

The derivation is an infimum of a charged ledger under H0–H4. It is not a
proved lower bound for factoring, not a RAM lower bound, and not a statement
that every implementation of MNFS achieves \(C_*\). It is the standard
heuristic MNFS constant, now with every program stage and every row
identified. The Lee–Venkatesan randomized analysis proves a square
congruence at this coefficient under its assumptions; the nontrivial-factor
step remains conditional. The constant is below the GNFS value
\((64/9)^{1/3}=1.9229994\) by

\[
1.9229994271-1.9018836118=0.0211158152\ldots .
\]

---

## 10. What is proved, heuristic, or missing

### 10.1 The assumptions H0–H4

**H0 (fan existence and height).** For all large \(N\), the fan
\(f^{(j)}=f_N+j(x-m)\) contains at least \(e^{(f+o(1))H}\) irreducible
polynomials of degree \(d\), and the discarded reducible members cost
\(e^{(f+o(1))H}\). The coefficient height is at most \((k+1)m\), which is
\(e^{(1/\delta+o(1))DH}\). This follows heuristically from Hilbert
irreducibility for the linear family \(f_N(x)+y(x-m)\) and from random
polynomial statistics. It is not proved effectively.

**H1 (smoothness and independence).** The rational and per-field algebraic
smoothness probabilities are (5.4)–(5.5), and the events are independent
enough across the rational side and the \(k\) fields that (5.6)–(5.7) hold.
The per-pair yield is \(kP_A=e^{(f-s_A+o(1))H}\), and the total supply is
\(R=e^{(2v-s_R+f-s_A+o(1))H}\). The field independence is the
MNFS-specific part; the rational side is shared, so one rational-smooth
value is tested in all fields.

**H2 (batch testing and sparse algebra).** Bernstein’s batch smoothness
test computes the \(B_2\)-smooth part of all \(e^{(2v-s_R+f)H}\) fan norms
in time \(e^{(2v-s_R+f+o(1))H}\). Sparse Wiedemann/Lanczos solves the
\(e^{cH}\)-dimensional binary system in time \(e^{(2c+o(1))H}\). Square-root
extraction costs at most \(e^{(2a+f+o(1))H}\), or \(e^{(r+o(1))H}\) with a
quasi-linear implementation.

**H3 (rank and fruitfulness).** After the factor-two surplus (6.2), the
matrix has \(R/C_{\rm col}=e^{\delta_0}>1\), rank
\((1-o(1))C_{\rm col}\), nullity \(\Theta(e^{rH})\), and the sign map on the
kernel has rank at least \(1\). A random dependency gives a proper gcd with
probability at least \(1/2\).

**H4 (characters and roots).** The sign, unit, and quadratic-character
columns separate the square classes in each \(K_j\), so the selected
algebraic products have square roots in \(K_j\). The roots can be computed
by Montgomery’s algorithm and evaluated at \(m\) modulo \(N\); denominators
are handled as in §7.3. This is the standard NFS square-root heuristic; the
\(2\)-torsion of the class group is the obstruction, and \(e^{o(H)}\)
character columns are enough information-theoretically.

Under H0–H4, the row table of §9.1 is a valid charged ledger, and the
program has expected time \(L_N[1/3,C_*]\).

### 10.2 Failure map: the first failing row

The following table lists the first row that fails if an ingredient is
removed or replaced. The exact obstruction is stated in each case.

| Missing or incompatible ingredient | First failing row | Exact obstruction | Resulting coefficient |
|---|---|---|---|
| Batch smoothness test (H2) replaced by per-value trial division | Algebraic test | Per-norm cost \(e^{aH}\), row \(2v-s_R+a+f=2.6027602\) | 2.6027602 |
| Fan tested by a separate box sieve per field | Algebraic test | \(k\) box sieves, row \(2v+f=2.0269162\) | 2.0269162 |
| Fan existence H0 fails: only \(e^{o(H)}\) irreducible members | Fan/supply | \(f=o(1)\); the fan loses the \(+f\) supply | 1.9230 (finite-\(k\) limit) |
| Independence H1 fails: fields perfectly correlated | Supply | Yield per pair is \(P_A\), not \(kP_A\); supply \(r-f\) | 1.9230 (effective one-field fan) |
| Sign map H3 fails: rank \(0\) | Extraction | Every dependency is trivial; no mixed sign, every gcd is \(1\) or \(N\) | failure |
| Characters H4 fail | Extraction | Product is only a square ideal, not a square element | failure/retry |
| Factor-two surplus omitted | Supply / row count | \(R=e^{rH}<2e^{rH}=C_{\rm col}\); no kernel unless repaired | \(C_*+\log2/H\) after repair (otherwise failure) |
| Mandatory special-\(q\) descent for every non-smooth norm | Descent | The supply \(1.9019\) counts only fully smooth norms; descent is a different source | not in this ledger |
| \(k\) finite or polynomial | Fan/supply | \(f=(\log k)/H=o(1)\) | 1.9230 |

The first row of the table is the most important compatibility condition:
the \(1.9019\) constant relies on batch smoothness testing at
\(L[o(1)]\) per norm. A per-value trial division is not a valid substitute.
The second row is the fan-specific accounting condition: the shared
rational side is what makes the test row \(2v-s_R+f\) rather than \(2v+f\),
and the batch test is what makes it \(2v-s_R+f\) rather than
\(2v-s_R+a+f\). The affine fan is a third, implementation-level condition:
it gives the index sieve of §5.2, but the batch test is already enough for
the coefficient.

For the plain program as specified, there is no coefficient-level failing
row. The only exact-parameter failure is the factor-two row/column count,
and it is repaired at cost \(O(1/H)\) in the coefficient.

### 10.3 Why the binding rows cannot be lowered inside this ledger

At the optimum, the scan \(2v\) and the solve \(2c\) both bind. To lower the
coefficient one would have to:

1. enumerate the rational-smooth pairs in time close to their number, below
   the box scan \(L[2v]\), or
2. use a sparse \(\mathbb F_2\) solver with exponent \(\omega<2\), or
3. change the accounting of the shared rational side so that the rational
   pairs are not enumerated at the box-scan cost \(2v\).

Cheaper algebraic tests, more fields, or a different cutoff split do not
help: the test row is already slack by \(f_*\), and the fan exponent is
already at its optimum. This is the same conclusion as the survey
`sub-190-survey.md`; the new content here is the end-to-end row table and
the factor-two repair.

### 10.4 Relation to the existing notes

The terminal inequality and the \(t_*\) optimization are in
`coppersmith-mnfs-constant.md` and `mnfs-k-optimization.md`. This note adds:

- the fixed program with the base-\(m\) monic construction and the fan;
- the batch smoothness test as the mechanism for the \(L[o(1)]\) per-norm
  cost, with the total-bit-size calculation;
- the two-block column count and the factor-two surplus;
- the multi-field square congruence and the extraction row;
- the descent/recursion/termination accounting;
- the failure map with the first failing row.

The coefficient is unchanged: \(C_*=1.9018836118\ldots\).

---

## 11. Parameter selection recipe

Given a composite \(N\) with no small prime factor:

1. Remove small factors by trial division up to a fixed bound; test
   primality and perfect powers. If \(N\) is prime or a perfect power,
   reduce.
2. Compute \(H=(\log N)^{1/3}(\log\log N)^{2/3}\) and
   \(D=(\log N/\log\log N)^{1/3}\).
3. Set the coefficient-optimal values
   \[
   C=C_*,\quad t=t_*,\quad r=\frac C2,\quad v=\frac C2,\quad
   a=\frac{tC}{2},\quad f=r-a,\quad
   \delta=\sqrt{\frac{2(1+t)}{C}}.
   \]
4. Keep \(r,a,f,\delta\) fixed and increase only the box coordinate.
   Choose a fixed small \(\delta_0>0\) (for example \(0.01\)) and set
   \[
   v=\frac C2+\frac{\log2+\delta_0}{2H}.
   \]
   This is the factor-two surplus. If a strict \(\epsilon\)-margin is
   required, replace \(\delta_0\) by \(\delta_0+\epsilon H\).
5. Set
   \[
   d=\left\lceil \delta D\right\rceil,\quad
   m=\left\lfloor N^{1/d}\right\rfloor,\quad
   B_1=\left\lceil e^{rH}\right\rceil,\quad
   B_2=\left\lceil e^{aH}\right\rceil,\quad
   A=\left\lceil e^{vH}\right\rceil,\quad
   k=\left\lceil e^{fH}\right\rceil.
   \]
6. Build \(f_N\) from the base-\(m\) expansion. Because \(m=\lfloor
   N^{1/d}\rfloor\), the leading coefficient is \(1\). Build
   \(f^{(j)}=f_N+j(x-m)\) for \(j\) in a range of length \(J=\Theta(k)\)
   (a constant multiple of \(k\)); discard reducible members; if fewer than
   \(k\) survive, increase \(J\) by a constant factor. The cost is
   \(e^{(f+o(1))H}\).
7. Run the rational sieve, batch algebraic test, matrix construction,
   sparse solve, square-root extraction, and gcd as in §§4–7.
8. On a trivial gcd, try another dependency; on a failed run, restart with
   a fresh fan. Recurse on any proper factor.

The finite-\(N\) rounding (\(d\) integer, \(m\) floor, \(B_1,B_2,A,k\)
ceilings) changes the coefficient by \(O(1/D)\) or \(O(1/H)=o(1)\). The
safety margin in step 4 absorbs the factor two and the rounding. The
coefficient of the resulting program is \(C_*+o(1)\).

A compact numerical table:

| Quantity | Formula | Value |
|---|---:|---:|
| \(C_*\) | \(((92+26\sqrt{13})/27)^{1/3}\) | 1.9018836118 |
| \(t_*\) | \((\sqrt{13}-1)/3\) | 0.8685170918 |
| \(r_*=v_*\) | \(C_*/2\) | 0.9509418059 |
| \(a_*\) | \(t_*C_*/2\) | 0.8259092118 |
| \(f_*\) | \(r_*-a_*\) | 0.1250325942 |
| \(\delta_*\) | \(\sqrt{2(1+t_*)/C_*}\) | 1.4017532353 |
| \(\sigma\) | \(1/\delta_*+\delta_*v_*\) | 2.0463780783 |
| \(s_R\) | \(1/(3\delta_*r_*)\) | 0.2500651883 |
| \(s_A\) | \(\sigma/(3a_*)\) | 0.8259092118 |
| scan | \(2v_*\) | 1.9018836118 |
| test | \(2v_*-s_R+f_*\) | 1.7768510177 |
| solve | \(2r_*\) | 1.9018836118 |
| supply | \(2v_*-s_R-s_A+f_*\) | 0.9509418059 |
| extraction | \(2a_*+f_*\) | 1.7768510177 |

---

## 12. Reproduction

The constants and rows can be checked with:

```python
import math

s13 = math.sqrt(13)
C = ((92 + 26 * s13) / 27) ** (1 / 3)      # 1.9018836118...
t = (s13 - 1) / 3                           # 0.8685170918...
r = C / 2
a = t * C / 2
f = r - a
delta = math.sqrt(2 * (1 + t) / C)          # 1.4017532353...
sigma = 1 / delta + delta * r               # 2.0463780783...
sR = 1 / (3 * delta * r)                    # 0.2500651883...
sA = sigma / (3 * a)                        # 0.8259092118...

assert abs(C**3 - (92 + 26 * s13) / 27) < 1e-12
assert abs(27 * C**6 - 184 * C**3 - 12) < 1e-9
assert abs(a - sA) < 1e-12
assert abs(sR - 2 * f) < 1e-12
assert abs(2 * r - C) < 1e-12
assert abs(2 * r - sR - sA + f - r) < 1e-12   # supply = r

rows = {
    "scan": 2 * r,
    "test": 2 * r - sR + f,
    "solve": 2 * r,
    "supply": 2 * r - sR - sA + f,
    "extract": 2 * a + f,
    "generate": f,
    "roots": r,
    "storage": 2 * r - sR,
}
for name, value in rows.items():
    print(f"{name:8s} {value:.10f}")

print("C", C)
print("t", t)
print("delta", delta)
print("sigma", sigma)
```

The finite-\(k\) interpolation (2.1) can be checked in the same way: for a
chosen \(f\), solve \(t\mapsto f=C(1-t)/2\) with
\(C^3=32(1+t)/(9t^2(2-t)^2)\), and observe that \(C(0)=(64/9)^{1/3}\).

---

## 13. Conclusion

The plain MNFS fixed program is complete at the level of the charged ledger:
fan construction, rational sieve, batch algebraic test, binary matrix,
Montgomery roots, gcd, and recursion. Under H0–H4 its coefficient is

\[
C_*=\left(\frac{92+26\sqrt{13}}{27}\right)^{1/3}
=1.9018836118\ldots,
\]

with the rational scan and the sparse solve binding, and the algebraic test
row slack by \(f_*=0.1250326\ldots\). The exact optimal tuple is short by a
factor two in the row/column count; the repair costs \(\log2/H=o(1)\), so the
coefficient is unchanged.

The first coefficient-level failure, if the batch test is replaced by
per-value trial division, is the algebraic test row at \(2.6027602\). If the
fan is tested by separate box sieves per field, it is \(2.0269162\). If the
fan is finite or polynomial, the constant is \(1.9230\). If the sign map has
rank zero, extraction fails; if the characters do not separate the square
classes, the product is only a square ideal. No r44 auxiliary/timer row is
used.

---

## References

- D. Coppersmith, *Modifications to the number field sieve*, J. Cryptology
  **6** (1993), 169–180. DOI 10.1007/BF00198464.
- J. P. Buhler, H. W. Lenstra, Jr., and C. Pomerance, *Factoring integers
  with the number field sieve*, Lecture Notes in Math. **1554** (1993),
  50–94.
- D. J. Bernstein, *How to find smooth parts of integers*, preprint, 2004.
  The batch smoothness test used in §5.1.
- P. L. Montgomery, *Square roots of products of algebraic numbers*, 1994;
  P. Nguyen, *A Montgomery-like square root for the number field sieve*,
  1999. The algebraic square-root step.
- J. Lee and R. Venkatesan, *Rigorous analysis of a randomised number field
  sieve*, J. Number Theory **187** (2018), 92–159; arXiv:1805.08873.
  Theorem 2.1, Remarks 2.7 and 4.4, Conjecture 7.1.
- Fan Factories: *Multiple Number Fields in Factorization Factories and
  Batch NFS*, Working Paper, 5 November 2026. Lemma 2.1 (batch smoothness),
  Lemma 2.2 (fan construction), Proposition 3.1 (cost), H1–H3.
- R. Barbulescu and C. Pierrot, *The multiple number field sieve for medium-
  and high-characteristic finite fields*, LMS J. Comput. Math. **17**
  (2014), 230–246. The closed-form MNFS optimum.
- Internal notes:
  `coppersmith-mnfs-constant.md` (terminal inequality and the \(1.902\)
  comparison),
  `mnfs-k-optimization.md` (free-\(f\) optimization, finite-\(k\) curve),
  `cogentic-mnfs-sign-map.md` (sign map and fruitfulness),
  `sub-190-survey.md` (landscape and the binding rows).

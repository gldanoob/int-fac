# Output-sensitive enumeration of rational-smooth pairs

**Status.** Cost-model note, 30 November 2026. It prices one proposed
lever: list the pairs $(a,b)$ with $a-bm$ $B$-smooth in time proportional
to the number of such pairs, instead of scanning the whole box. The note is
**not** a per-input upper bound for factoring, **not** a lower bound for
factoring, and **not** a theorem about any concrete algorithm. Its object
is the terminal scan row of the NFS ledger, in the units of
[`coppersmith-mnfs-constant.md`](coppersmith-mnfs-constant.md) and
[`factory-batch-r44.md`](factory-batch-r44.md).

The short answer is:

- The lever is a statement about the **scan coefficient** $2e$, not about
  the per-candidate smoothness-test cost. ECM, batch smoothness, remainder
  trees and batch gcd move the test cost by $e^{o(H)}$ only; they cannot
  change a leading $L[1/3,c]$ constant
  ([`smoothness-constant-shaving.md`](smoothness-constant-shaving.md)
  §§4–5).
- If the scan cost $L[2e]$ is replaced by $L[2e-\varepsilon]$, the full
  MNFS ledger gives a monotone ladder $T(\varepsilon)$ with
  $T(0)=1.9018836$ (MNFS), $T(0.3683)=1.6385862$ (the factory point), and
  every value in between. Any constant $\varepsilon>0$ lowers MNFS;
  $\varepsilon\ge0.00223$ crosses $1.90$; the factory floor needs the
  entire rational loss, $\varepsilon=s_R=1/(3\delta\beta)$ pointwise.
- The **ideal** case — enumeration costs one unit per rational pair, so
  $\varepsilon=s_R$ pointwise — is exactly the Coppersmith point. The fan
  shuts off ($v=0$), the single polynomial remains, and the per-input
  ledger value is
  \[
  c_{\rm out}=2\beta^*=1.6385862342\ldots,
  \qquad
  \beta^*=\Bigl(\frac{2+\sqrt6}{6}\Bigr)^{2/3}.
  \]
  No new supply regime appears.
- **No known method has $\varepsilon>0$.** The five natural designs
  (segmented sieve with early abort, ECM, remainder/product trees and
  batch gcd, cofactor bucketing, lattice enumeration) all have
  $\varepsilon=0$ (full box) or worse. In the random-array model a
  per-position method is proved to need essentially every position; the
  transfer to $a-bm$ is the standard random-norm heuristic H1, not a
  theorem.
- The method changes **only the cost of the rational source**, not the
  terminal relation supply: the supply inequality, the relation count and
  the matrix are unchanged. The floor $2\beta^*$ is set by the algebraic
  test together with the linear algebra. The lever alone cannot go below
  $1.6385862$; doing so needs a different algebraic terminal or a sparse
  solver with exponent $\omega<2$.

---

## 1. Units, box, and the smooth count

Use the factory units. Put

```
L = log N,   z = log log N,   D = (L/z)^(1/3),   H = Dz = L^(1/3) z^(2/3),
L[c] = exp((c+o(1)) H),
d = delta D,   m = floor(N^(1/d)),   A = L[e],   B = L[beta],   B_a = L[beta_a].
```

The sieve box is $\lvert a\rvert\le A$, $1\le b\le A$; its volume is
$L[2e]$. The dictionary with
[`factory-batch-r44.md`](factory-batch-r44.md) §2.1 is
$e=\alpha$, $B_1=B$, and $\beta$ there is $\beta$ here. The fan has
$V=L[v]$ number fields. The two norms and their Dickman losses are

```
sigma_R = 1/delta,                    s_R = sigma_R/(3 beta)   = 1/(3 delta beta),
sigma_A = 1/delta + delta e,          s_A = sigma_A/(3 beta_a) = (1/delta + delta e)/(3 beta_a).
```

The rational norm is $L[2/3,1/\delta]$; the algebraic norm is
$L[2/3,\sigma_A]$. The column exponent is

```
c = max(beta, beta_a + v).
```

The supply of relations is

```
rational-smooth pairs       P = L[2e - s_R]
both-smooth pairs           Q = L[2e - s_R - s_A]
relations after the fan     R = Q * V = L[2e + v - s_R - s_A].
```

The ledger is used at equality,

```
2e + v - s_R - s_A = c,                                            (S)
```

because otherwise $e$ could be reduced. The three work rows are

```
scan                2e
fan tests           2e - s_R + v        (each of the P pairs in each of the V fields)
linear algebra      2c
```

and $T=\max(2e,\;2e-s_R+v,\;2c)$. At the MNFS optimum
$(2e,2e-s_R+v,2c)=(1.90188,1.77685,1.90188)$.

The rational smoothness density is the entire object of the lever. With
$u=\log(Am)/\log B$, Dickman's estimate gives
\[
u=\frac{D}{\delta\beta}+o(1),\qquad
\rho(u)=\exp\!\Bigl(-u\log u\,(1+o(1))\Bigr)
      =\exp\!\Bigl(-\frac{H}{3\delta\beta}(1+o(1))\Bigr),
\]
and therefore
\[
\#\{B\text{-smooth }a-bm\}
=\lvert\text{box}\rvert\cdot\rho(u)
=L[2e]\cdot L[-s_R]
=L[2e-s_R]=P.
\]
The box has $L[2e]$ positions and the smooth pairs number $P=L[2e-s_R]$;
the ratio is $L[-s_R]$, a constant density, not an $e^{o(H)}$ correction.
At the MNFS point $s_R\approx0.2501$; at the factory point
$s_R\approx0.3683$. The survey's "density $L[-0.25]$" is the MNFS value.

Two elementary facts about the box are used repeatedly below.

1. **The marked values are isolated.** Since $m=L[2/3,1/\delta]$ and
   $A=L[e]$ with $DH/H=D\to\infty$, one has $m/A=e^{(D/\delta-e+o(1))H}\to
   \infty$. For a fixed value $s$, the equation $a-bm=s$ with
   $\lvert a\rvert,\lvert b\rvert\le A$ has at most one solution. Thus the
   smooth pairs are in bijection with the smooth values in the $A$ windows
   $[bm-A,bm+A]$, and there is no line or lattice multiplicity to exploit.
2. **The windows are short.** Each window has length $2A$, while the values
   have size $Am$. Enumerating smooth numbers in such a window is a
   short-interval problem, not the classical global enumeration of smooth
   integers up to $Am$.

## 2. The scan/output gap and the ideal primitive

Write the enumeration cost as

```
E = L[2e - eps],        0 <= eps <= s_R.                           (E)
```

The upper limit $\varepsilon\le s_R$ is physical: the method must write
$P=L[2e-s_R]$ pairs, so it cannot cost less than one operation per pair.
The extreme $\varepsilon=0$ is full scanning; $\varepsilon=s_R$ is the
ideal output-sensitive primitive. The task's two readings correspond to

- **input = the box:** the input size is $L[2e]$, so "input plus outputs"
  is $L[2e]$ and $\varepsilon=0$;
- **input = $(N,m,A,B)$ only:** the box is implicit, and a
  $\operatorname{poly}(\log N)+L[2e-s_R]$ algorithm is the ideal
  $\varepsilon=s_R$ primitive.

There is no useful intermediate reading: any explicit representation of the
search space has $L[2e]$ positions. A method that scans a constant fraction
of the box still has cost $L[2e]$; only skipping all but an
$e^{-\Theta(H)}$ fraction changes an exponent.

## 3. The ledger with an output-sensitive scan

### 3.1 Rows

Replace only the scan row $2e$ by $E=L[2e-\varepsilon]$; the fan tests and
the linear algebra are untouched:

```
R1 = 2e - eps           (enumeration)
R2 = 2e - s_R + v       (fan tests)
R3 = 2c                 (linear algebra)
T(eps) = max(R1, R2, R3),   subject to (S).                        (L)
```

Two facts drive everything below.

- $R2$ does not depend on $\varepsilon$: the primitive returns the same $P$
  pairs, and each still has to be tested in each field.
- The linear algebra row $R3=2c$ does not depend on $\varepsilon$ either.

So output sensitivity can only remove $R1$, and the floor is whatever
$R2$ and $R3$ leave.

### 3.2 The fan baseline: $\varepsilon=0$ is MNFS

At $\varepsilon=0$, minimizing (L) over $(\delta,\beta,\beta_a,v)$
reproduces the published MNFS point:

```
delta = 1.4017534,  beta = 0.9509418,  beta_a = 0.8259092,  v = 0.1250326,
e = 0.9509418,      s_R = 0.2500652,   s_A = 0.8259092,
c = 0.9509418,      T = ((92 + 26 sqrt 13)/27)^(1/3) = 1.9018836119.
```

The rows are $(2e,2e-s_R+v,2c)=(1.9018836,1.7768502,1.9018836)$: the fan
test is slack and the scan and the solve bind. The box contains
$Q=L[c-v]$ both-smooth pairs, and the fan turns them into $L[c]$ relations.

### 3.3 The ideal limit is exactly the Coppersmith point

Set $\varepsilon=s_R$ pointwise (the ideal primitive). Then
$R1=2e-s_R=P$, and by (S)

```
R2 = 2e - s_R + v = c + s_A,        R1 = c + s_A - v,        R3 = 2c.
```

Hence $T=\max(c+s_A-v,\;c+s_A,\;2c)=\max(c+s_A,\;2c)$ because $v\ge0$. The
minimum is at

```
v = 0,   beta_a = beta,   c = beta,   s_A = (1/delta + delta e)/(3 beta).
```

Indeed if $c>\beta$ then $T\ge2c>2\beta$, so $c=\beta$ is better. Within
$c=\beta$ the fan forces $\beta_a\le\beta-v$; lowering $\beta_a$ raises
$s_A$, and the test row also grows with $v$. Thus $v=0$ and
$\beta_a=\beta$ is the cheapest single-field choice; the one-dimensional
minimization in §3.5 confirms the fan width decreases to zero at the
endpoint. The supply (S) becomes

```
2e = beta + s_R + s_A.                                             (S')
```

The two surviving rows cross at $s_A=\beta$, i.e. $\sigma_A=3\beta^2$,
while $2e=2\beta+s_R$ gives
$e=\beta+s_R/2=\beta+1/(6\delta\beta)$. Eliminating $\delta$ at
$\delta=1/\sqrt\beta$ gives the Coppersmith equation

```
2 sqrt(beta) + 1/(6 beta) = 3 beta^2.                              (C)
```

Its root has a closed form. Put $y=(2+\sqrt6)/6$; then

```
beta*  = y^(2/3)              = 0.8192931171...
delta* = y^(-1/3)             = 1.1047915574...
alpha* = beta* + 1/(6 sqrt(beta*)) = 1.0034250433...
e*     = alpha*,   s_R* = 0.3682638...,   s_A* = beta*,
c*     = 2 beta* = 2 y^(2/3)  = 1.6385862342...
s*     = 2 alpha*             = 2.0068500867...
```

Equivalently,
\[
c_{\rm out}
=2\beta^*
=\Bigl(\frac{20+8\sqrt6}{9}\Bigr)^{1/3}
=1.6385862342\ldots .
\]
At this point all three rows tie:
$(R1,R2,R3)=(1.6385862,1.6385862,1.6385862)$, the box holds
$Q=L[\beta^*]$ both-smooth pairs, and $P=L[2\beta^*]$ rational pairs.
This is precisely the factory's per-target point. The ideal
output-sensitive primitive does **not** create a new optimum; it removes
the precomputation row and exposes the factory point as a single-input
point.

The floor is $2\beta^*$ for a structural reason: the two rows that survive
ideal enumeration are the algebraic test (which carries the loss $s_A$)
and the linear algebra (which carries $2\beta$). Output sensitivity cannot
lower either. Going below $1.6386$ needs a cheaper algebraic terminal (the
MNFS fan at a different parameter point, a better terminal row) or a
sparse solver with exponent $\omega<2$, not a cheaper rational source.

### 3.4 The $s_R/2$ correction: why the naive $1.5263$ is wrong

A tempting shortcut is to put $v=C/2$ in the ideal ledger and drop the
shift $s_R/2$ that the box enlargement forces. Then the supply
$C\ge a+s_A$ with $a=C/2$ and
$s_A=(1/\delta+\delta C/2)/(3a)$ gives, by AM–GM,

```
C/2 >= (2/(3C))(1/delta + delta C/2) >= (2/(3C)) sqrt(2C)
=> C^(3/2) >= 4 sqrt2 / 3
=> C >= (32/9)^(1/3) = 1.5262856...
```

That is the SNFS constant. It is **not** the correct value of the ledger,
because $s_R/2$ is a constant ($\approx0.1841$ at the endpoint), not an
$o(H)$ term. It cannot be dropped in an $L[1/3,c]$ calculation. Keeping it
means the ideal point has

```
2e - s_R = C   =>   e = (C + s_R)/2 = C/2 + 1/(3 delta C),
```

so the algebraic height is $\delta e=\delta C/2+1/(3C)$, one extra
$1/(3C)$ in the algebraic loss. The supply becomes

```
3C^2/4 >= sqrt(2C) + 1/(3C).
```

With $x=C^{3/2}$ this is $9x^2-12\sqrt2\,x-4\ge0$, whose positive root is
$x=(2/3)(\sqrt2+\sqrt3)$, giving again
$C=x^{2/3}=1.6385862\ldots$. The discrepancy $1.6386$ versus the naive
$1.5263$ is entirely the box enlargement needed to produce $e^C$ smooth
outputs. It is the same phenomenon that makes the Coppersmith factory
precomputation $2.0069$ rather than its table size $1.6386$.

### 3.5 The sensitivity ladder

Minimizing (L) for fixed $\varepsilon$ gives the table below. The last
column is the binding row; $v$ is the fan width. The values are numerical
solutions of the exact row algebra; the last digits are not meaningful.

| $c=T(\varepsilon)$ | $\varepsilon$ | $\beta$ | $v$ | binding |
|---:|---:|---:|---:|---|
| 1.9018836 (MNFS) | 0 | 0.950942 | 0.124808 | $R1=R3$ |
| 1.9000000 | 0.002229 | 0.950000 | 0.124298 | $R1=R3$ |
| 1.8850833 | 0.020000 | 0.942542 | 0.118085 | $R1=R3$ |
| 1.8597793 | 0.050000 | 0.929861 | 0.101327 | $R1$ |
| 1.8181363 | 0.100000 | 0.909067 | 0.068108 | $R1=R3$ |
| 1.8005992 | 0.121550 | 0.900300 | 0.049609 | $R1=R3$ |
| 1.7504868 | 0.182022 | 0.875226 | 0.023932 | $R1=R3$ |
| 1.6943002 | 0.250000 | 0.847150 | 0.016821 | $R1$ |
| 1.6450256 | 0.326023 | 0.822513 | 0.000046 | $R1=R2=R3$ |
| 1.6385862 (factory) | 0.368264 | 0.819293 | 0 | $R1=R2=R3$ |

The ladder is steep at the bottom: MNFS is only $0.0018836$ above $1.90$,
so $\varepsilon\approx0.00223$ already crosses the line. It is not a family
of algorithms; $\varepsilon$ is whatever a primitive delivers, and the
table is the sensitivity of the constant to that delivery.

Two cautions on reading the ladder.

- **A constant fraction of the box is not a constant saving.** Scanning a
  fraction $f$ of the positions costs $L[2e]\cdot f$, whose exponent is
  $2e-\lvert\log f\rvert/H=2e-o(H)$. To get $\varepsilon=\Theta(1)$ one
  must skip a fraction $1-e^{-\Theta(H)}$ of the box, i.e., essentially all
  of it. Partial pruning is an $e^{o(H)}$ rearrangement.
- **The fan dies before the factory point.** The fan width falls
  monotonically and is zero by $c\approx1.645$. For
  $\varepsilon\gtrsim0.30$ the optimum is the single-polynomial point.
  This is not an accident; §3.3 explains it.

### 3.6 The single-polynomial slice

For comparison, freeze $v=0$, $\beta_a=\beta$. Then $c=\beta$,
$s_A=p_2=(1/\delta+\delta e)/(3\beta)$, and (S) is
$2e=\beta+s_R+s_A$. The rows are

```
T_single(eps) = max(2e - eps,  2e - s_R,  2 beta).
```

- $\varepsilon=0$: minimizing gives the GNFS/2D-floor point
  $\beta_G=(8/9)^{1/3}=0.9614997$, $\delta_G=3^{1/3}=1.4422496$,
  $T=(64/9)^{1/3}=1.9229994$.
- $\varepsilon=s_R$: the same elimination as §3.3 gives the factory point
  $1.6385862$.
- In between: $T_{\text{single}}(0.02)=1.9031$, $T_{\text{single}}(0.05)=1.8739$,
  $T_{\text{single}}(0.10)=1.8265$, $T_{\text{single}}(0.20)=1.7368$,
  $T_{\text{single}}(0.30)=1.6564$.

The single-polynomial curve starts at the 2D floor and ends at the factory
floor; the fan curve starts at MNFS and ends at the same factory floor. The
fan is worth $0.0211$ at $\varepsilon=0$ and nothing at $\varepsilon=s_R$.

## 4. Designs and their prices

Each design is priced by its cost exponent and by the $\varepsilon$ it
delivers. The recurring fact is that a per-candidate test, however cheap,
is still one test per box position.

### 4.1 Segmented sieving with early aborts

For a prime $p\nmid m$ the condition $p\mid a-bm$ cuts a sublattice of
index $p$ in the box, so a line or lattice sieve visits

```
sum_{p <= B_0} #{box points : p | a-bm} = L[2e] * sum_{p<=B_0} 1/p
                                        = L[2e] * (log log B_0 + O(1))
                                        = L[2e + o(H)].
```

Early abort divides out the small primes, computes the remaining cofactor
and discards it when it exceeds the cap. It reduces the *cofactorization*
work, which is $L[2e]\cdot e^{o(H)}$ per surviving candidate and is
therefore already inside the scan exponent; it does not reduce the
$L[2e]$ visits. Total $L[2e+o(H)]$, so $\varepsilon=0$. Segmented and
special-$q$ variants change constants and memory, not the exponent.

### 4.2 ECM-based smoothness detection

ECM finds a factor $p$ in expected $L_p[1/2,\sqrt2]$. For a cutoff
$B=L[\beta]$, $\log(\text{ECM cost})=O(\sqrt\beta\,\sqrt D\,z)=o(H)$, so
one smoothness test costs $e^{o(H)}$
([`smoothness-constant-shaving.md`](smoothness-constant-shaving.md)
(4.1)). The number of candidates is unchanged: to find the $P$ smooth pairs
one must still test the box, so the total is $L[2e+o(H)]$ and
$\varepsilon=0$. ECM is the right tool for splitting an already-found
cofactor; it is not a search accelerator.

### 4.3 Lattice and remainder trees; batch gcd

Bernstein's batch smoothness tests $n$ values of size $X$ in
$O(n\log^2 X)$ arithmetic plus $e^{o(H)}$ factor-base work. The input here
is the box, $n=L[2e]$, so the tree costs $L[2e+o(H)]$ and
$\varepsilon=0$. The same applies to product trees, scaled remainder
trees and batch gcd: they are linear in the number of values supplied. A
"tree over the implicit box" would have to materialize the $L[2e]$ leaves;
the leaves are the input.

### 4.4 Bucketing by cofactors

Bucket each value by its $B_0$-smooth part (or by the size of its
cofactor). Building the buckets requires computing that part for each box
value, which is a sieve; cost $L[2e+o(H)]$, $\varepsilon=0$.

The alternative is to generate the smooth parts instead of sieving them.
The number of $B_0$-smooth integers up to $Am=L[2/3,1/\delta]$ is

```
Psi(Am,B_0) = Am * rho(u) = exp((1/delta) D H - H/(3 delta beta_0) + o(H))
           = exp(Theta(DH)),
```

which is $e^{\Theta(DH)}$, not $L[1/3,c]$ for any finite $c$, because
$DH/H=D\to\infty$. This is far larger than the box $L[2e]$. Bucketing by
generation is strictly worse than scanning; $\varepsilon<0$.

### 4.5 Smooth-number generation plus a window test

The same count defeats the "generate all smooth $v$ and keep those with
$v\bmod m\in[-A,A]$" plan. There are $e^{\Theta(DH)}$ smooth values below
$Am$, of which only $P=L[2e-s_R]$ land in the $A$ windows of width $2A$
around the multiples of $m$. Generating the superset is asymptotically
worse than the box. This is the short-interval obstruction in its cleanest
form: the global smooth-number recursion is output-sensitive on $[1,Am]$,
but the outputs we need are a density-$e^{-\Theta(DH)}$ slice of that
range.

### 4.6 Random sampling plus batch tests

Sample box positions and test them. To collect the $K'$ needed objects at
density $\rho$, a per-position strategy needs $K'/\rho$ probes. For
rational pairs, $K'=P=L[2e-s_R]$ and $\rho=L[-s_R]$, giving $L[2e]$. For
both-smooth pairs, $K'=L[c-v]$ and $\rho=L[-(s_R+s_A)]$, giving
$L[c-v+s_R+s_A]=L[2e]$ by (S). Either way the cost is exactly the box and
$\varepsilon=0$. This is also the black-box lower bound of §5.2.

### 4.7 Lattice enumeration

For each prime $p\le B$ the points with $p\mid a-bm$ form a lattice of
determinant $p$. A complete lattice enumeration visits
$\#\{\text{box}\}\cdot\sum_{p\le B}1/p=L[2e+o(H)]$ points. Lattice
reduction (LLL, multiple-lattice sieve, special-$q$) improves the constant
per prime and the memory pattern; it does not change the total count. The
smooth pairs themselves are isolated (§1), so there is no higher-dimensional
solution lattice to jump between. $\varepsilon=0$.

### 4.8 Summary

| Design | Cost exponent | $\varepsilon$ | Reason |
|---|---:|---:|---|
| segmented/lattice sieve, early abort | $2e+o(H)$ | 0 | visits every box point |
| ECM smoothness test | $2e+o(H)$ | 0 | one $e^{o(H)}$ test per point |
| remainder/product tree, batch gcd | $2e+o(H)$ | 0 | linear in the $L[2e]$ leaves |
| cofactor bucketing (build) | $2e+o(H)$ | 0 | bucket key is a sieve |
| cofactor bucketing (generate) | $\Theta(DH)$ | $<0$ | $\Psi(Am,B_0)=e^{\Theta(DH)}$ |
| smooth generation + window | $\Theta(DH)$ | $<0$ | same superset |
| random sampling | $2e$ | 0 | probes $=K'/\rho$ |
| **ideal primitive** | $2e-s_R$ | $s_R$ | one unit per output |

## 5. Why the natural designs all have $\varepsilon=0$

### 5.1 Tight supply forces a full harvest

The ledger is used at equality: on the both-smooth side the box contains
exactly the number of objects the supply requires. At the MNFS point the box contains
$Q=L[c-v]$ both-smooth pairs and the fan needs all of them for its $L[c]$
relations. At the factory point the box contains $Q=L[\beta^*]$
both-smooth pairs and the algebraic test needs all of them. There is no
surplus on the both-smooth side to subsample.

Oversizing the box does not help either. If the box is enlarged by a
factor $L[\zeta]$, it contains $L[\zeta]$ times the needed objects, and
sampling the required $K'$ costs $K'/\rho=L[2e]$ regardless of $\zeta$;
the exponent is unchanged. So the scan exponent is pinned at $2e$ by the
density, not by a particular choice of box.

### 5.2 The black-box bound

Model the box as $V=L[2e]$ positions, each independently carrying the
needed object with probability $\rho=L[-q]$. A strategy that learns only
from per-position tests makes $k$ tests and sees $\operatorname{Bin}(k,\rho)$
objects in distribution, whatever the (possibly adaptive) choice of
positions, because the answers are independent and identically distributed.
To see $K'$ objects with probability $1-o(1)$ it needs
$k\ge(1-o(1))K'/\rho$. With the tight-supply values above, $K'/\rho=L[2e]$.
Hence

```
k >= (1-o(1)) L[2e],   i.e.  eps = 0.                              (B)
```

This is a theorem about the random-array model. It is not a theorem about
arithmetic: an algorithm is allowed to compute $a-bm$, trial-divide, take
gcds, and exploit correlations. The transfer is the standard random-norm
heuristic H1: for coprime box points the values $a-bm$ behave, for
smoothness, like random integers of the same height. Under H1, (B) applies
to every method whose only access to a value is per-value work.

The bound is also tight up to $e^{o(H)}$: sieving reaches $L[2e+o(H)]$.
So in this model the scan exponent is exactly $2e$ — not merely "no known
method does better".

### 5.3 There is no multiplicative generation rule

The classical output-sensitive enumeration of $y$-smooth integers costs
about their number because the smooth integers are closed under
multiplication: one generates them by recursively multiplying small
primes. The rational-pair set is not closed. The product of two marked
values is

```
(a1 - b1 m)(a2 - b2 m) = a1 a2 - (a1 b2 + a2 b1) m + b1 b2 m^2,
```

which is quadratic in $m$ and is not of the form $a-bm$. It corresponds to
a degree-two object, not to a box point. There is no recursion that
generates the marked set from smaller marked sets. This is the structural
reason the known output-sensitive primitive does not transfer, and it is
independent of the particular parameter point.

### 5.4 What a successful primitive would have to do

It would have to certify, for a whole structured family of positions, that
none (or few) are smooth, in less than the size of the family — or jump
directly between smooth values using arithmetic structure. Divisibility is
the only structure used today, and exploiting it is exactly sieving, which
costs the box. No method of this kind is known. The gap is one of kind,
not of constants: the ladder in §3.5 says a saving of $0.00223$ suffices
to cross $1.90$, yet every known method has saving exactly zero in the
$L$-exponent.

## 6. Relation supply: what changes and what does not

The supply inequality (S), the relation count $R=L[c]$, the column
exponent $c=\max(\beta,\beta_a+v)$ and the matrix are unchanged by
$\varepsilon$. The only row that changes is the rational source:

```
scan 2e  ->  enumeration 2e - eps.
```

So the answer to "supply or constant factor" is: **constant factor only**,
and specifically the cost of the rational source. Consequences:

- The ideal primitive at the factory point replaces the precomputation
  $L[2\alpha^*]=L[2.0068501]$ by $L[2\beta^*]=L[1.6385862]$; the terminal
  matrix is the same $L[\beta^*]$ square. It makes the factory's
  per-target figure a single-input figure in the oracle model.
- It does **not** reach a new supply regime. The floor $2\beta^*$ is the
  crossing of the algebraic test and the linear algebra; neither is
  touched.
- It does **not** lower MNFS at fixed parameters: MNFS's own rows tie at
  $2c=1.9019$, and an output-sensitive scan only removes a row that is
  already tied with the solve. To profit, the algorithm must also switch
  off the fan and move to the single-polynomial point, which is why the
  ladder ends at the factory point rather than below it.

This also explains the survey's phrasing. "MNFS drops to the factory's
$1.6386$" is correct only in the sense that the ideal primitive moves the
optimum to the single-polynomial point; MNFS with its fan intact does not
drop below $1.9019$.

A stronger, different primitive would be a **joint** output-sensitive
enumerator: one that lists both-smooth pairs, or relation-field triples, at
cost proportional to their number. That would change the supply row, not
just the scan, and the floor would be a different optimization. It is not
the lever under study here, and it is a much stronger arithmetic
assumption; we do not price it.

## 7. Comparison

| Setting | Constant | Model / status |
|---|---:|---|
| 2D floor (GNFS, single polynomial, full scan) | 1.9229994 | heuristic; proved model-relative floor in the stated accounting |
| MNFS (fan, full scan) | 1.9018836 | heuristic |
| output-sensitive fan, $\varepsilon=0.00223$ | 1.9000000 | heuristic |
| output-sensitive fan, $\varepsilon=0.12155$ | 1.8000000 | heuristic |
| ideal output-sensitive (oracle, $\varepsilon=s_R$) | 1.6385862 | elementary given the oracle; NFS heuristics for the densities |
| factory per target | 1.6385862 | amortized, heuristic |
| factory precomputation | 2.0068501 | heuristic |
| r44 box, maximal rational sharing | 1.6710993 | model-relative, per [`factory-batch-r44.md`](factory-batch-r44.md) |

Ordering: $1.6385862<1.6710993<1.9018836<1.9229994<2.0068501$. The
output-sensitive ladder spans the interval between MNFS and the factory
floor; it does not go below the factory floor. The $2.0068501$
precomputation is not on the ladder: it is the full scan plus the full
rational loss, i.e. the $\varepsilon=0$ box cost before the table is
compressed to its output size.

The r44 row is a useful check that the floor is not an artefact of the
rational source: even granting the r44 terminal box all rational work, its
per-target floor is $1.6710993$, above $1.6385862$, because its own
algebraic terminal is heavier. Ideal rational enumeration does not repair
that; the $1.6386$ belongs to the plain single-polynomial terminal
accounting.

The $1.923$ row is a proved floor only inside the specified single-field,
common-cutoff, full-scan accounting
([`coppersmith-mnfs-constant.md`](coppersmith-mnfs-constant.md) §2.2). The
ideal primitive changes the scan row, so it lies outside that theorem's
hypothesis; it does not "violate" the floor, it stops assuming the scan.
Likewise, $1.6386$ is still above the NFS-framework floor $1.5263$
(claimed constant, proved exponent); the remaining gap is the algebraic
height $1/\delta$, which output sensitivity on the rational side does not
remove.

## 8. Proved versus heuristic

- **Proved (model).** The row algebra (L), the tight-supply identity, the
  equivalence "ideal enumeration $=$ Coppersmith point" (the elimination
  leading to (C)), and the closed forms for $\beta^*$, $\delta^*$,
  $\alpha^*$ and $2\beta^*$. The black-box bound (B) is a theorem about
  the random-array model (a Chernoff/Yao argument).
- **Proved (cost).** ECM at a cutoff $L[\beta]$ costs $e^{o(H)}$ per
  candidate; batch smoothness/product trees cost linear time in the
  number of supplied values; sieving visits $L[2e+o(H)]$ points; lattice
  enumeration visits $L[2e+o(H)]$ points. These are the inputs to the
  "$\varepsilon=0$" column.
- **Heuristic.** The density exponents $s_R,s_A$ (Dickman/CEP applied to
  the norms); the constants $1.9018836$ and $1.6385862$ (standard NFS
  optimizations); the transfer of (B) from the random-array model to
  $a-bm$ (H1); the fan existence and column independence.
- **Not proved / not claimed.** That no arithmetic algorithm can have
  $\varepsilon>0$. That is an algorithmic state of the art, not a theorem.
  Nor is $1.6385862$ a per-input bound: without the oracle it is the
  factory's amortized per-target figure, and the box-limited per-input
  constant is $1.9018836$ (MNFS) or $1.9229994$ (single polynomial).
- **Not a factoring lower bound.** All constants are optima of a cost
  model. The $1.526$ NFS-framework floor and the $1.211$ unpaid ceiling
  are different statements; see
  [`faster-factoring-landscape.md`](faster-factoring-landscape.md).

In one sentence: the elementary part is the identity
$c_{\rm out}=2\beta^*$; the open part is the existence of an enumerator
that delivers $\varepsilon=s_R$; the NFS densities in between are
heuristic.

## 9. Reproduction

The closed forms and the ladder can be checked with the following. It uses
only the ledger (S) and (L); the minimizations are four-dimensional after
substituting $e$ from (S).

```python
import math
from scipy.optimize import minimize, brentq

def rows(delta, beta, beta_a, v, eps):
    c = max(beta, beta_a + v)
    den = 2 - delta/(3*beta_a)
    e = (c - v + 1/(3*delta*beta) + 1/(3*delta*beta_a))/den
    sR = 1/(3*delta*beta)
    sA = (1/delta + delta*e)/(3*beta_a)
    return e, sR, sA, c, max(2*e - eps, 2*e - sR + v, 2*c)

def T(eps):
    f = lambda x: rows(math.exp(x[0]), math.exp(x[1]),
                       math.exp(x[2]), math.exp(x[3]), eps)[4]
    best = None
    for x0 in ([math.log(1.4), math.log(0.95), math.log(0.826), math.log(0.125)],
               [math.log(1.10), math.log(0.82), math.log(0.82), math.log(1e-6)]):
        r = minimize(f, x0, method='Nelder-Mead',
                     options=dict(xatol=1e-11, fatol=1e-13, maxiter=20000))
        best = r if best is None or r.fun < best.fun else best
    return best.fun

MNFS = ((92 + 26*math.sqrt(13))/27)**(1/3)   # 1.9018836119
assert abs(T(0) - MNFS) < 1e-6
assert abs(T(0.368264) - 1.6385862342) < 1e-6

# closed forms at the ideal point
y = (2 + math.sqrt(6))/6
beta = y**(2/3); delta = y**(-1/3); alpha = beta + 1/(6*math.sqrt(beta))
assert abs(2*beta - 1.6385862342) < 1e-9
assert abs(2*alpha - 2.0068500867) < 1e-9
assert abs(2*math.sqrt(beta) + 1/(6*beta) - 3*beta*beta) < 1e-12

# saving needed to cross 1.90
eps90 = brentq(lambda e: T(e) - 1.90, 0.0, 0.05, xtol=1e-10)  # 0.0022293
print(MNFS, T(0.121550), eps90)
```

The single-polynomial slice is the same code with $v=0$ and
$\beta_a=\beta$; it gives $(64/9)^{1/3}$ at $\varepsilon=0$ and
$1.6385862$ at $\varepsilon=s_R$.

## 10. References

- D. Coppersmith, *Modifications to the number field sieve*, J.
  Cryptology **6** (1993), 169–180,
  [DOI](https://doi.org/10.1007/BF00198464). MNFS and the factory.
- D. J. Bernstein and T. Lange, *Batch NFS*, SAC 2014,
  [ePrint 2014/921](https://eprint.iacr.org/2014/921).
- D. J. Bernstein, *Batch smoothness testing*, and the scaled remainder
  tree; see the batch-NFS reference and
  [`smoothness-constant-shaving.md`](smoothness-constant-shaving.md) §5.
- K. Dvijotham et al., *Fan Factories: Multiple Number Fields in
  Factorization Factories and Batch NFS*, Google DeepMind working paper,
  5 Nov 2026,
  [PDF](https://storage.googleapis.com/deepmind-media/papers/Fan_Factories_Multiple_Number_Fields_in_Factorization_Factories_and_Batch_NFS.pdf).
- J. D. Lee and R. Venkatesan, *Rigorous analysis of a randomised number
  field sieve*, J. Number Theory **187** (2018), 92–159,
  [arXiv:1805.08873](https://arxiv.org/abs/1805.08873).
- E. R. Canfield, P. Erdős and C. Pomerance, *On a problem of Oppenheim
  concerning “factorisatio numerorum”*, J. Number Theory **17** (1983),
  1–28. The uniform smoothness count behind $s_R,s_A$.
- [`research/coppersmith-mnfs-constant.md`](coppersmith-mnfs-constant.md):
  the $(b,\kappa,g)$ accounting, the Coppersmith point, and the r44 rows.
- [`research/factory-batch-r44.md`](factory-batch-r44.md): the amortized
  model $C(\mu)=\max(s-\mu,t)$, the factory point $(2.0068501,1.6385862)$,
  and the r44 maximal-sharing floor $1.6710993$.
- [`research/smoothness-constant-shaving.md`](smoothness-constant-shaving.md):
  the scan row $2v$, the $e^{o(H)}$ cost of ECM and batch testing, and the
  large-prime charge.
- [`research/global-nfs-optimization.md`](global-nfs-optimization.md) and
  [`research/mnfs-k-optimization.md`](mnfs-k-optimization.md): the
  $\omega<2$ and output-sensitive-enumeration routes as the two live
  levers.
- [`research/sub-190-survey.md`](sub-190-survey.md) §9.4: the lever as
  stated, with the density $L[-0.25]$ and the MNFS/factory comparison.

# Cyclotomic and special-form coverage for the `1.526` path

**Status.** This note counts how many inputs can use an SNFS-style
`L[1/3,(32/9)^(1/3)]` path through a known low-height polynomial or a
cyclotomic value, and prices a hybrid that tries that path before a general
fallback. The coverage counts are elementary and unconditional. The constant
`1.5262856567...` is the standard heuristic SNFS constant; `1.923` and
`1.902` are the heuristic GNFS and MNFS constants. The constant-versus-height
table in §4 is a model calculation in the same single-field terminal ledger
used to derive `1.526` and `1.923` in
[the MNFS comparison note](coppersmith-mnfs-constant.md); it is not a new
full-algorithm bound. The headline is:

1. **No positive density.** At the SNFS height, special forms cover at most
   `X^(1/2+o(1))` integers up to `X`; the cyclotomic leading term is exactly
   `2(sqrt(2)-1)X^(1/2)+O(X^(1/4+o(1)))`. The fraction of all integers, of
   semiprimes, and of balanced (hard) semiprimes is at most `X^(-1/2+o(1))`.
2. **Finding the form is cheap relative to the fallback.** A constructive
   detector costs `O(h^2 D^2 polylog(N))` for height `h`; with the useful
   height budget `log h = O(H)` this is `L[1/3,2c+o(1)]`, and choosing
   `2c <= c_gen` keeps it at or below the fallback.
3. **Hybrid constants are the fallback constants.** The worst case and the
   average case over uniform `N` (or over hard semiprimes) are both
   `1.9229994271` with a GNFS fallback, or `1.9018836119` with an MNFS
   fallback. The `1.5262856567` figure is only the conditional cost on the
   zero-density special set. It is never a general worst-case or average-case
   bound.

## 1. What a special form has to be

Let `X >= 2` and `N in [X,2X]`. Put

$$
H=(\log N)^{1/3}(\log\log N)^{2/3},\qquad
D=\Bigl(\frac{\log N}{\log\log N}\Bigr)^{1/3},
$$

so `H = D log log N`, `log N = D^2 H`, and `e^{DH}=L[2/3]`.

A **special representation** of `N` is a pair `(f,m)` with

$$
f\in\mathbb Z[x],\qquad d=\deg f\ge2,\qquad
\|f\|_\infty=\max_i|f_i|\le h,\qquad N=|f(m)|.
$$

The cyclotomic case is `f = Phi_k`, `m = a`, `d = phi(k)`. We exclude `d=1`:
the linear polynomial `f(x)=x`, `m=N` represents every integer, but it has no
second (algebraic) side and gives no SNFS saving. This exclusion is essential;
without it the coverage question is trivial.

The height is measured on the `e^{DH}=L[2/3]` scale. Write

$$
\log h = A\,DH .
$$

The standard SNFS class is `A -> 0`, i.e. `log h = o(DH)`. In particular
`log h = O(H)` gives `A = O(1/D) -> 0`, so it is well inside the SNFS class.
A fixed coefficient height is the special case `A = 0` exactly.

The single-field, common-cutoff terminal ledger used in
[the MNFS comparison](coppersmith-mnfs-constant.md) has field degree
`delta D` and coefficient-height exponent `A`. Its relaxed supply inequality
(equation (2) there, with `v=C/2` and `b=r=a`) is

$$
C \ge b+\frac{1/\delta+A+\delta C/2}{3b}.
$$

At `b=C/2` this is equivalent to

$$
3C^2-2\delta C-4A-\frac4\delta\ge0,
$$

so the smallest constant is

$$
C(A,\delta)=\frac{\delta+\sqrt{\delta^2+12A+12/\delta}}{3}.
\tag{1}
$$

Two checks fix the units:

* `A=0`, optimized at `delta=sqrt(2/C)`, gives `C^3=32/9` and
  `C=(32/9)^(1/3)=1.5262856567...`.
* `A=1/delta`, optimized at `delta=2/sqrt(C)`, gives `C^3=64/9` and
  `C=(64/9)^(1/3)=1.9229994271...`.

The second case is the generic base-`m` polynomial: its coefficients are at
most `m=N^(1/d)`, so `log h<=log m=(log N)/d=DH/delta`, i.e. `A<=1/delta`.
This is the phase boundary used in §4.

## 2. Exact coverage at the SNFS height

### 2.1 Fixed degree and height

For `2 <= d <= D` and `h >= 1`, let `S_X(d,h)` be the set of
`N in [X,2X]` having a degree-`d` representation of height at most `h`.

**Lemma 2.1.** With an absolute implied constant,

$$
|S_X(d,h)|\le (2h+1)^{d+1}\bigl((2X)^{1/d}+4h+1\bigr).
\tag{2}
$$

**Proof.** There are at most `(2h+1)^{d+1}` polynomials. For a fixed `f` with
leading coefficient `a_d != 0`, every `m > 2h` satisfies

$$
|f(m)|\ge |a_d|m^d-\sum_{i<d}|a_i|m^i
\ge m^d-\frac{h(m^d-1)}{m-1}\ge \frac{m^d}{2},
$$

so `m <= (2X)^(1/d)`. The `|m| <= 2h` range contributes at most `4h+1`
values per polynomial, which is the second term. `square`

### 2.2 The SNFS height

**Corollary 2.2.** Suppose `log h = o(DH)` (the SNFS height) and
`2 <= d <= C D` for a fixed `C`. Then

$$
\Bigl|\bigcup_{d=2}^{\lfloor CD\rfloor} S_X(d,h)\Bigr|
\le X^{1/2+o(1)}.
\tag{3}
$$

**Proof.** The `d=2` term is at most `(2h+1)^3(2X)^(1/2)`. Since
`log h=o(DH)`, `(2h+1)^3 = exp(o(DH)) = X^{o(1)}`, so this term is
`X^(1/2+o(1))`. For `d>=3`,
`(2h+1)^{d+1} = exp(O(D)\,o(DH)) = exp(o(\log X)) = X^{o(1)}` and
`X^{1/d} <= X^{1/3}`. There are `O(D) = X^{o(1)}` degrees, so the tail is
`X^(1/3+o(1))`. `square`

The dominant term is the quadratic `d=2` term. In particular, the number of
integers in `[X,2X]` with a degree-two representation of height
`h = exp(O(H))` is at most `(2h+1)^3(2X)^(1/2) = X^(1/2+o(1))`.

If the height is allowed to grow as `h = exp(cH)` for a fixed `c`, the
leading constant is explicit:

$$
|S_X(2,h)| \le (2h+1)^3 (2X)^{1/2}
= X^{1/2}\exp(3cH+o(H)),
$$

which is still `X^(1/2+o(1))` because `H = o(log X)`. Thus any fixed
`L[1/3]`-scale height gives the same `X^(1/2)` order.

### 2.3 Cyclotomic values

**Corollary 2.3.** For `k >= 3`, let `N = Phi_k(a)`. The number of such
`N in [X,2X]` is `O(X^{1/phi(k)})`. The indices with `phi(k)=2` are
`k=3,4,6`. The identity `Phi_6(a)=Phi_3(a-1)` shows that `k=3` and `k=6`
give the same set of values, so only the `k=3` and `k=4` families are
distinct at leading order. Each contributes `(sqrt(2)-1)X^{1/2}+O(1)`
values, and the two families are disjoint: `a^2 < a^2+a < (a+1)^2`, so
`Phi_3(a)=Phi_4(b)` has no positive solution. Hence the total number of
distinct cyclotomic values in the interval is

$$
2(\sqrt2-1)X^{1/2}+O\bigl(X^{1/4+o(1)}\bigr)
=0.8284271247\ldots\,X^{1/2}+O(X^{1/4+o(1)}).
\tag{4}
$$

If one only requires `N | Phi_k(a)` with a cofactor `<= X^{o(1)}`, multiply
the count by `X^{o(1)}`.

**Proof.** `Phi_k(a)=a^{phi(k)}(1+O(1/a))`, so the `a`-interval has length
`O(X^{1/phi(k)})`. For `k=3` and `k=4` the roots of `Phi_k(a)=X,2X` give an
interval of length `(sqrt2-1)X^{1/2}+O(1)`. The `k=6` values satisfy
`Phi_6(a)=Phi_3(a-1)` and add no new values beyond the `k=3` family. The
`k=3` and `k=4` families are disjoint because `a^2<a^2+a<(a+1)^2` for
`a>=1`. If `phi(k)=d`, then `k << d log log d`, so the number of such `k` is
`X^{o(1)}`; the next degrees contribute `O(X^{1/4+o(1)})`. `square`

### 2.4 Semiprimes and hard semiprimes

Let `N` be a semiprime, and let `N` be **hard** if `N=pq` with both primes in
`(X^{1/2}/2, 2X^{1/2})` (balanced). The number of semiprimes up to `X` is
`~ X log log X / log X`; the number of balanced semiprimes is
`Theta(X/log^2 X)`. Corollary 2.2 bounds the special subset by
`X^{1/2+o(1)}` in either case. Therefore

$$
\frac{\#\{\text{special semiprimes}\le X\}}{\#\{\text{semiprimes}\le X\}}
\le X^{-1/2+o(1)},
\tag{5}
$$

and the same bound holds for balanced/hard semiprimes. **No positive
density.**

### 2.5 The positive-density threshold

For fixed degree `d`, (2) shows that a positive density requires

$$
h^{d+1}\gtrsim X^{1-1/d},
\qquad\text{i.e.}\qquad
h\gtrsim X^{(d-1)/(d(d+1))}.
\tag{6}
$$

At `d=2` this is `h >~ X^{1/6}`. At that height

$$
\log h=\frac16\log X=\frac{D^2H}{6},
\qquad A=\frac{\log h}{DH}=\frac D6\to\infty,
$$

so the ledger constant (1) is no longer `1.526`: for large `A` it grows like
`sqrt(A)`, and the time is `L[1/2]`, not `L[1/3]`. Quantitatively, with
`h=X^eta` the optimized constant is `C ~ 2 sqrt(eta D/3)`, so the time is

$$
L[1/2,\,2\sqrt{\eta/3}+o(1)].
$$

At `eta=1/6` this is `L[1/2,sqrt(2)/3+o(1)] = L[1/2,0.4714...+o(1)]`.
Thus **positive density and the `1.526` constant are mutually exclusive for
quadratics.** At degree `d=Theta(D)` the threshold (6) is
`h >~ X^{1/D}=exp(DH)`, which is exactly the generic base-`m` height; there
the polynomial is the general NFS polynomial, not a special-form speedup.

## 3. Cyclotomic specialization and the supply line

The SNFS-usable cyclotomic forms are the values `N = Phi_k(a)` with `a` in
the range that puts `N` in `[X,2X]` (so `a` is about `X^{1/phi(k)}`), and with
the coefficient height of `Phi_k` small (or `N` dividing such a value with a
small cofactor). For the dominant `k=3,4,6` the height is `1`, so the
polynomial is genuinely SNFS-height (with `k=3` and `k=6` giving the same
value family).
The count is (4). For larger `k`, the coefficient height of `Phi_k` grows,
but the count `O(X^{1/phi(k)})` is independent of the height and is even
smaller. The `1.526` constant additionally requires the height to be
`o(DH)`, which holds for the dominant `k=3,4,6` and for `k` with few prime
factors, and fails only for large `k` whose count is already negligible. In
every case the set of cyclotomic values is thin.

This is **not** the same promise as the repository's cyclotomic-supply line.
There, one is given (or constructs) a multiple `M` of `Phi_k(p)` at an
unknown prime factor `p | N`; a polynomial-time splitter then recovers `p`.
The results in [cyclotomic-supply.md](cyclotomic-supply.md) and
[cyclotomic-order-multiples.md](cyclotomic-order-multiples.md) concern that
supplied-multiple promise, not an SNFS polynomial `f` with `f(m)=N`. They do
not increase the set of `N` that are cyclotomic values.

The supply line also contains a matching obstruction. For every fixed finite
list of indices and polynomials, a fraction at least `1-epsilon` of balanced
prime pairs has `gcd(Phi_k(t),P_i(N)) <= C` at both primes, so the residual
`Phi_k(t)/gcd(...)` is `>> N^{phi(k)/2}`. Size-dependent lists, lists with
growing indices `K=X^{o(1)}`, and exponents built from `floor(sqrt(aN))` all
leave a large residual on a fraction tending to one. Consequently one cannot
manufacture a small cyclotomic **multiple** for a positive proportion of
balanced semiprimes by choosing a public exponent list. This is consistent
with, and independent of, the coverage count (4).

The precomputed-list and overlap results
([polynomial-order-supply.md](polynomial-order-supply.md),
[cyclotomic-overlap-count.md](cyclotomic-overlap-count.md),
[moderate-cyclotomic-overlap.md](moderate-cyclotomic-overlap.md)) are also
different models: fixed lists of supplied polynomials, lattice recovery of a
hidden factor, or gcds of `Phi_k` at the two primes. They give populations of
order `X^{1+o(1)}` or `X^{2-theta+o(1)}` for their respective promises, not
SNFS-height polynomial values. None of them changes the `X^{1/2+o(1)}` SNFS
coverage.

Even lower special-form constants exist in still narrower classes. The
one-sided index NFS's `1.211` row for balanced `p^2 q` requires the coarse
split of `N` to be known in advance; it is an even thinner special class and
does not affect the density conclusions here.

## 4. The constant-versus-height trade-off

The following is a **model calculation in the terminal ledger (1)**. It ties
the field degree `delta D` to the representation degree (the same field is
used in the terminal step). It is included to show how the constant degrades
as the height grows; it is not a new full-algorithm theorem. The repository's
own caveat applies: terminal-step-only relaxations can shrink once all rows
are priced ([coppersmith-mnfs-constant.md](coppersmith-mnfs-constant.md), §6).
Because the full constant is the maximum of the row constants and the terminal
row is one of them, every input whose full constant is at most `c` also has
terminal constant at most `c`. Hence the density bound (9) is an upper bound
for the full-algorithm set, not only for the terminal relaxation.

Fix a target constant `c` with

$$
c_{\mathrm{SNFS}}=(32/9)^{1/3}\le c<c_{\mathrm{gen}},
$$

where `c_gen = (64/9)^(1/3)` for a GNFS fallback or
`((92+26 sqrt(13))/27)^(1/3)` for an MNFS fallback.

For degree `d=delta D` and height exponent `A`, (1) gives

$$
C(A,\delta)\le c
\quad\Longleftrightarrow\quad
A\le A_c(\delta):=\frac{3c^2-2\delta c-4/\delta}{4}.
\tag{7}
$$

The count at this degree is at most `X^{A delta+o(1)}` for `delta=Theta(1)`
(the range where the maximum below is attained) as long as `A delta<1`. If
`A delta>=1`, then `A>=1/delta`, so `h>=m=N^{1/d}`; the base-`m` expansion has
all digits below `m<=h`, every `N` is represented, and
`C(A,delta)>=C(1/delta,delta)>=c_gen`, contradicting `c<c_gen`. Hence for
`c<c_gen` the non-generic case always has `A delta<1`.

Maximizing `A_c(delta) delta` over `delta>0` gives

$$
\max_{\delta>0} A_c(\delta)\delta
=\frac{9c^3}{32}-1=:\Theta(c),
\tag{8}
$$

attained at `delta=3c/4`. Adding the fixed-degree `d=2` floor `X^{1/2}` (the
classical fixed-degree SNFS term of §2, not the `delta->0` limit of (1)), the
union over degrees is at most

$$
X^{\max(1/2,\Theta(c))+o(1)}.
\tag{9}
$$

**Consequences.**

* At `c=c_SNFS`, `Theta(c_SNFS)=0`, so the coverage exponent is `1/2`; this
  is the `X^{1/2+o(1)}` count of §2.
* For every `c<c_gen`, `Theta(c)<1`, so (9) is `o(X)`: **zero density**.
* At `c=c_gen`, `Theta(c_gen)=9(64/9)/32-1=1` exactly. The extremal
  representation has `delta=3c_gen/4`, `A=1/delta`, i.e. it is the generic
  base-`m` polynomial. The bound becomes trivial (`X^{1+o(1)}`), but the
  covering family is the fallback itself, not a special-form speedup.

The exact values are collected in the table.

| `c` | `Theta(c)=9c^3/32-1` | coverage exponent `max(1/2,Theta)` | fraction bound |
|---:|---:|---:|---:|
| `1.5262856567` (SNFS) | `0` | `1/2` | `X^(-1/2+o(1))` |
| `1.6000000000` | `0.1520000000` | `1/2` | `X^(-1/2+o(1))` |
| `1.7000000000` | `0.3817812500` | `1/2` | `X^(-1/2+o(1))` |
| `1.7471609295` (`(16/3)^(1/3)`) | `1/2` | `1/2` | `X^(-1/2+o(1))` |
| `1.8000000000` | `0.6402500000` | `0.6402500000` | `X^(-0.359750+o(1))` |
| `1.9018836119` (MNFS) | `0.9348368038` | `0.9348368038` | `X^(-0.065163+o(1))` |
| `1.9229994271` (GNFS) | `1` | `1` | `1` (trivial; generic) |

For the MNFS row the exact expressions are

$$
\Theta(c_{\mathrm{MNFS}})
=\frac{13\sqrt{13}-2}{48}
=0.9348368037\ldots,
\qquad
1-\Theta
=\frac{50-13\sqrt{13}}{48}
=0.0651631962\ldots.
$$

Thus even if the special path is allowed to be as fast as MNFS (`1.902`), the
set on which it is faster has density at most `X^{-0.0652+o(1)}`. If it is
allowed only the SNFS constant, the density is at most `X^{-1/2+o(1)}`.

**Why the phase transition is exactly at the fallback.** The generic
base-`m` polynomial for any `N` and any `d` has `m=floor(N^{1/d})` and digits
in `[0,m)`. It is constructible in polynomial time for every `N`. Its height
is at most `m`, with worst-case height `m`; the worst-case height has
`A=1/delta`, and (1) minimized over `delta` is `c_gen`. For
`A>=1/delta` every `N` is representable at that height, but the constant is
at least `c_gen`. For `A<1/delta`, the digit condition is a genuine
restriction, and the count is `X^{A delta+o(1)}<X`. This is the exact sense in
which positive density forces the general fallback.

## 5. Finding the form: the detector and its cost

The coverage bounds count existence. The following detector makes them
constructive within the height budget.

**Algorithm 5.1** (degree-`d` detector). Given `N`, `d`, `h`:

1. For each candidate leading coefficient `a=1,...,h`:
2. Compute `m_0=floor((N/a)^{1/d})`.
3. For each `m` in `[m_0-Ch,m_0+Ch]` with `m>2h`:
4. Compute the balanced base-`m` digits `r_0,...,r_s` of `N`
   (`|r_i|<=m/2`).
5. If `s<=d`, `r_s=a`, and `|r_i|<=h` for all `i`, output
   `f(x)=sum r_i x^i`, `m`.

**Lemma 5.2.** If `N=f(m)` with `deg f=d`, `||f||_infty<=h`, leading
coefficient `a in [1,h]` (for `N>0` and `m>2h` the leading coefficient is
positive), and `m>2h`, the algorithm finds a representation of `N`.

**Proof.** Write `N=a m^d+R` with
`|R|<=h(1+m+...+m^{d-1})<=2h m^{d-1}`. Then

$$
\Bigl|\Bigl(\frac Na\Bigr)^{1/d}-m\Bigr|
\le \frac{2h m^{d-1}}{d m^{d-1}}=\frac{2h}{d}\le h,
$$

so the true `m` is in the window. Since `m>2h`, the balanced base-`m`
expansion is unique: if two coefficient vectors in `[-h,h]` agreed, their
difference would have a lowest nonzero digit divisible by `m` but of absolute
value `<m`. Hence the digits are the coefficients of `f`. `square`

The case `m<=2h` gives
`N<=h(d+1)(2h)^d=exp(O(d log h+log d))`. In the regime
`log h=o(DH)` and `d<=CD` this is `exp(o(log X))=X^{o(1)}`, so for large `X`
it cannot occur with `N>=X`. Small `N` is handled separately (trial division
up to a fixed bound, or a direct scan). Consequently the constructive coverage
matches the existence bound (3) for forms with `m>2h`; the excluded range is
only `X^{o(1)}` inputs.

**Cost 5.3.** For each degree, the algorithm tests `h(2Ch+1)=O(h^2)` pairs
`(a,m)`, each costing `O(d)` big-integer operations, i.e.
`O(d M(log N))` bit operations. Over `d<=D_max` the total is

$$
O(h^2 D_{\max}^2 M(\log N)).
\tag{10}
$$

If `log h=cH`, then `h^2=L[1/3,2c]` and `D_max^2=L[0]`, so the detector costs

$$
L[1/3,\,2c+o(1)].
\tag{11}
$$

If instead `log h=A\,DH`, then `h^2=L[2/3,2A]`. Since `DH >> H`, this is
larger than any `L[1/3]` bound for fixed `A>0`; the detector itself would
become the bottleneck. Thus the usable height budget for an
`L[1/3]`-dominated hybrid is `log h=O(H)`, not the full `L[2/3]` height.

**Choosing the budget.** To keep the detector at or below the fallback,
choose `c<=c_gen/2`:

* Conservative: `c=c_SNFS/2=0.7631428...`, detector
  `L[1/3,1.5262857]`, same as the special path.
* Maximal: `c=c_gen/2`, detector `L[1/3,c_gen]`, tying the fallback.
  With a GNFS fallback this is `c<=0.9614997...`; with MNFS,
  `c<=0.9509418...`.

The cyclotomic detector is cheaper. For `f=Phi_k`, iterate `k` with
`phi(k)<=D`, compute `m=floor(N^{1/phi(k)})`, and test `Phi_k(m)=N` (or
divisibility with a small cofactor). There are `D log log D=X^{o(1)}` such
`k`, and each test is `poly(log N)`, so the cost is `X^{o(1)}`. It finds the
cyclotomic part of (4) with `phi(k)<=D`; the neglected tail has `phi(k)>D`
and is `X^{o(1)}` in count.

We do not claim that `h^2` in (10) is optimal. The density and constant
conclusions do not depend on the detector: even a free detector cannot cover
a positive density below `c_gen`, by §4.

## 6. The hybrid algorithm and its constants

Define the hybrid algorithm:

1. Run the detector with height budget `log h=cH`, where `2c<=c_gen`.
2. If a form is found, run SNFS at constant `c_SNFS+o(1)`.
3. Otherwise run the general fallback at constant `c_gen`.

The detector is charged to every input, including the inputs on which it
fails. If a detected form fails during the SNFS run, the algorithm can fall
back to the general path; the combined cost is then still `L[c_gen]`, so the
constants below are unchanged.

**Worst case.** For a non-special `N`, or a special `N` whose form lies
outside the budget, the detector fails and the fallback runs. Hence

$$
T_{\mathrm{worst}}=L[c_{\mathrm{gen}}],
\qquad
c_{\mathrm{gen}}=
\begin{cases}
(64/9)^{1/3}=1.9229994271\ldots,&\text{GNFS fallback},\\
((92+26\sqrt{13})/27)^{1/3}=1.9018836119\ldots,&\text{MNFS fallback}.
\end{cases}
$$

The detector contributes `max(1.526,2c)<=c_gen`. The `1.526` constant is
**not** the worst case; the adversary simply chooses an `N` with no
budgeted representation. If one allows `2c>c_gen`, the worst case becomes
`2c>c_gen`, i.e. the search is worse than not searching at all.

**Average case.** For `N` uniform in `[X,2X]`, let
`f_X=|S_X|/X<=X^{-1/2+o(1)}` be the special fraction. Then

$$
\mathbb E[T]
\le L[2c]+(1-f_X)L[c_{\mathrm{gen}}]+f_X L[c_{\mathrm{SNFS}}]
=(1+o(1))L[c_{\mathrm{gen}}].
\tag{12}
$$

Indeed

$$
f_X L[c_{\mathrm{SNFS}}]
=L[c_{\mathrm{gen}}]\cdot
\exp\bigl((c_{\mathrm{SNFS}}-c_{\mathrm{gen}}+o(1))H\bigr)f_X,
$$

and `f_X<=exp(-(1/2+o(1))D^2H)`, while the other factor is
`exp(O(H))`; the product is superpolynomially smaller than `L[c_gen]`.
Therefore the average constant is exactly `c_gen`, not a weighted average
between `1.526` and `1.923`.

**Hard semiprimes.** The same computation with the uniform distribution on
balanced semiprimes gives the same conclusion, because the special fraction
is still `<=X^{-1/2+o(1)}` and the total number of balanced semiprimes is
`Theta(X/log^2 X)`.

**Conditional constants.** If the input is promised to lie in the special set,
the cost is `L[1.5262856567+o(1)]`; with the conservative budget
`c=c_SNFS/2` the detector is at most the same, and with a larger budget it is
at most the fallback. This is a conditional statement about a zero-density
input class. It is not an average over the input space and it is not a
worst-case bound over all `N`.

The numerical summary is:

| Input class | GNFS fallback | MNFS fallback |
|---|---:|---:|
| Worst case over all `N` | `1.9229994271` | `1.9018836119` |
| Average over uniform `N` | `1.9229994271` | `1.9018836119` |
| Average over hard semiprimes | `1.9229994271` | `1.9018836119` |
| Conditional on special set | `1.5262856567` | `1.5262856567` |

## 7. Relation to the repository's cyclotomic research

The cyclotomic-supply results are frequently summarized as "a cyclotomic
multiple splits `N` in polynomial time". That statement has a different
quantifier from the SNFS coverage question:

* **Supply model.** A multiple `M` of `Phi_k(p)` is supplied, where `p` is an
  unknown prime factor. The splitter uses `M` and `N`; it does not need
  `N=Phi_k(a)`. The promise is on `M`, not on the shape of `N`.
* **SNFS model.** The input itself is `N=f(m)` with small `f` and `m`, or
  `N=Phi_k(a)` with small `a`. The polynomial is known from `N` alone and
  supplies the algebraic side of the sieve.

The supply line's density-one residual bounds show that the first promise is
not freely available: for any fixed public exponent list, most balanced pairs
have a large residual, so the supplied multiple is far from a full cyclotomic
value. The SNFS line's coverage count shows that the second promise is also
thin: only `X^{1/2+o(1)}` inputs have the required small-height polynomial.
The two obstructions are different, and neither converts the other into a
positive-density fast path.

The precomputed-list construction in
[polynomial-order-supply.md](polynomial-order-supply.md) is the closest to a
positive-density statement: for fixed lists the number of covered products is
at most `X^{1+o(1)}`, and a construction attains `X/(log X)^{C_t}`. But the
model is a supplied-multiple/lattice-decoding model, and the exponent
`1+o(1)` is the population exponent for that model, not an SNFS height count.
It does not give a small-height `f` with `f(m)=N` for a positive fraction of
`N`.

## 8. Summary and exact constants

**Coverage.**

* At the SNFS height (`log h=o(DH)`), the number of `N in [X,2X]` with a
  degree-`d` representation, `2<=d<=CD`, is at most `X^{1/2+o(1)}`; the
  dominant term is the quadratic one, `(2h+1)^3(2X)^{1/2}`.
* Cyclotomic values `Phi_k(a)` contribute
  `2(sqrt2-1)X^{1/2}+O(X^{1/4+o(1)}) = 0.8284271247... X^{1/2}+O(X^{1/4+o(1)})`
  (`Phi_6(a)=Phi_3(a-1)`, so the `k=6` family is not a third family, and the
  `k=3` and `k=4` families are disjoint).
* The fraction of all integers, of semiprimes, and of balanced semiprimes is
  at most `X^{-1/2+o(1)}`. There is no positive-density special-form family
  at the SNFS height.
* Positive density at fixed degree `d` requires
  `h >~ X^{(d-1)/(d(d+1))}`; at `d=2` this is `X^{1/6}`, and the constant is
  then `L[1/2,sqrt(2)/3+o(1)]`, not `1.526`.
* In the terminal-ledger interpolation, a constant `c<c_gen` covers at most
  `X^{max(1/2,9c^3/32-1)+o(1)}` integers. At `c=c_gen` the exponent reaches
  `1`, but the extremal representation is the generic base-`m` polynomial,
  i.e. the fallback itself.

**Finding the form.**

* Detector cost: `O(h^2 D^2 M(log N))`. With `log h=cH` this is
  `L[1/3,2c+o(1)]`; with `2c<=c_gen` it is at or below the fallback.
* The conservative budget `c=c_SNFS/2` makes the detector
  `L[1/3,1.5262857]`; the maximal budget `c=c_gen/2` makes it
  `L[1/3,c_gen]`.
* Cyclotomic detection is `X^{o(1)}`.
* A height budget on the `L[2/3]` scale, `log h=A DH` with `A>0`, makes the
  `h^2` detector `L[2/3,2A]`, which is worse than any `L[1/3]` fallback; the
  usable budget is the `L[1/3]` scale.

**Hybrid constants.**

* Worst case: `1.9229994271` (GNFS) or `1.9018836119` (MNFS).
* Average over uniform `N`: the same.
* Average over hard semiprimes: the same.
* Conditional on the special set: `1.5262856567`.
* The `1.526` figure is never a general worst-case or average-case bound.

**Exact constants used.**

| Quantity | Value |
|---|---:|
| `c_SNFS=(32/9)^(1/3)` | `1.5262856567377758` |
| `c_GNFS=(64/9)^(1/3)` | `1.9229994270765445` |
| `c_MNFS=((92+26 sqrt13)/27)^(1/3)` | `1.9018836118648392` |
| `Theta(c)=9c^3/32-1` | formula (8) |
| knee `(16/3)^(1/3)` | `1.7471609294725976` |
| `Theta(c_MNFS)=(13 sqrt13-2)/48` | `0.9348368037714970` |
| `1-Theta(c_MNFS)=(50-13 sqrt13)/48` | `0.0651631962285030` |
| `delta_SNFS=sqrt(2/c_SNFS)=3c_SNFS/4` | `1.1447142425533319` |
| `delta_GNFS=2/sqrt(c_GNFS)=3c_GNFS/4` | `1.4422495703074083` |
| cyclotomic leading constant `2(sqrt2-1)` | `0.8284271247461903` |

## References

* [The known faster-factoring landscape](faster-factoring-landscape.md)
* [Coppersmith's MNFS constant in the `L[1/3,c]` units](coppersmith-mnfs-constant.md)
* [Classical general-integer factoring: is there a route below `1.90`?](sub-190-survey.md), especially §§8.1–8.2
* [Cyclotomic multiples computed from the input](cyclotomic-supply.md)
* [Deterministic splitting from one cyclotomic multiple](cyclotomic-order-multiples.md)
* [How many balanced products can fixed polynomials supply?](polynomial-order-supply.md)
* [How often two cyclotomic values can have nearly maximal gcd](cyclotomic-overlap-count.md)
* [Prime pairs with a common cyclotomic divisor above a power threshold](moderate-cyclotomic-overlap.md)
* D. Coppersmith, *Modifications to the number field sieve*, J. Cryptology
  **6** (1993), 169–180.
* J. Lee and R. Venkatesan, *Rigorous analysis of a randomised number field
  sieve*, J. Number Theory **187** (2018), 92–159.
* C. Pomerance, *A Tale of Two Sieves*, Notices Amer. Math. Soc. **43**
  (1996), 1473–1485.
* D. Zhu, X. Lv, and X. Liu, *On the complexity formulae of the number field
  sieve and its variants*, Designs, Codes and Cryptography **94**, 51 (2026).

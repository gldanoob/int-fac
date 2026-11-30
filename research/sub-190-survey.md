# Classical general-integer factoring: is there a route below `1.90`?

Status: 30 November 2026. This note expands the candidate list in
[faster-factoring-landscape.md](faster-factoring-landscape.md). It
surveys classical general-integer factoring algorithms for a heuristic
constant below `1.90` in `L_N[1/3,c]`, or for an exponent below `1/3`. It
deliberately separates four questions that are often conflated:

1. **One input, from scratch.** The whole cost, including any
   precomputation, is charged to that input.
2. **Amortized / shared precomputation.** Many integers of the same size
   share a one-time table or computation.
3. **Special-form input.** `N` has a known low-height polynomial
   representation, e.g. `N = a^e +/- b`.
4. **Finite-field discrete logarithm.** The algorithm works in
   `F_{q^n}` and exploits a known characteristic.

The headline is:

- **No published per-input, general-`N`, classical method has a heuristic
  constant below `1.90`.** The best is Coppersmith's multiple number
  field sieve (MNFS) at
  `((92 + 26 sqrt(13))/27)^(1/3) = 1.9018836...`, only `0.00188` above
  `1.90`.
- **Sub-`1.90` constants do exist**, but only in the amortized,
  special-form, or finite-field settings listed below. None of them is a
  per-input general-`N` bound.
- **No classical general-`N` method with exponent below `1/3` is known.**
  The best rigorous general bound is still `L_N[1/2,1]` (Lenstra--
  Pomerance, 1992), unless one accepts the unverified 2026 Cogentic claim
  of `L_N[1/3,105]`. A constant of `105` is not a constant improvement
  over `1.90`.

The closest thing to a lower bound is the 2026 Zhu--Lv--Liu framework
result: the standard NFS/tower framework cannot go below
`L(1/3, (32/9)^(1/3)) = L(1/3, 1.526...)` and cannot have exponent below
`1/3` inside that framework. The exponent part is proved; the `1.526`
constant part is stated in the paper and should be treated as claimed
unless the full proof is checked. It is a framework result, not a lower
bound for all factoring algorithms.

## 1. Notation and accounting

Write

```
L_N[alpha, c] = exp((c + o(1)) (ln N)^alpha (ln ln N)^(1-alpha)).
```

`L[c]` means `L_N[1/3,c]`. A statement `time = L[c]` is a heuristic
asymptotic statement: the `o(1)` is not effective, and the standard NFS
smoothness, independence and dependency heuristics are assumed. A
"proved" statement below means an actual theorem, not an NFS heuristic.

A term such as `L[1.704]` may be an **area--time** cost, not a RAM time.
This distinction matters for batch NFS, whose headline number is an AT
product. The tables say which model is being used.

## 1.1 Master table

The table gives the constant, scope, status and the short obstruction.
Details and sources are in the sections below. "Amortized" means the
constant is per target after shared work or for a batch; it is not a
one-input from-scratch bound.

| Method | Constant | Scope | Status | Obstruction |
|---|---:|---|---|---|
| GNFS | `1.9230` | general `N`, one input | heuristic | two-sided norm ledger; sieve = LA |
| MNFS | `1.9019` | general `N`, one input | heuristic | sieve = LA = `1.9019`; test row slack |
| Coppersmith factory | `1.6386` (precomp `2.0069`) | general `N`, amortized | heuristic | precomputation charged for one input |
| Fan factory | `1.7929` (precomp `1.923`) | general `N`, amortized | heuristic working paper | single-input total `1.923` |
| Fan batch NFS | `1.8839` | general `N`, batch `L[0.0213]` | heuristic working paper | amortized over the batch |
| Batch NFS | `1.704` (AT) | general `N`, batch `L[0.5]` | heuristic | AT model, not RAM time |
| SNFS | `1.5263` | special-form `N` | heuristic | general `N` lacks small-height polynomial |
| One-sided index NFS | `1.526` / `1.211` | special index-form / special `p^2q` | heuristic, claimed | general squarefree only `2.201`/`1.923` |
| FFS | `1.5263` | finite fields | heuristic | no base field/Frobenius in `Z` |
| Cubic sieve | `L_p[1/2,0.8165]` | prime-field DL | heuristic | CSC solution unknown; `L[1/2]` anyway |
| Quadratic sieve | `L[1/2,1]` | general `N` | heuristic | group/smoothness barrier at `1/2` |
| CFRAC | `L[1/2,1.414]` | general `N` | heuristic | group/smoothness barrier at `1/2` |
| ECM | `L_p[1/2,1.414]` | factor `p` | heuristic | group order `~p` |
| HECM | `L_p[1/2,2]` | factor `p` | proved | Jacobian size `~p^g` |
| LP class group | `L[1/2,1]` | general `N` | proved | class group size `~sqrt(N)` |
| Dixon | `L[1/2,2.828]` | general `N` | proved | random-squares `1/2` barrier |
| Cogentic randomized | `L[1/3,105]` | general `N` | claimed | constant `105`, unverified |
| Cogentic deterministic | `exp(3 (ln N)^(3/4))` | general `N` | claimed | `L[3/4]`-type, unverified |
| Shor | polynomial | general `N` | proved (quantum) | not classical |

## 2. The ledger that produces `1.923` and `1.9019`

The constants are not mysterious. They come from a small number of rows.

### 2.1 GNFS

Let `d = delta (ln N / ln ln N)^(1/3)`, sieve box `E = L[e]`, and factor
base `B = L[beta]`. The rational norm is about `E N^(1/d)`; the algebraic
norm is about `E^d N^(1/d)`. The relation-count condition and the cost
rows give, at the optimum `e = beta` and `delta = 3^(1/3)`,

```
c_GNFS = 2 beta = (64/9)^(1/3) = 1.9229994...
```

The sieve and the linear algebra both cost `L[2 beta]`; they bind
together. This is the origin of the `1.923` terminal-step wall in the
single-field NFS, and of the repo's `1.9431417` r44 variant (the r44
ledger adds terminal/auxiliary rows above the `1.923` floor).

### 2.2 MNFS

Coppersmith's MNFS uses one rational side `x - m` and a fan of
`V = L[v]` algebraic polynomials `f_i`, all with `f_i(m) = 0 mod N`.
A pair `(a,b)` whose rational norm `a - bm` is smooth can be tested in
any field of the fan. The ledger gains an extra `v` in the relation
supply, but pays `v` in the number of columns and in the algebraic tests:

```
columns s = max(beta, beta_a + v)
relations: 2e + v - 1/(3 beta delta) - (delta e + 1/delta)/(3 beta_a) >= s
cost: max(2e, 2e - 1/(3 beta delta) + v, 2s)
```

At the published closed-form optimum,

```
beta   = 0.95094...
delta  = 1.40175...
v      = 0.12503...
beta_a = 0.82591...
c_MNFS = 2 beta = ((92 + 26 sqrt(13))/27)^(1/3) = 1.9018836...
```

The three cost rows at the optimum are

```
sieve       1.9019
linear alg. 1.9019
algebraic tests 1.7768
```

So the algebraic-test row has slack. This is the key structural fact:

- Making smoothness tests cheaper (ECM, batch smoothness, recursion) does
  **not** lower the MNFS constant at `omega = 2`.
- Adding more fields does **not** lower it either; `v` is already
  optimized.
- The binding rows are the sieve and the linear algebra. A genuine
  improvement must reduce one of those, or reduce the rational-side
  smoothness penalty, or leave the NFS framework.

The MNFS construction and constant are due to Coppersmith
["Modifications to the number field sieve", J. Cryptology 6 (1993),
169--180](https://doi.org/10.1007/BF00198464). The closed-form optimum is
recorded in Lee--Venkatesan and in Barbulescu--Pierrot; see
[Lee--Venkatesan, arXiv:1805.08873](https://arxiv.org/abs/1805.08873).
The constant is heuristic and general-`N`.

## 3. Coppersmith variants and factories

### 3.1 Multiple number field sieve (MNFS)

- **Constant:** `1.9018836...`.
- **Scope:** general `N`, one input, no shared precomputation.
- **Status:** heuristic; the standard NFS smoothness and dependency
  assumptions. The fan relation supply is not proved.
- **Exact obstruction:** at the optimum, sieve = linear algebra =
  `1.9019`; the test row is slack at `1.7768`. More fields or cheaper
  tests do not help. To go below `1.90` one needs either a cheaper
  rational side (output-sensitive enumeration of rational-smooth pairs)
  or a sparse linear-algebra exponent below `2`.

A common misreading is that MNFS is "just a row tweak". It is a different
relation-collection algorithm: the rational smooth pair is shared across
many fields, and the matrix must certify squares in every field used.
The sign-map and dependency conditions are nontrivial; the repo's
[cogentic-mnfs-sign-map.md](cogentic-mnfs-sign-map.md) records the
arithmetic condition for a dependency to give a factor.

Lee--Venkatesan prove a rigorous randomized NFS variant at the **GNFS**
constant for producing square congruences; their MNFS extension is only
sketched, and complete factor extraction is conditional (semiprimes
`p,q = 3 mod 4` under their Conjecture 7.1). So MNFS is not a proved
algorithm even at `1.9019`.

### 3.2 Coppersmith's factorization factory

Coppersmith's second modification precomputes the rational side `x - m`
once for a given bit size, stores the pairs with smooth rational norm,
and reuses them for every integer of that size. The per-target cost is
the algebraic side plus linear algebra:

```
precomputation: L[2.0069]
per target:     L[1.6386]
```

- **Constant:** `1.6386` per target, after `2.0069` shared
  precomputation.
- **Scope:** many integers of the same bit size, general `N`;
  amortized/batch.
- **Status:** heuristic; the rational-side table is the factory's
  precomputation.
- **Exact obstruction:** the precomputation is chargeable for a single
  input. From scratch the cost is `max(2.0069, 1.6386) = 2.0069`, worse
  than MNFS. The `1.6386` is not a per-input bound, and it needs many
  same-size targets.

This is the commonly quoted "amortized `1.639`". The per-target exponent
is `1.6386`; the precomputation exponent is `2.0069`. It is not the same
as batch NFS, and it is not a per-input `1.639`.

### 3.3 Batch NFS (Bernstein--Lange)

Bernstein and Lange remove the stored rational table by factoring a large
batch together and testing many values for smoothness at once:

```
batch size:      L[0.5+o(1)] integers
circuit area:    L[1.181...+o(1)]
total time:      L[1.022...+o(1)]
area-time/key:   L[1.704...+o(1)]
```

- **Constant:** `1.704` per key in the **area--time** model.
- **Scope:** a batch of `L[0.5]` same-size general integers; no
  precomputation table.
- **Status:** heuristic; standard NFS heuristics.
- **Exact obstruction:** `1.704` is an AT product, not a serial RAM
  time. The circuit factors `L[0.5]` keys in total time `L[1.022]`, so
  the per-key amortized time is `L[0.522]`; but the circuit area is
  `L[1.181]`, and the area--time product per key is `L[1.704]`. It cannot
  be compared directly with `c_MNFS` as a single-input RAM constant.

Source: [Bernstein--Lange, "Batch NFS", SAC 2014,
ePrint 2014/921](https://eprint.iacr.org/2014/921).

### 3.4 Fan factories and fan batch NFS (2026)

The November 2026 Fan Factories working paper combines the factory's
shared rational side with a per-target fan of number fields. Its
closed-form trade-off is:

```
precomputation L[c]  ->  per-target L[F(c)]
F(1.9019) = 1.9019   (MNFS baseline)
F(1.9100) = 1.8586
F(1.9230) = 1.7929   (budget = one GNFS run)
F(1.9300) = 1.7593
F(1.9400) = 1.7133
F(c >= c_tr = (2401/324)^(1/3) = 1.9496) = F_1(c)
F(2.0069) = 1.6386  (Coppersmith factory floor)
```

In batch mode, with `M = L[mu]` integers and no precomputation:

```
mu = 0.0213: 1.8839 per integer (best gain, 0.0180)
mu = 0.1000: 1.8179 per integer
mu >= 0.2785: one polynomial per integer is optimal
```

- **Constants:** `1.7929` per target with one-GNFS-run precomputation;
  `1.8839` per integer in a no-precomputation batch of `L[0.0213]`
  integers.
- **Scope:** many same-size general integers; the single-input total is
  `max(1.923, 1.7929) = 1.923`, and the batch total at `mu = 0.0213` is
  `1.8839 + 0.0213 = 1.9052`.
- **Status:** working paper dated 5 November 2026; standard NFS
  heuristics H1--H3; algebraic identities and feasibility witnesses are
  machine-checked in Lean 4, but the analytic heuristics are not proved
  and the paper is not peer-reviewed.
- **Exact obstruction:** amortization. A single input from scratch never
  goes below `1.9019` in this trade-off; the fan only converts a shared
  precomputation into a lower per-target cost. The batch mode is
  amortized over `L[0.0213]` integers. The per-target `1.7929` is below
  `1.90`, but the all-in single-input cost is `1.923`.

Source: [Dvijotham, Heninger, Jones, Kohli, Kozlovskii, Kushagra,
Pabbaraju, Stanforth, Thakurta, Thomé, Tomasev, Wagner, "Fan Factories:
Multiple Number Fields in Factorization Factories and Batch NFS",
Google DeepMind working paper, 5 Nov
2026](https://storage.googleapis.com/deepmind-media/papers/Fan_Factories_Multiple_Number_Fields_in_Factorization_Factories_and_Batch_NFS.pdf).

The table below summarizes the factory/batch landscape. "RAM" means
serial time; "AT" means area--time.

| Variant | Per-target `c` | Precomputation | Batch size | Model | Status |
|---|---:|---:|---:|---|---|
| MNFS | 1.9019 | none | 1 | RAM | heuristic |
| Coppersmith factory | 1.6386 | 2.0069 | many same-size | RAM | heuristic |
| Fan factory | 1.7929 | 1.923 | many same-size | RAM | heuristic working paper |
| Fan batch NFS | 1.8839 | none | `L[0.0213]` | RAM | heuristic working paper |
| Batch NFS | 1.704 | none | `L[0.5]` | AT | heuristic |

### 3.5 Other "Coppersmith" or near-Coppersmith variants

- **Multiple-lattice NFS** (Bernstein 1995) is a practical special-q /
  multiple-lattice variation. It changes relation collection overhead,
  not the asymptotic constant. It is not the same as the multiple number
  field sieve. See [Bernstein, "The multiple-lattice number field
  sieve"](https://cr.yp.to/papers/mlnfs-19950518-retypeset20220326.pdf).
- **Finite-field MNFS** (Matyukhin; Barbulescu--Pierrot; Pierrot) adapts
  the fan idea to discrete logarithms in `F_{p^n}`. Its constants
  (`1.88`, `1.82`, etc.) are finite-field DL constants and exploit a
  known characteristic and subfield structure. They are not integer
  factoring constants.
- **Coppersmith's lattice small-root method** is a different tool. It
  factors in polynomial time only when extra bits of a factor are known;
  it gives no general-`N` `L[1/3]` improvement. It should not be confused
  with MNFS or the factory.

## 4. Cubic sieve, algebraic sieves, and higher-dimensional NFS

### 4.1 The cubic sieve

The cubic sieve is a **discrete-logarithm** algorithm over prime fields,
due to Reyneri and rediscovered several times. It is not a general
integer factoring algorithm. Its heuristic running time is

```
L_p[1/2, sqrt(2 alpha)]  with 1/3 <= alpha < 1/2,
best case alpha = 1/3: L_p[1/2, sqrt(2/3)] = L_p[1/2, 0.8165...].
```

It requires a solution of the cubic-sieve congruence

```
X^3 = Y^2 Z (mod p),   X^3 != Y^2 Z,   X,Y,Z = O(p^alpha).
```

No general method is known for producing such a solution; it is available
for special primes (for example primes close to a perfect cube). The
algorithm is below the quadratic-sieve constant in the `L[1/2]` scale, but
it is still `L[1/2]`, not `L[1/3]`, and it does not transfer to factoring.

Source: Das and Veni Madhavan, ["On the cubic sieve method for computing
discrete logarithms over prime
fields"](https://doi.org/10.1080/120716031000120827); Coppersmith,
Odlyzko and Schroeppel, "Discrete logarithms in `GF(p)`".

### 4.2 "Algebraic sieve" / the algebraic side of NFS

"Algebraic sieve" is normally just the algebraic side of the number
field sieve. There is no independent algebraic-sieve algorithm with a
different constant. The rational side is `Z`; the algebraic side is a
number field. The constant is set by the pair of norms and the linear
algebra, as in Section 2. Replacing the rational side by a polynomial
ring is the function-field sieve (Section 5), not an integer method.

### 4.3 Higher-dimensional NFS

For integer NFS, the sieve is a two-dimensional lattice sieve. Sieving
over higher-dimensional polynomial families (`t > 2`) increases the norm
ledger: a standard calculation gives constants

```
t = 2: (64/9)^(1/3) = 1.9230
t = 3: (128(t-1)/(9t))^(1/3) ~ 2.1165   (model value)
t = 4: (128(t-1)/(9t))^(1/3) ~ 2.2013   (model value)
t -> infinity: (128/9)^(1/3) ~ 2.423
```

So for integer NFS, `t = 2` is optimal; higher-dimensional sieving makes
the constant worse. The qualitative fact is standard (Joux--Lercier--
Smart--Vercauteren 2006; Barbulescu--Pierrot 2014); the explicit `t`
values above are a model calculation, not new published constants.

In finite fields, higher-dimensional NFS is useful because the field has
a known characteristic and subfield structure. That is a different
problem: the constants `1.923`, `1.88`, `1.82` there are not integer
factoring constants. The tower NFS (TNFS) for general `p` also gives
`(64/9)^(1/3)`; the tower degree cancels for integer `N`. See
Barbulescu--Gaudry--Kleinjung, "The tower number field sieve" (2015).

The **multiple number field sieve** is not a higher-dimensional sieve;
it is a fan of number fields sharing one rational side. It is the only
multi-field variant with a lower constant (`1.9019`).

A different object is the repo's `r = 3` **terminal-box** model. Its
best-case accounting gives `6^(1/3) = 1.8171`, but only with a sublattice
sieve and a height-zero three-term form. With a line sieve the constant is
`(10/9) 6^(1/3) = 2.0190`, and the generic height-`1/2` form gives
`9^(1/3) = 2.0801`; both are above `1.923`. This is a speculative
terminal-step model, not a published general-`N` relation-collection
algorithm. See [terminal-3d-cost.md](terminal-3d-cost.md).

### 4.4 The 2026 one-sided index NFS

A 2026 preprint replaces the two-sided resultant with the equation-order
index `[O_K : Z[alpha]]` of a single field. Its own complexity table is
the cleanest statement of what is and is not possible:

| Target class | Polynomial height | Constant | Status |
|---|---|---:|---|
| General squarefree `n = pq`, fixed-`m` LLL | `n^(3/(d+1))` | `(32/3)^(1/3) = 2.201` | slower than GNFS |
| General squarefree `n = pq`, existence floor | `n^(2/(d+1))` | `(64/9)^(1/3) = 1.923` | matches GNFS |
| General `n = p^2 q`, fixed-`m` LLL | `n^(2/(d+1))` | `1.923` | matches GNFS |
| General `n = p^2 q`, nonlinear selection (open) | `n^(1/(d+1))` | `(32/9)^(1/3) = 1.526` | conditional |
| Special flat index-form `n = pq` | `n^(1/(d-1))` | `1.526` | constructive, special form |
| Special balanced `n = p^2 q` with `n = \lvert \Delta(f) \rvert` | `n^(1/(2d-2))` | `(16/9)^(1/3) = 1.211` | special, coarse split known |

The paper is explicit that for **general squarefree** `n` it does not
beat GNFS: the best constructive height gives `2.201`, and even an oracle
at the existence floor only matches `1.923`. The `1.526` and `1.211`
rows are special-form rows. The `1.211` row also assumes the generator
already knows the coarse split of `n = p^2 q`.

- **Status:** heuristic; predominantly AI-generated, not peer-reviewed;
  a proof-of-concept implementation is reported.
- **Exact obstruction:** the density of polynomials with `n | I(f)` is
  about `1/n^2`; the existence floor is `n^(2/(d+1))`, which matches
  GNFS. A constructive `n^(1/(d+1))` polynomial for general `n = p^2 q`
  is an open nonlinear polynomial-selection problem. For general
  squarefree `n`, the index route does not improve the constant.

Source: [Oisin Robinson, "An Index-Based Number Field Sieve for Integer
Factorization", ePrint 2026/3085](https://eprint.iacr.org/2026/3085).

### 4.5 The NFS-framework lower bound

Zhu, Lv and Liu give, for the standard NFS/tower framework (two
polynomial sides, resultant, sieving, linear algebra), a lower bound of

```
L(1/3, (32/9)^(1/3)) = L(1/3, 1.526...)
```

and prove that the exponent cannot be below `1/3`. The constant part is
stated in the published abstract; the publicly available proof excerpt
establishes the exponent bound, so the `1.526` constant lower bound should
be treated as claimed unless the full proof is checked. This is a
**framework** lower bound, not a lower bound for all factoring algorithms. It explains
why the NFS landscape has a floor at the SNFS constant: within the
two-sided polynomial construction, one cannot do better than the
special-number case. An improvement below `1.526` would require leaving
the framework. The 2026 one-sided index construction is a different
architecture and only claims sub-`1.526` constants on special families,
so it does not contradict the bound. The bound leaves a large gap: it
only says NFS variants cannot go below `1.526`, while the best known is
`1.9019`. It does not by itself explain why `1.90` is a barrier; it only
rules out the SNFS floor.

Source: [Zhu, Lv, Liu, "On the complexity formulae of the number field
sieve and its variants", Designs, Codes and Cryptography 94, 51
(2026)](https://doi.org/10.1007/s10623-025-01788-5).

## 5. Function field sieve analogues

The function field sieve (FFS) solves discrete logarithms in `F_{q^n}`.
In the ranges where it is analyzed as an `L[1/3]` algorithm (Adleman;
Adleman--Huang; Schirokauer's special FFS), the heuristic complexity is

```
L_{q^n}[1/3, (32/9)^(1/3)] = L[1/3, 1.526...]
```

for suitable `q`. The special function field sieve matches the SNFS
constant. For small characteristic there are much faster algorithms:

- Joux's `L(1/4 + o(1))` algorithm for discrete logarithms in small
  characteristic;
- the Barbulescu--Gaudry--Joux--Thomé heuristic quasi-polynomial
  algorithm;
- a 2026 provably quasi-polynomial algorithm (Lido,
  [arXiv:2206.10327](https://arxiv.org/abs/2206.10327)).

These are genuine sub-`L[1/3]` classical algorithms, but they are
**finite-field discrete-logarithm** algorithms, not integer factoring
algorithms.

Why the FFS does not transfer to `Z`:

1. **No base field.** FFS works in `F_q[x]` with a small base field
   `F_q`. The base field supplies a characteristic, a Frobenius, many
   small-degree irreducibles and a degree function. `Z` is the prime
   field; it has no proper subfield and no small characteristic to
   exploit. The "characteristic" of `Z/NZ` is `N`, whose factors are
   exactly what is unknown.
2. **Degree versus size.** FFS smoothness is smoothness of polynomials
   in their degree; the norm of a polynomial is bounded by its degree.
   Integer smoothness is smoothness in size. Replacing "degree" by
   "log size" loses the FFS advantage and returns the NFS ledger.
3. **No Frobenius/tower.** The small-characteristic algorithms use
   identities such as `x^q - x = prod (x - a)` and field towers. `Z/NZ`
   has no known small-characteristic Frobenius; powering produces
   integer carries. The tower NFS for general `p` collapses to
   `(64/9)^(1/3)` for integer `N`; the tower degree cancels.
4. **Different problem.** FFS is for discrete logarithms. The integer
   analogue of FFS is NFS, not a new integer algorithm. A finite-field
   DL algorithm does not automatically factor integers.

Finite-field NFS variants illustrate the contrast: exTNFS (`1.7472`),
MexTNFS (`1.7114`), SexTNFS (`1.5263`) are below `1.90`, but they are
DL algorithms in `F_{p^n}` with composite `n` and a known characteristic.
They exploit a subfield/characteristic structure that `Z/NZ` does not
have. None is a general integer factoring constant.

## 6. Class-group, elliptic, and higher-genus relation sources

These methods use smoothness in a group, not smoothness of polynomial
norms. They are general-purpose but `L[1/2]`-type.

### 6.1 Lenstra--Pomerance class-group method

The class-group relations method works in imaginary quadratic class
groups, collects smooth ideals, and uses a dependency to produce an
ambiguous form / nontrivial divisor. Its expected running time is

```
L_N[1/2, 1]
```

and it is **proved** (unconditional, randomized expected time). For
decades it was the best rigorous general factoring bound.

- **Scope:** general `N`.
- **Status:** proved.
- **Exact obstruction:** the class group has size about `sqrt(N)`, and
  the smoothness probability of ideals of the relevant size gives the
  `L[1/2,1]` balance. There is no two-dimensional polynomial-norm sieve
  of size `L[2/3]`; the group method cannot reach the NFS `L[1/3]`
  regime.

Source: Lenstra and Pomerance, "A rigorous time bound for factoring
integers", J. Amer. Math. Soc. 5 (1992), 483--516,
[DOI](https://doi.org/10.1090/S0894-0347-1992-1137100-0).

### 6.2 Elliptic curve method (ECM)

ECM works in the group of an elliptic curve modulo an unknown factor
`p`. Its heuristic expected time is

```
L_p[1/2, sqrt(2)]
```

in the size of the factor `p`, not in `N`.

- **Scope:** finds a factor `p`; best when `p` is much smaller than `N`.
- **Status:** heuristic time bound; the algorithm itself is rigorous in
  its output (a found factor is certified).
- **Exact obstruction:** the group order is about `p`; smoothness of
  group orders gives the `L[1/2]` balance. For balanced `N`, `p` is about
  `sqrt(N)`, so ECM is not a general-`N` `L[1/3]` method. It is a
  factor-size method, complementary to NFS.

### 6.3 Higher-genus (hyperelliptic) methods

The hyperelliptic curve method (HECM) of Lenstra--Pila--Pomerance uses
Jacobians of genus-`2` curves in the same way ECM uses elliptic curves.
It has a **proved** running time

```
L_p[1/2, 2]
```

for splitting `n` with least prime factor `p`. It is used in rigorous
analyses of randomized NFS to recognize smooth numbers. Increasing the
genus increases the group size (`~p^g`) and the cost of group arithmetic;
the optimal genus still gives an `L[1/2]`-type bound, not `L[1/3]`.
There is no known higher-genus relation source with an NFS-like `L[1/3]`
constant for **integer factoring**. For finite-field discrete logarithms,
Diem's high-genus Jacobian index calculus reaches
`L[1/3, (64/9)^(1/3) = 1.923]`; that is a DLP method, not an integer
factoring relation source.

Source: Lenstra, Pila, Pomerance, "A hyperelliptic smoothness test I",
[PDF](https://cr.yp.to/bib/1993/lenstra-hecm.pdf).

### 6.4 Class groups inside NFS

NFS uses class groups and units in the algebraic square-root stage; the
discrete-logarithm analogue uses Schirokauer maps. That is post-processing
of a relation matrix, not a relation source with a better exponent. It
does not change the `1.923`/`1.9019` constants.

## 7. Deterministic and unconditional methods

The following table separates proved, heuristic, and claimed results.
Constants are in the stated `L` scale; an entry such as `L[1/2,1]` is not
a constant in the `L[1/3]` table.

| Method | Bound | Scope | Status |
|---|---|---|---|
| Dixon random squares | expected `L[1/2, 2 sqrt(2)]` | general `N` | proved (1981) |
| Lenstra--Pomerance class group | expected `L[1/2, 1]` | general `N` | proved (1992) |
| Quadratic sieve | heuristic `L[1/2, 1]` | general `N` | heuristic |
| CFRAC | heuristic `L[1/2, sqrt(2)]` | general `N` | heuristic |
| ECM | heuristic `L_p[1/2, sqrt(2)]` | factor `p` | heuristic |
| HECM | proved `L_p[1/2, 2]` | factor `p` | proved |
| Harvey--Hittmeir | deterministic `N^(1/5+o(1))` | general `N` | proved |
| Cogentic randomized | claimed Las Vegas `L[1/3, 105]` | general `N` | claimed, unverified |
| Cogentic deterministic | claimed `exp(3 (ln N)^(3/4))` (of `L[3/4,3]` type) | general `N` | claimed, unverified |
| Lee--Venkatesan | `L[1/3, 1.923]` square congruences | randomized NFS | rigorous, extraction conditional |

### 7.1 Lenstra--Pomerance

The 1992 class-group method is the classical rigorous high point:
unconditional expected `L_N[1/2,1]`. It is randomized (expected time),
not deterministic. No proof of an `L[1/3]` bound existed in the verified
literature before the 2026 claims.

### 7.2 The 2026 `L[1/3]` claims

The November 2026 Cogentic release contains two manuscripts:

- **Randomized:** "Unconditional Integer Factorization in Time
  `L_N[1/3,O(1)]`" claims a Las Vegas algorithm with per-input expected
  time `L_N[1/3,105]` bit operations and workspace `L_N[1/3,40]`, for
  every `N >= 2`. The constant is **105**, not `1.05`; it is far above
  `1.90`. The paper reports a Lean development, but the proof sources
  were announced separately and have not been independently verified.
- **Deterministic:** "Unconditional Deterministic Subexponential Integer
  Factoring and Quadratic Nonresidue Construction" claims a proper
  divisor in `O(exp(3 (ln N)^(3/4)))` bit operations. This is of
  `L[3/4,3]` type (up to the `(ln ln N)^(1/4)` factor in the usual
  `L[3/4,3]` normalization), not `L[1/3]`. It is deterministic and
  unconditional at the paper level, but again not independently verified.

Even if the randomized claim is accepted, it does **not** give a
sub-`1.90` constant: `105 >> 1.90`. It is an exponent improvement (from
`1/2` to `1/3`), not a constant improvement. The deterministic claim is
not even an `L[1/3]` bound.

The pinned manuscripts, scope and verification status are recorded in
[cogentic-factoring-papers.md](cogentic-factoring-papers.md). The
repository has checked the theorem statements and models against the
pinned PDFs, but has not independently certified the manuscripts.

### 7.3 Is any sub-`L[1/3]` classical method known?

For **general integer factoring**, no. Every known classical
general-purpose method is `L[1/3]` or worse. The best rigorous bound is
`L[1/2,1]`; the best per-input heuristic is `L[1/3,1.9019]`. There is no
proved lower bound saying `L[1/3]` is optimal; it is an absence of
algorithms, not a theorem.

Sub-`L[1/3]` classical algorithms exist for **finite-field discrete
logarithms in small characteristic** (Joux `L[1/4+o(1)]`; quasi-
polynomial algorithms). They do not transfer to `Z` for the reasons in
Section 5. Quantum factoring (Shor) is polynomial, but it is not a
classical method.

## 8. Special-form and cyclotomic methods

### 8.1 SNFS

The special number field sieve applies when `N = f(m)` for a polynomial
`f` of small degree and **small height**, with `m` of size about
`N^(1/d)`. The algebraic norm of `a - b alpha` is about `E^d H(f)`,
rather than `E^d N^(1/d)`; the small height replaces the large
`N^(1/d)` factor, and the constant drops to

```
c_SNFS = (32/9)^(1/3) = 1.5262856...
```

- **Scope:** special-form `N`: Mersenne/Fermat/Cunningham numbers,
  `a^e +/- b` with small `a,b`, cyclotomic values `Phi_k(a)` with small
  `a`, etc.
- **Status:** heuristic, but the special-form relation supply is much
  better understood.
- **Exact obstruction to general `N`:** for arbitrary `N`, the base-`m`
  polynomial has coefficients of size about `N^(1/(d+1))`, not `O(1)`.
  That height factor is exactly what returns the GNFS ledger and
  `1.923`. General `N` cannot be given an SNFS-height polynomial without
  special structure.

### 8.2 Cyclotomic values

If `N = Phi_k(a)` for small `a`, then `f(x) = Phi_k(x)` and `m = a` give
an SNFS representation. This covers cyclotomic Cunningham numbers and
related special forms. If `a` is large, the height is large and the SNFS
advantage degrades. Cyclotomic values are a thin set, not a
positive-density family of general integers. Aurifeuillean
factorizations give algebraic factors for some special forms; they are
factorizations of special numbers, not a general algorithm.

### 8.3 Kirchner's conditional special-form claim

Kirchner (2018) describes NFS techniques that, if a suitable family of
number fields exists, would factor a **special** integer `n` in time
`L_n[1/3, (16/9)^(1/3)] = 1.211...`. The paper explicitly says none of
the techniques is proved (even heuristically) to work for a concrete
family; it is a hope, not a general-`N` algorithm. It is a special-form
conditional result, not a route below `1.90` for general `N`.

Source: Kirchner, "NFS factorization: new hopes", Prikl. Diskr. Mat.
Suppl. 11 (2018), 25--30,
[Math-Net](https://mathnet.ru/eng/pdma386).

### 8.4 The 2026 one-sided index NFS, special rows

As in Section 4.4, the one-sided index NFS gives `1.526` for a
constructive flat index-form family and `1.211` for a contrived balanced
`p^2 q` family where the generator knows the coarse split. These are
special-form rows. For general squarefree `n`, the same paper's
constructive constant is `2.201`, and its existence floor is `1.923`.
It is not a general-`N` sub-`1.90` route.

## 9. Verdict

### 9.1 Per-input general `N`

No published classical method has a heuristic constant below `1.90` for
one general input from scratch. The ordering is:

```
MNFS                 1.9019   <-- best per-input general-N
GNFS                 1.9230
r44 single-field     1.9431   (repo-specific, terminal-step model)
```

The gap from MNFS to `1.90` is `0.00188`. Nothing structural happens at
`1.90`; it is simply just below MNFS. But the gap is not a
parameter-tuning gap: at the MNFS optimum the sieve and linear algebra
both bind at `1.9019`, and the test row is already slack at `1.7768`.
More fields, cheaper tests, and standard large-prime variations do not
close it.

### 9.2 Amortized / batch general `N`

Sub-`1.90` constants are known, but only with shared work or a batch:

- **Coppersmith factory:** `1.6386` per target after `2.0069`
  precomputation. Best per-target floor for unlimited precomputation.
- **Fan factory:** `1.7929` per target after a one-GNFS-run (`1.923`)
  precomputation. For a batch of `L[mu]` targets, the amortized
  per-target exponent is `max(1.923 - mu, 1.7929)`; it drops below
  `1.90` for `mu > 0.023`.
- **Fan batch NFS:** `1.8839` per integer with no precomputation, for a
  batch of `L[0.0213]` integers; the total batch exponent is `1.9052`.
- **Batch NFS:** `1.704` per key in the area--time model, not serial RAM
  time.

These are real sub-`1.90` constants in their stated accounting. They are
not per-input bounds, and they do not improve the repo's single-input r44
line by themselves.

### 9.3 Special-form and finite-field

SNFS (`1.526`), the one-sided index NFS special rows (`1.526`, `1.211`),
and the finite-field FFS/NFS variants (`1.526`, `1.7472`, `1.7114`, etc.)
are below `1.90`, but they do not cover general `N`. They are the right
comparison points for special inputs, not for a general factoring
algorithm.

Several other sub-`1.90` numbers that circulate are real theorems about a
different model: `1.639`/`1.793`/`1.884` are amortized factory/batch
constants, `1.704` is an area--time constant, and oracle-model constants
(such as affine-root or signature oracles) are not general factoring
constants. An internal 2026 r44 "terminal box" calculation also reports a
conditional `6^(1/3) = 1.8171` for box dimension `r >= 3`, but it is a
speculative terminal-step model with no explicit form and no published
algorithm; see [sub-190-search.md](sub-190-search.md). None of these is a
single-input general-`N` `L_N[1/3,c]` bound.

### 9.4 Most promising concrete direction

The answer depends on whether amortization is allowed.

**If many same-size inputs are allowed:** the most concrete direction is
the fan factory / batch NFS. It is already published (working paper) and
gives `1.7929` per target after one GNFS-run of precomputation, or
`1.8839` per integer in a no-precomputation batch of `L[0.0213]`
integers. The next step is to put its shared-rational-side model into the
same ledger as the r44 ECM/auxiliary/timer rows and optimize the combined
maximum; whether those terminal rows compose with the fan-factory
relation model is open. This is the shortest published path to a
general-`N` constant below `1.90` in the amortized sense, but it is not a
single-input improvement by itself.

**If one input from scratch is required:** there is no published route
below `1.90`, and the two concrete levers are both open:

1. **Output-sensitive enumeration of rational-smooth pairs.** If the
   pairs `(a,b)` with `a - bm` smooth could be listed in time close to
   their number, the MNFS program could drop to the factory's per-target
   `1.6386`. This is essentially the factory cost model made
   single-input. It is a genuine algorithmic problem: smooth values have
   density `L[-0.25]` in the box, and no known method enumerates them
   below box cost.
2. **Sparse linear algebra with exponent `omega < 2`.** At the MNFS
   optimum the linear algebra costs `L[2 beta]`; a solver with
   `omega < 2` would lower the constant (a model calculation gives
   roughly `1.86` at `omega` around `1.67`). No sub-quadratic sparse
   solver over `GF(2)` is known; Wiedemann/Lanczos is `C^(2+o(1))`.

The "break the height barrier" route to `1.526` is not concrete for
general `N`: it would require SNFS-height polynomials for arbitrary
integers, which the counting heuristic rules out and no construction
supplies.

### 9.5 Sub-`L[1/3]`?

No classical general-`N` factoring method with exponent below `1/3` is
known. The NFS framework result of Zhu--Lv--Liu proves exponent `>= 1/3`
and states a constant lower bound of `1.526` **within that framework**;
the constant part should be treated as claimed unless the full proof is
checked. It is not a lower bound for all algorithms. The only classical
sub-`L[1/3]` algorithms in this area are finite-field small-characteristic
discrete logarithms, which do not transfer to `Z`. Quantum factoring is
polynomial, but it is not classical.

## 10. Primary sources

- D. Coppersmith, "Modifications to the number field sieve", J.
  Cryptology 6 (1993), 169--180,
  [DOI](https://doi.org/10.1007/BF00198464). MNFS `1.9019`; factory
  `1.6386`/`2.0069`.
- D. J. Bernstein and T. Lange, "Batch NFS", SAC 2014,
  [ePrint 2014/921](https://eprint.iacr.org/2014/921). AT `1.704`.
- K. Dvijotham et al., "Fan Factories: Multiple Number Fields in
  Factorization Factories and Batch NFS", Google DeepMind working paper,
  5 Nov 2026,
  [PDF](https://storage.googleapis.com/deepmind-media/papers/Fan_Factories_Multiple_Number_Fields_in_Factorization_Factories_and_Batch_NFS.pdf).
  Fan factory `1.7929`; fan batch `1.8839`.
- J. D. Lee and R. Venkatesan, "Rigorous analysis of a randomised number
  field sieve", J. Number Theory 187 (2018), 92--159,
  [arXiv:1805.08873](https://arxiv.org/abs/1805.08873).
- H. W. Lenstra Jr. and C. Pomerance, "A rigorous time bound for factoring
  integers", J. Amer. Math. Soc. 5 (1992), 483--516,
  [DOI](https://doi.org/10.1090/S0894-0347-1992-1137100-0).
- A. Das and C. E. Veni Madhavan, "On the cubic sieve method for computing
  discrete logarithms over prime fields", Int. J. Comput. Math. 82 (2005),
  1481--1495, [DOI](https://doi.org/10.1080/120716031000120827).
- O. Schirokauer, "The special function field sieve", SIAM J. Discrete
  Math. 16 (2002), 81--98,
  [DOI](https://doi.org/10.1137/S0895480100372668); L. Adleman and M.-D.
  Huang, "Function field sieve method for discrete logarithms over finite
  fields", Inform. and Comput. 151 (1999), 5--16.
- H. W. Lenstra Jr., J. Pila and C. Pomerance, "A hyperelliptic smoothness
  test I", [PDF](https://cr.yp.to/bib/1993/lenstra-hecm.pdf).
- Y. Zhu, C. Lv and J. Liu, "On the complexity formulae of the number field
  sieve and its variants", Designs, Codes and Cryptography 94, 51 (2026),
  [DOI](https://doi.org/10.1007/s10623-025-01788-5).
- O. Robinson, "An Index-Based Number Field Sieve for Integer
  Factorization", ePrint 2026/3085,
  [eprint](https://eprint.iacr.org/2026/3085).
- P. Kirchner, "NFS factorization: new hopes", Prikl. Diskr. Mat. Suppl.
  11 (2018), 25--30, [Math-Net](https://mathnet.ru/eng/pdma386).
- The Cogentic manuscripts and their verification status are indexed in
  [cogentic-factoring-papers.md](cogentic-factoring-papers.md).

## 11. Accuracy and status notes

- The `1.923`, `1.9019` and `1.6386`/`2.0069` constants are standard
  (Coppersmith 1993; the closed-form MNFS optimum is recorded in
  Lee--Venkatesan and Barbulescu--Pierrot). Bernstein--Lange (2014) give
  `1.704` in the area--time model; the Fan Factories paper (2026) gives
  `1.7929` and `1.8839` under its stated heuristics.
- The Fan Factories paper is a **working paper** dated 5 November 2026.
  It uses standard NFS heuristics H1--H3, and its algebraic identities
  and feasibility witnesses are machine-checked in Lean 4. The analytic
  heuristics are not proved, and the paper is not peer-reviewed. The
  `1.7929` and `1.8839` numbers should be cited with that status.
- The Cogentic `L[1/3,105]` and `L[3/4,3]`-type results are **claims** in
  pinned manuscripts, not independently verified theorems. The constant
  `105` is not competitive with `1.90`; the deterministic companion is
  not an `L[1/3]` bound.
- The one-sided index NFS preprint is predominantly AI-generated, not
  peer-reviewed, and its sub-`1.526` rows are special-form. Its general
  squarefree rows are `2.201` (constructive) and `1.923` (existence
  floor), not improvements.
- Batch NFS `1.704` is an **area--time** cost, not a serial RAM time.
  Do not compare it directly with MNFS `1.9019` or factory `1.6386`.
- The Zhu--Lv--Liu result is a framework result about the standard
  NFS/tower model. Its exponent bound is proved; the `1.526` constant
  bound is stated and should be treated as claimed unless the full proof
  is checked. It is not a lower bound for factoring, and it does not
  automatically cover the one-sided index construction or non-NFS
  algorithms.
- All constants below `1.923` in this note, except the explicitly proved
  `L[1/2]` methods, are heuristic or claimed. "Faster" means a smaller
  heuristic `c` in `L_N[1/3,c]`, not an unconditional theorem.

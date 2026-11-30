# Pricing a class-group / meet-in-the-middle ideal transport against the r44 auxiliary bank

**Scope.** This note prices a hypothetical replacement of the r44 auxiliary ideal
rows by a class-group transport. It changes no ledger, Lean file or Makefile. It
also does not assert a new factoring bound: every numerical comparison below is
either labelled *heuristic* or stated only *conditional* on an explicit
algorithmic guarantee.

The short answer is:

1. In the model where the auxiliary field has
   `log |D_K| = δ Λ + o(Λ)`, a random-walk/birthday or meet-in-the-middle
   transport has leading coefficient `δ/4` (heuristic), a full Cayley-graph
   traversal has `δ/2` (provable from a GRH/Bach generating set), and a
   relation/linear-algebra transport has coefficient `0` (conditional on the
   standard class-group discrete-log heuristics).  All three transport
   coefficients are numerically below `J = 1.09256168` for the plausible r44
   range `δ ∈ [1, 2]`, with the field `K` assumed given.
2. None of these is a *proved* replacement for the actual r44 level.  The
   missing ingredient is not a class-group generation theorem.  It is a
   **norm-windowed short-product (or sumset-expansion) theorem**: every target
   class at every level `y` must be represented by a product of at most
   `L = y/β` small prime ideals, constructibly, uniformly over the 38 levels.
   No such theorem is known, and the provable full-group traversal produces
   products whose norm is not controlled.
3. The 38 ideal rows are not the only co-binding rows.  The rational entry is a
   39th row at the same price `1.9431417`.  Replacing only the 38 ideal searches
   leaves the rational entry at the cap, so the headline does not move at all.
   A device that lowers the cap must also replace or lower the rational entry.
4. If the field in question is the NFS main field rather than a genuinely
   auxiliary field with `log |D| = O(Λ)`, then `log |D| / Λ → ∞`, and every
   class-group coefficient in this note is multiplied by that diverging factor.
   The `exp(Θ(Λ))` discriminant model is an extra hypothesis, not an automatic
   consequence of the r44 setup.

---

## 1. The exact r44 row being replaced

Use the r44 parameters from the frozen ledger and `Round44.lean`.  The
auxiliary degree and rational part are

```
κ = 4/(3 b J),      ρ = 1/(3κb),      α = J − ρ,
```

and the exact values are:

| Quantity | Exact value | Decimal |
|---|---:|---:|
| `b` | `42529/50000` | `0.85058` |
| `ξ` (slack) | `1/10^8` | `0.00000001` |
| `cap` | `19431417/10^7` | `1.9431417` |
| `J = cap − b − 2ξ` | `13657021/12500000` | `1.09256168` |
| `κ = 4/(3 b J)` | `2500000000000/1742458338327` | `1.4347545333` |
| `ρ = 1/(3κb)` | `13657021/50000000` | `0.27314042` |
| `α = J − ρ` | `40971063/50000000` | `0.81942126` |

Each auxiliary box has

```
raw = b + 2ξ + α + ρ = b + 2ξ + J = cap.
```

The algebraic part is `α`, the rational part is `ρ`; the ledger calls their sum
the joint price `J`.  Strictly, the r44 bank is one stored field with a
same-field descent; the 38 objects are ideal levels (boxes), plus the rational
entry.  We price the 38 ideal searches, as the task asks.  The rational entry is
the same formula at the last child.  The 38 ideal levels and the rational entry
therefore all tie at `cap`.

The level schedule is generated in `one_bank_witness` by

```
width(y) = 3((J − ρ)y − ρ)/κ,
parent(y) = min(v, floor(grid · min(width(y) − ξ, 2width(y) − (J + 3ξ)/b)) / grid),
y_1 = 1,  y_{i+1} = parent(y_i),  v = 2^20.
```

Representative values:

| Level | `y` | `width(y)` | `width/y` |
|---:|---:|---:|---:|
| 1 | `1` | `1.1422459` | `1.1422` |
| 2 | `1.0000016` | `1.1422487` | `1.1422` |
| 10 | `1.0432076` | `1.2162764` | `1.1659` |
| 11 | `1.1480626` | `1.395930` | `1.2159` |
| 20 | `45.01525` | `76.55660` | `1.7007` |
| 30 | `9640.75` | `16517.6` | `1.7133` |
| 38 | `715949.6` | `1226685.2` | `1.7134` |

Three facts matter for the pricing:

- Only the first **10** levels have `y < J`; levels 11–38 have `y > J`, up to
  `2^20`.  A method whose cost grows with the window size `exp(yΛ)` is therefore
  sub-`J` only on the first ten levels and is enormously above `J` at the top.
- The schedule has a fixed 38 levels, so summing 38 independent transports at
  coefficient `c` still has coefficient `c` (the factor 38 is `exp(o(Λ))`).
- The rational entry is a separate row at `cap`.  A replacement of the 38 ideal
  rows alone leaves `max = cap`.  To move the headline, the rational entry must
  also be replaced (or its price lowered).  The second residual timer is
  `1.943141616108376`, only `8.389 · 10^-8` below `cap`, so even a replacement
  of all 39 rows only buys that tiny amount unless another row is lowered.

### Cap arithmetic

If a transport replaces all 39 rows at coefficient `c`, the new row is

```
b + 2ξ + c = 0.85058002 + c.
```

The new headline is the maximum of this row, the second residual timer
`1.943141616...`, and the other r44 rows.  Consequently:

| transport `c` | new auxiliary row | below the second timer? |
|---:|---:|---|
| `0` | `0.85058` | yes |
| `0.25` | `1.10058` | yes |
| `0.50` | `1.35058` | yes |
| `0.91` | `1.76058` | yes |
| `1.09256` | `1.94314` | ties the old cap |

Every numerically plausible class-group coefficient in this note is below
`0.91` at `δ ≤ 1.82`, so the *ideal row* would cease to bind.  The headline
would then be the second residual timer, `1.943141616...`, not a number near
`1.1`.  To move the headline substantially, another row (the rational entry,
the residual timers, or the private screens) must also be lowered.  This is why
a sub-`J` ideal transport alone is worth only about `8.4 · 10^-8` in the
published ledger.

---

## 2. Units, the field model, and what "coefficient" means

Let

```
Λ = Λ(N) = (log N)^{1/3} (log log N)^{2/3}
```

with natural logarithms, and write `L[c] = exp((c + o(1))Λ)`.  A cost with
coefficient `c` is `exp(cΛ + o(Λ))` bit operations.  (Below, `L` without a
bracket is a product length, not the complexity class.)  A polynomial factor
`poly(log N)` or `poly(log |D|)` is `exp(o(Λ))` and has coefficient zero.  This
is why only the number of group operations and the number of stored objects
matter in the leading term.

Let `K` be the auxiliary field, of degree

```
d = κ Λ / log log N,   κ ≈ 1.4347545,
```

and discriminant

```
log |D_K| = δ Λ + o(Λ),   δ > 0.
```

The class number satisfies the standard upper bound

```
h = |Cl(K)| ≤ exp((δ/2 + o(1))Λ).          (2.1)
```

Under GRH, Bach's bound gives a generating set of prime ideals of norm
`O((log |D_K|)^2) = exp(o(Λ))`; there are `exp(o(Λ))` such generators.  A class
can be stored as a reduced ideal with `d · O(log |D|) = exp(o(Λ))` bits (in the
quadratic case this is `O(log |D|) = O(Λ)` bits).  Composition and
reduction cost `O(M(log |D|) log |D|)` bit operations, i.e. `exp(o(Λ))`; a scan
of the degree-`d` power basis costs at most `d^{O(1)} = exp(o(Λ))`, and even a
`d^d` factor is `exp(O(d log d)) = exp(o(Λ))` because
`d ≈ Λ/log log N`.

Thus, throughout, **per-step class-group arithmetic is free in Λ units**.  The
explicit ledger is:

```
one composition + reduction:  M(log |D|) log |D|  bit ops  = exp(o(Λ))
one stored class:              d · O(log |D|) = exp(o(Λ))  bits
list of m classes:             m exp(o(Λ)) bits,  log2 = log2 m + o(Λ)
```

The coefficient is determined by:

- the number of group elements visited,
- the number of products in a list,
- the list memory measured in bits.

### What `δ` is at r44

The ledger's G.57 guard reads

```
(1 + 2H) / κ^3 < 15/4.
```

For the auxiliary bank the height term is `H = 0`, so if the numerator
`1 + 2H` is read as the normalized discriminant coefficient, the natural value
is `δ = 1`.  For the main r44 field `H ≈ 0.4104`, so `1 + 2H ≈ 1.8208` and
`δ ≈ 1.82`.  The guard only certifies the upper bound `δ < (15/4)κ^3 ≈ 11.08`,
so the numerical comparisons below are stated for a range of `δ` and should not
be read as a derivation of the exact discriminant of a particular auxiliary
field.

### Scope warning: the NFS main field is not of this form

If `K` is the main NFS algebraic field, its defining polynomial has degree
`d ≈ κΛ/log log N` and height `(log N)^{O(1)}`.  The discriminant is then
`Θ((log N)^{2/3+o(1)}) = Λ^{2-o(1)}`, not `Θ(Λ)`.  In that case
`δ = log|D_K|/Λ → ∞`, and all coefficients below are multiplied by `δ`.
No class-group route is competitive there.  The `exp(Θ(Λ))` model is essential.

---

## 3. Method (i): random walk with birthday collision

### The algorithm

Fix a factor base `S` of prime ideals of norm at most `exp(βΛ)`, so
`|S| = exp((β + o(1))Λ)`.  A level with norm exponent `y` needs a product of
length

```
L = y/β                                    (3.1)
```

so that the product has norm `exp(βLΛ) = exp(yΛ)`.  One may take
`β = 1/sqrt(log Λ)`; then `|S| = exp(o(Λ))`, `L = y/β = exp(o(Λ))`, and
generating the factor base and forming each half-product are `exp(o(Λ))`
operations.  To hit a target class `c`, form two lists

```
A = { products of L/2 elements of S },
B = { c^{-1} · products of L/2 elements of S }.
```

A collision `a = b` gives `c = a b^{-1}` as a product of `L` small prime ideals.
Build `√h` random elements of each list, store their classes in a hash table,
and look for a collision.  Each half-product costs `L/2 = y/(2β)` compositions.

### Cost

If `y ≥ δ/2`, then the number of possible half-products,
`|S|^{L/2} = exp(yΛ/2)`, is at least `√h = exp(δΛ/4)`, so `√h` distinct
half-products can be sampled inside the window.  The two lists have size
`√h`, their product has size `h` (birthday), and the expected collision is
constant.  Therefore

```
time   = exp((δ/4 + o(1))Λ) · (y/β) · poly(log |D|) = L[δ/4],
memory = exp((δ/4 + o(1))Λ) · exp(o(Λ)) bits = L[δ/4].
```

The factor `y/β` is `exp(o(Λ))` in Λ units (the r44 levels have
`y ≤ 2^20`, and one may take `β = 1/sqrt(log Λ)`), and the per-step
`poly(log |D|)` is `exp(o(Λ))`.

If `y < δ/2`, the window contains only `exp(yΛ/2) < √h` half-products.  Sampling
all of them and repeating `exp(δ/2 − y)` times gives

```
time = memory = L[max(y/2, δ/2 − y/2)].          (3.2)
```

For the r44 bank the smallest level is `y = 1`.  Hence:

- if `δ ≤ 2`, all 38 levels satisfy `y ≥ δ/2`, and the birthday cost is
  `δ/4`;
- if `δ > 2`, the first levels are in the degraded branch and the bank maximum
  is `max(δ/4, δ/2 − 1/2)`.

Numerically:

| `δ` | birthday coefficient (bank max) | vs `J = 1.09256168` |
|---:|---:|---|
| `1.00` | `0.2500` | below |
| `1.82` | `0.4550` | below |
| `2.00` | `0.5000` | below |
| `2.1851` | `0.5926` | below |
| `3.1851` | `1.0926` | equal |
| `4.00` | `1.5000` | above |

So the *numerical* threshold for the whole bank is `δ < 2J + 1 = 3.18512336`,
not `4J`; the `4J` value is the threshold only at the critical window
`y = δ/2`, which the first r44 level does not have when `δ > 2`.

### Why this is only heuristic

The birthday hit uses the model that the `√h` half-products are independent
uniform group elements.  For an arbitrary finite abelian group and an arbitrary
generating set this is false.  The worst case is a cyclic group with a single
generator: the Cayley graph is a cycle of length `h`, the ball of radius `r` has
`2r + 1` elements, and hitting a target at distance `h/2` needs `h/2` steps, not
`√h`.  Adding more generators does not by itself prove square-root expansion;
the sumset can grow linearly (e.g. an arithmetic progression of generators in a
cyclic group).

The exact property needed is a **sumset-expansion theorem**:

> **(EXP)** There is `c > 0` such that for every level `y` in the r44 schedule
> and every target class `c`, the two structured sets above intersect with
> probability at least `1/2` after `exp((δ/4 + o(1))Λ)` samples; equivalently,
> `|S^{≤L}| ≥ min(h, exp(cLΛ))` for `L ≤ y/β`, or the diameter of the
> Cayley graph of `Cl(K)` with respect to `S` is at most `L`.

GRH plus Bach's bound gives generation, not **(EXP)**.  No unconditional
diameter or expansion bound of this strength is known for class groups.  (The
traversal also needs a test for equality of classes; in the quadratic case
reduced forms give one, and in general it is part of the assumed class-group
arithmetic.)

---

## 4. Method (ii): meet-in-the-middle

There are two distinct MITM variants; they should not be conflated.

### (ii-a) Subset products of `t` generators

Choose `t` small prime ideals `g_1, …, g_t`, build the `2^{t/2}` subset products
of the first half and the `2^{t/2}` subset products of the second half (shifted
by `c^{-1}`), sort/hash, and find a collision.  If `2^t ≥ h`, take
`t = log_2 h = (δ/(2 log 2))Λ ≈ 0.7213 δ Λ`.

```
time   = 2^{t/2} · poly(log |D|) = √h · exp(o(Λ)) = L[δ/4],
memory = 2^{t/2} · exp(o(Λ)) bits = L[δ/4],
representation length = t          = Θ(Λ) prime factors.
```

The cost is the same `δ/4` as the birthday walk, but the product is much
*shorter*: `t = Θ(Λ)` factors instead of `√h = exp(δΛ/4)` factors.

The guarantee needed is stronger than generation: the `2^t` subset sums must
cover (or hit) every class.  This is a **complete-sequence / dissociated-basis
theorem**:

> **(CSP)** There is a constructible set of `t = log_2 h + O(log log h)` small
> prime ideals whose subset sums cover `Cl(K)`, and the covering can be searched
> in `2^{t/2} poly` time.

Generation does not imply **(CSP)**.  For example, in `(Z/3)^2` (order 9) no
3-element set has 8 distinct subset sums covering the group with the missing
element, and a 4-element covering set is needed; the counting bound
`2^t ≥ h` is not sufficient.  More generally, redundant generators can have
tiny sumsets even when they generate.

### (ii-b) Length-`L` products in the norm window

If the level window fixes the product length `L = y/β`, split it into two
halves of length `L/2` and enumerate *all* `|S|^{L/2} = exp(yΛ/2)` half-products
in each list.  A collision gives a product of length `L` and norm `exp(yΛ)`.

```
time   = exp((y/2 + o(1))Λ),
memory = exp((y/2 + o(1))Λ),
```

and this is *provable* as a search: if a representation of length `L` exists,
the full enumeration finds it.  But the cost grows with `y`.  It is sub-`J`
only for `y < J` (the first 10 levels) and is `exp(2^19 Λ)` at the top level.
The existence of a length-`L` representation for every class is again a
short-product theorem; counting `|S|^L ≥ h` (i.e. `y ≥ δ/2`) is necessary but
not sufficient, because collisions can make the image smaller than the number
of products.

### Comparison

| Variant | Time coefficient | Memory coefficient | Product length | Proved? |
|---|---:|---:|---|---|
| (ii-a) subset MITM, `t = log_2 h` | `δ/4` | `δ/4` | `Θ(Λ)` | only with **(CSP)** |
| (ii-b) full window MITM | `y/2` | `y/2` | `y/β` | search is exhaustive; existence needs **(SPR)** |
| Birthday walk | `δ/4` (or `δ/2−y/2`) | same | `y/β` | only with **(EXP)** |

At the critical window `y = δ/2`, both (ii-b) and the birthday walk give
`δ/4`.  For `y > δ/2`, the birthday walk keeps `δ/4` by sampling `√h` random
half-products, while (ii-b) pays `y/2` to enumerate the whole window.  For
`y < δ/2`, the birthday walk degrades to `δ/2 − y/2`, and (ii-b) is cheaper
(`y/2`) but still only finds a representation if one exists.

Neither subset MITM variant respects the r44 norm window automatically.  With
`t = log_2 h = Θ(Λ)` factors, the product has norm
`exp(βtΛ) = exp(Θ(Λ^2))`, not `exp(yΛ)` for the fixed levels `y ≤ 2^20`.
It solves the unconstrained class problem, not the windowed level.  The
length-`L` variant (ii-b) is the windowed one.

---

## 5. Method (iii): relation collection and linear algebra

This is the standard index-calculus / class-group discrete-log approach.

### The algorithm

1. Choose a factor base `S` of prime ideals of norm at most `B = exp(βΛ)`,
   with `|S| = exp((β + o(1))Λ)`.
2. Collect relations: principal ideals `(α)` of norm at most `X = exp(ξΛ)` whose
   prime factorization lies in `S`.  Each gives an integer vector of exponents
   in `Z^{|S|}`.
3. Build the relation matrix `A` (rows = relations, columns = factor-base
   elements) and compute its kernel / Smith form.  The quotient
   `Z^{|S|}/ker A` is (a quotient of) `Cl(K)`.
4. For the target class `c`, find one `B`-smooth ideal in `c` of norm at most
   `X_t = exp(ξ_t Λ)`, append its exponent vector as a right-hand side, and
   solve for an exponent vector `e` with `A e = c`.
5. The output is the product `∏ P_i^{e_i}`; it is a representation of `c` by
   small prime ideals.  It can be stored as the exponent vector of length
   `|S|`.

### Cost in Λ units

The standard subexponential class-group algorithm takes `β = o(1)` with
`βΛ = o(Λ)`; one convenient choice is `β = 1/sqrt(log Λ)` (the usual
`L[1/2]` factor-base size is another).  It scans ideals of norm up to `B^u`
for a parameter `u` (in the choice below, `u = ξ/β = δ sqrt(log Λ)/2`).  Then:

- **Relation collection.**  A random principal ideal `(α)` of norm `exp(ξΛ)` is
  `B`-smooth with Dickman probability
  `ρ(ξ/β) = exp(−(ξ/β) log(ξ/β) + O(1))`; this is the NFS/KeyBreak smoothness
  heuristic for the norm form, not a theorem about an arbitrary form.  With
  `β = 1/sqrt(log Λ)` and `ξ = δ/2`, one has
  `(ξ/β) log(ξ/β) = O(sqrt(Λ log Λ)) = o(Λ)`.  The number of trials to get
  `|S| = exp(o(Λ))` relations is `exp(2βΛ + o(Λ)) = exp(o(Λ))`.
- **Linear algebra.**  Sparse Wiedemann on an `|S| × |S|` matrix costs
  `|S|^2 = exp(2βΛ) = exp(o(Λ))` bit operations and `|S| = exp(o(Λ))` memory.
- **Target descent.**  Reduce the target class to an integral ideal of norm at
  most `√|D_K| = exp((δ/2)Λ)` (Minkowski/LLL), then test that ideal and `O(1)`
  small translates for `B`-smoothness.  The number of candidates is `O(1)`, so
  the cost is `exp(βΛ) · ρ(δ/(2β))^{-1}`, which is `exp(o(Λ))` with the same
  `β`.  (Enumerating or reducing a representative of a *prescribed* class is the
  class-group action problem, and its cost is part of the same heuristic.)
- **Per-step arithmetic.**  `poly(log |D|)`, `d^{O(1)}` and even `d^d` are
  `exp(o(Λ))`.  This uses that the degree-dependent overhead of the class-group
  algorithm is at most `exp(O(d log d))`; a hypothetical `exp(Θ(d^2))` overhead
  would be larger than `Λ` and would invalidate the coefficient-zero claim.

Hence the leading coefficient is

```
time   = exp(o(Λ)),   coefficient 0,
memory = exp(o(Λ)),   coefficient 0.
```

This is far below `J`.  The representation length is `|S| = exp(o(Λ))`
exponent entries (each of `O(Λ)` bits), i.e. `exp(o(Λ))` bits; the number of
prime factors counted with multiplicity is at most
`log_2 N(I) = (δ/(2 log 2))Λ ≈ 0.7213 δ Λ`, but for a random smooth ideal it is
typically `O(log log |D|) = O(log Λ)`, much shorter.

### What is actually proved, and what is not

The following parts are *provable* once the relation matrix and a smooth target
ideal are in hand:

- the linear algebra and reconstruction,
- the verification that the output class is `c`,
- the bit length of the exponent vector.

The following are *not* proved by the field data alone:

- that a `B`-smooth ideal of norm `exp(δ/2 Λ)` exists in **every** class
  (Minkowski gives an ideal, not a smooth one);
- that the relation matrix has full rank / that `S` generates `Cl(K)` with the
  stated density;
- the Dickman distribution in each prescribed class (the average-case
  smoothness theorem is a KeyBreak-type input, not a theorem about an arbitrary
  class);
- GRH for the class-group `L`-functions used to generate `S` and to bound the
  relation density.

Thus `coefficient 0` is a **conditional heuristic complexity**, not a theorem
from the stated hypotheses.  The classical `L_{|D|}[1/2]` analysis of Buchmann
and related algorithms is the source of the `o(Λ)` estimate; it is subexponential
in `log |D|`, hence `exp(o(Λ))` when `log |D| = O(Λ)`.

### The norm-window gap

The relation method represents the *class* compactly, but its explicit ideal has
norm **at most** `√|D_K| = exp(δ/2 Λ)` (Minkowski), and the compact exponent
vector can correspond to a product of much larger norm.  If a level requires a
norm in `[exp(yΛ), exp(gΛ)]`, then:

- if `y ≥ δ/2`, the small Minkowski ideal is below the window; it can be
  multiplied by a product of small principal ideals of length `exp(o(Λ))` to
  raise its norm into the window.  The leading cost stays `exp(o(Λ))`, but the
  norm-control/lattice step is an extra operation not supplied by the linear
  algebra;
- if `y < δ/2`, the average number of integral ideals of norm at most
  `exp(yΛ)` in a class is `exp((y − δ/2)Λ) < 1`, so no uniform guarantee for
  every class is possible by counting.  At the first r44 level `y = 1`, this
  says a uniform replacement requires `δ ≤ 2`.

The linear algebra also does not automatically produce a *short* product in the
sense of few prime factors: the exponent vector can have large multiplicities.
Extracting a sparse or short representative is a separate short-vector /
subset-sum problem.

---

## 6. Comparison table

Assume `log |D_K| = δΛ`.  Coefficients are in `Λ` units; `J = 1.09256168`.
The field `K` is assumed given, as in the task model.

Cost anatomy (`poly` means `poly(log |D|) = exp(o(Λ))`):

| Method | number of group ops | per-op cost | list memory | leading coeff. |
|---|---:|---|---:|---:|
| Full BFS | `h · exp(o(Λ))` (all generators) | `poly` | `h · poly` bits | `δ/2` |
| Birthday walk | `√h = exp(δΛ/4)` | `poly` (times `L`) | `√h · poly` bits | `δ/4` |
| MITM, subset | `2^{t/2} = √h` | `poly` | `√h · poly` bits | `δ/4` |
| MITM, window | `exp(yΛ/2)` | `poly` (times `L`) | `exp(yΛ/2) · poly` bits | `y/2` |
| Exhaustive window | `exp(yΛ)` | `poly` | `exp(yΛ)` products | `y` |
| Relation/linear algebra | factor-base square `exp(2βΛ)` | bit ops | factor-base square entries | `0` |

The main comparison:

| Method | Time coeff. | Memory coeff. | Product length | Window? | Proved? | Sub-`J` condition |
|---|---:|---:|---|---|---|---|
| Full Cayley BFS / full group | `δ/2` | `δ/2` | `≤ h` (uncontrolled) | no | yes, given a generating set | `δ < 2J = 2.1851` |
| Birthday walk | `δ/4`, or `δ/2 − y/2` if `y < δ/2` | same | `y/β` | yes | no, needs **(EXP)** | `δ < 2J+1 = 3.1851` |
| MITM, `t = log_2 h` generators | `δ/4` | `δ/4` | `Θ(Λ)` | no (norm `exp(Θ(Λ^2))`) | no, needs **(CSP)** | `δ < 4J = 4.3702` (counting) |
| MITM, full length-`L` window | `y/2` | `y/2` | `y/β` | yes | search yes; existence needs **(SPR)** | `y < 2J` |
| Exhaustive length-`L` products | `y` | `y` | `y/β` | yes | search yes; existence needs **(SPR)** | `y < J` |
| Relation / linear algebra | `0` | `0` | `exp(o(Λ))` factor-base entries | only after norm control; needs `y ≥ δ/2` for a uniform guarantee | conditional heuristics | always, if heuristics hold |

Numerical values for the bank (`y_min = 1`):

| `δ` | BFS `δ/2` | Birthday bank max | Relation | `J` |
|---:|---:|---:|---:|---:|
| `1.00` | `0.5000` | `0.2500` | `0` | `1.09256` |
| `1.82` | `0.9100` | `0.4550` | `0` | `1.09256` |
| `2.00` | `1.0000` | `0.5000` | `0` | `1.09256` |
| `2.1851` | `1.0926` | `0.5926` | `0` | `1.09256` |
| `3.00` | `1.5000` | `1.0000` | `0` | `1.09256` |
| `3.1851` | `1.5926` | `1.0926` | `0` | `1.09256` |
| `4.00` | `2.0000` | `1.5000` | `0` | `1.09256` |

At `δ = 1`, which is the natural value for the `H = 0` auxiliary bank, the
provable BFS coefficient is `0.5`, the heuristic birthday coefficient is
`0.25`, and the conditional relation coefficient is `0`.  All are well below
`J`.  At `δ = 1.82` (the main-field guard value) they are `0.91`, `0.455` and
`0`.  The BFS coefficient crosses `J` at `δ = 2.1851`; the birthday bank max
crosses at `δ = 3.1851`; the relation method has no positive threshold in this
model.

---

## 7. The exact guarantee that is missing

The r44 level is not the abstract problem "find any representative of a class".
It is:

> Given a level `y` in the fixed schedule and a target class `c_y`, find an
> integral ideal `I ∈ c_y` whose norm lies in the prescribed window
> `[exp(yΛ), exp(g(y)Λ)]`, whose prime factorization uses only prime ideals of
> norm at most `exp(βΛ)`, and which is a product of at most `L = y/β` such
> ideals.  The construction must work for all 38 levels with the same leading
> cost.

The weakest theorem that would make a class-group transport a valid replacement
is a **norm-windowed short-product theorem**:

> **(SPR)** For every field `K` in the auxiliary family, every level
> `y ∈ [1, 2^20]` of the r44 schedule, and every target class `c`, there is an
> ideal `I ∈ c` with `exp(yΛ) ≤ N(I) ≤ exp(g(y)Λ)` such that
> `I = ∏_{i=1}^{L} P_i`, `y/β ≤ L ≤ g(y)/β`, `N(P_i) ≤ exp(βΛ)`, and `I` is
> constructible in `exp((δ/4 + o(1))Λ)` time and memory.

A stronger, structured version is:

> **(SPR+)** The products of length between `y/β` and `g(y)/β` from the fixed
> small-prime set cover every class, and the covering is compatible with the
> nested class ratios of the r44 descent (the `I_j` form a chain with the
> prescribed parent/child classes).

One global representation of the top class is not enough.  Each of the 38
levels has its own target class `c_y`, and the descent needs a chain
`I_1 | I_2 | … | I_38` with the prescribed parent/child class ratios.  A single
short product for the top class does not determine the 37 intermediate ideals;
**(SPR+)** is the statement that the class-group representation can be chosen
compatibly across the whole chain.

For the birthday/MITM methods, **(SPR)** is replaced by the sumset-expansion
statement **(EXP)** or the complete-sequence statement **(CSP)**.  For the
relation method, the missing statement is a class-group discrete-log theorem
with smoothness in every prescribed class, plus a norm-control step.

What is known unconditionally is much weaker:

- **Generation:** under GRH, small prime ideals generate `Cl(K)` (Bach).  This
  gives a representation of *some* length, not a bound on the length.
- **Minkowski:** every class has an integral ideal of norm at most `√|D_K|`.
  This gives a norm bound, but not a smooth factorization and not a product of
  *small* prime ideals.
- **Class-group algorithms:** subexponential `L_{|D|}[1/2]` complexity for
  class group / discrete log, conditional on GRH and smoothness heuristics.

None of these implies **(SPR)**, **(EXP)** or **(CSP)**.  In particular,
`δ/4 < J` or `δ/2 < J` is only a *counting* comparison; it does not prove that
the structured product set meets the target class.

### Is any variant provably sub-`J`?

- **BFS/full traversal:** yes for the *class-representation* problem when
  `δ < 2.1851`, assuming a generating set and class-group arithmetic.  It is not
  a valid replacement for the *level* because its product norm is uncontrolled
  and it may use up to `h` factors.
- **Birthday/MITM:** no.  The `δ/4` coefficient is a heuristic birthday
  estimate; the worst-case Cayley graph can have diameter `h`, and the sumset
  can grow linearly.  A proof would require **(EXP)** or **(CSP)**.
- **Relation/linear algebra:** no unconditional proof.  The `0` coefficient is
  conditional on standard class-group discrete-log heuristics and does not by
  itself produce the norm-windowed, nested product.
- **Exhaustive window search:** the search is provable, but existence of a
  length-`L` product for every class is **(SPR)**; without it the algorithm may
  simply find nothing.  Its cost `y` is above `J` for levels 11–38 anyway.

Therefore **no variant in this note is a proved sub-`J` replacement for the
actual 38-level r44 row.**  The numerical coefficients are encouraging, but
they price a different, weaker problem.

If the r44 level were only "find any ideal in the target class", the full BFS
would already be a proved sub-`J` replacement for `δ < 2.1851`.  The obstruction
is the norm window and the nested chain, not the existence of a class-group
representation.

---

## 8. What would change the ledger, and what would not

A change to the r44 headline requires all of the following:

1. A transport that replaces both the 38 ideal rows **and** the rational entry,
   or a separate reduction of the rational entry.  Otherwise the rational entry
   remains at `cap = 1.9431417`.
2. A coefficient strictly below `J = 1.09256168` (more precisely, below
   `J − 8.389·10^{-8}` to beat the second residual timer, if the goal is to
   lower the headline at all).
3. A construction that respects the 38 norm windows and the nested class
   ratios, not merely a class representation.
4. A proof of the required short-product/expansion theorem, or an explicit
   restriction of the claim to a heuristic model.

Items 1–3 are structural.  Even a hypothetical `δ/4` birthday transport, which
looks numerically far below `J`, does not by itself give item 3 or item 4.
A relation/linear-algebra transport with coefficient `0` does not give item 3
without a norm-control step, and its `0` is not proved.

The most concrete research target is therefore:

> Prove a diameter/expansion bound for the Cayley graph of `Cl(K)` generated by
> prime ideals of norm at most `(log |D_K|)^{O(1)}`, uniformly for the auxiliary
> field family, with diameter at most `y/β` at each r44 level, and show that the
> resulting product can be chosen in the prescribed norm window and nested
> across levels.

This is strictly stronger than Bach's generation theorem and is not implied by
GRH.  Until it (or an equivalent **(SPR)**) is proved, the class-group route
should be recorded as a heuristic alternative, not as a priced row of the
verified ledger.

---

## 9. Summary

| Question | Answer |
|---|---|
| What is the per-level budget? | `J = 1.09256168`; the cap is `1.9431417`; the rational entry is a 39th row at the cap. |
| Random-walk/birthday coefficient | `δ/4` (heuristic), degraded to `δ/2 − y/2` when `y < δ/2`; bank threshold `δ < 3.1851`. |
| MITM coefficient | `δ/4` for subset MITM (needs **(CSP)**); `y/2` for full window MITM (existence needs **(SPR)**). |
| Relation/linear algebra coefficient | `0` (conditional on class-group discrete-log heuristics); the reduced representative has norm at most `exp(δΛ/2)`, and norm control is extra. |
| Provable class representation | Full Cayley BFS at `δ/2` (given GRH/Bach generators); sub-`J` iff `δ < 2.1851`; norm uncontrolled. |
| Provable level replacement | None known.  Needs **(SPR)** / **(EXP)** / **(CSP)**. |
| Does replacing only the 38 ideal rows lower the cap? | No; the rational entry remains at `cap`. |
| If `K` is the NFS main field | `δ = log D / Λ → ∞`; all class-group coefficients diverge, so the model does not apply. |

On the word "short": only the birthday walk and the length-`L` window MITM
produce a product with `exp(o(Λ))` factors, i.e. coefficient zero in `Λ` units
(`L = y/β`, with `y ≤ 2^20` and `β` chosen so that `L = exp(o(Λ))`).  The full
BFS may use up to `h` factors, the subset MITM uses `Θ(Λ)` factors, and the
relation method returns an exponent vector of length `exp(o(Λ))` whose
multiplicity sum is typically `O(log Λ)` but can be `Θ(Λ)` in the worst case.
A "short product" in the strict sense therefore points at the birthday/window
methods, which are precisely the heuristic ones.

The numerical message is that class-group transport is not obviously too
expensive: in the `exp(Θ(Λ))` discriminant model its leading coefficients are
`0.25–0.5` at `δ = 1`, comfortably below `J`.  The rigorous message is that the
r44 level is a *norm-windowed, nested short-product* problem, and no known
theorem supplies the required short product with the required norm and chain.
The gap is algorithmic, not a constant: it is the difference between "the class
group is generated by small primes" and "every class has a short, smooth,
window-respecting product".

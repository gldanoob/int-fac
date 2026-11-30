# Faster algorithms on restricted input distributions

Status: 30 November 2026. This note asks a narrower question than the
general surveys: for inputs drawn from a **restricted class** — balanced
semiprimes, integers with a prescribed small factor, integers with many
prime factors, and integers of special algebraic form — what is the best
constant `c` in

```
L_N[1/3, c] = exp((c + o(1)) (log N)^(1/3) (log log N)^(2/3)),
```

both **worst-case over the class** and **on average over a stated law on the
class**? It compares those constants with the general
`(64/9)^(1/3) = 1.922999…` (GNFS) and
`((92 + 26√13)/27)^(1/3) = 1.901884…` (MNFS), and asks two further questions:

1. does any distribution admit a constant below `1.90`?
2. can a *general* algorithm use a distributional fast path without losing the
   general worst-case bound?

The note is a synthesis and a set of derivations. It adds no new factoring
algorithm and no lower bound for factoring. It is deliberately explicit about
the difference between the four cost notions that are routinely conflated:
worst-case over the class, arithmetic mean over a distribution on the class,
per-input expected time over private coins, and density-one ("almost all")
success. The distinctions are the main content.

---

## 1. Notation, classes, and the four cost questions

Put `L = log N`, `D = (L/log L)^(1/3)`, `H = D log L = L^(1/3)(log L)^(2/3)`, so
`log N = D^2 H`. A quantity of size `exp((c+o(1))H)` has coefficient `c`; a
quantity of size `exp(O(L^α))` with `α < 1/3` is `L[1/3, 0]` in this scale.

The four classes studied are:

| Class | Promise | Natural measure |
|---|---|---|
| `C_bal` | `N = pq`, `p,q` distinct primes in `[N^(1/2-o(1)), N^(1/2+o(1))]` | uniform over such pairs |
| `C_small(α)` | `N` has a prime factor `p ≤ N^α`, fixed `0 < α < 1/2`; the cofactor is unrestricted | uniform over `b`-bit integers satisfying the promise, or a stated law on `p` |
| `C_many(k)` | `N` has `k = ω(N)` prime factors counted with multiplicity | uniform over `b`-bit integers with `k` factors, or a stated law on `k` |
| `C_many^sm(k)` | `C_many(k)` plus `N` is `N^(1/k)`-smooth (every prime factor ≤ `N^(1/k)`) | uniform over such integers, or a stated law on `k` |
| `C_sf` | `N = f(m)` for a supplied polynomial `f` of small height, or `N` is a perfect power, or `N = p^2 q` with a supplied coarse split | the supplied family |

For each class `C` and a stated law `D` on it, four numbers are different:

- **`c_worst(C)`** — `max_{N in C}` of the running time, expressed in `L[1/3,c]`.
  This is the number that competes with the general worst-case constant.
- **`c_avg(C,D)`** — the coefficient of `E_{N~D}[time]`. This is what the
  "average-case" papers of the repo bound (arithmetic mean over inputs).
- **`c_pi(C)`** — the coefficient of `max_{N in C} E_coins[time]` for a
  randomized algorithm. This is per-input expected time, not an input average.
- **`c_d1(C)`** — a coefficient that holds for all `N` in a subset of `D`-measure
  `1-o(1)`. "Density one" says nothing about the size of the mean unless the
  exceptional set is small enough; §7 makes this quantitative.

A bound of the form `L_N[1/2, c] = exp(c L^(1/2)(log L)^(1/2))` is **not** an
`L[1/3]` bound with a large constant. Since `L^(1/2)(log L)^(1/2)` is
asymptotically much larger than `H = L^(1/3)(log L)^(2/3)`, an `L[1/2]` bound is
weaker than every fixed `L[1/3,c]` bound. When a class only has an `L[1/2]`
bound, the honest entry in an `L[1/3]` table is "no finite `c` from this route";
the general NFS bound still supplies `c ≤ 1.923` unless the class is *harder*
than general `N` (it never is). This convention is used throughout.

---

## 2. Why the general ledger is distribution-blind

The GNFS/MNFS constants come from the terminal-step ledger of
[coppersmith-mnfs-constant.md](coppersmith-mnfs-constant.md). With degree
`d = δD`, rational cutoff `e^{rH}`, per-field algebraic cutoff `e^{aH}`, box
exponent `v`, and polynomial coefficient height `A` on the `DH` scale, the two
ordinary heights are

```
rational:    1/δ
algebraic:   A + δv
```

and the Dickman losses are `s_R ≥ 1/(3δr)`, `s_A ≥ (A + δv)/(3a)`. The supply
and cost rows are

```
supply:  2v - s_R - s_A + f ≥ c,        columns: c = max(r, a + f),
cost:    C ≥ max{ 2v, 2v - s_R + f, 2c }.
```

The point for this note is that **every quantity in this ledger depends on `N`
only through `L = log N`**. It does not see the sizes of the prime factors, the
number of factors, or the arithmetic shape of `N`. Consequently:

- a generic `N` in any class pays the same NFS constant as any other generic
  `N` of the same size;
- a class can beat the general constant only if its promise changes one of
  `A`, the relation supply, or the first-split cost — not merely because its
  elements happen to factor in a special way.

The three constants that will recur are:

| Ledger hypothesis | Constant | Source |
|---|---:|---|
| `A = 1/δ`, one field, common cutoff | `(64/9)^(1/3) = 1.9229994` | GNFS |
| `A = 0`, one field, common cutoff | `(32/9)^(1/3) = 1.5262857` | SNFS, special form only |
| `A = 1/δ`, `e^{ηH}` fields, `a < r` | `((92+26√13)/27)^(1/3) = 1.9018836` | MNFS |

The special-form saving is exactly `A = 0`; the multiple-field saving is the
fan; neither is a property of a *generic* balanced semiprime, small-factor
integer, or many-factor integer. This is why the broad classes below do not
inherit `1.526`, and why the fan does not fall below `1.9019`.

---

## 3. Balanced semiprimes

### 3.1 Worst case over the class

The generic member of `C_bal` has no small factor, no special algebraic
representation, and `p - 1`, `q - 1` are typically not smooth. NFS on it is the
general NFS: `GNFS 1.922999`, `MNFS 1.901884` (heuristic). The proved general
bound is Lenstra–Pomerance `L[1/2, 1]`. ECM is at its *worst* here: with
`p = N^(1/2)`, `α = 1/2`, and `L_p[1/2,√2] = L_N[1/2,√(2α)]`, one gets
`L_N[1/2,1]`, which is worse than NFS. So the class worst case is

```
c_worst(C_bal) = 1.922999 (GNFS)    or    1.901884 (MNFS, heuristic),
proved: L[1/2, 1].
```

There is no known balanced-specific structural saving. The balanced condition
is the *hardest* condition for all factor-size methods (ECM, `p-1`, class
groups), and it is neutral for NFS.

### 3.2 Sub-classes with a genuine fast path

Three sub-classes do have a cheaper route, and it is important to see why they
do not move the class constant:

- **Close factors.** If `|p - q| ≤ N^(1/4)`, Fermat's difference of squares
  takes `O((p-q)^2/N^(1/2)) = O(1)` iterations after `⌈√N⌉`, hence polynomial
  time (`c = 0`). More generally `|p-q| ≤ N^(1/4+o(1))` gives `N^{o(1)}`. But
  for uniform balanced `p,q`, `|p-q| = Θ(√N) = Θ(N^{1/2})`, so the close
  sub-class has measure about `N^(1/4)/N^(1/2) = N^(-1/4)`. This is far too
  small to change any average (§7).
- **Smooth predecessor.** `p - 1` is `b`-smooth with Dickman probability
  `ρ(u)` at `u = (log p)/(log b) ≈ (1/2) log N / log log N`, i.e.
  `ρ(u) = N^(-1/2+o(1))`. This is a vanishing fraction, not a positive-density
  family, for balanced semiprimes. (The positive-density predecessor theorem of
  [smooth-predecessor-products.md](smooth-predecessor-products.md) concerns the
  unbalanced band `b^A < p ≤ b^{2A}`, not `p ≈ N^(1/2)`.)
- **Blum orientation.** Restricting to `p ≡ q ≡ 3 (mod 4)` does not change the
  NFS constant. It does make the Lee–Venkatesan square-congruence extraction
  available under their Conjecture 7.1, i.e. it removes a *correctness*
  obstruction at the same `1.9019`. It is a distributional enabler, not a
  constant improvement.

### 3.3 Average over uniform balanced semiprimes

The repo has two rigorous mean-time results:

- With ordinary RH (or the Cureton–Thorner strip), the arithmetic mean bit cost
  over uniform balanced semiprimes is `exp(O(√(b log b)))`, i.e. `L[1/2, O(1)]`
  ([mean-time-elliptic-factoring.md](mean-time-elliptic-factoring.md)).
- Unconditionally, the mean is `exp(O(b^(2/3)(log b)^(4/3)))`, which is weaker
  than `L[2/3, O(1)]` and hence much weaker than `L[1/3, c]`
  ([zero-density-hasse-intervals.md](zero-density-hasse-intervals.md)).

Both are **larger** than the heuristic `L[1/3, 1.923]`. The deterministic NFS
runs in `L[1/3, 1.923]` on *every* input, so the average of the min-cost
algorithm is at most `1.923` (heuristically) and at most `1.9019` with MNFS.
The mean-time `L[1/2]` results are rigorous but not faster in the `L[1/3]`
scale; their value is that they are unconditional (or RH-conditional) proofs,
not constants.

No heuristic path on all but a negligible fraction of balanced semiprimes is
known at a constant below `1.90`. The density-one Legendre algorithm is
`L[1/2]`, so it does not help the `L[1/3]` average; running it and falling back
to NFS is dominated by NFS. See §7.

**Verdict for `C_bal`:** worst case `1.923` / `1.9019`; average (heuristic)
`1.923` / `1.9019`; average (proved) only `L[1/2, O(1)]`. **No sub-`1.90`
constant.**

---

## 4. Integers with a small factor

There are two different promises, and they behave very differently:

- `C_small(α)`: `N` has *some* prime factor `p ≤ N^α`, fixed `α < 1/2`, and the
  cofactor is unrestricted.
- `C_tiny(β)`: the factor is `p ≤ exp((log N)^β)` with `β < 1`; this is a
  sub-polynomial factor.

### 4.1 The ECM conversion

ECM on a prime factor `p` has heuristic expected time
`L_p[1/2, √2] = exp((√2+o(1)) √(log p log log p))`. If `p = N^α`, so
`log p = α log N`, then

```
L_p[1/2, √2]
  = exp((√2+o(1)) √α (log N)^(1/2) (log log N)^(1/2))
  = L_N[1/2, √(2α)].
```

For `α = 1/2` this is `L[1/2,1]`; for `α = 1/3` it is `L[1/2, 0.8165]`; for
`α = 1/4` it is `L[1/2, 0.7071]`. All are `L[1/2]`, so all are asymptotically
**larger** than any `L[1/3,c]`. The general NFS bound `1.923` (or `1.9019`)
therefore wins for fixed `α`, even though ECM is much better at finite sizes.
The crossover is at `L/log L ≈ (1.923/√(2α))^6`; for `α = 0.1` this is
`L/log L ≈ 6.3×10^3`, i.e. `L ≈ 5.5×10^4` and `N ≈ e^{5.5×10^4}`. Below that
size ECM is the practical winner; above it, NFS is.

Consequently:

```
c_worst(C_small(α)) = 1.922999 (GNFS)  or 1.901884 (MNFS),   not L[1/2].
```

The ECM bound is a real distributional fast path, but it is a **finite-size**
fast path, not an asymptotic `L[1/3,c]` improvement.

### 4.2 When the factor is genuinely tiny

If `p = exp((log N)^β)`, then `log p = (log N)^β` and

```
ECM = exp((√2+o(1)) (log N)^(β/2) (log log N)^(1/2)).
```

Compare with `H = (log N)^(1/3)(log log N)^(2/3)`. For `β < 2/3`, the exponent
`(log N)^(β/2)` is `o((log N)^(1/3))`, so ECM is `exp(o(H)) = L[1/3,0]`. At the
boundary `β = 2/3`, the exponent is `(log N)^(1/3)(log log N)^(1/2)`, which is
still `o(H)` because `(log log N)^(1/2) = o((log log N)^(2/3))`. Thus

```
p ≤ exp((log N)^(2/3))   ⇒   ECM finds p in L[1/3, 0]  (heuristic).
```

This is a genuine `c = 0` distribution in the `L[1/3]` scale. It is
essentially the same regime as the KeyBreak bounded first-split pass: that pass
finds a factor at or below `y = 2^{d^2⌈√m_b⌉}` in `exp(o(H))` time
([keybreak-private-shape-work.md](keybreak-private-shape-work.md)). The cutoff
`y` itself is `exp(Θ(L^(2/3)/(log L)^(1/6)))`, which is larger than `exp(H)`;
it is the *pass cost* `exp(√(log y log log y))` that is `exp(o(H))`. The ECM
statement above is the same regime in a simpler heuristic model.

### 4.3 The cofactor trap, and peeling

A cheap first split is **not** the same as cheap complete factorization. If
`N = p·M` with `p` tiny but `M` a hard semiprime of size `N^{1-o(1)}`, the
remaining `M` still costs the general `1.923`. The class promise must cover the
whole factorization (as in `C_bal`, or in the many-factor class below) for
`c = 0` to be the class constant. For `C_small(α)` with unrestricted cofactor,
the adversary takes `M` hard, and `c_worst = 1.923`.

There is a useful **peeling formula** for the case where a factor is supplied
(or is found at negligible cost). If `p ≤ N^α` is removed, the cofactor
`M = N/p ≥ N^{1-α}` is factored by NFS at

```
L_M[1/3, c_0] = L_N[1/3, c_0 (1-α)^(1/3)],     c_0 = 1.922999 or 1.901884.
```

This is below `1.90` once

```
1.923 (1-α)^(1/3) < 1.90   ⇔   α > 0.0354    (GNFS),
1.902 (1-α)^(1/3) < 1.90   ⇔   α > 0.0030    (MNFS).
```

For `α = 0.1` the GNFS value is `1.923·0.9^(1/3) = 1.857`; for `α = 1/4` it is
`1.747`; for `α = 1/3` it is `1.680`; for `α → 1/2` it tends to `1.526`.
So **a supplied factor of size `N^{0.04}` already gives a sub-`1.90` peel**.

The trap is that the two gains do not combine. For a fixed `α > 0`, *finding*
`p = N^α` costs ECM `L[1/2, √(2α)]`, which is larger than `1.923`; the maximum
of the two is `L[1/2]`, not the peel constant. For the peel to be the total
cost, `p` must be findable at `L[1/3,0]`, i.e. `log p = o((log N)^(2/3))`, which
forces `α = o(1)` and `(1-α)^(1/3) = 1-o(1)`. The peel gain is then `o(1)`, not
the fixed `0.02–0.4` quoted above. So the peel formula is a statement about
**supplied** factors (or factors found by a non-ECM oracle), not about the
promise `p ≤ N^α`.

### 4.4 Average over a law on `p`

The average is governed by the upper tail of `log p`:

- If `log p` is uniform on `[1, α log N]` (or any law with a fixed fraction of
  its mass near `N^α`), the ECM cost is dominated by the top of the range and
  the average is `L[1/2, √(2α)]`, hence not an `L[1/3]` improvement; the
  general NFS `1.923` is still the better `L[1/3]` bound.
- If the law is supported on `p ≤ exp((log N)^(2/3))`, the whole class is
  `c = 0` (for semiprimes; for general `N` the cofactor must also be
  controlled).

The positive-density `p-1` result of
[smooth-predecessor-products.md](smooth-predecessor-products.md) gives
polynomial time on a positive proportion of unbalanced semiprimes
`b^A < p ≤ b^{2A}`. That is `c = 0` **on that subset**, but a fixed positive
proportion does not change the class average constant (§7): the hard
complement still contributes `L[1/3,1.923]`.

**Verdict for `C_small(α)`:** worst case `1.923` / `1.9019`; average `1.923` /
`1.9019` for any law with non-negligible mass near `N^α`. **No sub-`1.90`
constant** for fixed `α`. The sub-class `C_tiny(2/3)` has `c = 0` (heuristic
ECM; `exp(o(H))` in the KeyBreak pass under GRH), and supplied-factor peeling
has `c = 1.923(1-α)^(1/3)`, but neither is the natural fixed-`α` class.

---

## 5. Integers with many prime factors

Let `k = ω(N)` (with multiplicity). The least prime factor is at most the
geometric mean `N^(1/k)`. But a promise on `k` alone does **not** bound the
cofactor left after removing that factor: an adversary can take
`N = p·M` with `p` tiny and `M` a hard semiprime. Then `k = 3` while the hard
cofactor `M` costs the general `1.923`. This is the same cofactor trap as
§4.3. Two classes must therefore be separated:

- `C_many^sm(k)`: `N` is `N^(1/k)`-smooth, i.e. **every** prime factor is at
  most `N^(1/k)`. This includes the balanced `k`-factor inputs, and it is the
  class for which peeling closes.
- `C_many(k)`: `N` has exactly `k` prime factors, of arbitrary sizes. A hard
  cofactor is allowed.

### 5.1 ECM interpolation on the smooth class

With `p ≤ N^(1/k) = exp(L/k)` and the natural scale

```
k = g (L/log L)^(1/3),        g > 0,
```

one has `log p ≤ L^(2/3)(log L)^(1/3)/g` and
`log log p = (2/3) log L + o(log L)`. Hence

```
ECM = exp((√2+o(1)) (log p)^(1/2) (log log p)^(1/2))
    = exp((2/√(3g) + o(1)) L^(1/3)(log L)^(2/3))
    = L[1/3, 2/√(3g)].
```

Thus

```
c_ECM(g) = 2/√(3g) = 1.1547… / √g.
```

For `C_many^sm`, every cofactor after removing some factors is still
`N^(1/k)`-smooth, so each ECM step is `L[1/3, c_ECM(g)]` and there are
`k = g (L/log L)^(1/3) = exp(o(H))` steps. The total is

```
k · L[1/3, c_ECM(g)] = L[1/3, c_ECM(g)].
```

The class constant is the better of this and the general NFS bound:

```
c(C_many^sm(g)) = min(1.922999, 2/√(3g))       (use 1.901884 for MNFS).
```

For `C_many(k)` (arbitrary sizes), only the *first* split is bounded by
`c_ECM(g)`; the remaining cofactor can be a hard semiprime, so the class worst
case is `1.922999` / `1.901884`.

The crossover with `1.923` is at `g = (1.1547/1.923)^2 = 0.3605`; with `1.9019`
at `g = 0.3685`. Some values:

| `g = k/(L/log L)^(1/3)` | `c_ECM(g)` | `C_many^sm` constant |
|---:|---:|---:|
| `0.25` | `2.309` | `1.923` (NFS) |
| `0.36` | `1.924` | `1.923` (NFS) |
| `0.50` | `1.633` | `1.633` |
| `1` | `1.155` | `1.155` |
| `2` | `0.816` | `0.816` |
| `4` | `0.577` | `0.577` |
| `10` | `0.365` | `0.365` |
| `log L` | `2/√(3 log L)` | `→ 0` |

So the smooth many-factor class is **not** a jump from `1.923` to `0`: it has a
continuous interpolation `2/√(3g)`, and it is already below `1.90` once
`g > 0.369`, i.e. once

```
k > 0.369 (log N/log log N)^(1/3).
```

This threshold is smaller than `(log N)^(1/3)` by a factor
`(log log N)^(1/3)`. For `k = (log N)^(1/3)` one has `g = (log log N)^(1/3)`,
so `c = 2/√(3 (log log N)^(1/3)) → 0`, consistent with the earlier estimate.
For fixed `k` (say `k = 3`), `g → 0`, `c_ECM → ∞`, and the general NFS `1.923`
is the class constant even for the smooth class; the ECM first split is
`L[1/2, √(2/k)]`, e.g. `L[1/2, 0.8165]` for `k = 3`.

### 5.2 The KeyBreak small-prime pass (GRH)

The repo's [keybreak-private-shape-work.md](keybreak-private-shape-work.md)
gives a different, GRH-based route. After preprocessing, run the bounded
first-split pass with cutoff `y = 2^{d^2⌈√m_b⌉}`, `d ≈ 3D/4`, so
`log y = Θ(L^(2/3)/(log L)^(1/6))`. If every prime factor of `N` exceeds `y`,
then

```
ω(N) ≤ L/log y = O(L^(1/3)(log L)^(1/6)) = o(H).
```

Contrapositively, if `ω(N) = Ω(H)` (more precisely
`ω(N) ≳ H/(log L)^(1/2)`), then some prime is at most `y`, and the pass finds a
factor in `exp(o(H)) = L[1/3,0]` under GRH and the KeyBreak H.3 useful-prime
inputs. In the `g` scale this is `g ≳ (log L)^(1/2)`, so the pass covers a
smaller class than the ECM interpolation (which already gives `c < 1.90` at
`g > 0.37`), but it gives a GRH-level `exp(o(H))` guarantee instead of the
heuristic ECM model. It is a first split; for `C_many^sm` it peels to a complete
factorization in `exp(o(H))`, while for `C_many(k)` the hard cofactor is again
the obstruction.

### 5.3 The cofactor trap for arbitrary many-factor inputs

For `C_many(k)` the worst case is not the balanced one. Take
`N = p_1 ⋯ p_{k-2} · q r` with `p_i` tiny and `q,r ≈ N^(1/2)` primes. Then
`ω(N) = k`, the least factor is tiny, but after removing the `p_i` the cofactor
`qr` is a balanced semiprime and costs `1.923`. The number-of-factors promise
does not exclude this. Hence

```
c_worst(C_many(k)) = 1.922999 / 1.901884      for arbitrary factor sizes,
```

and the smooth hypothesis `N` is `N^(1/k)`-smooth is essential for the
`c_ECM(g)` entries. This is the many-factor analogue of the small-factor
cofactor trap of §4.3.

### 5.4 Average over a law on `k`

The typical integer has `ω(N) = log log N`, i.e.
`g = (log log N)/(L/log L)^(1/3) → 0`, and is not `N^(1/k)`-smooth: its
largest prime factor is typically a fixed power of `N` (Dickman–Golomb), far
above `N^{1/log log N}`. So the many-factor fast path covers a **thin** set,
not a density-one set. Averaging over all `b`-bit integers, or
over a law with `k = O(1)` or `k = log log N`, gives the general `1.923` /
`1.9019`. Averaging over a law supported on `C_many^sm` with `g > 0.37` gives
the corresponding `c_ECM(g)`, down to `0`.

**Verdict for the many-factor classes:** `C_many^sm(g)` has
`min(1.923, 2/√(3g))`, **sub-`1.90` for `g > 0.37`** and `→ 0` as `g → ∞`
(in particular `k = Ω(H)`). `C_many(k)` with arbitrary factor sizes has the
general `1.923` / `1.9019` because of the hard cofactor. The smooth many-factor
class is broad enough to cross `1.90` at `k` only
`0.37 (log N/log log N)^(1/3)`, but it is still far above the typical
`log log N` and is a genuine restriction, not a property of all integers with
`k` factors.

---

## 6. Integers of special algebraic form

### 6.1 SNFS: `N = f(m)` with small height

This is the one broad class where the ledger itself changes. If `N = f(m)` for
a supplied `f` of degree `d` and coefficient height `exp(o(DH))` (on the `DH`
scale, `A = 0`; constant coefficients are the standard case), the algebraic
norm loses the `1/δ` term. The supply inequality of §2 becomes, at
`v = r = C/2` and common cutoff exponent `q = r`,

```
C ≥ q + 1/(3δq) + δC/(6q),
```

whose AM–GM optimum is `C^3 ≥ 32/9`, i.e.

```
c_SNFS = (32/9)^(1/3) = 1.5262857.
```

This is a genuine sub-`1.90` constant, and it is the floor of the standard
NFS/tower framework: Zhu–Lv–Liu claim `c ≥ 1.526` and exponent `≥ 1/3` inside
that framework (with the caveat recorded in
[sub-190-survey.md](sub-190-survey.md) that the available appendix proves the
exponent part but not independently the constant part).

The class includes Mersenne/Fermat/Cunningham numbers, `a^e ± b` with small
`a,b`, and `Φ_k(a)` with small `a`. If `a` grows, the coefficient height grows,
the `A = 0` hypothesis fails, and the constant degrades continuously toward
`1.923`; the SNFS advantage is not free for a large-height representation.

### 6.2 Other special forms

| Form | Constant | Status |
|---|---:|---|
| Perfect power `N = m^e`, `e ≥ 2` | `0` (polynomial: root extraction + recurse on `m`) | proved |
| `N = p^2 q` with a supplied coarse split | `(16/9)^(1/3) = 1.211414` | special/conditional (2026 index-NFS preprint) |
| `N = p^2 q` without the coarse split | `1.922999` | matches GNFS; nonlinear selection open |
| `N = pq` flat index form | `1.526286` | special form (index NFS) |
| `N = f(m)` small `f` | `1.526286` | SNFS, heuristic |
| Carmichael `N` (Korselt family) | `0` (polynomial on yes-instances) | proved under ERH (Shallue–Webster) |
| `p - 1` smooth | `0` (Źrałek `p-1`, polynomial) | proved |

The `p^2 q` and `pq` index rows are the special rows of the 2026 one-sided
index NFS; the general squarefree rows of that paper are `2.201` (constructive)
and `1.923` (existence floor), not improvements
([sub-190-survey.md](sub-190-survey.md) §4.4).

### 6.3 The representation is part of the input

SNFS requires the pair `(f,m)`. If only `N` is given and the representation is
hidden, deciding whether `N = f(m)` for a small-height `f` is itself related to
factoring; no polynomial-time detector is known for the general case. So the
special-form class is a class of **supplied representations**, not a class of
integers that a general algorithm can recognize for free. This matters for §8:
a general algorithm can use SNFS when the representation is supplied, but it
cannot manufacture one for a generic `N` without solving the hard problem.

### 6.4 Worst and average within the class

For a fixed supplied family (e.g. `N = 2^e + 1`), SNFS applies to every member,
so

```
c_worst(C_sf) = c_avg(C_sf) = 1.526286   (heuristic).
```

The adversary inside the class can choose the hardest special-form `N`, but it
is still `1.526`. The adversary *outside* the class is the generic `N`, which is
`1.923`; that is a different class.

**Verdict for `C_sf`:** **yes, sub-`1.90`**, at `1.526` (SNFS), `1.211`
(`p^2 q` with coarse split), or `0` (perfect powers, Carmichael under ERH,
smooth `p-1`). These are the strongest distributional constants in the
`L[1/3]` scale, but they require special structure or extra input.

---

## 7. What averaging can and cannot buy

The following elementary lemma is the main tool for comparing an average
against a worst case.

**Averaging lemma.** Let `D` be a law on a class `C`, and let `A` be an
algorithm with `A(N) ≤ T_f` for `N` in a subset `S` and `A(N) ≤ T_s` for
`N` in `C \ S`, where `δ = D(C \ S)`. Write `T_f = L[1/3,c_f]` (with
`c_f = 0` for polynomial time) and `T_s = L[1/3,c_s]`. Then

```
E_D[A] ≤ (1-δ) T_f + δ T_s
       ≤ L[1/3, max(c_f, c_s - γ) + o(1)],
       γ = log(1/δ)/H.
```

Consequences:

- If `δ` is a fixed positive constant, or `δ = 1/poly(b)` (so
  `log(1/δ) = O(log log N) = o(H)`), then `γ = 0` and the average is
  `L[1/3,c_s]`. A positive-density or even a `1/poly(b)`-density fast path
  does **not** lower the `L[1/3]` constant.
- If `δ = exp(-γH)` with `γ > c_s - c_f`, the average is `L[1/3,c_f]`. The
  exceptional set must be exponentially small in `H`, not merely `o(1)`.
- If `δ = N^{-c} = exp(-cL)`, then `γ = cL/H → ∞` and the average is
  `L[1/3,c_f]`; a fast path that fails on only `N^{-c}` of the inputs is
  enough. This is much stronger than density one: `N^{-c}` is far smaller
  than the number of balanced semiprimes, for example.
- If the fast path is only `T_f = L[1/2,c]` (not `L[1/3,c_f]`), the lemma does
  not produce an `L[1/3]` improvement at all; `L[1/2]` is asymptotically
  larger than `L[1/3,1.923]`, so the general NFS is the better bound and the
  "fast" path is not fast in this scale.

Applying the lemma:

- **Balanced semiprimes.** The rigorous density-one/mean-time path is
  `L[1/2,O(1)]`, so it does not improve the `L[1/3]` constant. The
  smooth-predecessor and close-factor easy sets have fixed or `N^{-1/4}`
  measure, so the hard complement has fixed measure, `γ = 0`, and the average
  is `1.923` / `1.9019`. No sub-`1.90` average is known.
- **Small factor, fixed `α`.** ECM is `L[1/2]`, so the average is the general
  `1.923` unless the law is supported on the `c = 0` tiny-factor region.
- **Many factors.** For the smooth class `C_many^sm` the constant is
  `min(1.923, 2/√(3g))` with `g = k/(L/log L)^(1/3)`, decreasing continuously
  from `1.923` at `g ≈ 0.36` to `0` as `g → ∞`. A law supported on
  `C_many^sm` with `g > 0.37` is sub-`1.90`; arbitrary many-factor inputs
  retain `1.923` because of the hard cofactor. A law with `k = O(1)` or
  `k = log log N` (so `g → 0`) is at `1.923`.
- **Special form.** A law supported on a supplied SNFS family has
  `c_avg = 1.526` for the whole law, because `S = C`. A mixture with a fixed
  fraction of generic `N` has average `1.923` (the larger exponential
  dominates), no matter how large the special-form fraction is, unless the
  generic part is `exp(-Ω(H))` of the mass.

Two repo-specific cautions:

1. The density-one Legendre result has an exceptionally small exceptional
   set: `δ = exp(-Ω(√(L log L)))`, so `γ = Ω(√(L log L)/H) → ∞`. The lemma
   would give average `= T_f`, but `T_f = L[1/2,O(1)]`, which is worse than
   `1.923`. Thus the result is a rigorous `L[1/2]` bound, not a sub-`1.90`
   average.
2. The rigorous `L[1/3,O(1)]` fast paths (Cogentic/KeyBreak) have constants
   `2.8–105`, all above `1.9019`. Their exceptional sets are tiny
   (`exp(O(b^(2/3)(log b)^(1/3)))` inputs, a fraction `N^{-Ω(1)}`), so by the
   lemma they *do* control the average of their own algorithm; but their
   constant is worse than the heuristic NFS, so they do not give a
   sub-`1.90` average either. They are unconditional-exponent results, not
   constant improvements.

---

## 8. Can a general algorithm exploit a fast path without losing the worst case?

### 8.1 Yes: cap and fall back

The standard construction is a wrapper:

```
run the fast-path detector/trial with a cap;
if it returns a verified factor, recurse;
otherwise run the general algorithm (GNFS or MNFS).
```

The worst-case time is the maximum of the fast-path cap and the general bound,
so it is **unchanged** at `1.923` / `1.9019`. This is exactly the device used in
[mean-time-elliptic-factoring.md](mean-time-elliptic-factoring.md), which
interleaves the elliptic search with the unrestricted deterministic algorithm
"to retain its worst-case guarantee", and in the KeyBreak schedule's
trial-division fallback.

Detection is not an obstacle for the fast paths considered here:

- SNFS needs `(f,m)` supplied; if it is supplied, the detector is free.
- `p-1` smoothness / tiny factors / many factors can be *tried* with a cap; a
  failure is observable, and a returned factor is verified by division.
- The special-form check (perfect power, cyclotomic, etc.) is polynomial when
  the form is part of the input.

So a general algorithm **can** use a distributional fast path on its subclass
without losing the general worst-case bound. It simply cannot *lower* the
general bound that way, because the maximum is attained on the hard complement.

### 8.2 No: a proper subclass cannot lower the maximum

Lowering the general worst-case constant would require the fast path to cover
**all** inputs at `c < 1.90`, or a worst-case-to-average reduction that maps an
arbitrary `N` into the fast class while preserving a usable factor. Neither is
known:

- **Random self-reduction fails to preserve the promises.** Multiplying `N` by
  a random smooth number produces an integer with many known small factors;
  the oracle returns those known factors, and the hard cofactor `N` remains.
  Multiplying by a random prime gives a number with a known factor; again the
  oracle's answer is useless for `N`. The special-form, tiny-factor, and
  many-factor promises are not preserved by these transformations.
- **Density-based local supplies can miss every balanced pair.** The
  set-theoretic construction of
  [partner-target-barrier.md](partner-target-barrier.md) shows that a local
  success set of density `γ` can be chosen so that every pair in a large graph
  — in particular every balanced pair — misses it for `T` probes, for
  `T ≪ p^d`. A fast path certified only by a density count is therefore not a
  uniform worst-case guarantee.
- **NFS is distribution-blind.** Since the general ledger depends only on
  `log N`, there is no "average balanced semiprime" that is cheaper for NFS
  than the worst one. Any improvement must come from a genuinely different
  first split or relation source, not from the factor distribution.

Thus the answer to the second question is: **yes for the worst-case bound
(preserved), no for the worst-case constant (not lowered).** A distributional
fast path is a safe add-on, not a route to a general sub-`1.90` bound.

### 8.3 When a fast path *can* lower the average

By §7, a distributional fast path lowers the input average only if:

- it runs at `L[1/3,c_f]` with `c_f < 1.90` (not `L[1/2]`), and
- its failure set has measure `δ` with `log(1/δ) > (1.923 - c_f)H`, or
  `δ = N^{-c}`.

The special-form and many-factor/tiny-factor classes satisfy the first
condition on their whole class; the balanced and fixed-`α` classes do not. A
general algorithm that runs a `c = 0` fast path and falls back will therefore
have a **distribution-dependent** average: `0` on a law concentrated on the
fast class, `1.923`/`1.9019` on a law concentrated on the hard class. The
worst case over all laws is still `1.923`/`1.9019`.

---

## 9. Summary table

Heuristic constants unless marked. "Proved" means a theorem (possibly
RH/GRH-conditional as noted), not an NFS heuristic. `—` means no finite
`L[1/3,c]` bound from the stated route; the general NFS bound still applies.

| Class / sub-class | Worst-case `c` | Average `c` | Mechanism | Below `1.90`? |
|---|---:|---:|---|---|
| General `N` | `1.922999` / `1.901884` | same | GNFS / MNFS | no |
| General `N`, proved | `L[1/2,1]` | `L[1/2,1]` | Lenstra–Pomerance | no |
| `C_bal` | `1.922999` / `1.901884` | `1.922999` / `1.901884` (heur.); `L[1/2,O(1)]` proved (RH) | NFS; ECM only `L[1/2,1]` | no |
| `C_bal`, `|p-q| ≤ N^(1/4)` | `0` (poly) | `0` on sub-class | Fermat | yes (sub-class) |
| `C_bal`, Blum `p,q ≡ 3 (4)` | `1.901884` | same | MNFS + LV extraction (cond.) | no |
| `C_small(α)`, fixed `α` | `1.922999` / `1.901884` | same for laws with mass near `N^α` | NFS beats ECM `L[1/2,√(2α)]` | no |
| `C_tiny(β ≤ 2/3)`, semiprime | `0` (heur. ECM; `exp(o(H))` KeyBreak/GRH) | `0` | ECM / small-prime pass | yes |
| `C_small(α)`, factor supplied | `1.923(1-α)^(1/3)` | same | peel + NFS on cofactor | yes for `α > 0.035` (GNFS) / `0.003` (MNFS) |
| `C_many(k)`, arbitrary sizes | `1.922999` / `1.901884` | same | NFS; hard cofactor after peeling | no |
| `C_many^sm(g)`, `k = g(L/log L)^(1/3)` | `min(1.923, 2/√(3g))` | same | ECM peeling | yes for `g > 0.37`; `→0` as `g→∞` |
| `C_many^sm`, `k = Ω(H)` | `0` (`exp(o(H))`, GRH/KeyBreak) | `0` | bounded small-prime pass + peeling | yes |
| `C_sf`, SNFS `N=f(m)` | `1.526286` | `1.526286` | `A=0` in the ledger | yes |
| `C_sf`, `N=p^2 q` + coarse split | `1.211414` | `1.211414` | index NFS special row | yes |
| `C_sf`, `N=p^2 q` no coarse split | `1.922999` | `1.922999` | index NFS general row | no |
| `C_sf`, perfect power | `0` | `0` | root extraction + recurse | yes |
| Amortized factory (not a distribution) | `1.6386` after `2.0069` precomp. | — | Coppersmith factory | yes, but not per-input |
| Batch (not per-input) | `1.8839` per integer for `L[0.0213]` | — | Fan batch NFS | yes, but batch |
| Area–time batch | `1.704` AT/key | — | Batch NFS | different metric |

The `1.8839` and `1.704` rows are included only to mark the boundary: they are
**not** single-input `L[1/3,c]` constants and do not describe a distribution of
one input. See [sub-190-survey.md](sub-190-survey.md) §3 for their accounting.

---

## 10. Verdict

1. **No broad natural distribution with unrestricted factor sizes goes below
   `1.90`.** Balanced semiprimes, fixed-`α` small factor, and arbitrary
   `k`-factor integers all have class worst case `1.922999` (GNFS) or
   `1.901884` (MNFS, heuristic). Their proved bounds are only `L[1/2]`. ECM
   helps at finite sizes and for tiny factors, but for fixed `α` it is
   `L[1/2,√(2α)]`, which is asymptotically worse than `L[1/3]`.

2. **Sub-`1.90` constants exist only on genuinely restricted classes:**
   - special form: SNFS `1.526286`, `p^2 q` with coarse split `1.211414`,
     perfect powers `0`, Carmichael under ERH `0`;
   - tiny factor `p ≤ exp((log N)^(2/3))`: ECM/KeyBreak `0` (with the
     cofactor caveat);
   - smooth many factors `k = g (log N/log log N)^(1/3)`:
     `min(1.923, 2/√(3g))`, below `1.90` for `g > 0.37` and tending to `0`
     as `g → ∞`; in particular `k = Ω(H)` gives `exp(o(H))` via KeyBreak.
     Arbitrary `k`-factor inputs keep `1.923` because of the hard cofactor;
   - supplied-factor peeling: `1.923(1-α)^(1/3)`, below `1.90` for
     `α > 0.035` (GNFS) or `0.003` (MNFS), but not combinable with a cheap
     first split at fixed `α`;
   - amortized/batch: `1.6386`, `1.8839`, `1.704` (different models).

3. **Averaging is not density.** A fast path on a positive-density,
   density-one, or `1/poly(b)`-density subset does not change the `L[1/3]`
   average constant; the exceptional set must be `exp(-Ω(H))` or `N^{-c}`.
   A fast path that is only `L[1/2]` does not help the `L[1/3]` scale at all.
   This is why the rigorous `L[1/2]` balanced-semiprime results and the
   `L[1/3,O(1)]` Cogentic/KeyBreak results (constants `2.8–105`) do not give
   sub-`1.90` constants.

4. **A general algorithm can use a fast path safely but not to lower the
   general bound.** Cap the fast path and fall back to NFS; the worst case is
   the maximum, hence `1.923`/`1.9019`. To lower the general worst case one
   needs a fast path on *all* inputs at `c < 1.90`, or a worst-case-to-average
   reduction preserving a factor; neither is known. The special-form,
   tiny-factor, and many-factor promises are not preserved by random
   self-reduction, and density-based local supplies can be made to miss every
   balanced pair ([partner-target-barrier.md](partner-target-barrier.md)).

5. **The honest comparison to `1.923`/`1.9019` is therefore:**
   - worst-case general: `1.9019` (heuristic MNFS), `1.923` (GNFS),
     `L[1/2,1]` proved;
   - balanced semiprimes: same;
   - fixed small factor: same;
   - fixed many factors: same;
   - special form: `1.526`, `1.211`, or `0`, depending on the supplied
     structure;
   - thin tiny-factor/many-factor classes: `0`;
   - amortized/batch: `1.639–1.884`, not per-input.

---

## 11. Caveats

- `1.922999`, `1.901884`, and `1.526286` are heuristic NFS constants; the
  first two are not proved general factoring bounds, and the third is
  special-form only. Lee–Venkatesan prove the square-congruence phase at the
  first two constants, with factor extraction conditional (Conjecture 7.1 for
  semiprimes `p,q ≡ 3 mod 4`).
- ECM's `L_p[1/2,√2]` is a heuristic expected-time bound. The KeyBreak
  `exp(o(H))` small-prime pass is a manuscript-level/GRH statement depending on
  its H.3 useful-prime inputs; it is not an independent theorem here.
- The `p^2 q` coarse-split `1.211` row is a special/conditional row of a 2026
  index-NFS preprint; the same paper's general squarefree constructive constant
  is `2.201`, and its existence floor is `1.923`.
- The Zhu–Lv–Liu `1.526` framework lower bound is a theorem about the standard
  NFS/tower framework, not about all factoring algorithms, and the constant
  part is claimed rather than independently verified in the available appendix.
- "Average" in this note always means an arithmetic mean over a stated law on
  inputs. It is not the per-input expected time over private coins (Cogentic,
  Lenstra–Pomerance), and it is not a density-one statement. The distinctions
  are collected in §1 and used in §7.
- No new algorithm or lower bound is claimed. The sub-`1.90` entries are
  inherited from the cited methods and are sub-`1.90` only in their stated
  classes/models.

## References

Repo notes:

- [faster-factoring-landscape.md](faster-factoring-landscape.md)
- [sub-190-survey.md](sub-190-survey.md), [sub-190-search.md](sub-190-search.md)
- [coppersmith-mnfs-constant.md](coppersmith-mnfs-constant.md)
- [legendre-average-factoring.md](legendre-average-factoring.md),
  [mean-time-elliptic-factoring.md](mean-time-elliptic-factoring.md),
  [zero-density-hasse-intervals.md](zero-density-hasse-intervals.md),
  [many-prime-hasse-intervals.md](many-prime-hasse-intervals.md)
- [smooth-predecessor-products.md](smooth-predecessor-products.md)
- [keybreak-private-shape-work.md](keybreak-private-shape-work.md)
- [partner-target-barrier.md](partner-target-barrier.md)
- [cogentic-factoring-papers.md](cogentic-factoring-papers.md),
  [known-results.md](known-results.md)

External:

- D. Coppersmith, *Modifications to the Number Field Sieve*, J. Cryptology
  **6** (1993), 169–180.
- J. Lee, R. Venkatesan, *Rigorous analysis of a randomised number field
  sieve*, J. Number Theory **187** (2018), 92–159.
- H. W. Lenstra Jr., C. Pomerance, *A Rigorous Time Bound for Factoring
  Integers*, J. Amer. Math. Soc. **5** (1992), 483–516.
- A. K. Lenstra, H. W. Lenstra Jr., M. S. Manasse, J. M. Pollard, *The Number
  Field Sieve*, 1993.
- Y. Zhu, C. Lv, J. Liu, *On the complexity formulae of the number field sieve
  and its variants*, Des. Codes Cryptogr. **94** (2026), 51.
- O. Robinson, *An Index-Based Number Field Sieve for Integer Factorization*,
  ePrint 2026/3085.
- D. J. Bernstein, T. Lange, *Batch NFS*, SAC 2014.
- K. Dvijotham et al., *Fan Factories: Multiple Number Fields in
  Factorization Factories and Batch NFS*, Google DeepMind working paper,
  5 Nov 2026.

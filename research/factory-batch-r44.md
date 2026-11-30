# The r44/KeyBreak line in a factorization factory: amortized per-integer cost

**Status.** Cost-model analysis of a batch/amortized setting. It is **not** a
per-input upper bound, **not** a per-input lower bound, and **not** a
Theorem-1-style statement. The r44 per-input coefficient remains the
conditional `19431417/10^7 = 1.9431417` of the paper-t3 ledger; everything
below is a leading-order exponent for a non-uniform algorithm that spends a
precomputation before it sees any target and then processes many targets of the
same bit length.

## Verdict

Reusing the r44/KeyBreak **rational side** in a Coppersmith-style factory does
**not** lower Coppersmith's per-target figure `1.638586…`.

* The most favorable admissible sharing (the terminal rational entry is also
  supplied by the shared table, and only the algebraic share of the auxiliary
  box remains per target) gives the model-relative lower bound
  `t_r44 ≥ 2(7/12)^{1/3} = 1.671099…`.
* The frozen r44 schedule with its certified stops and timers gives
  `t_r44 = 1.759470…` at the retuned base `b = 0.666909…`; the harvest and
  residual rows, not the box, bind there.
* If the auxiliary ideal bank is charged per target (which is the physically
  correct reading: the bank lives in the target's algebraic field), the
  per-target floor is the terminal barrier itself,
  `t_r44 ≥ (64/9)^{1/3} = 1.922999…`.

All three are above `1.638586…`. The r44 ECM private screen, auxiliary ideal
banks and residual timers are per-target descent devices; the factory shares
the rational side, so those devices do not remove the rows that control the
batch per-target cost. The 1.639 floor belongs to a *different* terminal
accounting (plain algebraic smoothness with the rational side precomputed), not
to the r44 box.

The rest of the note states the exact model, the reused data, its size, the
amortization count, and the scope caveats.

---

## 1. The amortized model

Write

```
H = (log N)^(1/3) (log log N)^(2/3),      L[c] = exp((c + o(1)) H).
```

Fix a bit length `n` and let `K` targets `N_1,…,N_K ∈ [2^{n−1},2^n)` have the
same size. Write `K = L[μ]`, i.e. `μ = log K / H` up to `o(1)`. A factory has

* a **precomputation exponent** `s`: one-time work `L[s]`,
* a **per-target exponent** `t`: work `L[t]` for each target after the
  precomputation.

Then

```
total(K)   = L[s] + K·L[t] = L[max(s, μ + t)],
per-target = L[max(s − μ, t)].
```

So the **amortized coefficient** is

```
C(μ) = max(s − μ, t),        μ = log K / H.
```

The break-even batch size is

```
μ_amort = s − t,        K_amort = L[s − t].
```

For `K < K_amort` the batch is *not* free: one target costs `L[s]`, which is
worse than ignoring the precomputation. This is the standard Coppersmith
factory accounting ([Coppersmith 1993], [Bernstein–Lange, §2.5], [Fan
Factories, §1.2 and §3]).

Two different quantities must not be conflated:

* `t` is the **amortized per-target** coefficient, valid only when the
  precomputation is charged to `L[μ]` targets.
* the **per-input worst case** is a different statement. It is `L[s]` for one
  target from scratch, and the r44 per-input coefficient is `1.9431417` in its
  own conditional model.

No `max(s − μ, t)` statement is a per-input bound. It quantifies over a batch
of same-size targets and averages the precomputation over them.

---

## 2. Coppersmith's baseline in these units

This section fixes the units and checks that the model reproduces Coppersmith's
`(c_pre, c_target) ≈ (2.0069, 1.639)` before it is applied to r44.

### 2.1 Single-polynomial factory

Parameters (all leading-order exponents):

* `δ > 0`: field degree `d = δ D`, `D = (log N / log log N)^{1/3}`.
* `α > 0`: sieve bound `A = L[α]`; the rational side is sieved on
  `[−A,A] × [1,A]` once, at cost `L[2α]`.
* `β > 0`: rational smoothness bound `B_1 = L[β]`.
* `γ = β` for a single algebraic polynomial (Coppersmith's factory); the
  fan case `γ < β` is MNFS and is not used here.

The shared table is

```
D = { (a,b) : |a|,|b| ≤ A,  a − b m is B_1-smooth },
m = floor( (2^{n−1})^{1/d} ),
```

with the factorizations stored. `m` depends only on `n` and `d`, not on the
target, so the same table serves every `N` in the size range with
`gcd(m,N)=1`.

The rational norm has size `L_N[2/3, 1/δ]`; the rational smoothness loss is
`1/(3δβ)`. Hence

```
precomputation cost  s = 2α,
stored table size    φ = 2α − 1/(3δβ).
```

For each target, test the stored pairs for algebraic smoothness. The algebraic
norm of `(a,b)` has size `L_N[2/3, σ]` with

```
σ = 1/δ + δα.
```

With `B_2 = L[β]` (single polynomial), the algebraic smoothness probability is
`L[−σ/(3β)]`. To obtain `L[β]` relations one tests

```
β + σ/(3β)
```

pairs, and the sparse linear algebra is `L[2β]`. Thus

```
t = max( β + σ/(3β),  2β ).
```

The supply constraint is `φ ≥ β + σ/(3β)`, i.e.

```
2α − 1/(3δβ) ≥ β + σ/(3β).          (S)
```

### 2.2 The floor

At the floor the testing term is saturated by linear algebra,
`β + σ/(3β) = 2β`, so `σ = 3β²`. The supply constraint is tight,
`2α = 2β + 1/(3δβ)`. Eliminating `α` and minimizing `1/δ + δβ` over `δ`
gives

```
2√β + 1/(6β) ≤ 3β².
```

The positive root is

```
β* = 0.8192931171…,   δ* = 1/√β* = 1.1047915574…,
α* = β* + 1/(6δ*β*) = 1.0034250433…,
σ* = 3β*² = 2.0137236353… .
```

Therefore

```
t* = 2β* = 1.6385862342…,
s* = 2α* = 2.0068500867…,
μ* = s* − t* = 0.3682638525…,
K* = L[0.3682638525…] targets.
```

This is Coppersmith's `(2.0069, 1.6386)` point. The equality case has
`σ = 3β²`, `2α = 2β + 1/(3δβ)`, and the table size `φ = 2α − 1/(3δβ) = t`.
The last identity is a useful check: **the table stores exactly as many pairs
as one target tests.**

The same model with `α = β` and the joint rational+algebraic loss gives
`(64/9)^{1/3} = 1.922999…` for GNFS and `((92+26√13)/27)^{1/3} = 1.901884…`
for MNFS, so the units are consistent with the landscape table
([`faster-factoring-landscape.md`](faster-factoring-landscape.md),
[`coppersmith-mnfs-constant.md`](coppersmith-mnfs-constant.md)).

### 2.3 Coppersmith in the table

| quantity | value |
|---|---:|
| precomputation `s` | `2.0068500867…` |
| per target `t` | `1.6385862342…` |
| break-even `μ = s − t` | `0.3682638525…` |
| targets to amortize | `L[0.3682638525…]` |
| one target from scratch | `L[2.0068500867…]` (worse than GNFS `1.923`) |

The last row is the reason a factory is useless for one input: the
precomputation alone exceeds the whole per-input GNFS or MNFS cost.

---

## 3. What is actually reusable in r44/KeyBreak

The r44 ledger is a single-base, private-row design with fixed data
`b = .85058`, `κ = k = 1.00508`, `T = t = .73778`, `ξ = 10⁻⁸`,
`cap = 19431417/10^7`, 38 auxiliary ideal levels, a rational entry, and two
residual timers. Its 39 box rows are exactly `cap`; the closest non-box row is
the second residual timer `1.943141616…`
([`r44-box-geometry.md`](r44-box-geometry.md),
[`r44-timer-variants.md`](r44-timer-variants.md),
[`RESULT.md`](/tmp/opencode/t3lean/RESULT.md)).

The reusable object is the **rational table**

```
D_r44 = { (a,b) : |a|,|b| ≤ A,  a − b m is B-smooth },
m = floor( (2^{n−1})^{1/d} ),
```

exactly as in §2.1. It depends on the bit length `n` and the degree, not on
the target. Its size is `L[φ]` with `φ = 2α − 1/(3δβ) = t`.

The following r44 objects are **not** reusable across targets:

* **The 38 auxiliary ideal levels.** They are a *same-field* ideal descent:
  one auxiliary bank of 38 sequential cleanups in the target's algebraic field
  ([`coppersmith-mnfs-constant.md`](coppersmith-mnfs-constant.md) §6). The
  field polynomial `f_N` is built from the base-`m` digits of `N`, so different
  targets have different fields. A single fixed `f` cannot have
  `f(m) ≡ 0 (mod N)` for many unrelated `N`. Hence the bank is per target.
* **The two residual timers.** They price two private coordinates by calling
  the fixed r42/r22/r20 programs
  ([`r44-timer-variants.md`](r44-timer-variants.md) §4). They are per-target
  private work, not rational-side work.
* **The ECM private screen.** It is part of the private/terminal descent
  ([`keybreak-private-elliptic-schedule.md`](keybreak-private-elliptic-schedule.md)).
  It is per target.

So a factory can share the rational *sieve*, but not the algebraic bank, the
timers or the private screen. This is the structural reason the batch
per-target does not fall to `1.639`.

---

## 4. The r44 box and its rational/algebraic split

The r44 auxiliary box is the 2D terminal step. Write `J` for its per-level
excess. The ledger's own identities are
([`r44-box-geometry.md`](r44-box-geometry.md) §1–2,
[`r44-timer-variants.md`](r44-timer-variants.md) §1):

```
pad = b + 2ξ,
row = pad + a + R = pad + J,       a = 3J/4,  R = J/4.
```

The box growth condition is

```
G(b,J) = (9/4) b² J² − J − b − 3ξ > 0.          (★)
```

The loss `J` decomposes into three pieces:
width `κg/3`, algebraic height `(1+2H)/(3κb)`, and rational height
`1/(3κb)`. At the AM–GM point `κg/3 = 2/(3κb)`, so the width is `J/2` and the
two height terms are each `J/4`; the ledger groups the algebraic width and
algebraic height as `a = 3J/4` and the rational height as `R = J/4`.
Equivalently

```
J = J_alg + J_rat,      J_alg = 3J/4,   J_rat = J/4.
```

This is the split used below. `J_rat` is the rational entry; it is the value a
shared rational table can supply. `J_alg` is the algebraic width plus the
algebraic height; it is per target.

### 4.1 Maximal sharing: the model-relative lower bound

Assume the most favorable case: the shared table supplies *all* rational-side
work, including the terminal rational entry `J/4`. Then the per-target terminal
row is `b + 2ξ + 3J/4`, and the per-target linear algebra row is `2b` (the
ledger's `assembly` and `dependence` rows). The per-target coefficient is
therefore at least

```
t(b) = max( b + 3J/4,  2b ),        J = J(b) from (★).
```

At the crossing `b + 3J/4 = 2b`, i.e. `J = 4b/3`. Substituting into (★) with
`ξ = 0`:

```
(9/4) b² (16b²/9) − 4b/3 − b = 4b⁴ − (7/3)b = 0
⇒ b³ = 7/12.
```

Hence

```
b_* = (7/12)^{1/3} = 0.8355496558…,
J_* = 4b_*/3       = 1.1140662078…,
t_* = 2b_*         = 1.6710993117…,
s_* = b_* + J_*    = 7b_*/3 = 1.9496158636…,
μ_* = s_* − t_*    = b_*/3  = 0.2785165519…,
K_* = L[0.2785165519…].
```

This is a **lower bound** within the r44 box model: it keeps only the box row
and the linear-algebra row, drops every other r44 row, and grants all rational
work for free. Any admissible r44 factory has `t ≥ 1.671099…`.

Note that `t_* = 1.671099… > 1.638586…`: even this generously shared r44 box
does not reach Coppersmith's floor. The table size at this point is
`φ = s_* − J_*/4 = 2b_* = t_*`, as in §2.

### 4.2 The frozen r44 schedule

Now keep the certified r44 parameters:

```
κ = 1.00508,  T = .73778,  ξ = 10⁻⁸,  m = 2^18,  v = 2^20,
stops = (198236, 205102, 259158),  first_share = .435337,
timer = (1.94325, 1.94326),  bands = 2^18,
```

and remove the rational terms from the `raw near` row and from the box
(`3J/4` instead of `J`), leaving the harvest and residual rows unchanged.
Scanning `b` with exact rationals through the frozen `ordered_private_rows` and
the `(★)` box floor gives

```
b = 0.6669085742…,
J = 1.4567487948…,
t = 1.7594701903…,        (box and second residual tie)
s = b + J = 2.1236573690…,
μ = s − t = 0.3641871787…,
K = L[0.3641871787…].
```

Here the harvest/residual rows, which are per target and contain no rational
side, bind at `1.759470…`. The box alone is not the obstruction; the private
residual work is.

### 4.3 Conservative reading: the bank is per target

If the terminal rational entry is *not* shareable (because the auxiliary bank
is a same-field descent), the box row stays `b + J`, and the box floor is the
2D terminal barrier

```
min_b max( b + J(b), 2b ) = (64/9)^{1/3} = 1.9229994271…,
```

at `b = J = (64/9)^{1/3}/2 = 0.9614997…`. This is the r44 single-input
terminal floor; it is already above `1.638586…` even before the harvest and
residual rows are added.

---

## 5. Does the r44 device lower 1.639?

No. The quantitative summary is:

| model | precomp `s` | per target `t` | `μ = s − t` | `t − 1.638586` |
|---|---:|---:|---:|---:|
| Coppersmith factory | `2.006850…` | `1.638586…` | `0.368264…` | 0 |
| r44, maximal rational sharing (lower bound) | `1.949616…` | `1.671099…` | `0.278517…` | `+0.032513` |
| r44, frozen schedule | `2.123657…` | `1.759470…` | `0.364187…` | `+0.120884` |
| r44, auxiliary bank per target | — | `≥ 1.922999…` | — | `+0.284413` |

The ECM private screen, auxiliary ideal banks and residual timers are
*per-target* descent devices. In the factory, the rational side is precomputed
once, but the algebraic bank, the private screen and the timers are still
charged for each target. The row that the r44 devices improve (the per-level
excess `J` and the residual timers) is exactly the row that the factory cannot
share. Coppersmith's `1.638586…` comes from a different terminal accounting:
plain algebraic smoothness of the stored pairs, with the rational smoothness
loss paid in the precomputation and the linear algebra dominating at
`t = 2β` with `β = 0.819293…`. The r44 box forces `b + 3J/4 ≥ 2b` at
`b = (7/12)^{1/3} = 0.835550…`, i.e. a per-target of `1.671099…`, which is
already worse than Coppersmith before the r44 private rows are counted.

Equivalently, the r44 design is a *single-field, common-cutoff terminal* whose
own floor is `(64/9)^{1/3}`. A factory removes the rational loss but leaves the
algebraic terminal; the algebraic terminal is still `3J/4 ≥ b` at the
crossing, and that is `1.671099…`. To go below `1.638586…` one needs a
different terminal row (the MNFS fan, or a genuinely cheaper algebraic
smoothness test), not a cheaper rational side.

This is consistent with the earlier findings that the r44 devices are
orthogonal to the MNFS relation-supply trade-off and do not compose with it as
certified ([`coppersmith-mnfs-constant.md`](coppersmith-mnfs-constant.md) §6).
The fan-factory route, which does lower the per-target at fixed budget, is a
different algorithm: it gives each target a fan of `L[τ]` polynomials and uses
the shared rational table across the fan. It is not the r44 auxiliary bank.

---

## 6. Exact model and assumptions

### 6.1 The reused data

For a fixed bit length `n`:

* `d = δD`, `m = floor((2^{n−1})^{1/d})`, `A = L[α]`, `B = L[β]`.
* Stored table `D = {(a,b) : |a|,|b| ≤ A, a − bm is B-smooth}` with the
  complete factorization of each `a − bm`.
* Size `|D| = L[φ]`, `φ = 2α − 1/(3δβ)`. For the r44 schedule this is
  `φ = t` (the number of pairs one target tests). Each pair is
  `O(log N)` bits plus its factorization, so the storage is `L[t + o(1)]`
  bits in the unit-cost RAM model.
* The table is rebuilt for each bit length. All targets in the batch must lie
  in `[2^{n−1}, 2^n)` and satisfy `gcd(m,N)=1`.

The per-target work is the algebraic test of the stored pairs plus the linear
algebra. The r44 terminal devices are charged per target.

### 6.2 Smoothness and relation assumptions

The factory accounting uses the standard NFS heuristics:

* **(H1) Dickman smoothness.** For coprime pairs in the sieve region, the
  rational and algebraic norms are smooth with the probabilities of random
  integers of the same size; the rational and algebraic events are independent
  enough for the product law. The leading losses are the `u log u` terms,
  giving the `1/(3·)` coefficients.
* **(H2) RAM model.** Time is unit-cost random-access; Bernstein's batch
  smoothness test costs `L[o(1)]` per value, so testing `L[x]` values costs
  `L[x]`. Storage is charged only at the `L[·]` exponent, not at a hardware
  area-time price.
* **(H3) Dependencies.** The collected algebraic columns have enough rank for
  a dependency, and each dependency gives a nontrivial factor with probability
  at least `1/2`. The square root and extraction are charged at
  `L[o(1)]`.

The r44 row prices additionally inherit the paper-t3 premises: RH, Dirichlet
GRH, the corrected KeyBreak estimates, the Cureton–Thorner premise and
Younis's theorem, as recorded in
[`coppersmith-mnfs-constant.md`](coppersmith-mnfs-constant.md) §4. The factory
analysis does not remove or strengthen those premises; it only re-arranges the
same rows.

### 6.3 The exact amortized statement

For a batch of `K = L[μ]` targets of one bit length, in the model of §2 and
§4:

```
total work  = L[max(s, μ + t)],
per target  = L[max(s − μ, t)],
break-even  = L[s − t] targets.
```

For Coppersmith: `s = 2.006850…`, `t = 1.638586…`, break-even
`L[0.368264…]`. For the r44 maximal-sharing model: `s = 1.949616…`,
`t = 1.671099…`, break-even `L[0.278517…]`. For the frozen r44 schedule:
`s = 2.123657…`, `t = 1.759470…`, break-even `L[0.364187…]`.

If `K` is smaller than the break-even, the per-target is `s − μ`, which lies
between `s` and `t`; for `K = 1` (`μ = 0`) it is `s`, the precomputation
itself. In particular one target in the Coppersmith factory costs
`L[2.007]`, worse than per-input GNFS `L[1.923]`; one target in the r44 factory
costs `L[1.950]` or `L[2.124]`, also worse. The factory is only a batch
statement.

---

## 7. What is not claimed

1. **Not a per-input worst case.** `max(s − μ, t)` is an average over `L[μ]`
   same-size targets. It is not a bound on any single input. The per-input
   r44 coefficient remains `1.9431417` (conditional, in the r44 model), and
   the per-input Coppersmith-coefficient factory cost is `s = 2.0069`, not
   `1.639`.
2. **Not Theorem-1-style.** The paper's Theorem 1.1 is a per-input expected
   `L[1/3,c]` statement; a batch statement quantifies over a set of targets
   and charges the precomputation to the batch. It cannot be written as
   "for every `N`, time `L[1/3,1.639]`". The `o(1)` terms and the concrete
   sizes are not determined by the exponent comparison.
3. **Not a lower bound for factoring.** The `1.638586…` and `1.671099…`
   figures are optima of a cost model. They are not lower bounds on factoring,
   and the `1.923` terminal barrier is itself model-relative.
4. **Not the fan factory.** The MNFS fan gives a different per-target curve
   below `1.923` at a budget of one GNFS run (`1.7929` in the Fan Factories
   model). The r44 auxiliary bank is not that fan; it is 38 cleanups in one
   field. Composing the r44 timers with an MNFS fan would need a fresh ledger
   and is not certified.
5. **Not a hardware cost.** `1.639` is a unit-cost RAM exponent. Bernstein and
   Lange's batch NFS gives an area-time exponent `1.704…` per key and avoids
   the stored table; the table here is `L[t]` pairs and is expensive in any
   realistic memory model.

---

## 8. Reproduction

The Coppersmith point solves

```python
import math
from scipy.optimize import brentq
f  = lambda x: 2*math.sqrt(x) + 1/(6*x) - 3*x*x
b  = brentq(f, 0.5, 1.0)          # 0.8192931171...
d  = 1/math.sqrt(b)               # 1.1047915574...
a  = b + 1/(6*d*b)                # 1.0034250433...
s, t = 2*a, 2*b                   # 2.0068500867..., 1.6385862342...
```

The r44 lower-bound point is closed-form:

```python
b  = (7/12)**(1/3)                # 0.8355496558...
J  = 4*b/3                        # 1.1140662078...
s  = b + J                        # 1.9496158636...
t  = 2*b                          # 1.6710993117...
mu = s - t                        # 0.2785165519...
assert abs((9/4)*b*b*J*J - J - b) < 1e-12   # (star), xi = 0
```

The frozen-schedule figure follows from importing the frozen ledger without
running `__main__`, removing the rational terms from the `raw near` row and
replacing the box row `b+J` by `b+3J/4`, then scanning `b` with
`ordered_private_rows` and the positive root of `(★)`. At
`b = 0.6669085742…` the box and second residual tie at `1.7594701903…`;
`s = b + J = 2.1236573690…`.

All r44 arithmetic is exact `Fraction`; the decimals above are displays.

---

## 9. References

* D. Coppersmith, *Modifications to the number field sieve*, J. Cryptology
  **6** (1993), 169–180. DOI 10.1007/BF00198464. Factory:
  `c_pre ≈ 2.0069`, `c_target ≈ 1.6386`.
* D. J. Bernstein and T. Lange, *Batch NFS*, 2014,
  <https://cr.yp.to/factorization/batchnfs-20141109.pdf>. §2.5 describes
  Coppersmith's table and the `1.639` target, and the area-time `1.704`
  batch result.
* *Fan Factories: Multiple Number Fields in Factorization Factories and Batch
  NFS*, Google DeepMind working paper, 5 November 2026. §1.2 and §3 give the
  `c_pre`/`c_target` trade-off, the `F_1(c)` single-polynomial curve, the
  `c_tr ≈ 1.9496` transition, and the `1.7929` fan point at a one-GNFS
  budget.
* [`research/faster-factoring-landscape.md`](faster-factoring-landscape.md):
  the landscape table and the instruction to keep the batch setting separate.
* [`research/coppersmith-mnfs-constant.md`](coppersmith-mnfs-constant.md):
  `L[1/3,c]` units, the `(b,κ,g)` accounting, and the r44 row inventory.
* [`research/r44-box-geometry.md`](r44-box-geometry.md),
  [`research/r44-timer-variants.md`](r44-timer-variants.md): the r44 box
  identities `a = 3J/4`, `R = J/4`, the growth inequality `(★)`, and the
  residual rows.
* [`research/keybreak-shared-terminal-prebuild.md`](keybreak-shared-terminal-prebuild.md):
  the shared terminal table inside one input, and the `MNFS` coefficient from
  the same supply inequality.
* [`research/cogentic-mnfs-sign-map.md`](cogentic-mnfs-sign-map.md): the
  `max(s − μ, t)` amortized model.
* The frozen r44 ledger and ledger certificate:
  `/tmp/opencode/t3lean/ledger-r44.py`,
  `/tmp/opencode/t3lean/Round44.lean`, `/tmp/opencode/t3lean/RESULT.md`.

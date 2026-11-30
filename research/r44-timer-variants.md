# r44 timer/rebate variants: can the auxiliary cap and second timer drop below 1.9431417?

**Verdict.** Yes, but only slightly, and not as a *model change*. Retuning the shared
base `b` and the two ordered stops inside r44's existing two-timer / shared-base cost
model lowers **both** rows:

| quantity | r44 witness | best variant |
|---|---:|---:|
| auxiliary cap `C` (39 boxes at `C`) | `19431417/10^7 = 1.9431417` | `194314031/10^8 = 1.94314031` |
| second residual timer (`timerTwo`) | `1.9431416161083763` | `1.9431402708431065` |
| first residual timer (`timerOne`) | `1.9431415386942787` | `1.9431398984847723` |
| binding non-box row | none (boxes tie) | first lower harvest `1.9431403053148903` |

The gain is exactly `1.9431417 − 1.94314031 = 1.39·10⁻⁶`. It is **not** a below-exclusion
result: the audited r44 model exclusion `1.9431365` still stands, and the variant sits
`3.81·10⁻⁶` above it. The accounting floor `(64/9)^{1/3} = 1.922999427` is a further
`2.014·10⁻²` below and is not approached here.

No genuine timer/rebate *model* variant (three timers, cheaper restart debit, balanced
terminal device) improves on this. Within r44's two-timer class the exclusion
`1.9431365` is the hard barrier; within the r44 lane the binding inequality is the
crossing of the **old-field raw-near row** with the **first lower harvest row**
`(116)`, not the auxiliary boxes or the second timer.

All numbers below are exact `Fraction`s (decimals are conversions for readability).
The winning witness was run through the
frozen `one_bank_witness` (all of its assertions, including every box area, period,
width, density and H.18 guard) with no guard relaxed and no loss zeroed.

---

## 1. Exact anatomy of r44

Parameters: `b = .85058`, `κ = 1.00508`, `T = .73778`, `ξ = 10⁻⁸`, `m = 2^18`,
`v = 2^20`, `q0 = .71437`, `grid = 10¹²`, stops `(A, B0, D0) = (198236, 205102, 259158)`,
`first_share = .435337`, `timer = 1.94326`, `inner = 1.94325`.

The cap is an identity, not an independent quantity. With `J = C − b − 2ξ`, every
ideal box and the rational entry are priced at

```
row = b + 2ξ + a + R = b + 2ξ + J = C ,      a = 3J/4,  R = J/4,
```

so the 38 ideal boxes plus the entry are exactly at `C`. The non-box rows are:

| row | exact value | float | `C − row` |
|---|---:|---:|---:|
| first lower harvest | `5358824908873035543894244278926716123/2757820865121898470781747200000000000` | 1.9431374157204986 | 4.2842795·10⁻⁶ |
| raw near | `32785307397958002629177/16872324595712000000000` | 1.9431411013921693 | 5.9860783·10⁻⁷ |
| first residual | `5358836279296152632120313828812926171/2757820865121898470781747200000000000` | 1.9431415386942787 | 1.6130572·10⁻⁷ |
| second residual | `893139415465061059536399992763884381/459636810853649745130291200000000000` | 1.9431416161083763 | 8.3891624·10⁻⁸ |

So r44 is a *tie at the cap* among the 39 auxiliary boxes; the second timer is the
runner-up by `8.39·10⁻⁸`. Lowering `C` requires every non-box row to drop below the new
`C`. But the boxes are at `C` by construction, so the only real box constraint is the
first-box growth inequality derived next.

## 2. What the auxiliary boxes actually constrain

Write `g1 = g_J(1) = (9/8) b J²` for the first width. The descent starts at `y = 1`
and takes

```
parent = min( g1 − ξ , 2 g1 − (J + 3ξ)/b ) ,
```

and needs `parent > 1`. The second term is the one that binds at `y = 1` (the first term
is `≈1.142`). Hence the exact box-feasibility condition is

```
G(b, J) := 2 g1 − (J + 3ξ)/b > 1
        ⇔ (9/4) b² J² − J − b − 3ξ > 0 .                     (★)
```

For fixed `b` this gives a floor `J > J(b)` and the box-induced cap floor `b + J(b)`.
**Minimising `b + J(b)` over `b` gives exactly the terminal floor.** Put `s = b + J`
and `u = bJ`; (★) at equality is `(9/4)u² = s`, and real `b, J` with sum `s` and
product `u` need `s² ≥ 4u = (8/3)√s`, i.e. `s ≥ (64/9)^{1/3}`. Equality is at
`b = J = (64/9)^{1/3}/2 ≈ .96150`:

```
min_b ( b + J(b) ) = (64/9)^{1/3} + O(ξ) = 1.922999457…  at ξ = 10⁻⁸,
```

with the exact limit `(64/9)^{1/3} = 1.922999427076544…` when `ξ → 0`.

At the r44 base `b = .85058` the box floor is only `aux(.85058) = 1.943141164648`, i.e.
`5.4·10⁻⁷` below the r44 cap and `6.3·10⁻⁸` *above* the r44 raw-near row. So at r44's
base the boxes are already the binding cap; the second timer is below the cap but above
the box floor.

The box floor is not the obstruction to a larger gain: it can be pushed down to `1.923`
by raising `b`. What stops that is that the *other* rows rise with `b` (Slope `+1` for
every row containing `b + ξ`), while the old-field raw-near row falls with `b`.

## 3. Variant (ii): retuned shared base and ordered stops — the best variant

Keep the entire r44 program, the rectangle shares, the r43/r42 calls, the same
`κ, T, ξ, m, v, q0, grid, timer`. Change only

```
b          = 106322781/125000000 = .850582248
stops      = (198240, 205106, 259158)
first_share= 2176811/5000000     = .4353622
```

The first clipped parent is level `40`, not `38`; the first rounded parent is
`first = 250000026289/250000000000`. The extra two levels are a fixed integer
(`40` instead of `38`) before `N` is read, so they only change the polynomial
moment exponent of `(29)` and contribute `L[o(1)]`; they do not change the
coefficient. One calls

```
one_bank_witness(b, 1.00508, .73778, 1e-8, C, .707107, 2^18, 2^20,
                 .71437, 10^12, 40, first, local_root_budget=True,
                 ordered_stops=(198240,205106,259158),
                 first_share=2176811/5000000,
                 residual_timer=(7773/4000, 1.94326))
```

with `C = 194314031/10^8`. It passes every assertion. Its rows are:

| row | exact value | float | `C − row` |
|---|---:|---:|---:|
| first lower harvest | `1071766575571348119024460361529365219/551564173024379694156349440000000000` | 1.9431403053148903 | 4.685·10⁻⁹ |
| raw near | `102454380810153814492436941/52726187885043712000000000` | 1.9431403050326720 | 4.967·10⁻⁹ |
| second residual | `1786277594263245307829279096902791469/919273621707299490260582400000000000` | 1.9431402708431065 | 3.916·10⁻⁸ |
| first residual | `5358831755892152846737153965671669359/2757820865121898470781747200000000000` | 1.9431398984847723 | 4.115·10⁻⁷ |
| recognition near | `32679697826423069354094497102758763/16817984782399067299209216000000000` | 1.9431399331877233 | 3.768·10⁻⁷ |
| second lower harvest | `1786276403117058423311150300114989357/919273621707299490260582400000000000` | 1.9431389750959440 | 1.335·10⁻⁶ |
| shape draws | `5358821901249080552066055752673484399/2757820865121898470781747200000000000` | 1.9431363251406162 | 3.985·10⁻⁶ |

The 40 ideal boxes and the rational entry are all exactly `C`. The box growth margin is

```
G(b, C−b−2ξ) − 1 = 1.0516·10⁻⁷ > 0,
```

so the boxes are *not* the binding row here: `aux(.850582248) = 1.94314027502`, which is
`3.0·10⁻⁸` below `C`. The second timer is `3.92·10⁻⁸` below `C`.

**Why this is the end of this lane.** The first lower harvest is

```
h1(b) = b + ξ + P + e ,   P = (A + D0 − B0)e + r1 + r2 ,
```

which is affine in `b` with slope `+1`. The old-field raw-near row

```
R(b) = b + 2ξ + κg/3 + R_o(1 + 2H + 1/v),
g = (b + R_o(1 + 2H + 1/v) + 3ξ)/(2b − κ/3),  R_o = 1/(3κb),
```

is decreasing in `b` (about `−0.353` per unit `b` here). At `b = .850582248`,

```
h1 = 1.9431403053148903,   R = 1.9431403050326720,
```

a difference of `2.8·10⁻¹⁰`. The minimum of `max(h1(b), R(b), aux(b))` is therefore
attained at this crossing, at `≈ 1.943140305`. The clean rational
`C = 194314031/10^8 = 1.94314031` is a valid rounded-up witness of that infimum
(margin at the binding row `4.7·10⁻⁹`). The local infimum of this stop triple is
bracketed by `[1.9431403050327, 1.9431403053149]`.

So the surviving r44 lane floor is `1.94314031`, set by `h1` and `R`, with the boxes
`3·10⁻⁸` below and the second timer `3.9·10⁻⁸` below.

## 4. Variant (i): three timers / shared-base-with-rebate

**Shared base with rebate is already the r44 model.** There is one base `b`; the
charge `x = j − (pending rebate)` and the update `x ↦ x + r` are exactly the
pending-factorial/rebate bookkeeping of `(116)`–`(118)` (the code's `total`, `rebate`,
`first/second lower harvest`, `first/second residual`). Nothing is gained by
"sharing" a base that is already shared.

**A third timer is not available in the r44/r42 program.** Equations `(116)` and `(119)`
have exactly **two** residual rows — one per private coordinate (numerator and
denominator). `r42` finishes each coordinate with one capped timed call of the fixed
`r22` program; `r44` calls `r42` twice. There is no third residual share: the two
shares sum to one. The audited lower-bound class `(120)`–`(122)` correspondingly says
"Each coordinate finishes with one timed call … The last call finishes the last
coordinate." A third timer would have to split one coordinate's remaining share, which
is a different program, not r44, and is outside that class.

If one nevertheless prices the naive `k`-list extension (split coordinate 2's residual
into a second timed call), the row that binds in the real model, `h1 = b + ξ + P + e`,
is **partition-independent**: `P` depends only on the occupied index set and on
`r1 + r2`, not on how many timers the residual mass is spread over. Extra timers can
only lower the already-slack residual rows. A rough `k = 3` extension of the same cost
functional appears to reach `≈1.9413`, but it does so precisely by dropping the
one-timed-call-per-coordinate constraint, i.e. by ignoring a guard. It is therefore
rejected and not reported as a witness.

Conclusion: no admissible three-timer variant; the two-timer class is closed, and its
exclusion `1.9431365` covers arbitrary group sizes, orderings and share divisions.

## 5. Variant (iii): a different restart debit

At every ideal box the debit is its parent; at the rational entry it is `2v` (r44 text,
and `(116)`/the box ledger). The recurrence is

```
parent = min(g − ξ, 2g − (J + 3ξ)/b),   area surplus = (2g − debit)b − J − 2ξ ≥ ξ.
```

The debit is *forced* to be the next parent: that is what makes the area
`(2g − debit)b` telescope into the same `J` at the next level. Making `debit` smaller
than the parent leaves `(parent − debit)b` of area uncharged, which is a zeroed loss
and is rejected. At the first box the strongest possible reuse is `debit = y = 1`, and
then the area condition is

```
(2g1 − 1)b − J − 2ξ ≥ ξ  ⇔  (2g1 − 1)b ≥ J + 3ξ  ⇔  (★),
```

the same growth inequality as before. So a cheaper restart debit cannot lower the
first-box floor; it only turns the same inequality into the area test. No gain.

## 6. Variant (iv): the balanced terminal multiplicity/timer device

The balanced 4096-stage terminal family has valid infimum `1.9839824118…`
(`research/keybreak-single-root-width-one-limit.md`), and its low-raw charge at the r44
point is `≥ 2.03756` (`research/paper-t3-hybrid-check.md`). Replacing the r44 second
timer by that terminal device therefore *raises* the maximum to at least
`1.98398`; a row swap cannot help because the r44 cap is a maximum and every r44 row is
already `≤ 1.9431417`. The balanced "multiplicity" transport is a way to try to lower
the per-level excess `J`; the hybrid check prices its per-level transport above r44's
`J = 1.09256` once the terminal equality is enforced. So variant (iv) gives no gain.
(Citation: `research/paper-t3-hybrid-check.md`, sections "Why a row swap cannot help"
and "The pricing experiment".)

## 7. The obstruction

Two separate statements:

1. **Hard model barrier (all two-timer/shared-base schedules).** The audited exclusion
   (`supplement-r44.tex`, §"How much size two residual timers can certify", eqs.
   `(120)`–`(122)`) proves that *every* schedule in the class with budget `c` must
   satisfy the necessary condition

   ```
   1 ≤ G(x_*) + (3/4)y_*³ + (y_*/a)³ ,
   ```

   and that this fails for every base `b ∈ [0, c]` at `c = 3886273/2000000 = 1.9431365`.
   Hence no timer/rebate rearrangement inside the class can produce a coefficient
   below `1.9431365`. Our witness `1.94314031` is above it by `3.81·10⁻⁶`; it does not
   contradict the exclusion.

2. **Lane barrier (the r44 `κ, T` lane).** Within r44's fixed `κ = 1.00508`,
   `T = .73778`, `m = 2^18`, `v = 2^20`, the best schedule found is set by

   ```
   1.9431403050327  ≤  min_b max( h1(b), R(b), aux(b) )  ≤  1.9431403053149 ,
   ```

   attained at `b = .850582248`, where `h1` (slope `+1`) crosses `R` (slope `−0.353`).
   The auxiliary box growth `(★)` is `3.0·10⁻⁸` below this crossing and the second
   residual is `3.9·10⁻⁸` below it; neither binds. To go lower in this lane one would
   have to lower the per-level excess `K = h1 − b = 1.0925580573` by about
   `5·10⁻⁶` (or change `T`/`κ`, a different lane), and the class exclusion still caps
   any such attempt at `1.9431365`.

The terminal floor `1.923` is not reachable here for a separate reason: for
`b > .85058` the boxes and `R` keep falling, but every residual row contains
`b + ξ + O(1)` and rises with slope `+1`; at `b = .9615` (where the box floor is
`1.923`) the residual rows are already `≈ 2.05`. The balance is the
`h1 = R` crossing at `1.943140305`.

## 8. Reproduction

The winning witness is the call in §3, executed against the frozen
`/tmp/opencode/t3lean/ledger-r44.py` (`one_bank_witness`). It prints 41 boxes, all
equal to `C`, and accepts every assertion of `chain_witness`, `lane_bounds`,
`ordered_private_rows` and `one_bank_witness`. The exact rational inputs are:

```
b           = 106322781/125000000
κ           = 25127/25000
T           = 36889/50000
ξ           = 1/100000000
m           = 2^18
v           = 2^20
q0          = 71437/100000
grid        = 10^12
stops       = (198240, 205106, 259158)
first_share = 2176811/5000000
timer       = 97163/50000     (inner = 7773/4000)
first       = 250000026289/250000000000
levels      = 40
C           = 194314031/100000000
```

Result: `C = 1.94314031`, `timerTwo = 1.9431402708431065`,
`timerOne = 1.9431398984847723`, binding row `first lower harvest =
1.9431403053148903`. Gain over r44: `139/10^8 = 1.39·10⁻⁶`. Gap to the r44 model
exclusion: `194314031/10^8 − 3886273/2000000 = 381/10^8 = 3.81·10⁻⁶`. Gap to the
terminal floor: `≈2.014·10⁻²`.

No existing file was modified; this report is the only new file.

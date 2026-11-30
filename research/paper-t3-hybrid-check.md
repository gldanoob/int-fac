# Can the paper-t3 r44 ledger and the balanced 4096-stage ledger be merged?

Short answer: **no numerical gain from merging the existing rows.** The
experiment below prices the balanced terminal family at the r44 parameter point
and shows it cannot undercut the r44 binding row. The only realistic
combination is formal: port r44 into the Lean assembly to obtain a
*verified* conditional `1.9431417`, not a smaller number.

## The two binding rows

Balanced 4096-stage witness (research/keybreak-single-root-width-one-limit.md):

| Charge | Value |
|---|---:|
| staged screening | 1.984578735 |
| low raw | 1.984515433 |
| continuum infimum (private and low raw tie) | 1.9839824118… |

Paper-t3 r44:

| Charge | Value |
|---|---:|
| 38 auxiliary ideal searches + rational entry | 1.9431417 |
| second residual timer | 1.943141616108376 |
| r44 model exclusion | 1.9431365 |
| terminal-step barrier | `(64/9)^{1/3} ≈ 1.922999` |

## Why a row swap cannot help

Both coefficients are maxima over rows. A hybrid using one row from each family
has cost

```
max(min(our screen, their screen), min(our terminal, their terminal), …).
```

The r44 headline is the maximum of a complete ledger, so **every** r44 row is
already at most `1.9431417`, including its private screen. Replacing one r44
row by a cheaper balanced row cannot lower the maximum below the next r44 row.
Conversely, the balanced terminal family has global infimum `1.9839824`, so
replacing an r44 terminal row by the balanced one can only increase the
maximum.

## The pricing experiment

The balanced low-raw charge is (research/keybreak-single-root-subtwo-cost.md)

```
lowRaw = b + δ λ_L / 3 + 1/(3δb) + 2s,
λ_L = (β + 2A₊ + 1/(3δ³β) + 4η) / (2β − 1/3),
b = δβ,  A₀ = δ⁻³(1 + χ v₀),  v₀ = α/(2κ).
```

At the r44 point `b = .85058`, `κ = 1.00508`, and the r44 schedule parameters,
minimizing over `δ` (with `u = √(2/(3κδ))`) gives

```
min lowRaw = 2.03756   at δ ≈ 1.4865
```

which is worse than `1.9431417`. Relaxing κ as well (an unconstrained
extrapolation, not a valid model witness because the terminal equality is
dropped) still gives `1.98134` at `b = .85058`. The valid balanced infimum,
with the terminal equality enforced, is `1.9839824`. In every case the
balanced terminal row is above the r44 binding row.

The number of r44 auxiliary levels does not enter the maximum: all 38 levels
tie at the same per-level price `c_b + J`, with `c_b = b + 2ξ` and
`J = cBest − c_b ≈ 1.09256`. Reducing the count of levels changes no row price.
What would help is a device that lowers `J`, the per-level excess, below the
r44 value at the same `b`, or lowers the second timer below `1.943141616…`.

## What is worth combining

1. **Formal retarget (realistic):** port the r44 ledger (38 auxiliary rows,
   rational entry, two timers) into the Lean assembly and reuse the verified
   Dirichlet GRH, `cheb`, class-number/order, L19–L34 and C5 machinery. This
   yields a Lean-verified conditional `1.9431417`, lower than the current
   `1.9839824…` endpoint. It is a new formalization, not a row swap.
2. **Appendix B (release 3.1.0):** its sorted-stream compilation lemma and tape
   layouts are a template for a Lean `MultitapeRefinement` of our
   `pubWork`/`stageCosts` model.
3. **New terminal device (research):** to beat `1.9431417`, lower the auxiliary
   per-level excess `J` or the second timer. The r44 model excludes
   `1.9431365`, leaving only `5.2·10⁻⁶` inside that model; the accounting floor
   is `1.923`. A class-group/order descent would have to price its per-level
   transport below `J = 1.09256` at `b = .85058`; the present balanced descent
   does not (it prices above `1.98` once the terminal equality is enforced).

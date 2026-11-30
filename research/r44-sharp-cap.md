# The exact r44 cap is the second residual timer

The frozen r44 ledger uses the round cap `19431417/10^7 = 1.9431417`. Within
the same frozen model, the cap can be lowered to the second residual timer:

```
S = 893139415465061059536399992763884381
    / 459636810853649745130291200000000000
  = 1.9431416161083763…
```

and the frozen cap is above it by exactly

```
1.9431417 − S = 8.389162366218·10⁻⁸.
```

## Verified witness at `S + 10⁻¹⁴`

Using the frozen `ledger-r44.py` `one_bank_witness` with unchanged parameters
(`b=.85058`, `k=1.00508`, `t=.73778`, `ξ=10⁻⁸`, 38 levels) and

```
cap = S + 10⁻¹⁴ = 1.9431416161083863…,
first = 125000169649/125000000000,
```

all 39 auxiliary rows tie at the new cap, the second residual margin is
`10⁻¹⁴`, the first residual margin is `7.7414·10⁻⁸`, the least area surplus is
`1.00000045·10⁻⁸ > ξ`, and every parent/`g`/`pt`/`j`/`ka` guard passes. The
independent check gives `max rows = cap`, `timer = S`, `cap − timer = 10⁻¹⁴`,
and 39 ties.

## What is and is not improved

- This is a real `8.389·10⁻⁸` improvement in the coefficient of the *same*
  r44 program, because the ledger maximum may be the second residual timer
  rather than the auxiliary rows.
- It is not a route below `1.923`. The box-only floor is
  `1.943141164648…`, which is `4.5146·10⁻⁷` below `S`; so even an ideal box
  geometry stops at the timer, not at the `1.923` wall.
- Replacing all 39 auxiliary rows by a coefficient below `J` (for example via
  a class-group transport) still only reaches `S`, by the same argument. The
  class-group note shows no proved sub-`J` replacement exists; the heuristic
  MITM/birthday variants need a norm-windowed short-product/sumset-expansion
  theorem.
- To lower the headline further one must lower the **second residual timer**
  itself, which is outside the box geometry and outside the ideal-transport
  row.

## Status

The paper's `1.9431417` is therefore a rounded-up display of a model whose
infimum is `S = 1.9431416161083763…`. A feasible certificate exists at
`S + 10⁻¹⁴`. The `1.923` terminal-step barrier is untouched: it is a floor on
the terminal step, and the r44 gap `S − 1.922999… = 0.0201422…` is the cost of
the extra timer/auxiliary structure.

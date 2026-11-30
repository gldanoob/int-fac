# Faster factoring: the known landscape and the next candidates

The `1.923` terminal-step barrier is specific to the **single-field** NFS
terminal step. It is not the best known general-`N` constant. The known
landscape (classical, general `N` unless stated) is:

| Method | Constant in `L_N[1/3,c]` | Scope / status |
|---|---:|---|
| GNFS | `(64/9)^{1/3} ≈ 1.922999` | heuristic, general |
| **MNFS (multiple number field sieve)** | `((92 + 26√13)/27)^{1/3} ≈ 1.9019` | heuristic, general; Coppersmith 1993 |
| Coppersmith factorization factory | precompute `≈ 2.007`, then `≈ 1.639` per further integer | amortized/batch, not per-input worst case |
| SNFS | `(32/9)^{1/3} ≈ 1.526` | special-form `N` only |
| Function field sieve | `(32/9)^{1/3} ≈ 1.526` | finite fields, not integers |
| Lenstra–Pomerance class group | `L[1/2,1]` | proved, general |
| ECM | `L[1/2,√2]` | proved, factors |
| Quadratic sieve | `L[1/2,1]` | proved, general |
| Shor | polynomial | quantum |

The MNFS is a genuine way **through** the `1.923` wall: it pairs the rational
polynomial `x−m` with a fan of many algebraic polynomials having the same root
mod `N`, so a rational-smooth pair can yield a relation in any field of the
fan. The constant drops to `1.9019`. This is heuristic and a different
relation-collection algorithm, not a row tweak.

## What we have not done

- The repo's r44/KeyBreak line is single-field; its `1.9431417` is above both
  `1.923` and `1.9019`.
- The r44 later devices (ECM private screen, auxiliary ideal banks, timed
  residual calls, shared-base timers) are **descent/terminal** improvements,
  orthogonal to MNFS's relation-collection improvement.
- Whether they compose is open. A combined algorithm would need:
  1. an MNFS relation-collection model with the r44 ECM/auxiliary/timer rows;
  2. a single ledger whose maximum is optimized over both parameter sets;
  3. a proof or explicit heuristic for the relation supply in the fan.

## Near-term plan

1. Derive the MNFS trade-off in the same `(b,κ,g)` units used by the r44
   ledger, and identify which row replaces the single-field terminal row.
2. Add the r44 auxiliary/timer/ECM rows to the MNFS model and optimize the
   maximum. Determine whether the combined constant is below `1.9019`,
   between `1.9019` and `1.923`, or whether the devices are incompatible.
3. Survey the remaining faster-algorithm candidates (cubic sieve, FFS
   analogues, factory/batch, deterministic algebraic methods) for any
   general-`N` route below `1.90` or below `L[1/3]`.
4. Keep the batch/factory setting separate: `1.639` per further integer is
   amortized, not a per-input worst-case bound.

## Newer candidates (this investigation)

- **MNFS exact constant:** `((92+26√13)/27)^{1/3} = 1.9018836…`, from a split
  cutoff `r=b`, per-field `a<b`, paid by `e^{ηH}` polynomials. The per-field
  algebraic norm is unchanged; the fan is essential.
- **Higher-dimensional terminal box:** with box dimension `r`, the accounting
  gives `c ≥ (128(1+H)ρm²/(9r))^{1/3}`. Under the paper's norm growth
  (`ρ=1`) and the `g ≥ 1` box guard, `r=2` gives `1.922999` and `r ≥ 3`
  saturates at `6^{1/3} = 1.817121`. The unguarded `r=3` value `1.679895` uses
  a thin box where the point count fails. The load-bearing assumption is that
  the algebraic norm grows with the field degree, not the box dimension; the
  existence of an explicit `r ≥ 3` terminal form is open.
- **r44 retuned two-timer witness:** `1.94314031` (binding first lower
  harvest), still above the r44 model exclusion `1.9431365`.

## Caveat

All constants below `1.923` in the table except the proved `L[1/2]` methods
are heuristic. The only unconditional general bounds remain `L[1/2]`-type
(or the claimed but unverified `L[1/3, O(1)]` manuscripts). "Faster" here means
a smaller heuristic `c`, not an unconditional theorem.

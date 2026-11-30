# r44 auxiliary box geometry: the first-box cost is forced, and the second residual timer is the real cap

Checked 30 November 2026 against the frozen r44 ledger
(`/tmp/opencode/t3lean/ledger-r44.py`, functions `one_bank_witness`,
`chain_witness`, `round_forty_four`) and the exact Lean ledger
(`/tmp/opencode/t3lean/Round44.lean`).  All algebra below is exact rational
arithmetic (`fractions.Fraction`); decimals are only for display.

## Verdict

Changing the auxiliary box geometry cannot lower the r44 headline
`1.9431417` by any meaningful amount.

* The first auxiliary box (child `y = 1`) has a **forced** raw price
  `J_ξ = 1.0925611446483521…`.  The r44 box is already exactly the
  minimizer of the general box price for fixed `J` (the AM–GM equality
  point), so no rectangular, asymmetric, rectangular-lattice, split, or
  shared box can price the first level below `J_ξ`.
* The r44 cap is not set by the box floor.  The largest non-box row is the
  second residual timer
  `S = 893139415465061059536399992763884381 / 459636810853649745130291200000000000
  = 1.9431416161083763…`,
  which is independent of the box geometry.  Since a ledger maximum must be
  attained by a row and the second residual must stay strictly below the
  maximum, the cap can only approach `S` from above.
* The frozen cap `1.9431417` is `8.389162366218×10⁻⁸` above `S`.  That is the
  **entire** available gain.  An explicit exact variant at
  `cap = S + 10⁻¹⁴ = 1.9431416161083863…` passes every guard, with all 39
  auxiliary boxes tying at the new cap and the second residual exactly
  `10⁻¹⁴` below it.
* The first-box floor is `1.9431411646483521…`, which is `4.5146×10⁻⁷`
  *below* `S`.  Thus even a hypothetical box that reached the first-box
  floor would not lower the headline; the second residual would still be the
  maximum.  The obstruction is the second residual timer, not the box.

The exact "new cap" is the infimum `S`; every `S + ε` (`ε > 0`) is feasible,
and the concrete certificate below uses `ε = 10⁻¹⁴`.

| Quantity | Value |
|---|---:|
| frozen r44 cap | 1.9431417 |
| second residual timer `S` | 1.9431416161083763 |
| new cap (infimum) | 1.9431416161083763 |
| explicit certificate `S + 10⁻¹⁴` | 1.9431416161083863 |
| gain over frozen cap | 8.389162366218×10⁻⁸ |
| first-box-only floor `pad + J_ξ` | 1.9431411646483521 |

## 1. The r44 box algebra

Notation copied from `Round44.lean`:

```
pad = b + 2ξ,        b = 42529/50000,   ξ = 1/10^8
j   = cap - b - 2ξ
ka  = 4/(3 b j)                      (degree)
ra  = 1/(3 ka b) = j/4               (rational price)
g(y)= 3((j - ra)y - ra)/ka           (width)
pt(y)= (ka g(y)/3 + ra)/y = j - ra
raw(y)= pad + pt(y) + ra = pad + j = cap
```

The identity `pt = j - ra` is exact and is the reason **every** ideal box
and the rational entry tie at `cap` in the frozen ledger.  The Lean file
proves the same two equalities at the first box:

```
pt01 = 3j/4      ra = j/4      raw01 = pad + pt01 + ra = cap
```

(At r44 `one_bank_witness` calls `chain_witness` with `tiers = 0`; the
`chain_witness` tier loop is empty, and the 38 ideal boxes are the
`one_bank_witness` boxes below.  The `tiers > 0` algebra is the same
`aa + ra/child = joint` identity used in earlier rounds.)

At the first box `y = 1`:

```
g(1) = 3(j - 2ra)/ka = 9 b j²/8
p(1) ≤ 2g(1) - (j + 3ξ)/b = (9/4) b j² - j/b - 3ξ/b
p(1) - 1 = ( 9 b² j² - 4j - 4b - 12ξ ) / (4b).
```

The last display is the exact first-box area inequality.  The ledger's
`commonAux` guard
`6(j - 2ra)/ka - (j + 3ξ)/b > 1 + 1/grid` is precisely `p(1) > 1`
(with the `1/grid` rounding margin).

## 2. The first-box cost is forced

Let a general first box have degree `u > 0`, width `g > 0`, child `y = 1`,
and raw price `C`.  With the ledger's rational cost `ra = 1/(3ub)`,

```
C = u g/3 + 2 ra = u g/3 + 2/(3 u b).
```

AM–GM gives, for every `u > 0`,

```
C ≥ 2 sqrt( (u g/3) · 2/(3 u b) ) = (2/3) sqrt(2g/b).
```

The area guard is `(2g - p)b > C + 3ξ`, so `p ≤ 2g - (C+3ξ)/b`.
Advancing from the first child requires `p > 1`, hence

```
g > ( 1 + (C + 3ξ)/b ) / 2.
```

Combining the two displays:

```
C > (2/3) sqrt( ( 1 + (C+3ξ)/b ) / b ).
```

Squaring and clearing denominators gives the **exact obstruction**

```
Q_ξ(C) := 9 b² C² - 4 C - 4 b - 12 ξ > 0.
```

Its positive root is

```
J_ξ = ( 4 + sqrt(16 + 144 b³ + 432 b² ξ) ) / (18 b²)
    = 1.0925611446483521… .
```

Therefore no first box with the ledger's box cost can be priced below
`J_ξ`.  The inequality is strict (`p > 1` and the area guard is strict), so
`J_ξ` is an infimum, not an attained value.  With `ξ = 0` the same bound is
`J_0 = 1.0925611329160307…`, the root of `9b²C² - 4C - 4b = 0`.

The r44 box is exactly the AM–GM equality point.  At
`j = 13657021/12500000 = 1.09256168`:

```
ka = 2500000000000/1742458338327 = 1.4347545332993983…
g(1) = 71390370354470831601/62500000000000000000 = 1.1422459256715334…
ka g/3 = 2 ra = j/2
pt = 3j/4        ra = j/4
15(1 + g b ka²) = 45
Q_ξ(j) = 2138930289997158929/390625000000000000000000 = 5.475661542…×10⁻⁶
p(1) - 1 = 1.609390516…×10⁻⁶
```

So the current geometry is not merely feasible; it is the exact minimizer
of the general first-box price.  A different recurrence/degree/width pair
either has a smaller advance (and needs more levels) or pays more.

## 3. Rectangular, asymmetric, 2D/3D, split and shared boxes

### Asymmetric 1D boxes are a relabelling

The ledger's bank state is a scalar exponent `y`; a box is an interval.
If an asymmetric box extends by `L ≥ 0` to the left and `R ≥ 0` to the
right, its total width is `L + R = 2g`, its new area is `L + R - p = 2g - p`,
and its cost is `u(L+R)/3 + 2ra`.  Only the sum `L+R` appears in both the
cost and the gain.  Asymmetry cannot improve the ratio; the symmetric box
`L = R = g` is already the optimal representative.  This also rules out a
"two side lengths" box in the same 1D direction: it is the same variable.

### 2D/3D boxes either waste the extra side or need a different ledger

If a box is a genuine lattice box of sides `(u, w₁, …, w_d)` in `d+1`
dimensions, its honest count is the volume `u·w₁···w_d/3` (the r43
`finite_rectangular_decoder` counts lattice points, i.e. area, not a maximum
or a minimum side).  The r44 bank is 1D, so only one width direction can be
used for the advance; every extra width `w_i ≥ 1` multiplies the cost and
adds no gain.  The optimum sets the extra widths to their minimum and
reduces to the 1D box.  A genuinely 2D bank would change the state from a
scalar `y` to a vector and would require a new ledger and new guards; it is
not a variant of the r44 box.  In any case it would only lower the box
price, which is already `4.5146×10⁻⁷` below `S`, so it cannot lower the cap.

### Split / shared boxes

* **Split one level into several boxes.**  The first sub-box still starts at
  child `y = 1`, so its price is still `> J_ξ`.  Splitting cannot avoid the
  first sub-box.
* **Share one box across levels.**  A shared box must cover at least the
  first level's range; its width is at least the first level's width, so its
  price is at least the first level's price.  It replaces several rows by
  one but cannot lower the maximum.
* **More than one box per level.**  The first of them is still at `y = 1`
  and still pays `> J_ξ`.

### Numeric scan of the natural cost functionals

Fixing `y = 1`, `b = 42529/50000`, `ξ = 10⁻⁸`, and imposing
`1 < p < 2`, `p < 2g`, `g < 2`, the following floors were computed with an
exact-rational AM–GM bound where possible and a float grid plus refinement
for the illustration rows:

| Cost functional | Gain used | Minimal `C` | Status |
|---|---|---:|---|
| `u w/3` (current product) | `w` | **1.092561145** | valid; attains `J_ξ` |
| `(u+w)/3` (sum) | `w` | 1.478676881 | valid but worse |
| `max(u,w)/3` | `w` | 1.022271270 | invalid: undercharges the smaller side |
| `min(u,w)/3` | `max(u,w)` | 0.595760378 | invalid: doubly undercharges |
| `u w/3` | `max(u,w)` | 0.583582011 | invalid: width used for gain is not the paid width |
| 2D `u w₁w₂/3` | `max(w₁,w₂)` | ≥ 1.092561145 | extra side wasted |
| 2D bank (vector state) | 2D gain | can be lower | different algorithm, not r44 |

Among the 1D cost functionals, the only rows below `J_ξ` are the `max`,
`min`, and `max`-gain rows, and each of them pays for a side that is not
the side producing the advance.  They are exactly the "fake zero loss"
variants the task excludes: the lattice count is the product `u·w/3`, not
`max(u,w)/3` or `min(u,w)/3`.  The r43 rectangular decoder confirms the
product/area interpretation.  A genuinely 2D bank could also go below
`J_ξ` by a constant factor, but it changes the ledger state to a vector and,
as §4 and §6 show, cannot lower the cap below the non-box row `S` anyway.

## 4. The actual binding row: the second residual timer

The non-box rows are independent of `j` and of the box geometry.  At the
r44 parameters their largest value is the second residual timer

```
S = 893139415465061059536399992763884381
    / 459636810853649745130291200000000000
  = 1.9431416161083763…
```

(printed by the ledger as `1.9431416161083763`).  The hierarchy is:

| Quantity | Value | Meaning |
|---|---:|---|
| `J_0` | 1.0925611329160307 | first box, no `ξ` |
| `J_ξ` | 1.0925611446483521 | first box, with `ξ` |
| `pad + J_ξ` | 1.9431411646483521 | lowest possible box-only cap |
| `j₃₈` | 1.0925614975996911 | current recurrence, 38-level floor |
| `pad + j₃₈` | 1.9431415175996911 | current recurrence with 38 levels |
| `J_S = S - pad` | 1.0925615961083763 | per-level price at cap `S` |
| `S` | 1.9431416161083763 | second residual row; cap floor |
| frozen cap | 1.9431417000000000 | `19431417/10000000` |
| `frozen - S` | 8.389162366218×10⁻⁸ | entire available gain |

Note `J_ξ < j₃₈ < J_S < j_frozen`.  The current 38-level recurrence can
easily reach `J_S`; the first-box floor `J_ξ` is not the binding constraint.

The frozen `1.9431417` is itself a grid artifact.  It is the smallest `j`
whose first-box area-branch limit still floors to the fixed grid point
`first = 100000160939/100000000000`:

```
(9/4) b j² - j/b - 3ξ/b = first
j = 98806680894263103642935185888136316712506982491867195598561
    / 90435792050000000000000000000000000000000000000000000000000
  = 1.0925616799998281…
cap = 1.9431416999998281…  (rounded up to 1.9431417 in the ledger)
```

Thus the frozen cap is `1.824×10⁻⁷` above the box+38-level floor and
`8.389×10⁻⁸` above `S`.  Re-deriving `first` from the area limit (instead
of freezing it) removes the grid slack.

## 5. An exact feasible variant below 1.9431417

The variant below keeps every r44 parameter and the optimal box shape; the
only change is that `first` is re-derived from the area-branch limit and
`j` is lowered to the second-residual boundary.

Parameters:

```
b = 42529/50000        k = 25127/25000       t = 36889/50000
ξ = 1/10^8             scalar = 707107/1000000
ratio = 71437/100000     m = 262144            v = 1048576
grid = 10^12            bands = 2^18
stops = (198236, 205102, 259158)
first_share = 435337/1000000
residual_timer = (7773/4000, 97163/50000)
```

Certificate at `ε = 10⁻¹⁴`:

```
cap = S + 10⁻¹⁴
    = 111642426933133206988063566157666960489
      / 57454601356706218141286400000000000000
    = 1.9431416161083863…
j   = cap - b - 2ξ = 1.0925615961083863…
ka  = 4/(3bj)      = 1.434754643466… (slightly above the frozen ka)
ra  = j/4
g(y)= 3((j-ra)y-ra)/ka
first = 125000169649/125000000000 = 1.000001357192
```

Verification with the frozen `one_bank_witness` (all guards inside it pass):

* `levels = 38`; the construction produces exactly 38 ideal boxes plus the
  rational entry, so `len(boxes) == 39`.
* All **39** boxes tie at `cap` (38 ideal + rational entry).
* `max(rows) == cap`.
* Second residual `= S`, margin `10⁻¹⁴` below `cap`.
* First residual margin `7.741410763961×10⁻⁸`.
* Raw-near margin `5.147162170767×10⁻⁷`.
* Recognition-near margin `8.865621486325×10⁻⁷`.
* Least area surplus `1.0000004516585671×10⁻⁸ > ξ = 10⁻⁸`.
* The first-box grid point is `first = 125000169649/125000000000`; the
  area-branch limit at that `j` is `1.000001357192876…`, which floors to
  `first`.
* The `parent01 < 2·parent00`, `g01 < 2·parent00`, `pt01 + ξ < 36ka/25`,
  `j + ξ < 25ka/12`, `15(1+g b ka²) > 33`, and `15ka³/4 > 1` guards all
  pass; the symbolic tuple guards and the private-row identities are
  unchanged because they do not depend on `j`.

An `ε = 10⁻¹²` certificate behaves the same with `first = 200000271439/200000000000`
and second-residual margin `10⁻¹²`.

The exact new cap is the infimum `S`; the explicit certificate uses
`S + 10⁻¹⁴`.  The gain over `1.9431417` is

```
1.9431417 - S = 38559678357420640771099155619
                / 459636810853649745130291200000000000
              = 8.389162366218357×10⁻⁸.
```

This is exactly the frozen second-residual headroom; no box geometry
contributes to it.

## 6. Why no box variant can go below `S`

Let `M` be the maximum of all ledger rows.  Suppose the second residual
timer must be strictly below `M` (the ledger's `roundMaximum` convention,
and the task's requirement).  The second residual `S` is a row, so
`M > S`.  If every box row were `< M`, then since every non-box row is
`≤ S < M`, no row would equal `M`, contradicting `M = max(rows)`.
Hence at least one box row equals `M`, and the per-level box price at the
certified cap is `M - b - 2ξ`.

* The first box alone costs `> J_ξ`, so `M ≥ pad + J_ξ`.
* The second residual forces `M > S`.
* Since `S = 1.9431416161… > 1.9431411646… = pad + J_ξ`, the second
  residual is the stronger bound: `M > S`.
* Therefore the cap can approach `S` but not reach it.  The per-level price
  can approach `J_S = S - pad = 1.0925615961…` but not go below it while
  keeping the second residual strictly below the maximum.

Reaching the box floor `J_ξ` would require the first box to be priced
`pad + J_ξ < S`; then the second residual would be the maximum (or tie it),
violating the strict-below requirement.  This is the exact obstruction, and
it is independent of the box geometry.  The first-box floor is real but
irrelevant at the r44 parameters: it is `4.5146×10⁻⁷` below `S`.

For completeness, the box floor *is* reachable with a different per-level
degree schedule: use `u(y) = 2(y+1)/(3bjy)` and the maximal width
`g(y) = min(9bj²y²/(4(y+1)), y + (j+3ξ)/(2b) - δ)` (the second term enforces
`p < 2y`).  At `j = J_ξ + 10⁻⁹` this fits exactly 38 levels (the
interpolation parameter between the frozen recurrence and this schedule is
about `0.95`), and every box prices at most `j`.  It lowers the 39 box
rows to `≈ 1.94314116`, but the ledger maximum is then the second residual
`S`, so the headline does not move below `S`.

## 7. Reproduction

The numbers above were produced by importing the frozen ledger without
running `__main__` and calling `one_bank_witness` with the parameters in
§5.  Minimal exact-arithmetic check for the first-box obstruction:

```python
from fractions import Fraction as F
from math import isqrt

b  = F(42529, 50000)
xi = F(1, 10**8)

# positive root of 9 b^2 C^2 - 4 C - 4 b - 12 xi = 0
A, B, C0 = 9*b*b, F(-4), -4*b - 12*xi
D = B*B - 4*A*C0
s = F(isqrt(D.numerator * 10**60 * 10**60 // D.denominator), 10**60)
J_xi = (-B + s) / (2*A)
assert J_xi > F(10925611, 10**7)          # 1.0925611
print(J_xi)                                # ≈ 1.0925611446483521
print(b + 2*xi + J_xi)                     # ≈ 1.9431411646483521
```

Full-ledger verification (prints the 39 ties and the second-residual
margin):

```python
import importlib.util
from fractions import Fraction as F

spec = importlib.util.spec_from_file_location(
    "led", "/tmp/opencode/t3lean/ledger-r44.py")
led = importlib.util.module_from_spec(spec)
spec.loader.exec_module(led)

S   = F(893139415465061059536399992763884381,
        459636810853649745130291200000000000)
b, xi, grid = F(42529, 50000), F(1, 10**8), 10**12
cap = S + F(1, 10**14)
j   = cap - b - 2*xi
ka  = 4/(3*b*j)
ra  = j/4
g1  = 3*((j-ra) - ra)/ka
first = F((grid*min(g1-xi, 2*g1-(j+3*xi)/b))//1, grid)

rows = led.one_bank_witness(
    b, F(25127, 25000), F(36889, 50000), xi, cap,
    F(707107, 1000000), 2**18, F(2**20), F(71437, 100000),
    grid, 38, first, local_root_budget=True,
    largest_old_row="second residual", label="r44-geometry",
    ordered_stops=(198236, 205102, 259158),
    first_share=F(435337, 1000000),
    residual_timer=(F(7773, 4000), F(97163, 50000)))

assert sum(v == cap for v in rows.values()) == 39
assert rows["second residual"] == S
print(cap, S, cap - S)
```

No existing file was edited; this note is the only addition.

## 8. Conclusion

* **First-box price.**  Forced at `J_ξ = 1.0925611446483521…` by the area
  inequality `9b²J² - 4J - 4b - 12ξ > 0`.  The r44 box
  (`ka = 4/(3bj)`, `ra = j/4`, `g(1) = 9bj²/8`, `pt = 3j/4`) is the exact
  AM–GM minimizer.  Rectangular/asymmetric 1D boxes are relabellings;
  2D/3D boxes waste the extra side or require a different (2D-bank) ledger;
  split/shared boxes cannot avoid the `y = 1` first sub-box.
* **Real obstruction.**  The second residual timer
  `S = 1.9431416161083763…` is a non-box row and is independent of the box
  geometry.  The frozen cap `1.9431417` is only `8.389162366218×10⁻⁸` above
  it.
* **New cap.**  Infimum `S = 1.9431416161083763…`; explicit exact
  certificate at `S + 10⁻¹⁴ = 1.9431416161083863…`.  Gain
  `8.389162366218×10⁻⁸`, entirely from removing the frozen grid slack, not
  from a cheaper box.
* **Box-only floor.**  `pad + J_ξ = 1.9431411646483521…`, which is
  `4.5146×10⁻⁷` below `S`; it cannot become the headline while the second
  residual must stay strictly below the maximum.

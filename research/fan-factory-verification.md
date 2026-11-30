# Verification of the Fan Factories claims (`1.7929`, `1.8839`/`1.9052`, `1.6386`/`2.0069`)

Status: 30 November 2026. Independent check of the 2026 Google DeepMind
working paper cited by [sub-190-survey.md](sub-190-survey.md) and
[sub-190-search.md](sub-190-search.md), and of the batch/factory accounting in
[factory-batch-r44.md](factory-batch-r44.md). This note creates no new
algorithm and proves no new bound. It reconstructs the paper's model from its
own inequalities, recomputes the constants, and separates what is proved from
what is assumed.

**Verdict: conditional (arithmetic confirmed).** The four headline numbers are
exact consequences of the paper's stated cost model to the quoted four
decimals. The paper is, however, a 15-page working paper, not peer-reviewed,
with no implementation; the standard NFS heuristics H1--H3 are assumed, the
fan-field independence in H1 is a strong extra assumption, and the "full
version" containing the proofs and the Lean source is not part of the public
PDF. The claims are not invalid. They are heuristic, asymptotic, and
amortized/batch statements.

Two accounting statements in the secondary notes need correction:
`1.8839` is **per integer**, not the total batch exponent; the total is
`1.9052`. The search note's sentence that the factory total
`max(1.923, 1.7929 + mu)` "drops below 1.90 for `mu > 0.023`" is false as a
total statement; only the fixed-budget *amortized per-target* quantity
`max(1.923 - mu, 1.7929)` does. Comparisons of `1.8839` (RAM, per integer)
with Batch NFS `1.704` (area--time, per key) are invalid.

---

## 0. Claim-by-claim summary

| Claim | Verdict | Qualification |
|---|---|---|
| Fan factory: per-target `1.7929` after precomputation `L[1.923]` | **confirmed** in the model | needs H1--H3; one target gets nothing; total for one target is `1.923`, worse than MNFS `1.9019` |
| Fan batch: per-integer `1.8839` for a batch of `L[0.0213]` integers | **confirmed** in the model | this is the average per integer, not total work |
| Total batch exponent `1.9052` | **confirmed** as a derived quantity | equals the shared rational-sieve exponent `2 alpha`; total is above `1.90` and above `c_MNFS` |
| Coppersmith factory: `1.6386` per target after `2.0069` precomputation | **confirmed** in the model | standard 1993 factory; requires the larger precomputation |
| `1.8839` is per-integer, not total-batch | **confirmed** | total is `1.9052` |
| Single-input total `max(1.923,1.7929)=1.923` | **confirmed** | worse than the single-input best `c_MNFS=1.9019`; not a sub-`1.90` single-input result |
| "Factory total `max(1.923,1.7929+mu)` drops below `1.90` when `mu>0.023`" (search note) | **invalid as stated** | the total is `>=1.923`; only amortized per-target `max(1.923-mu,1.7929)` drops below `1.90`, at `mu>0.023` |
| `1.8839` vs Batch NFS `1.704` | **invalid comparison** | RAM per-integer vs area--time per-key |
| "Lean 4 machine-checked" | **not independently verified** | full version and Lean source are not in the public 15-page paper; a third-party review also did not rerun them |
| General `N`, no special form, no oracle | **confirmed** | but same-bit-length batch and `gcd(m,N)=1` are required |

---

## 1. Source and provenance

The paper is:

> K. Dvijotham, N. Heninger, O. Jones, P. Kohli, B. Kozlovskii, S. Kushagra,
> C. Pabbaraju, R. Stanforth, A. Thakurta, E. Thomé, N. Tomasev, A. Z. Wagner,
> *Fan Factories: Multiple Number Fields in Factorization Factories and Batch
> NFS*, Google DeepMind working paper, 5 November 2026.

The public PDF is at the URL used by the survey:

```
https://storage.googleapis.com/deepmind-media/papers/Fan_Factories_Multiple_Number_Fields_in_Factorization_Factories_and_Batch_NFS.pdf
```

It is 15 pages, 384,094 bytes. A title search of the arXiv API
(`ti:"Fan Factories"`) returns zero results; no arXiv version was found. The
paper repeatedly says "see the full version" for the algorithm in full, the
cost and memory analysis, all proofs, the Lean source, and the closed forms of
`F`, `F_1`, `c_B`, `c_B^(1)`. That full version is not part of the public PDF.
A third-party event review (hasitbeenpwned.com, 9 November 2026) likewise
records: "Some proofs and the Lean source are deferred to a full version; this
review does not certify the formalization." So the Lean claim is **asserted,
not independently checkable from the public paper**.

The paper is AI-assisted ("one model generated the proofs, and a second model
verified them"), is not peer-reviewed, and reports no implementation.

---

## 2. The model, exactly as stated

### 2.1 Notation and variables

The paper uses

```
L_N[t,c] = exp((c + o(1)) (ln N)^t (ln ln N)^(1-t)),
L[c]     = L_N[1/3,c],
d        = floor(delta (ln N / ln ln N)^(1/3)) = delta D,
A        = L[alpha],   B_1 = L[beta],   B_2 = L[gamma],
tau      = beta - gamma >= 0,   r = L[tau],
sigma    = 1/delta + delta alpha.
```

The rational polynomial is `f_0(x) = x - m`, with homogenization
`F_0(a,b) = a - bm`. The fan is Coppersmith's MNFS construction

```
f_N(x) = sum_{k=0}^d c_k x^k,   N = sum c_k m^k,   0 <= c_k < m,
f^(j)(x) = f_N(x) + j (x - m),   j = 1,...,r.
```

Lemma 2.2 of the paper proves, among other things:

```
(i)   f^(j)(m) = N, so f^(j)(m) = 0 mod N and m is not a root;
(ii)  the f^(j) have degree d and are pairwise coprime;
(iii) the coefficients of f^(j) are bounded by (r+1)m;
(iv)  if r = L[tau], then for |a|,|b| <= A,
      |F_0(a,b)| <= L_N[2/3, 1/delta],
      |F^(j)(a,b)| <= L_N[2/3, 1/delta + delta alpha] = L_N[2/3, sigma].
```

The bound in (iv) absorbs `A`, `r+1` and `d+1` as `L[o(1)]` in the
`L_N[2/3]` scale. The construction is explicit; the only fan-specific
assumption is in H3 (irreducibility) and H1 (independence of smoothness across
fields).

### 2.2 The three inequalities

The algorithm has four steps: (1) shared rational sieve; (2) per-target fan;
(3) per-target batch smoothness tests of all stored pairs in all fields;
(4) one per-target matrix and linear algebra.

**Precomputation.** Sieve `[-A,A] x [1,A]` and keep coprime pairs with
`a - bm` that is `B_1`-smooth. The sieve costs `L[2 alpha]`. A rational norm is
`B_1`-smooth with probability `L[-1/(3 delta beta)]`, so the stored set `T` has

```
|T| = L[2 alpha - 1/(3 delta beta)].                         (T)
```

**Per-target testing.** The matrix has dimension `L[beta]`. Each field of the
fan needs only `L[gamma]` relations, and there are `L[tau] = L[beta-gamma]`
fields, so total relations are `L[beta]`. An algebraic norm is `B_2`-smooth
with probability `L[-sigma/(3 gamma)]`; testing `L[gamma]` relations in one
field therefore tests

```
L[gamma + sigma/(3 gamma)]
```

stored pairs, and across the `L[tau]` fields the testing cost is

```
tau + gamma + sigma/(3 gamma) = beta + sigma/(3 gamma).       (test)
```

Linear algebra is `L[2 beta]`. Hence

```
t = max(2 beta, beta + sigma/(3 gamma)).                      (cost)
```

**Relation supply.** Every stored pair is tested in every field, so the yield
condition is

```
2 alpha - 1/(3 delta beta) >= gamma + sigma/(3 gamma).        (Y)
```

At fixed `delta, alpha`, the right side of (Y) is minimized at
`gamma = gamma_* := sqrt(sigma/3)` by AM--GM, where
`gamma_* + sigma/(3 gamma_*) = 2 gamma_*`. When `gamma_* < beta`, testing costs
`beta + gamma_* = 2 beta - tau`, strictly less than linear algebra, and
`tau = beta - gamma_*` is the optimal fan exponent. This is the paper's
"slack converted into relations."

The paper's **Proposition 3.1 (Cost)** states:

> Assume H1--H3. If `0 < gamma <= beta <= 2 alpha` and (Y) holds, the fan
> factory factors every target, with precomputation `L[2 alpha]` and cost
> `L[max(2 beta, beta + sigma/(3 gamma))]` per target. In batch mode, `L[mu]`
> targets cost `L[max(2 alpha - mu, 2 beta, beta + sigma/(3 gamma))]` per
> target.

The batch per-target formula is the total exponent minus `mu`; the total is
`L[max(2 alpha, mu + 2 beta, mu + beta + sigma/(3 gamma))]`.

### 2.3 The heuristics

The paper states H1--H3 explicitly. All running-time claims assume them.

> **(H1) Smoothness.** For coprime pairs in the sieve region, the norms
> `F_0(a,b)` and `F^(j)(a,b)` are smooth with the probabilities (1) that random
> integers of the sizes in Lemma 2.2(iv) would have, and these events are
> independent across the rational side and the fields of the fan.

> **(H2) Computational model.** Time is measured in the unit-cost RAM model.
> Sieving a region of `L[2 alpha]` points with a factor base of
> `L[beta] <= L[2 alpha]` primes costs `L[2 alpha]`. Block Wiedemann finds a
> dependency in a `D x D` matrix over `F_2` with `L[o(1)]` non-zero entries per
> row in time `D^2 L[o(1)]` and memory `D L[o(1)]`.

> **(H3) Square roots.** The fan polynomials are irreducible; a product of
> elements `a - b theta_j` whose exponent vector vanishes modulo 2 on the ideal
> and character columns of field `j` is a square in `Q(theta_j)`; and each
> dependency yields a non-trivial factor of `N` with probability at least
> `1/2`, independently across dependencies.

H1 and H3 are the standard NFS assumptions; H2 collects standard subroutine
facts. The paper says "No assumption specific to fans is needed" because
Lemma 2.2 is explicit and its properties are proved unconditionally. That is
true for the algebraic identity of the fan, but **not** for the analytic
independence in H1 or the irreducibility/dependency statements in H3. Those
remain assumptions.

### 2.4 What is shared and what is per target

Shared across all targets of one bit length:

- the rational polynomial `x - m`, where
  `m = floor(2^{(n-1)/d})` depends only on the bit length `n` and the degree
  `d` (hence on `delta` and the size);
- the rational sieve and the set `T` of pairs `(a,b)` with `a - bm`
  `B_1`-smooth, including the rational factor base;
- in factory mode, the stored table `T`; in batch mode, the streaming of `T`.

Per target:

- the fan `f^(j) = f_N + j(x-m)`, since `f_N` is the base-`m` expansion of that
  target's `N`;
- the algebraic smoothness tests of the stored pairs in every field;
- the matrix over `F_2`, the linear algebra, the sign/quadratic characters and
  the square root;
- in factory mode, all of the above except the shared table.

This is the structural reason the factory shares only the rational side: a
single fixed `f` cannot satisfy `f(m) = 0 mod N` for many unrelated `N`, so the
algebraic side is necessarily per target.

---

## 3. Re-derivation of the constants

### 3.1 Reduction to one variable

For fixed `alpha, delta`, put

```
sigma = 1/delta + delta alpha,   gamma_* = sqrt(sigma/3).
```

The optimal fan uses `gamma = gamma_*`, `beta >= gamma_*`, and (Y) tight:

```
2 alpha - 1/(3 delta beta) = 2 gamma_*
=> beta = 1/(6 delta (alpha - gamma_*)).
```

The per-target cost is `t = 2 beta` (testing is `beta + gamma_* <= 2 beta`),
and the precomputation is `s = 2 alpha`.

Define the paper's dimensionless invariant

```
u := delta^2 alpha.
```

At the stationary point one obtains

```
beta/alpha = 2(1+u) / ((u-1)(3u+1))  =: k,
alpha^3    = (3u+1)^4 / (144 u (1+u)^2),
c = 2 alpha,
t = 2 beta.
```

Eliminating `alpha` gives the closed form used below.

### 3.2 Regime I: the fan is active

For `u_0 <= u <= 2`, where

```
u_0 = (2 + sqrt(13))/3 = 1.8685170918...,
```

the fan is active (`gamma_* < beta`) and

```
c(u) = [ (3u+1)^4 / (18 u (1+u)^2) ]^(1/3),              (Regime I, c)
t(u) = [ 4(1+u)(3u+1) / (9 u (u-1)^3) ]^(1/3).           (Regime I, t)
```

At the lower endpoint `u = u_0`, `k = 1`, so `beta = alpha` and `c = t`. This is
exactly Coppersmith's MNFS point. Substituting `u_0` gives

```
c(u_0) = t(u_0) = ((92 + 26 sqrt(13))/27)^(1/3)
                = 1.9018836118648394... = c_MNFS.
```

At the upper endpoint `u = 2`, the fan shrinks to one polynomial
(`tau = 0`, `gamma = beta`), and

```
c(2) = (2401/324)^(1/3) = 1.9496158635973386... = c_tr,
t(2) = (14/3)^(1/3)     = 1.6710993116548616...
```

The slope there is

```
dt/dc |_{u=2} = -30/7 = -4.2857142857...,
```

exactly the paper's "common slope `-30/7`." This is a nontrivial check that the
closed form above is the paper's `F(c)`, not a different interpolation.

At the rounded one-GNFS budget `c = 1.9230` used in the paper's Table 1,
solving `c(u) = 1.9230` gives

```
u = 1.9260366107...,
t = 1.7928843530...        (paper: 1.7929).
```

At the exact `c_GNFS = (64/9)^(1/3) = 1.9229994271...`, the same calculation
gives `u = 1.9260350362...` and `t = 1.7928871518...`; the difference is in the
sixth decimal and both round to `1.7929`. The value `1.7929` in the paper is
therefore robust to the distinction between `1.9230` and `c_GNFS`.

At `c = 1.9230` the parameters are:

```
alpha = 0.961500...,   delta = 1.41533...,
beta  = 0.89644...,    gamma = 0.83014...,
tau   = beta - gamma = 0.06630...    (paper: 0.0663),
|T|   = 2 alpha - 1/(3 delta beta) = 1.66028...  (paper: 1.6603),
matrix dimension = beta = 0.89644... (paper: 0.8964).
```

At `1024` bits, `(ln N)^(1/3)(ln ln N)^(2/3) ~ 31.27`, so
`tau = 0.0663` means about `L[0.0663] ~ 8` fields per target, and the stored
table is about `L[1.6603] ~ 2^75` pairs.

### 3.3 Regime II and the floor

For `u >= 2`, the constraint `gamma <= beta` binds: `gamma = beta`, one
polynomial per target is optimal. Then `sigma = 3 beta^2`, `t = 2 beta`, and

```
c = 2 alpha = 2 beta + 1/(3 delta beta).
```

The equation `sigma = 1/delta + delta beta + 1/(6 beta) = 3 beta^2` gives

```
A = 3 beta^2 - 1/(6 beta),
delta = [ A + sqrt(A^2 - 4 beta) ] / (2 beta),
```

with `beta` running from `beta_tr = (7/12)^(1/3) = 0.8355496558...` at `c_tr`
down to the floor. The floor is where the two roots coincide (`A = 2 sqrt(beta)`,
`delta = 1/sqrt(beta)`), i.e.

```
3 beta^2 = 2 sqrt(beta) + 1/(6 beta).
```

With `z = beta^(3/2)`, this is `18 z^2 - 12 z - 1 = 0`, so

```
z = (2 + sqrt(6))/6,
beta_* = z^(2/3) = 0.8192931171...,
t_* = 2 beta_*  = 1.6385862342...  = 1.6386,
s_* = 2 beta_* + 1/(3 sqrt(beta_*)) = 2.0068500868... = 2.0069.
```

For `c >= s_*`, the budget constraint is slack and `F(c)` stays at `1.638586`.
This is Coppersmith's factory floor.

### 3.4 Batch mode

For `M = L[mu]` targets, the per-target exponent is

```
c_B(mu) = min_c max(c - mu, F(c)),
```

and the total exponent is `c_B(mu) + mu`. Equivalently, from Proposition 3.1,
`c_B(mu) = min max(2 alpha - mu, 2 beta, beta + sigma/(3 gamma))`.

At `mu = 0.0213`, the optimum is at

```
c = 2 alpha = 1.9052086363...,
F(c) = 1.8839086363...,
tau = 0.115383...        (paper: 0.1154),
total = c = 1.9052086363... = 1.9052.
```

The total equals the shared rational-sieve exponent `2 alpha`; the per-integer
figure is `total - mu = 1.8839086...`. Other batch values:

```
mu = 0.1000:  fan 1.817937...,  single polynomial 1.826462... (paper: 1.8179, 1.8265)
mu = 0.2785:  fan 1.671113... = single polynomial (transition)
mu = 0.3683:  fan 1.638586... (Coppersmith floor)
```

The maximum gain over the best previous per-integer exponent is `0.018086...`,
attained at `mu = 0.021432...`; the paper's "at most `0.0180`" is the difference
of the rounded four-decimal entries `1.9019 - 1.8839`, not the unrounded
maximum. This is a rounding-level discrepancy, not an error in the model.

### 3.5 Reproduction table for the paper's Table 1

The following values were recomputed from (Regime I, c)/(Regime I, t) and the
Regime II floor. All agree with the paper to four decimals.

| Setting | Paper `F` | Recomputed `F` | Paper `tau` | Recomputed `tau` |
|---|---:|---:|---:|---:|
| Factory, `c = 1.9019` | 1.9019 | 1.9018836 | 0.1250 | 0.12501 |
| Factory, `c = 1.9100` | 1.8586 | 1.858558 | 0.1018 | 0.10175 |
| Factory, `c = 1.9230` | 1.7929 | 1.792884 | 0.0663 | 0.06630 |
| Factory, `c = 1.9300` | 1.7593 | 1.759286 | 0.0481 | 0.04809 |
| Factory, `c = 1.9400` | 1.7133 | 1.713276 | 0.0231 | 0.02305 |
| Factory, `c >= c_tr` | `F_1(c)` | `F_1(c)` | 0 | 0 |
| Factory, `c = 2.0069` | 1.6386 | 1.638586 | 0 | 0 |
| Batch, `mu = 0.0213` | 1.8839 | 1.883909 | 0.1154 | 0.11538 |
| Batch, `mu = 0.1000` | 1.8179 | 1.817937 | 0.0798 | 0.07985 |
| Batch, `mu >= 0.2785` | `c_B^(1)(mu)` | `c_B^(1)(mu)` | 0 | 0 |

The `c = 1.9300` and `1.9400` baselines in the paper (`1.7877`, `1.7178`) are
the paper's own single-polynomial curve `F_1(c)`, not an independent published
number; Coppersmith analyzed only the optimum. The `c = 1.9230` baseline
`1.9019` is, by contrast, the independently published MNFS constant.

---

## 4. The checks requested

### 4.1 What is shared

Only the rational side is shared: the polynomial `x - m`, the rational sieve,
the rational factor base, and (in factory mode) the table `T` of pairs with
smooth rational norm. The algebraic fan `f^(j) = f_N + j(x-m)`, the algebraic
smoothness tests, the matrix, the linear algebra and the square root are per
target. In batch mode the same rational sieve is shared but `T` is streamed,
not stored. This is a genuine sharing of the rational side; it is **not** a
sharing of the algebraic side.

### 4.2 Precomputation cost

The precomputation exponent is `s = 2 alpha`. At the one-GNFS budget,
`c = 1.923`, so `s = 1.923`, equal to the exponent of one GNFS factorization.
But the computation is **only the rational sieve**, not a GNFS factorization,
and it does not factor anything. At the Coppersmith floor, `s = 2.0069`.

The precomputation is charged in full. For one target, the all-in exponent is
`max(s, t) = max(1.923, 1.7929) = 1.923`, worse than MNFS `1.9019`. This is why
the paper says "Nothing changes for a single integer."

### 4.3 Number of targets and amortization

For `M = L[mu]` same-bit-length targets, the factory total is

```
L[ max(s, mu + t) ] = L[ max(1.923, mu + 1.7929) ]
```

at the one-GNFS budget. This is `>= 1.923` for every `mu`; the factory never
has a total-cost exponent below `1.923` at that budget. Its amortized
per-target exponent is

```
max(1.923 - mu, 1.7929),
```

which drops below `1.90` when `mu > 0.023`. That is the correct statement of
the survey's threshold. It is **not** a total-cost statement: the total remains
`1.923` for `mu <= 0.1301` and grows as `mu + 1.7929` beyond that. Likewise,
the break-even against running MNFS on every target is at `mu ~ 0.0211`
(about three targets at 1024 bits, at leading order), not at `mu = 0.023`.

For the **optimal** factory/batch budget, the per-target curve is
`c_B(mu) = min_c max(c - mu, F(c))`, not the fixed-`1.923` formula. It drops
below `1.90` already at `mu ~ 0.00223` (about one target at 1024 bits). The
total `c_B(mu) + mu` is always above `1.90`: it is `c_MNFS = 1.9019` at `mu = 0`
and increases with `mu`, reaching `1.9052` at the paper's `mu = 0.0213`. So
`1.9052` is the total at the maximum-gain batch point, not the minimum total
over all batch sizes; the minimum total is the single-input MNFS value
`1.9019`.

At the batch optimum `mu = 0.0213`, `M = L[0.0213] ~ 2` at 1024 bits. The
asymptotic batch size `L[0.0213]` is subexponential but unbounded; at 1024 bits
it is literally about two integers. The paper's leading-order estimates are
not runtime predictions, and it says so.

### 4.4 Memory and table size

At the one-GNFS budget `c = 1.923`:

```
stored table |T| = L[1.6603] pairs   (~2^75 at 1024 bits),
per-target matrix = L[0.8964]        (~2^40 at 1024 bits).
```

The paper says: "Memory is a second obstacle in factory mode. At a budget of
one GNFS run the stored table holds `L[1.6603]` pairs, about [2^75] at 1024
bits at leading order, whereas each target needs only `L[0.8964]` working
memory, the size of its matrix (see the full version). Batch mode stores no
table; its cost in the area--time model of Bernstein and Lange, in which
storage is expensive, remains open." (The PDF text extraction renders the
superscript as "275"; `L[1.6603] = exp(1.6603 * 31.27) ~ 2^75`, and the
third-party review also gives about `2^75` pairs.)

This is a serious practical qualification. The `1.7929` factory is a
unit-cost-RAM exponent; it does not price the `2^75`-pair table in an
area--time or hardware model. The paper explicitly leaves the AT trade-off
open. The batch mode avoids the table but still has matrix memory
`L[beta] ~ L[0.94]` at `mu = 0.0213`. The paper also states that the results
"do not threaten deployed cryptosystems today that are based on 2048-bit and
larger RSA"; that is a scope statement, not a mathematical claim.

### 4.5 Relation-supply assumptions

The supply is `|T| = L[2 alpha - 1/(3 delta beta)]`. The yield condition is

```
2 alpha - 1/(3 delta beta) >= gamma + sigma/(3 gamma).        (Y)
```

At the optimum `gamma = gamma_* = sqrt(sigma/3)`, the right side is `2 gamma_*`,
and the table stores exactly the number of pairs needed per field:
`|T| = L[2 gamma_*]`. The fan then supplies `L[gamma_*]` relations per field
from `L[tau]` fields, for `L[beta]` relations total, matching the `L[beta]`
matrix dimension.

This tightness is the load-bearing part of the construction:

- **H1 independence across fields.** The fan polynomials
  `f^(j)(a,b) = F_N(a,b) + j b^{d-1}(a-bm)` share the same `F_N(a,b)` and the
  same smooth `a-bm`. They are therefore correlated. The paper assumes the
  smoothness events in the `L[tau]` fields are independent and behave like
  random integers of the stated sizes. This is a strong assumption. If the
  actual yield is lower by an `L[epsilon]` factor with `epsilon > 0`, the yield
  (Y) fails and the precomputation or the fan must grow, changing the exponent
  (an `L[o(1)]` factor would be absorbed). Coppersmith's
  MNFS uses the same kind of independence heuristic, so this is not a new
  assumption in kind, but it is the main analytic vulnerability of the
  `1.7929`/`1.8839` numbers.
- **H3 irreducibility and dependencies.** Lemma 2.2 proves pairwise coprimality,
  not irreducibility. H3 assumes the fan polynomials are irreducible and that
  each dependency yields a factor with probability at least `1/2`. These are
  standard but unproved for this fan.
- **`gcd(m,N)=1` and same bit length.** Every target must satisfy
  `gcd(m,N)=1`; if `gcd(m,N)>1`, that already reveals a factor. All targets
  must lie in `[2^{n-1},2^n)` so that the same `m` serves them.

The paper claims no fan-specific heuristic beyond H1--H3. The algebraic
identity and the coefficient/norm bounds of Lemma 2.2 are indeed proved
unconditionally. The analytic yield is not.

### 4.6 Is `1.8839` per-integer or total-batch?

**Per-integer.** The paper's Table 1 batch row is:

> `mu = 0.0213   MNFS (0.1250) 1.9019   0.1154   1.8839   0.0180`

The column is "Per-target" (equivalently per integer), and the abstract says
"the exponent per integer improves by at most `0.018`." The paper prints
`1.8839`; the total batch exponent is `1.8839 + 0.0213 = 1.9052`, which is
**above** `1.90` and also above `c_MNFS = 1.9019`. The `1.9052` is not a
separate entry in the paper's table; it follows from Proposition 3.1 (total =
per-target + `mu`) and equals the shared rational-sieve exponent `2 alpha`.
The per-integer figure is the total minus `mu`, i.e., the average per integer
after dividing the batch work by `L[mu]`.

So the correct reading is:

```
per-integer average:  1.8839  (below 1.90, below MNFS)
total batch work:     1.9052  (above 1.90, above MNFS single-input)
```

Neither is a single-input from-scratch bound. The single-input best remains
MNFS `1.9019`.

---

## 5. Verdict on the survey and search notes

### 5.1 `sub-190-survey.md`

The survey's Section 3.4 trade-off table is numerically correct:

```
F(1.9019) = 1.9019,   F(1.9100) = 1.8586,
F(1.9230) = 1.7929,   F(1.9300) = 1.7593,
F(1.9400) = 1.7133,   F(c >= c_tr) = F_1(c),
F(2.0069) = 1.6386.
```

The batch values `1.8839` at `mu = 0.0213`, `1.8179` at `mu = 0.1000`, and
"`mu >= 0.2785` one polynomial optimal" are also correct. The survey's
statements that `1.7929` needs a one-GNFS-run precomputation, that `1.8839` is
a batch per-integer figure, and that the total is `1.9052`, are all correct.
The survey correctly flags amortization, AT vs RAM, and special-form vs
general.

One imprecision: Section 9.2 says "For a batch of `L[mu]` targets, the
amortized per-target exponent is `max(1.923 - mu, 1.7929)`; it drops below
`1.90` for `mu > 0.023`." This is correct **for the fixed one-GNFS-budget
factory**. It is not the optimal factory/batch curve; the paper's `c_B(mu)`
drops below `1.90` at `mu ~ 0.00223` and gives `1.8839` at `mu = 0.0213`.
The survey is conservative here, not wrong in its own scope, but the phrase
"the amortized per-target exponent" should be qualified as "at the fixed
one-GNFS budget."

### 5.2 `sub-190-search.md`

The search note's main statements are correct:

- `1.8839` is per-integer, not total; the total is `1.9052`, still above `1.90`.
- The factory needs `L[1.923]` precomputation; one key gains nothing.
- The Coppersmith factory is `1.6386` after `2.0069`, not a single-input bound.
- The batch is a `L[0.0213]` batch, not a single input.
- The paper is a working paper with standard heuristics, no implementation,
  and the Lean work is not a proof of the heuristics.

Two wording problems:

1. The sentence "In factory mode, `M = L[mu]` targets cost
   `max(1.923, 1.7929 + mu)` ... This drops below `1.90` only when `mu > 0.023`"
   is **false as a total statement**. The total `max(1.923, 1.7929+mu)` is
   `>= 1.923`, so it never drops below `1.90`. The condition `mu > 0.023`
   applies to the *amortized per-target* `max(1.923 - mu, 1.7929)`. The survey
   version states this correctly; the search note conflates the two.
2. The note calls the fixed-budget amortization "the factory amortized total."
   It is the amortized per-target, not the total. The total is
   `max(1.923, mu + 1.7929)`.

### 5.3 `factory-batch-r44.md`

The r44 note's accounting is consistent with the paper. Its Coppersmith
parameters `(s,t) = (2.006850..., 1.638586...)`, break-even `mu = 0.368264...`,
and the formula `total = L[max(s, mu+t)]`, `per-target = L[max(s-mu,t)]` are
exactly the paper's. Its statement that the r44 auxiliary bank is not the fan,
and that the fan-factory route is a different algorithm, is correct. Its
comparison `1.671099... > 1.638586...` is a model-relative lower bound within
the r44 box, not a claim about the fan factory; it is correctly scoped.

---

## 6. Invalid or misleading comparisons

1. **`1.8839` (RAM, per integer) vs `1.704` (area--time, per key).** Invalid.
   `1.704` is Bernstein--Lange's area--time product per key for a batch of
   `L[0.5]` integers; `1.8839` is a unit-cost RAM per-integer exponent for a
   batch of `L[0.0213]`. The fan paper explicitly says the AT trade-off is
   open. Do not put them in the same column without the model label.
2. **`1.7929` vs `1.6386` without charging their different precomputations.**
   At the same budget `1.923`, the `1.6386` point is not available;
   Coppersmith's floor needs `2.0069`. At unlimited budget, `1.6386` is the
   floor and the fan adds nothing (`c >= c_tr`). Comparing the two numbers as
   if they were available at the same resources is misleading.
3. **`1.7929`/`1.8839` vs `1.9019` as a "single-input" improvement.** Invalid.
   `1.7929` needs a one-GNFS-run precomputation and `1.8839` needs a batch; the
   single-input best is still `1.9019`. The paper says "Nothing changes for a
   single integer."
4. **`1.8839` as a total-cost exponent.** Invalid. The total is `1.9052`,
   above `1.90` and above `c_MNFS`. The `1.8839` is the average per integer
   after dividing by `L[0.0213]`.
5. **Fan batch vs SNFS/FFS `1.526`, or vs the one-sided index NFS special
   rows `1.526`/`1.211`.** Invalid. Those are special-form or finite-field
   results. The fan is general `N` (no special form), but batch/amortized.
6. **`1.7929` as a hardware or AT cost.** Invalid. It is unit-cost RAM; the
   table is `L[1.6603]` pairs (~`2^75` at 1024 bits), and the paper says memory
   is a second obstacle. The AT analysis is open.
7. **"One GNFS run precomputation" as an actual GNFS factorization.** The
   precomputation is the rational sieve only, charged at the same exponent as
   one GNFS run. It does not factor anything and is not a GNFS run.

---

## 7. Exact theorem/claim quotes

Typography normalized; `cMNFS` is `c_MNFS`, etc.

> **Theorem 3.3 (Fan factory).** Assume H1--H3, and let `L[c]` be the
> precomputation budget.
>
> (a) **Improvement.** If `c_MNFS < c < c_tr`, then `F(c) < min{c_MNFS,
> F_1(c)}`: the fan factory factors each target faster than every previously
> known method with the same budget, and its optimal fan has `L[tau]`
> polynomials with `tau > 0`. With a budget of one GNFS run,
> `F(c_GNFS) ~ 1.7929`.
>
> (b) **Saturation.** If `c >= c_tr`, one polynomial per target is optimal:
> `F(c) = F_1(c)`.
>
> (c) **Shape.** `F` decreases continuously and strictly from
> `F(c_MNFS) = c_MNFS` to `1.6386`, which it reaches at `c ~ 2.0069`, the budget
> of Coppersmith's factory; for larger `c` it stays at `1.6386`, and no
> admissible tuple has a smaller per-target exponent. A budget below `c_MNFS`
> is useless: then `F(c) > c_MNFS`.

> **Theorem 3.4 (Fan batch NFS).** Assume H1--H3, and let `L[mu]` targets be
> factored together without precomputation. The per-target exponent `c_B(mu)`
> of the fan decreases continuously from `c_MNFS` at `mu = 0` to `1.6386` at
> `mu ~ 0.3683`, and is constant for larger `mu`. If `0 < mu < 0.2785`, it is
> strictly smaller than both `c_MNFS` and the exponent `c_B^(1)(mu)` of batch
> NFS with one polynomial per target; if `mu >= 0.2785`, one polynomial per
> target is optimal.

> **Proposition 3.1 (Cost).** Assume H1--H3. If `0 < gamma <= beta <= 2 alpha`
> and (Y) holds, the fan factory factors every target, with precomputation
> `L[2 alpha]` and cost `L[max(2 beta, beta + sigma/(3 gamma))]` per target. In
> batch mode, `L[mu]` targets cost `L[max(2 alpha - mu, 2 beta, beta +
> sigma/(3 gamma))]` per target.

> **Abstract.** "With a budget of one factorization, each further integer costs
> `L_N[1/3,1.793]`. ... For batches of integers factored together without
> precomputation, the exponent per integer improves by at most `0.018`."

> **Table 1, one-GNFS and batch rows.** "`c = 1.9230` (= `c_GNFS`) MNFS
> (0.1250) 1.9019 0.0663 1.7929 0.1090"; "`mu = 0.0213` MNFS (0.1250) 1.9019
> 0.1154 1.8839 0.0180."

---

## 8. Reproduction

The Regime I closed forms are enough to reproduce the factory numbers:

```python
import math
from scipy.optimize import brentq

u0 = (2 + math.sqrt(13)) / 3          # 1.8685170918
def c_reg1(u): return ((3*u+1)**4 / (18*u*(1+u)**2))**(1/3)
def t_reg1(u): return (4*(1+u)*(3*u+1) / (9*u*(u-1)**3))**(1/3)

assert abs(c_reg1(u0) - ((92+26*math.sqrt(13))/27)**(1/3)) < 1e-12
assert abs(t_reg1(2) - (14/3)**(1/3)) < 1e-12
u = brentq(lambda x: c_reg1(x) - 1.9230, u0, 2, xtol=1e-15)
print(t_reg1(u))                       # 1.79288435299...
```

The floor solves:

```python
import math
z = (2 + math.sqrt(6)) / 6
beta = z**(2/3)                        # 0.8192931171...
t = 2*beta                             # 1.6385862342...
s = 2*beta + 1/(3*math.sqrt(beta))     # 2.0068500868...
```

The batch optimum is a one-dimensional minimization. For `mu = 0.0213` the
optimum lies in Regime I, so solve `c(u) - mu = t(u)`:

```python
mu = 0.0213
y = brentq(lambda z: c_reg1(z) - mu - t_reg1(z), u0, 2)
print(c_reg1(y), t_reg1(y))            # 1.9052086..., 1.8839086...
```

For larger `mu` the optimum moves into Regime II and the Regime II curve above
is used; the transition is at `mu ~ 0.2785`.

The full paper's Table 1 is reproduced to four decimals by these formulas; see
the table in Section 3.5.

---

## 9. Verdict

**Conditional.** The arithmetic is confirmed: the paper's inequalities (T),
(test), (cost), (Y), the AM--GM choice `gamma = sqrt(sigma/3)`, the closed form
`F(c)`, the transition `c_tr = (2401/324)^(1/3)`, the `-30/7` slope, the floor
`(1.638586..., 2.006850...)`, and the batch values `1.8839`/`1.9052` all
reproduce. The `1.8839` is per-integer; the total is `1.9052`. The
`1.7929` is per-target after a one-GNFS-run precomputation; the single-input
total is `1.923`, worse than MNFS `1.9019`.

The result is **not** a per-input, from-scratch, general-`N` improvement below
`1.90`. It is an amortized factory/batch improvement under the standard NFS
heuristics H1--H3, with a strong fan-field independence assumption, no
implementation, no peer review, and the proofs/Lean source deferred to a full
version that is not in the public PDF. It is a real and interesting heuristic
batch result, but it should be cited with those conditions, and its
`1.8839`/`1.9052` accounting must be kept separate from the area--time
`1.704` and from any single-input claim.

The main outright false statement found in the secondary notes is the search
note's claim that the factory **total** `max(1.923, 1.7929+mu)` drops below
`1.90` for `mu > 0.023`; that condition applies only to the amortized
per-target. The paper itself is careful about total vs per-target and RAM vs
AT. The survey's fixed-budget threshold is correct in its own scope but is not
the optimal batch curve; that is a precision issue, not a false claim.

---

## 10. References

1. K. Dvijotham et al., *Fan Factories: Multiple Number Fields in
   Factorization Factories and Batch NFS*, Google DeepMind working paper,
   5 Nov 2026,
   <https://storage.googleapis.com/deepmind-media/papers/Fan_Factories_Multiple_Number_Fields_in_Factorization_Factories_and_Batch_NFS.pdf>.
2. D. Coppersmith, *Modifications to the number field sieve*, J. Cryptology
   6(3):169--180, 1993, DOI <https://doi.org/10.1007/BF00198464>. MNFS and the
   `1.6386`/`2.0069` factory.
3. D. J. Bernstein and T. Lange, *Batch NFS*, SAC 2014, ePrint 2014/921,
   <https://eprint.iacr.org/2014/921>. Area--time `1.704`, not RAM.
4. J. D. Lee and R. Venkatesan, *Rigorous analysis of a randomised number
   field sieve*, J. Number Theory 187:92--159, 2018,
   <https://arxiv.org/abs/1805.08873>.
5. This repository: [sub-190-survey.md](sub-190-survey.md),
   [sub-190-search.md](sub-190-search.md),
   [factory-batch-r44.md](factory-batch-r44.md),
   [coppersmith-mnfs-constant.md](coppersmith-mnfs-constant.md).
6. Third-party event review with the memory/Lean caveats:
   <https://hasitbeenpwned.com/events/rsa-fan-factories-2026/>.

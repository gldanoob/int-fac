# Classical dequantization of order finding and the `L[1/3,1.90]` question

**Status.** 30 November 2026. New note. It creates one file; it edits no
existing note, ledger, Lean file, or Makefile target, and it commits nothing.

## 0. Bottom line

1. **No classical order-finding algorithm is known to beat `L[1/3,1.90]` for
   general `N`.** No theorem rules one out either. The best published per-input
   general-`N` algorithm constant remains the factoring constant
   `1.9018836...` (MNFS, heuristic), inherited by order finding through a
   polynomial-time reduction.
2. **Order finding and factoring are randomized polynomial-time equivalent.**
   Factoring reduces to order finding by Shor's split, and order finding reduces
   to factoring by factoring `N` and each `p-1`, then computing the order modulo
   each prime power. The reductions use `poly(log N)` oracle calls. Since
   `poly(log N) = exp(o(H))`, they preserve the `L[1/3,c]` constant. Therefore
   "beat `1.90` for order finding" is the same open problem as "beat `1.90` for
   factoring", not a weaker target.
3. **The often-quoted black-box bound `Omega(sqrt(ord))` is model-specific and
   is often quoted without its model.** It is the birthday bound in the
   unstructured orbit/period oracle model. It is *not* a generic-group
   element-order theorem: Shoup's `Omega(sqrt(p))` is for discrete logarithm;
   the proved generic unknown-order bound `Omega(|G|^{1/3})` is for the
   **group-order** problem (Sutherland 2007; Hhan 2024); and Sutherland's
   element-order algorithms beat
   `sqrt(N)`, so the conjectured `Omega(sqrt(N))` element-order bound is false.
   None of these is an `L[1/3,c]` lower bound for factoring.
4. **The AxiomMath ERH/theta-model result is an analytic nonvanishing theorem,
   not an order-finding algorithm.** It gives no `ord_N(a)`, no `phi(N)`, no
   `lambda(N)`, and no factoring witness. It does not change the black-box
   bounds, and it does not, by itself, change the best `L[1/3,c]` constant. At
   most it derandomizes or makes effective reductions that already assume an
   order multiple or `phi(N)`.
5. **A `poly(log N)` classical order oracle would be enough**: it would put
   factoring in `BPP` and dequantize Shor. Weaker sufficient assumptions are a
   classical order-multiple oracle, a `phi(N)` or `lambda(N)` oracle, and a
   non-black-box dequantization of the abelian hidden subgroup problem. A
   number-field-specific order algorithm at `L[1/3,c<1.90]` would also suffice,
   but by the equivalence it would simply be a new factoring record. All of
   these are open; none follows from ERH or from L-function nonvanishing.

---

## 1. The reduction and the equivalence

Write `b = log_2 N`, `H = (log N)^{1/3} (log log N)^{2/3}`, and

```
L_N[1/3,c] = exp((c + o(1)) H).
```

For reference, the single-field GNFS constant is `1.922999...` and the best
published per-input general-`N` classical algorithm constant is `1.9018836...`
(MNFS, heuristic). The target `1.90` is below both. The best proved general
upper bound for factoring is still the unconditional expected `L[1/2,1]`
(Lenstra--Pomerance). Nothing in this note changes those numbers.

### 1.1 Factoring reduces to order finding

This is Shor's reduction. For odd composite `N` with at least two distinct
prime factors, choose a random unit `a mod N`, obtain `r = ord_N(a)`, and test
`gcd(a^{r/2} - 1, N)` when `r` is even and `a^{r/2} != -1 mod N`. A random `a`
succeeds with probability bounded below by an absolute constant; `O(log N)`
repetitions and recursive splitting give the factorization. The order-finding
subroutine is called `poly(b)` times, and all other work is polynomial. Prime
powers are handled separately.

Thus, if `T_ord(N)` is the cost of one order computation and `T_fact(N)` the
cost of complete factorization,

```
T_fact(N) <= poly(b) * T_ord(N) + poly(b)        (randomized).
```

Under ERH the random base choice can be replaced by a deterministic
`poly(log N)`-size set, so the same reduction becomes deterministic. That is a
change in uniformity, not in the `L[1/3,c]` exponent.

### 1.2 Order finding reduces to factoring

This direction is less often stated but elementary.

1. Factor `N = prod_i p_i^{e_i}` using the factoring oracle.
2. For each `i`, the group `(Z/p_i^{e_i}Z)^*` is cyclic of order
   `phi_i = p_i^{e_i-1}(p_i - 1)`. The exponent `p_i` and the multiplicity
   `e_i` are known from step 1; factor `p_i - 1` with the same oracle.
3. Starting from `E = phi_i`, remove each prime factor `q` of `phi_i` while
   `q | E` and `a^{E/q} = 1 mod p_i^{e_i}`. The final `E` is
   `ord_{p_i^{e_i}}(a)`.
4. Return `lcm_i ord_{p_i^{e_i}}(a)`.

The oracle is called once on `N` and once on each `p_i - 1`, i.e. at most
`b + 1` times, and every input is smaller than `N`. The rest is polynomial.
Hence

```
T_ord(N) <= (b + 1) * T_fact(N) + poly(b)        (deterministic given the oracle).
```

This is the key structural fact: order finding is not a separate, easier
problem with its own `L[1/3]` constant. Up to polynomial factors, it is the same
problem as factoring. The reduction is not a dequantization of Shor: it uses
factoring as a subroutine, so it cannot be faster than factoring. It shows that
the order-finding column inherits the factoring column, not that order finding
has an independent shortcut.

### 1.3 Consequence for the constant

Because `b = exp(o(H))`, a polynomial number of oracle calls does not change the
leading `L[1/3,c]` constant. Therefore:

> **Equivalence theorem (randomized polynomial-time).** Order finding and
> integer factoring have the same achievable `L_N[1/3,c]` constants, up to
> lower-order terms. A classical order-finding algorithm with `c < 1.90` yields
> a randomized factoring algorithm with `c < 1.90`; conversely, a factoring
> algorithm with `c < 1.90` yields an order-finding algorithm with `c < 1.90`.

The word "randomized" is needed only for the factoring-from-order direction.
The order-from-factoring direction is deterministic given a correct factoring
oracle. Under ERH, both directions can be made deterministic.

These are statements about correct oracle algorithms. A heuristic factoring
algorithm transfers its heuristic to the resulting order-finding algorithm, and
a heuristic order-finding algorithm transfers its heuristic to factoring. The
reduction does not turn a heuristic into a proof.

This theorem is the reason the question has a clean answer: the two problems are
the same target. There is no known order-finding algorithm below `1.90` because
any such algorithm would already be a factoring algorithm below `1.90`; and no
lower bound excludes either.

---

## 2. What is actually proved about black-box order finding

The statement "the black-box lower bound is `Omega(sqrt(ord))`" conflates three
different models. The differences matter.

| Model | Problem | Proved bound | Status |
|---|---|---|---|
| Unstructured orbit/period oracle | find the cycle length `r` | `Omega(sqrt(r))` birthday bound; Cleve's `Omega(sqrt(2^n/m))` for exponents `< 2^m` | birthday bound; theorem in Cleve's model, only for oracle-only algorithms |
| Generic group, known order | discrete logarithm | `Omega(sqrt(p))`, `p` the largest prime factor of the group order | theorem (Nechaev 1994; Shoup 1997) |
| Generic group, unknown order | group order | `Omega(|G|^{1/3})` (prime-order case; RSA-group case separately) | theorem (Sutherland 2007; Hhan 2024) |
| Generic group, unknown order | element order | no `Omega(sqrt(ord))` theorem; Sutherland gives `o(sqrt(N))` algorithms | conjectured `Omega(sqrt(N))` bound is false |
| Standard binary RAM | order finding or factoring | only `Omega(log N)` (input read) | no better general lower bound known |

### 2.1 The unstructured orbit/period oracle

The clean formal model is Cleve's: an unknown permutation `P` on
`{0,...,2^n - 1}`, a point `y`, and queries `(x,y) -> P^x(y)` for
`0 <= x < 2^m`. The goal is the least `r > 0` with `P^r(y) = y`. Cleve proves
that any classical deterministic procedure requires

```
Omega(sqrt(2^n / m))
```

queries (assuming `m >= n`), and that the bounded-error randomized version is
exponential in `n`. Quantumly the same model is solvable with `O(1)` queries
(Cleve; Shor's QFT), which is the query-complexity core of the quantum speedup.
For `m = poly(n)` the classical bound is `Omega(2^{n/2}/poly(n))`. When the
cycle length is `Theta(2^n)`, this is the familiar `Omega(sqrt(ord))` scale, up
to the polynomial factor coming from `m`. For a *promised* cycle length `r`, the
standard birthday/adversary argument gives `Omega(sqrt(r))` up to lower-order
factors, matched by baby-step giant-step; this promised-cycle form is the sense
in which the literature quotes `Omega(sqrt(ord))`, and it is not the same
statement as Cleve's worst-case theorem.

This is a genuine lower bound, but its model is deliberately unstructured: the
algorithm sees only oracle answers, not the binary representation of `a^x mod N`.
It does not apply to an algorithm that manipulates the residues arithmetically,
which is exactly what NFS and index-calculus methods do. It is not an
`L[1/3,c]` bound: for `r` of order `N` it is `exp(0.5 log N)`, far larger than
`L[1/3,1.90] = exp(O((log N)^{1/3}(log log N)^{2/3}))`.

### 2.2 The generic group: `Omega(sqrt(p))` is for discrete log, not order finding

Shoup's theorem is about discrete logarithm in a cyclic group of order `n` with
largest prime factor `p`: any generic algorithm needs `Omega(sqrt(p))` group
operations. Nechaev proved the related bound. This is the bound that is often
incorrectly transferred to order finding.

It does not transfer. In the generic group model, an algorithm computing an
element order can do more than compute one discrete log: it can combine order
information from several elements and use a bound on the group order.
Sutherland's thesis explicitly disproves the conjectured `Omega(sqrt(N))` lower
bound for generic element-order computation:

- a generic element-order algorithm with complexity `o(N^{1/2})`;
- `O((N/log log N)^{1/2})` when the element order `N` is prime;
- `O(N^{1/3})` for nearly half of the possible element orders `N`;
- subexponential time in the element-order parameter `N` when only one success
  in a random sequence of problems is required (this is still far above any
  `L[1/3,c]` in the bit length `b`).

In the unknown-order generic group model, the algorithm sees group elements as
opaque labels and is not given the group order (it may use a bound on `|G|`).
Hhan's 2024 re-proof gives a matching generic lower bound for the **group-order
problem** in that model:

```
Omega(|G|^{1/3})
```

group operations (prime-order case, Theorem 4.1; the RSA-group case is his
Theorem 4.2). That is a bound for recovering the group order, not a theorem about
the element order `ord_N(a)`. For `(Z/NZ)^*`, the group-order problem is
recovering `phi(N)`, which is equivalent to factoring; Shor's subroutine is the
element-order problem `ord_N(a)`. Sutherland's element-order algorithms beat
`sqrt(N)`, so no `Omega(sqrt(ord))` element-order theorem follows from these
generic-group results.

For the Shor setting, the relevant worst case (for example balanced semiprimes)
has `ord_N(a)` of order `N` up to polynomial factors. The proved generic
group-order lower bound is `exp((1/3) log N)` at that scale, and
Sutherland's element-order algorithms are `O(N^{1/3}) = exp((1/3) log N)` in the
cases where they achieve that bound. Both are far above `L[1/3,1.90]`. The known
generic element-order algorithms therefore do not reach `1.90`; a `1.90`
algorithm would have to leave the black-box/generic regime or improve
substantially on Sutherland's methods. We do not claim a lower bound excluding a
future generic element-order algorithm at `1.90`; the proved generic lower bound
is for the group-order problem.

### 2.3 What this does and does not settle

The black-box and generic bounds are **restricted-model** lower bounds. They
explain why a purely black-box (oracle-only) dequantization of Shor is
impossible, and why the known generic-group order algorithms are far above
`L[1/3]`. They do **not** rule out an arithmetic algorithm that uses the binary
representation of `Z_N`, smoothness, or number-field structure, and the generic
group-order lower bound does not directly exclude a better generic element-order
algorithm. In the standard binary RAM model, the strongest general lower bound
for order finding or factoring remains `Omega(log N)`.

There is no theorem of the form "order finding requires `L[1/3,c]` for some
`c > 0`", and none of the form "no classical order-finding algorithm beats
`1.90`". The black-box bounds are not such theorems.

---

## 3. Can a classical order-finding algorithm beat `L[1/3,1.90]`?

### 3.1 What is known

The order-finding algorithms that use factoring as a subroutine inherit its
constants through §1; the direct black-box and generic algorithms are listed
separately:

| Method | Cost | Status |
|---|---|---|
| Factor with MNFS, then compute the order from the factorization | `L[1/3,1.9018836...]` | heuristic; best published per-input general-`N` algorithm constant |
| Factor with Lenstra--Pomerance, then compute the order | `L[1/2,1]` | proved expected time |
| Generic element-order algorithm (Sutherland) | `o(sqrt(N))`; `O(N^{1/3})` for many `N` | proved, but `exp(Omega(b))`, far above `L[1/3,1.90]` |
| Baby-step giant-step / Pollard rho | `O(sqrt(r)) <= O(sqrt(N))` | proved, `exp(0.5 log N)` |
| Quantum Shor | `poly(log N)` | `BQP`, not classical |

No classical order-finding algorithm with `c < 1.90` is known. No classical
factoring algorithm with `c < 1.90` is known either, and by §1.3 these are the
same statement up to polynomial factors.

Repository-internal cost models that display numbers below `1.90` (for example
the sparse-LA accounting lever) are not established algorithms; they are
conditional or model-relative cost calculations. The published per-input
general-`N` record remains `1.9018836...`, and the r44 conditional upper bound is
`1.9431417...`, above `1.90`. If a repo-internal model were realized as a correct
factoring algorithm below `1.90`, the equivalence theorem would immediately give
an order-finding algorithm at the same constant. Until then, it is not a known
algorithm in the sense used here.

### 3.2 What is not known

There is no lower bound excluding `c < 1.90` for order finding or factoring. The
strongest published framework lower bound for factoring is `1.526286` in the
standard NFS/tower framework (Zhu--Lv--Liu 2026), far below `1.90`; it does not
exclude MNFS `1.9019`, let alone a hypothetical `1.90` algorithm. The single-field
terminal accounting floor `1.922999` is not a lower bound on factoring; it is a
floor inside one cost model.

A proof that every classical order-finding algorithm needs `c >= 1.90` would be
a proof that every classical factoring algorithm needs `c >= 1.90`, by §1.3.
That would be a major complexity-theoretic result. No technique currently
available proves such a thing; the generic and black-box bounds are far above
`1.90` but apply only to restricted models.

### 3.3 The precise answer

- **Can any classical order-finding algorithm beat `1.90`?** Not known; no such
  algorithm is established in the literature. The best published constant is
  `1.9018836...` (heuristic), inherited from MNFS.
- **Is it provably impossible?** No. No general lower bound rules it out.
- **Is it a weaker target than beating `1.90` for factoring?** No. By the
  equivalence theorem, it is the same target up to polynomial factors.

The honest one-sentence answer is:

> There is no known classical order-finding algorithm below `1.90`, and no known
> theorem that one is impossible; by the order-finding/factoring equivalence, a
> `1.90` order-finding algorithm would be a `1.90` factoring algorithm.

---

## 4. The ERH/theta-model result: what it does and does not give

### 4.1 What the AxiomMath repository proves

The AxiomMath `erh-totally-real` repository describes a Lean 4 formalization of
the following statement:

> The Dedekind zeta function of every totally real number field, and more
> generally the L-function of every norm-composed Dirichlet character over a
> totally real or CM field, has no zeros with real part greater than `1/2`.

The README states that the proof is conditional on three published theorems,
which enter as axioms:

- X. Yuan and S.-W. Zhang, *On the averaged Colmez conjecture*, Ann. of Math.
  187 (2018), Theorem 1.1;
- S. Dasgupta and M. Kakde, *On the Brumer--Stark conjecture*, Ann. of Math. 197
  (2023), Theorem 1.3;
- S. Dasgupta, M. Kakde, J. Silliman and J. Wang, *The Brumer--Stark conjecture
  over Z*, arXiv:2310.16399, Theorem 1.1.

The main Lean theorems are `totallyReal_normTwist`,
`totallyReal_poleRemovedZeta`, `totallyReal_uniformSign`, `cm_normTwist`,
`cm_poleRemovedZeta`, `centralConj_normTwist`, and
`centralConj_poleRemovedZeta`. The selected endpoint is
`ERH.main_of_thetaModel_cubicalSections`. The `ERH.ThetaModel` object is the
Lean structure used by the proof (theta/CM data). It is **not** a model of
computation, and the name "theta model" should not be read as a computational
model.

This is an analytic nonvanishing theorem. It is conditional, and it is not the
full ERH for all number fields: the repository's scope is totally real fields,
CM fields, norm-composed Dirichlet characters, uniform-sign ray-class
characters, and the central-conjugation extension. The repository explicitly
says it does not prove the three cited theorems.

### 4.2 Why nonvanishing is not an order-finding algorithm

There is no known implication from

```
L(s, chi) != 0 for Re(s) > 1/2
```

to an algorithm that computes `ord_N(a)`. The two statements live in different
worlds:

- nonvanishing is a statement about the zeros of an analytic function;
- order finding is a computation of a group-theoretic invariant of `a` in
  `(Z/NZ)^*`.

Zero-free regions do help *some* algorithmic steps: they bound the least prime
in an arithmetic progression, the least quadratic nonresidue, and the size of
witnesses. Those bounds can make a reduction deterministic or effective. They do
not supply the order itself. Even a full proof of ERH is not known to imply
`factoring in P`; what it gives is deterministic polynomial-time factoring
**from `phi(N)` or from an order multiple** (Miller; Bach), and computing that
input is the hard part.

The ERH/theta-model result therefore does not:

- compute `ord_N(a)`, `phi(N)`, or `lambda(N)`;
- produce a factoring witness;
- dequantize Shor or the abelian hidden subgroup problem;
- change the `Omega(|G|^{1/3})` generic group-order bound or the
  `Omega(sqrt(r))` orbit bound;
- change the MNFS constant `1.9018836...` or the Lenstra--Pomerance `L[1/2,1]`
  bound;
- provide a new relation source for NFS.

The hard input is the order multiple or the totient. A full `phi(N)` is
equivalent to factoring under randomized polynomial-time reductions (and
deterministic under ERH); an order-multiple oracle is sufficient for factoring
through Bach's reduction. The ERH theorem supplies witnesses and zero-free
regions, not the multiple.

At most, it can derandomize or make effective a reduction that already has the
order multiple. For example, with an order-multiple oracle, Miller's/Bach's
reduction becomes deterministic under ERH; the ERH theorem supplies the
small-witness bounds. But the oracle is exactly what is missing. The
`L[1/3,c]` cost of producing the multiple is untouched.

### 4.3 Does ERH change the lower bound?

No. The black-box lower bounds are information-theoretic or model-theoretic
statements about what an algorithm can learn from oracle answers or generic
group operations. They do not depend on the location of L-function zeros. A
proof of ERH, even unconditional and for all fields, would not weaken
`Omega(sqrt(r))` in the orbit model or `Omega(|G|^{1/3})` for the group-order
problem in the unknown-order generic group model. It also would not create an
`L[1/3,c]` lower bound for arithmetic algorithms.

### 4.4 Does ERH change the `1.90` question?

No. It does not give an algorithm with a smaller constant. It does not give an
algorithm at all for the hard step. The best per-input general-`N` classical
constant remains `1.9018836...` (heuristic) and the best proved general bound
remains `L[1/2,1]`.

The correct way to use the ERH result in this program is as an **analytic
input**: it can justify small witnesses, prime densities, and deterministic
reductions. It is not a dequantization of order finding.

---

## 5. Structural assumptions that would be needed

The following table separates the possible routes. "Sufficient" means sufficient
to beat `L[1/3,1.90]` for general `N`; "status" means whether any such algorithm
or theorem is known.

| Assumption | What it would give | Status | Relation to the lower bounds / ERH |
|---|---|---|---|
| Classical `poly(log N)` order algorithm or oracle | factoring in `BPP`; full dequantization of Shor; cost `poly(log N)`, below every `L[1/3,c]` | open | orbit/generic bounds only exclude oracle-only or generic algorithms; ERH does not supply it |
| Classical order-multiple oracle: a nonzero multiple of `ord_N(a)` with `poly(log N)` bits, in `poly(log N)` time | factoring in `BPP` via Bach/Miller; deterministic under ERH | open | ERH makes the reduction deterministic but does not produce the multiple |
| `phi(N)` or `lambda(N)` oracle | factoring in polynomial time beyond the oracle (Miller; Bach); deterministic under ERH | open; computing the value is equivalent to factoring | ERH supplies witnesses, not the value |
| Dequantized abelian HSP over `Z` or `Z_N`, using the binary representation | order finding; hence factoring | open; no known technique | black-box lower bound against oracle-only HSP; Tang-style dequantization is for quantum linear algebra, not HSP |
| Number-field-specific order algorithm at `L[1/3,c<1.90]` (class groups, units, L-values, ...) | a new factoring record by §1.3 | speculative; no known route | ERH nonvanishing does not provide the relation source or the group computation |
| Classical discrete-log algorithm in `Z_N^*` at `L[1/3,c<1.90]` | a major breakthrough in a different problem; not known to imply factoring directly | open; generic DL bound `Omega(sqrt(p))` | Shoup's bound is for DL, not order finding; ERH does not give it |
| Proof that every classical order-finding/factoring algorithm has `c >= 1.90` | a negative answer to the question | open; no technique | black-box bounds are above `1.90` but restricted; NFS framework floor is `1.526` |

### 5.1 The strongest sufficient assumption

A classical `poly(log N)` order oracle is the cleanest sufficient assumption. It
is exactly the dequantization of Shor's order-finding subroutine. With it,
factoring is in `BPP` by §1.1, and the entire `L[1/3]` discussion disappears:
the cost is `poly(log N)`, below every `L[1/3,c]`. No such oracle is known, and
the black-box lower bounds say that an oracle-only construction cannot exist. A
dequantization would therefore have to be non-black-box: it would have to use the
arithmetic representation of `a^x mod N`, not just query answers.

### 5.2 Weaker sufficient assumptions

An order-multiple oracle is weaker than an exact order oracle but still enough:
Bach's reduction and Miller's splitting use any nonzero multiple of the order
(see `order-and-crt-reductions.md`). A `phi(N)` or `lambda(N)` oracle is also
enough. Randomized polynomial-time factoring from `sigma(N)` or other divisor
sums is known (Bach--Miller--Shallit), but those are different oracle inputs,
not an order-finding algorithm. Under ERH, the totient/order-multiple
reductions are deterministic and polynomial beyond the oracle. The
ERH/theta-model theorem can supply the analytic hypotheses for the reduction,
but it cannot supply the multiple or the totient. So these are conditional
statements of the form

```
(order multiple or phi(N) oracle) + ERH  =>  factoring in polynomial time,
```

not algorithms for general `N`.

### 5.3 The number-field-specific route

A number-field-specific order algorithm would try to compute a multiple of
`ord_N(a)` from class-group, unit-group, or L-value data. This is a legitimate
speculative direction, but:

- no such algorithm is known at `L[1/3,c<1.90]`;
- by §1.3, any such algorithm would already be a factoring algorithm at the
  same constant, so it would be a new factoring record, not a separate
  order-finding advance;
- ERH nonvanishing bounds class numbers and prime densities, but it does not
  compute class groups or unit groups, and it does not produce the relation
  source that NFS/class-group methods need.

The ERH result is therefore not a shortcut through this route. It may improve
the *analysis* of an existing route, but not the route itself.

### 5.4 What would not be enough

- **A proof of ERH alone.** It does not give an order algorithm, a totient, or a
  factoring witness.
- **A proof of L-function nonvanishing in a wider strip.** Same reason: zeros
  are not orders.
- **A generic-group algorithm.** Sutherland's element-order bounds
  (`O(N^{1/3})` for many `N`, `O(sqrt(N/log log N))` for prime element order) are
  `exp(Omega(b))`, far above `L[1/3,1.90]`; the proved generic lower bound is
  `Omega(|G|^{1/3})` for the group-order problem, not for element order.
- **A Tang-style dequantization of quantum linear algebra.** Those algorithms
  dequantize low-rank linear algebra and recommendation systems, not the abelian
  hidden subgroup problem. No analogous dequantization of Shor's order finding
  is known.
- **An algorithm for special `N`** (SNFS-form, Carmichael numbers, etc.). The
  question is general `N`; special-family algorithms do not give a general
  constant.
- **A faster way to verify or use an order once given.** The hard part is
  finding the order, not checking it.

---

## 6. Claim ledger

| Claim | Status | Model / source |
|---|---|---|
| Shor reduces factoring to order finding in quantum polynomial time | theorem | Shor 1994/1997 |
| Factoring and order finding are randomized polynomial-time equivalent | theorem; reductions in §1 | Shor; Bach; Miller |
| A classical `poly(log N)` order oracle puts factoring in `BPP` | theorem, conditional on the oracle | §1.1 |
| An order-multiple oracle plus ERH gives deterministic polynomial-time factoring | theorem, conditional on the oracle and ERH | Bach; Miller; `order-and-crt-reductions.md` |
| Classical unstructured orbit/period finding needs `Omega(sqrt(r))` queries (promised cycle length) | standard birthday/adversary bound; Cleve's formal theorem is `Omega(sqrt(2^n/m))` | Cleve 1999, quant-ph/9911124 |
| Generic discrete log needs `Omega(sqrt(p))` group operations | theorem | Nechaev 1994; Shoup 1997 |
| Generic unknown-order **group-order** finding needs `Omega(|G|^{1/3})` group operations | theorem | Sutherland 2007; Hhan 2024, Theorem 4.1 |
| Generic element-order finding needs `Omega(sqrt(ord))` group operations | **false / no such theorem**; Sutherland gives `o(sqrt(N))` element-order algorithms | Sutherland 2007 |
| The conjectured `Omega(sqrt(N))` generic element-order bound is true | **false** | Sutherland 2007 |
| No classical order-finding algorithm with `c < 1.90` is known | none known; existence open | §3 |
| No classical factoring algorithm with `c < 1.90` is known | none known; existence open | §3; `factoring-lower-bounds.md` |
| No lower bound rules out `c < 1.90` for order finding or factoring | none known; strongest general bound is `Omega(log N)` | §2.3; `factoring-lower-bounds.md` |
| AxiomMath ERH/theta-model proves nonvanishing (conditionally) | theorem, conditional on three published inputs | `AxiomMath/erh-totally-real`; Yuan--Zhang; Dasgupta--Kakde; DKSW |
| AxiomMath ERH/theta-model gives an order-finding algorithm | **not implied**; no such algorithm | §4 |
| ERH changes the black-box order-finding lower bound | **no** | §4.3 |
| ERH changes the `L[1/3,1.90]` landscape | **no** | §4.4 |
| Best published per-input general-`N` algorithm constant | `1.9018836...` (MNFS, heuristic) | `faster-factoring-landscape.md` |
| Best proved general factoring bound | `L[1/2,1]` unconditional expected (Lenstra--Pomerance) | `factoring-lower-bounds.md` |
| Published NFS/tower framework lower bound | `1.526286` | Zhu--Lv--Liu 2026; `factoring-lower-bounds.md` |

---

## 7. Consequences for this program

1. **The classical ledger is untouched.** If the goal is a per-input general-`N`
   constant below `1.9018836...`, the levers remain relation collection and
   sparse linear algebra, as in `sub-190-survey.md`. Dequantizing Shor would be
   a much larger breakthrough than a constant improvement: it would put
   factoring in `BPP`, not merely lower `c`.

2. **Do not cite `Omega(sqrt(ord))` as a general order-finding barrier.** It is
   a black-box orbit bound, not a generic-group element-order theorem. The
   proved generic unknown-order bound is `Omega(|G|^{1/3})` for the group-order
   problem, while Sutherland's element-order algorithms beat `sqrt(N)`. Shoup's
   `Omega(sqrt(p))` is for discrete logarithm. These distinctions matter when
   comparing models.

3. **Do not cite ERH nonvanishing as an order-finding algorithm.** The
   AxiomMath result is an analytic theorem about zeros, conditional on three
   published inputs. It does not compute orders, totients, or factors. It can
   make a reduction deterministic, but it does not supply the hard input.

4. **The structural target is non-generic arithmetic.** Any algorithm at
   `L[1/3,1.90]` must exploit the binary representation of `Z_N` (or improve
   substantially on the known generic methods). Black-box orbit methods are
   provably too slow in their model; the known generic-group algorithms are far
   above `1.90`, although there is no matching lower bound for generic
   element-order algorithms. That is the regime of NFS, ECM, and class-group
   methods, not the regime of a black-box dequantization of the HSP.

5. **If someone claims a theta-model dequantization, ask for the algorithm.**
   The required output is an explicit `ord_N(a)`, or a polynomial-bit multiple
   of it, or `phi(N)`/`lambda(N)`, with a stated cost. Nonvanishing of an
   L-function is not that output.

---

## 8. References

### Order finding, factoring, and reductions

- P. Shor, *Polynomial-time algorithms for prime factorization and discrete
  logarithms on a quantum computer*, SIAM J. Comput. 26 (1997); arXiv:quant-ph/9508027.
- R. Cleve, *The query complexity of order-finding*, Inf. Comput. 192 (2004);
  arXiv:quant-ph/9911124.
- M. Hhan, *A new approach to generic lower bounds: classical/quantum MDL,
  quantum factoring, and more*, arXiv:2402.11269 (2024).
- V. I. Nechaev, *Complexity of a determinate algorithm for the discrete
  logarithm*, Math. Notes 55 (1994), 165--172.
- V. Shoup, *Lower bounds for discrete logarithms and related problems*,
  EUROCRYPT 1997, https://www.shoup.net/papers/dlbounds1.pdf.
- A. V. Sutherland, *Order computations in generic groups*, PhD thesis, MIT,
  2007, https://math.mit.edu/~drew/sutherland-phd.pdf.
- A. V. Sutherland, DSpace abstract and download:
  https://dspace.mit.edu/entities/publication/6a06e19b-9c0b-4464-a866-8208a3f194f9.
- A. K. Lenstra and C. Pomerance, *A rigorous time bound for factoring
  integers*, J. Amer. Math. Soc. 5 (1992).
- D. Coppersmith, *Modifications to the number field sieve*, J. Cryptology 6
  (1993). MNFS constant `1.9018836...`.
- A. K. Lenstra, H. W. Lenstra, M. S. Manasse, and J. M. Pollard, *The number
  field sieve*, 1993.
- J. M. Pollard, *Theorems on factorization and primality testing*, 1974;
  baby-step giant-step and rho methods.
- Y. Zhu, C. Lv, and J. Liu, *On the complexity formulae of the number field
  sieve and its variants*, Des. Codes Cryptogr. 94, 51 (2026),
  https://doi.org/10.1007/s10623-025-01788-5. The `1.526286` NFS/tower
  framework lower bound.

### Order multiples, totients, and ERH reductions

- E. Bach, *Discrete logarithms and factoring*, Technical Report CSD-84-186,
  UC Berkeley, 1984.
- G. L. Miller, *Riemann's hypothesis and tests for primality*, J. Comput.
  System Sci. 13 (1976).
- E. Bach, G. Miller, and J. Shallit, *Sums of divisors, perfect numbers and
  factoring*, SIAM J. Comput. 15 (1986).
- The repository note `order-and-crt-reductions.md` for the order-multiple
  contracts and the Bach/Miller reductions.

### The AxiomMath ERH/theta-model formalization

- AxiomMath, `erh-totally-real`, https://github.com/AxiomMath/erh-totally-real.
  The README, `main.lean`, and `external.lean` give the exact theorem names,
  scope, and the three literature inputs.
- X. Yuan and S.-W. Zhang, *On the averaged Colmez conjecture*, Ann. of Math.
  187 (2018), Theorem 1.1.
- S. Dasgupta and M. Kakde, *On the Brumer--Stark conjecture*, Ann. of Math.
  197 (2023), Theorem 1.3.
- S. Dasgupta, M. Kakde, J. Silliman, and J. Wang, *The Brumer--Stark
  conjecture over Z*, arXiv:2310.16399, Theorem 1.1.

### Repository context

- `research/quantum-alternative-models.md` for the model/accounting survey.
- `research/faster-factoring-landscape.md` for the `1.923`/`1.9019` constants.
- `research/factoring-lower-bounds.md` for the lower-bound typology and the
  `1.526286` NFS/tower framework bound.
- `research/sub-190-survey.md` for the classical ledger and the relation
  collection/linear algebra levers.

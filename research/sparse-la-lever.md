# Sparse linear algebra as a lever below `1.90`: the GNFS/MNFS ledger and the `ω`-curve

**Status.** This note derives the linear-algebra row of the NFS ledger when
the dependency finder is allowed an exponent `ω < 2`. The algebra is
elementary. The NFS relation-supply and smoothness inputs are the usual
heuristics (H1–H3), so even the baseline `1.9019` is not a proved factoring
bound. The only genuinely new object is a **sparse `F_2` solver with exponent
`ω_s < 2`**; no such solver is known or proved. The often-quoted `1.86` is a
conditional model output for `ω_s = 5/3`, not a consequence of the dense
matrix-multiplication exponent being below `2`.

The short answer:

- **Dense matrix-multiplication exponent `ω_d < 2` does not lower the NFS
  linear-algebra row.** The NFS matrix is sparse, with `n = L[β]` columns and
  `nnz = n^{1+o(1)}`. Wiedemann already solves it in `n^{2+o(1)}`; a dense
  `n^{ω_d}` algorithm must materialise `n^2` entries, so its time and memory
  are `L[2β]`. The row remains `2β`.
- **A sparse `F_2` solver with exponent `ω_s < 2` would lower the row to
  `ω_s β`.** In the MNFS ledger this gives the curve derived below:
  `C_MNFS(2) = 1.9018836…`, `C_MNFS(1.9) = 1.8870170…`,
  `C_MNFS(1.8) = 1.8718761…`, and a floor
  `C_MNFS(5/3) = (3125/486)^{1/3} = 1.8595360…`.
  Every `ω_s < 1.9872302…` beats `1.90`; the curve is flat at
  `1.859536…` below `5/3`. The threshold is not `1.67`.
- **GNFS is unchanged.** If one *forces* the LA row to bind, its ledger
  gives `C_G^{bind}(ω_s) = (4ω_s^4/(9(ω_s-1)^2))^{1/3}`, which is
  minimised at `ω_s = 2`. For `ω_s < 2` this candidate is above `1.923`,
  so the optimal GNFS strategy keeps the `ω_s=2` cutoffs and leaves the LA
  row slack: `C_GNFS(ω_s) = 1.9229994…` for all `ω_s ≤ 2`. The cheaper LA
  row is neutral, not harmful.
- **Other rows bind.** At `ω_s = ω_0 = (3+√17)/4 = 1.7807764…` the
  algebraic-test row joins the binding set; for `5/3 ≤ ω_s ≤ ω_0` all three
  cost rows tie. At `ω_s = 5/3` the value is `1.859536…`; for `ω_s < 5/3`
  the sieve and test rows bind, the LA row is slack, and the constant is
  **flat** at `1.859536…`. The LA lever alone therefore saturates at
  `1.8595`, not `1.90`.

---

## 1. Notation and the LA row in the ledger

Write

\[
H=\Lambda(N)=(\log N)^{1/3}(\log\log N)^{2/3},\qquad
D=\left(\frac{\log N}{\log\log N}\right)^{1/3},
\]

so that `log N = D^2 H` and `H = D log log N`. A coefficient `c` means a
factor `exp((c+o(1))H) = L_N[1/3,c]`.

The MNFS parameters are

\[
d=\delta D,\quad A=L[\alpha],\quad B_1=L[\beta],\quad B_2=L[\gamma],\quad
r=L[\eta],\quad \eta=\beta-\gamma,
\]

with `0 < γ ≤ β ≤ 2α`. Here `A` is the sieve box, `B_1` the rational
smoothness bound, `B_2` the per-field algebraic bound, and `r` the number of
fan fields. Put

\[
\sigma:=\frac1\delta+\delta\alpha .
\]

The three per-target cost rows are

\[
R_{\rm scan}=2\alpha,\qquad
R_{\rm test}=\beta+\frac{\sigma}{3\gamma},\qquad
R_{\rm LA}=\omega_s\beta, \tag{1.1}
\]

where `ω_s` is the exponent of the dependency finder on an
`L[β]`-dimensional matrix. The relation-supply condition is

\[
2\alpha-\frac{1}{3\delta\beta}
\;\ge\;\gamma+\frac{\sigma}{3\gamma}. \tag{1.2}
\]

The ledger is the min–max

\[
\boxed{\;
C(\omega_s)=
\min_{\delta,\alpha,\beta,\gamma}
\max\left\{
2\alpha,\;\omega_s\beta,\;\beta+\frac{\sigma}{3\gamma}
\right\}
\;} \tag{1.3}
\]

subject to (1.2), `0 < γ ≤ β ≤ 2α`, `η = β-γ`. The phases are sequential,
so the total is the maximum of the rows, not their sum.

For GNFS there is one field, `η = 0`, the common cutoff is `b = γ = β`,
and the algebraic-test row is absorbed into the supply condition. The GNFS
ledger is

\[
C_G(\omega_s)=
\min_{\delta,\alpha,b}
\max\{2\alpha,\;\omega_s b\}
\quad\text{s.t.}\quad
2\alpha\ge b+\frac{2/\delta+\delta\alpha}{3b},
\quad 0<b\le2\alpha. \tag{1.4}
\]

Two points about (1.1) are important:

1. `β` is the **matrix dimension exponent**: the number of columns is
   `L[β]`. It is not a fixed number; it is re-optimised together with
   `α, γ, δ` when `ω_s` changes.
2. `R_LA = ω_s β` is a statement about a **sparse solver**. If the only
   available solver is Wiedemann/block Wiedemann, then `ω_s = 2` and
   `R_LA = 2β`, independent of the dense matrix-multiplication exponent.
   Section 3 makes this distinction precise.

---

## 2. The relation matrix: size, sparsity, memory

### 2.1 Size and column count

The rational columns are the primes up to `B_1`, so there are
`π(B_1) = L[β]` of them. In the fan, field `i` contributes `π(B_2) =
L[γ]` algebraic columns, and there are `r = L[η]` fields; their total is
`L[η+γ] = L[β]`. The total column count is therefore

\[
n=L[\beta]+L[\beta]=L[\beta]
\]

(the sum of two `L[β]` quantities is again `L[β]`; only the leading
constant doubles, which is `L[o(1)]` in the exponent). The number of
relations is `n + L[o(1)]`: just enough for a kernel, with a negligible
surplus for rank.

### 2.2 Sparsity

A relation is a pair `(a,b)` whose rational norm is `B_1`-smooth and whose
algebraic norm in one fan field is `B_2`-smooth. A smooth norm of size
`L[2/3,s]` has about

\[
\frac{\log X}{\log B}=\frac{s}{\beta}\,D
\]

prime factors. Since `D = (log N/log log N)^{1/3} = exp(o(H)) = L[o(1)]`,
the row weight is

\[
w=L[o(1)].
\]

Hence

\[
\operatorname{nnz}(M)=n\,w=L[\beta+o(1)].
\]

This is the crucial sparsity fact behind the `2β` row. If the matrix were
dense, `nnz = n^2 = L[2β]`, and Wiedemann would cost `n·nnz = L[3β]`; the
ledger row would be `3β`, not `2β`. The `2β` row is a statement about the
NFS matrix's sparsity, not about matrices in general.

Large-prime variations can add `L[o(1)]` nonzeros per row; they change
constants, not the exponent, under the standard model.

### 2.3 The MNFS block structure

The MNFS matrix has the form

\[
M=\begin{pmatrix}
R_1&A_1&0&\cdots&0\\
R_2&0&A_2&\cdots&0\\
\vdots&\vdots&&\ddots&\vdots\\
R_r&0&0&\cdots&A_r
\end{pmatrix},
\]

where `R_i` is the rational block of field `i` and `A_i` is its algebraic
block. Each row touches the rational columns and exactly one algebraic
block. The algebraic blocks are `L[γ]`-dimensional; the rational coupling is
`L[β]`-dimensional.

One might hope to solve the small algebraic blocks first and then a smaller
rational system. The counting does not give a free lunch: the aggregate
algebraic surplus is `L[β]`, not `L[o(1)]`, because the rational columns
`n_R = L[β]` must also be matched. The coupled rational system is again
`L[β]`-dimensional. No known block-aware solver improves the exponent below
`2β`; the standard ledger charges one `L[β]`-dimensional sparse solve. A
block-aware solver is a separate hypothesis, not part of the `ω_s` curve.

### 2.4 Memory

Wiedemann stores a few vectors of length `n` plus the sparse matrix:

\[
\text{memory}=O(n+\operatorname{nnz})=L[\beta].
\]

A dense method stores `n^2` entries:

\[
\text{memory}=L[2\beta].
\]

If memory is charged as a row in the ledger, write it as `ω_m β` with
`ω_m = 1` for Wiedemann and `ω_m = 2` for a dense method. The dense memory
row `2β` already pins the constant at `1.9019` even if the dense time row
were `ω_d β < 2β`. A useful sparse solver must have both
`ω_s < 2` and `ω_m < 2`; near-linear memory `ω_m = 1` is the natural
target.

---

## 3. What “`ω < 2`” can mean: dense MM versus sparse solver

There are two different exponents in circulation, and conflating them is the
main source of the `1.86` overclaim.

### 3.1 Dense matrix-multiplication exponent `ω_d`

Let `ω_d` be the exponent for multiplying two dense `n×n` matrices over a
field. The best proved bound as of late 2026 is

\[
\omega_d < 2.371177
\]

(Dupont et al., arXiv:2608.16884, improving the earlier `2.371339` of
Alman–Duan–Vassilevska Williams–Xu–Xu–Zhou). The conjectured value is
`ω_d = 2`; `ω_d < 2` is a major open problem. A 2026 unrefereed manuscript
claims `ω_d = 9/4` over every field with a Lean-checked proof replayed by a
third party; even if accepted, `9/4 > 2`, so it would rule out `ω_d < 2`,
not provide it. We do not rely on that claim.

Suppose, hypothetically, that `ω_d < 2`. Can we use it for the NFS matrix?
The matrix is sparse, with `nnz = n^{1+o(1)}`. A dense MM algorithm needs a
dense representation:

- writing down the dense matrix costs `n^2 = L[2β]` time and memory;
- the multiplication itself costs `n^{ω_d} = L[ω_d β]`;
- the total is `L[\max(2,ω_d)β] = L[2β]` because `ω_d < 2`.

If `ω_d > 2`, Wiedemann's `n^2` is better anyway. Thus the dense exponent
never improves the NFS row: the row is `2β` for every `ω_d`. The only way to
get `ω_d β < 2β` is a **sparsity-preserving** algorithm that avoids the
`n^2` dense intermediate. That is a sparse solver, not a dense MM algorithm.

### 3.2 Sparse-solver exponent `ω_s`

Let `ω_s` be the exponent of an algorithm that, given an `n×n` matrix over
`F_2` with `nnz = n^{1+o(1)}`, finds a nonzero kernel vector in time
`n^{ω_s+o(1)}` and memory `n^{1+o(1)}`, without densifying. Then and only
then is the ledger row

\[
R_{\rm LA}=L[\omega_s\beta].
\]

The known algorithms and their exponents are:

| Method | Time | Memory | `ω_s` | Status |
|---|---|---:|---:|---|
| Wiedemann (1986) | `O(n·nnz)=n^{2+o(1)}` | `O(n+nnz)` | `2` | proved, randomized |
| Block Wiedemann (Coppersmith 1994) | `O(n·nnz)=n^{2+o(1)}` | `O(nb+nnz)` | `2` | proved, randomized |
| Block Lanczos (Montgomery 1995) | `O(n·nnz)=n^{2+o(1)}` | `O(nb+nnz)` | `2` | proved, randomized |
| Sparse Gaussian elimination | fill-dependent; worst `n^3` | fill can be `n^2` | no `<2` bound | no subquadratic guarantee |
| Structured elimination + Wiedemann | reduces constants/core | core-dependent | `2` in the exponent | practical; no proven sub-`2` core bound |
| Dense fast MM (`ω_d`) | `n^{ω_d}` + `n^2` densify | `n^2` | `2` effectively | `ω_d<2` unproved; memory pins `2β` |
| **Hypothetical sparse solver** | `n^{ω_s}`, `ω_s<2` | `n^{1+o(1)}` | `<2` | **no such solver known/proved** |

The subquadratic part of block Wiedemann (Thomé 2002) accelerates the
Berlekamp–Massey/linear-generator step, but the dominant cost is the
`O(n)` matrix–vector products, each `O(nnz)`, so the total remains
`n^{2+o(1)}`. Block size buys parallelism and word packing (32 or 64 bits at
a time), not an exponent below `2`.

Sparse Gaussian elimination can be very fast on structured matrices, and
structured Gaussian elimination is the practical first step in NFS. But
fill-in can be `Θ(n^2)` in the worst case, and no known elimination order
gives a subquadratic bound for random-like sparse matrices. A subquadratic
sparse solver would be a breakthrough in sparse linear algebra; it is not a
consequence of fast dense MM.

### 3.3 The exact assumption

> **(S) Sparse-`F_2` kernel solver.** There is a randomized algorithm
> `A` with the following property. For every `n×n` matrix `M` over `F_2`
> with `nnz(M)=n^{1+o(1)}`, given `M`, `A` outputs a nonzero
> `x ∈ F_2^n` with `Mx=0` (or a left-kernel vector) with probability at
> least `1-1/n`, in time `n^{ω_s+o(1)}` bit operations and memory
> `n^{1+o(1)}` bits, for some constant `ω_s<2`. The bound must hold for the
> NFS matrix distribution (or be proved for all such sparse matrices).

Wiedemann satisfies (S) with `ω_s=2`, not `<2`. No algorithm is known or
proved to satisfy (S) with `ω_s<2`. A dense `ω_d<2` algorithm does not
satisfy (S): it needs `n^2` memory and `Ω(n^2)` time to densify.

A **practical** `ω_s<2` solver is a stronger requirement than (S): it must
also have constants and memory behaviour that beat block Wiedemann/Lanczos
at realistic NFS sizes, not merely a better asymptotic exponent. No such
solver is known.

---

## 4. GNFS: the lever does not help

For GNFS, use (1.4). The `ω_s=2` optimum is
`α=b=0.9614997…`, `δ=1.44225…`, with `2α=2b=1.9229994…` and the
supply tight. For any `ω_s<2` the **same parameters are feasible**: the
supply does not involve `ω_s`, and the cost becomes
`max(2α, ω_s b)=2α=1.9229994…` because `ω_s b<2b`. Hence
`C_GNFS(ω_s) ≤ 1.9229994…`.

Conversely, the GNFS supply floor is independent of `ω_s`. Minimising
`b+(2/δ+δα)/(3b)` over `b` and `δ` (the standard GNFS
calculation, with the supply-optimal `b` equal to `α` at the joint
optimum) gives

\[
2\alpha\ge \left(\frac{64}{9}\right)^{1/3}=1.9229994\ldots,
\]

so `max(2α,ω_s b) ≥ 1.923` for every feasible point. Therefore

\[
\boxed{\;C_GNFS(\omega_s)=\left(\frac{64}{9}\right)^{1/3}
=1.9229994\ldots\quad(\omega_s\le2).\;} \tag{4.1}
\]

The cheaper LA row is simply left slack.

It is instructive to see what happens if one **forces** the LA row to bind.
Set `2α=ω_s b=C`, so `α=C/2`, `b=C/ω_s`. The supply becomes

\[
C\left(1-\frac1{\omega_s}\right)
\ge \frac{2\omega_s}{3y}+\frac{\omega_s y}{6C},
\qquad y=\delta C.
\]

The right side is minimised at `y=2√C`, with value `2ω_s/(3√C)`. Hence

\[
C^{3/2}\ge \frac{2\omega_s^2}{3(\omega_s-1)},
\qquad
C_G^{\rm bind}(\omega_s)^3=\frac{4\omega_s^4}{9(\omega_s-1)^2}. \tag{4.2}
\]

At `ω_s=2` this is `(64/9)^{1/3}=1.9229994…`. For `ω_s<2` it is **larger**
than `1.923`:

| `ω_s` | true `C_GNFS` | binding-LA candidate `C_G^{\rm bind}` | Comment |
|---:|---:|---:|---|
| `2.0` | `1.9229994` | `1.9229994` | LA binds |
| `1.9` | `1.9229994` | `1.9265589` | LA slack; candidate not used |
| `1.8` | `1.9229994` | `1.9389912` | LA slack |
| `1.7` | `1.9229994` | `1.9639889` | LA slack |
| `1.6` | `1.9229994` | `2.0075435` | LA slack |

The interpretation is important. At `ω_s=2` the GNFS sieve and LA rows tie,
but the **supply** constraint is the real obstruction. Forcing the LA row to
bind lets the common cutoff `b` rise (`b=C/ω_s`), and the rational plus
algebraic smoothness cost rises faster than the LA saving. The optimal GNFS
strategy is therefore to ignore the cheaper LA row and keep the `ω_s=2`
cutoffs. GNFS neither benefits nor is harmed; the `1.86` route is an
**MNFS** route, not a GNFS route.

---

## 5. MNFS: the `ω_s`-curve

For MNFS, use (1.3). Set

\[
2\alpha=C,\qquad \omega_s\beta=C,\qquad
\alpha=\frac C2,\qquad \beta=\frac{C}{\omega_s},
\qquad \gamma=t\beta=\frac{tC}{\omega_s}.
\]

Let `q = δC`, so `σ = 1/δ+δα = C/q+q/2`. The supply condition (1.2) becomes

\[
C-\frac{\omega_s}{3q}
\ge \frac{tC}{\omega_s}+\frac{\omega_s\sigma}{3tC}.
\]

Substituting `σ`, this is a quadratic inequality in `q`:

\[
\omega_s q^2
-6tC^2\left(1-\frac{t}{\omega_s}\right)q
+2\omega_sC(1+t)\le0. \tag{5.1}
\]

A real `q` exists iff the discriminant is non-negative:

\[
C^3\ge F(t):=
\frac{2\omega_s^4(1+t)}
     {9t^2(\omega_s-t)^2}. \tag{5.2}
\]

The test row is

\[
R_{\rm test}
=\beta+\frac{\sigma}{3\gamma}
=\frac{C}{\omega_s}+\frac{\omega_s\sigma}{3tC}
\le C. \tag{5.3}
\]

There are two branches.

### 5.1 Upper branch: test slack

If (5.3) is slack, the minimal `C` for fixed `t` is `F(t)^{1/3}`.
Differentiating `log F(t)` gives

\[
\frac{1}{1+t}-\frac2t+\frac2{\omega_s-t}=0
\iff
3t^2+(4-\omega_s)t-2\omega_s=0.
\]

The positive root is

\[
t_*(\omega_s)=\frac{\omega_s-4+\sqrt{\omega_s^2+16\omega_s+16}}{6},
\qquad
\boxed{\;C^3=F(t_*)\;}. \tag{5.4}
\]

At `ω_s=2`, `t_*=(√13-1)/3=0.8685171…`, and `F(t_*)` is the standard
MNFS value `(92+26√13)/27=6.8794197…`, whose cube root is
`1.9018836…`.

### 5.2 Lower branch: `5/3 ≤ ω_s ≤ ω_0`

The test becomes tight when `ω_s` drops below

\[
\omega_0=\frac{3+\sqrt{17}}{4}=1.7807764\ldots
\]

At `ω_0`, `t_* = ω_0-1 = (ω_0+1)/(2ω_0)`. For
`5/3 ≤ ω_s ≤ ω_0`, both the supply and the test bind. Eliminating `σ`
between (5.3) and the supply equality gives

\[
C^3=\frac{\omega_s^4}
{18(t\omega_s-1)(1-t)}. \tag{5.5}
\]

The right side is minimised by maximising
`(tω_s-1)(1-t)`, a downward parabola with maximum at

\[
t=\frac{\omega_s+1}{2\omega_s}.
\]

Substituting,

\[
\boxed{\;
C^3=\frac{2\omega_s^5}{9(\omega_s-1)^2}
\;},\qquad 5/3\le\omega_s\le\omega_0. \tag{5.6}
\]

At `ω_s=5/3` this gives the minimum

\[
C(5/3)=\left(\frac{3125}{486}\right)^{1/3}=1.85953597\ldots
\]

For `ω_s<5/3`, the expression (5.6) rises again. But it is no longer the
ledger: the `ω_s=5/3` parameters are feasible for every smaller `ω_s`. Their
LA row is `(5/3)β=1.859536…`, which only decreases as `ω_s` falls, while
the sieve and test rows stay at `1.859536…`. Hence

\[
\boxed{\;C(\omega_s)=1.85953597\ldots\quad(\omega_s\le5/3).\;} \tag{5.7}
\]

The rising part of (5.6) below `5/3` is the **binding-LA candidate**; it is
dominated by the plateau (5.7) and is not the true ledger. This is the
min–max monotonicity check: lowering the LA exponent cannot hurt, because
one can always keep the old parameters and leave the LA row slack.

The two branches (5.4) and (5.6) agree at `ω_0`, with
`C(ω_0)=1.8689328…`; (5.6) and the plateau agree at `5/3`.

### 5.3 The curve

The table gives the exact ledger values and the binding rows. `β, γ, δ, σ`
are the re-optimised parameters, not the `ω_s=2` values.

| `ω_s` | `C_MNFS` | `t` | `β` | `γ` | `δ` | `σ` | `R_test` | Binding rows |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `2.00000` | `1.9018836` | `0.86852` | `0.950942` | `0.825909` | `1.401753` | `2.046378` | `1.776851` | sieve = LA |
| `1.99000` | `1.9004089` | `0.86454` | `0.954979` | `0.825616` | `1.400803` | `2.044926` | `1.780595` | sieve = LA |
| `1.98723` | `1.9000000` | `0.86344` | `0.956105` | `0.825535` | `1.400540` | `2.044523` | `1.781639` | sieve = LA |
| `1.95000` | `1.8944838` | `0.84860` | `0.971530` | `0.824441` | `1.396983` | `2.039109` | `1.795971` | sieve = LA |
| `1.90000` | `1.8870170` | `0.82863` | `0.993167` | `0.822967` | `1.392162` | `2.031824` | `1.816134` | sieve = LA |
| `1.85000` | `1.8794817` | `0.80860` | `1.015936` | `0.821487` | `1.387290` | `2.024523` | `1.837423` | sieve = LA |
| `1.80000` | `1.8718761` | `0.78851` | `1.039931` | `0.820001` | `1.382365` | `2.017206` | `1.859932` | sieve = LA |
| `1.7807764` | `1.8689328` | `0.78078` | `1.049504` | `0.819428` | `1.380457` | `2.014388` | `1.868933` | sieve = LA = test (at `ω_0`) |
| `1.75000` | `1.8647405` | `0.78571` | `1.065566` | `0.837230` | `1.370013` | `2.007280` | `1.864740` | sieve = LA = test |
| `1.70000` | `1.8604243` | `0.79412` | `1.094367` | `0.869056` | `1.351865` | `1.997240` | `1.860424` | sieve = LA = test |
| `1.66667` | `1.8595360` | `0.80000` | `1.115722` | `0.892577` | `1.338866` | `1.991735` | `1.859536` | sieve = LA = test |
| `1.50000` | `1.8595360` | `0.80000` | `1.115722` | `0.892577` | `1.338866` | `1.991735` | `1.859536` | sieve = test (LA slack) |

For every `ω_s<5/3` the value is the same `1.8595360`, with the `5/3`
parameters; the LA row is slack. The table stops at the plateau.

An independent numerical min–max over `(α,β,γ,δ)` reproduces the same
values: `1.9018836` at `ω_s=2`, `1.8718761` at `1.8`, and the flat
`1.8595360` for `ω_s≤5/3`.

Two features are worth pointing out.

1. **The matrix grows as the solver gets faster.** At `ω_s=2`,
   `β=0.950942`. At `ω_s=1.8`, `β=1.039931`; at `ω_s=5/3`,
   `β=1.115722`. Using the old `β` and simply multiplying by `ω_s`
   would give `1.8·0.950942=1.7117` and `1.6667·0.950942=1.5849`, both
   far too optimistic. The correct values are `1.8719` and `1.8595`.
   The LA saving is partly spent on a larger matrix and a larger sieve.
2. **The fan grows as the solver gets faster.** `η=β-γ` is
   `0.125033` at `ω_s=2`, `0.170200` at `1.9`, `0.219930` at `1.8`, and
   `0.223145` at `5/3`. The cheaper LA makes a larger fan affordable; that
   is the mechanism by which the re-optimised MNFS curve drops.

---

## 6. Does `ω_s < 2` alone reach below `1.90`?

### 6.1 The threshold

On the upper branch, `C_MNFS(ω_s)=1.90` at

\[
\omega_{90}=1.98723018\ldots
\]

So in the hypothetical sparse-solver model, **every** `ω_s<1.9872302…`
puts MNFS below `1.90`: the curve decreases from `1.9018836…` at `ω_s=2`
to the plateau `1.8595360…` at `ω_s=5/3`, and stays there for all smaller
`ω_s`. There is no lower crossing; the rising part of the binding-LA
candidate (5.6) is dominated by the plateau. The improvement is very
front-loaded near `ω_s=2`: the gap from `1.9018836` to `1.90` is only
`0.0018836`, and a `0.64%` reduction in the sparse-solver exponent suffices
to close it.

The often-quoted `1.86` is not the threshold. It is the **floor** of the
curve, at `ω_s=5/3`:

\[
C_MNFS(5/3)
=\left(\frac{2(5/3)^5}{9(2/3)^2}\right)^{1/3}
=\left(\frac{3125}{486}\right)^{1/3}
=1.85953597\ldots
\]

At `ω_s=1.67` the value is `1.8596…`, essentially the floor. The survey's
"roughly `1.86` for `ω` near `1.67`" is therefore a correct description of
the **minimum**, not of the threshold.

### 6.2 Which rows bind

- **`1.7807764 < ω_s < 2`:** the sieve and LA rows bind;
  `R_test` is slack. The test row is `1.776851` at `ω_s=2`, `1.816134` at
  `1.9`, and `1.859932` at `1.8`.
- **`5/3 ≤ ω_s ≤ ω_0 = 1.7807764`:** all three rows bind. At
  `ω_s=ω_0`, `C=1.8689328…`; at `ω_s=5/3`, `C=1.8595360…`.
- **`ω_s < 5/3`:** the sieve and test rows bind; the LA row is slack.
  `C` is flat at `1.8595360…`. The test row is the obstruction; the LA
  lever has saturated.
- Making the LA solver arbitrarily fast (`ω_s → 1`) does **not** drive the
  constant below `1.8595`. The `5/3` solution remains feasible and its
  sieve/test rows stay at `1.859536…`.

Thus the LA lever alone can reach `1.8595`, but not below: once the LA row
is cheap enough, the algebraic-test/supply rows take over. To go below
`1.8595` one must also make the algebraic smoothness test cheaper (a
separate lever), change the relation source, or leave the NFS ledger.

### 6.3 Dense `ω_d < 2` is not enough

If `ω_d` is the dense matrix-multiplication exponent, none of the numbers in
§5 applies. The LA row remains `2β` (Section 3.1), so the constant remains
`1.9018836` for MNFS and `1.9229994` for GNFS. The `1.86` curve requires a
genuine sparse solver with `ω_s<2`, near-linear memory, and no densification.
This is the precise correction to the survey's phrasing.

---

## 7. Exact assumption and proof status

### 7.1 What is proved

| Statement | Status |
|---|---|
| Wiedemann finds a kernel vector in `O(n·nnz)=n^{2+o(1)}` time and `O(n+nnz)` memory over any field | **proved**, randomized |
| Block Wiedemann / block Lanczos have the same `n^{2+o(1)}` exponent; block size affects constants and parallelism | **proved**, randomized |
| Sparse Gaussian elimination has no subquadratic worst-case bound; fill-in can be `Θ(n^2)` | **proved/standard** (worst-case examples) |
| Dense MM best proved exponent `ω_d<2.371177` | **proved** (2026 preprint) |
| `ω_d<2` is open; `ω_d=2` is open | **open** |
| The ledger algebra (4.1), (5.4), (5.6), (5.7) | **elementary**, given the model |
| GNFS `1.922999…` and MNFS `1.901883…` | **heuristic** NFS constants, not proved factoring bounds |
| A sparse `F_2` solver with `ω_s<2`, near-linear memory | **not known, not proved** |

### 7.2 What is heuristic

The relation-supply condition (1.2), the Dickman smoothness probabilities,
the independence across the rational side and the fan fields, and the
rank/fruitfulness of the algebraic columns are H1–H3 of the Fan Factories
paper. They are not proved. Lee and Venkatesan prove a randomized
square-congruence at the MNFS constant under their assumptions; the
nontrivial-factor step is conditional. The `ω_s` curve inherits all of
these heuristics; it is not a proved factoring bound even if a sparse
solver were supplied.

### 7.3 What is hypothetical

The entire `ω_s<2` curve is hypothetical. The values

\[
1.8870170\ (ω_s=1.9),\quad
1.8718761\ (ω_s=1.8),\quad
1.8595360\ (ω_s=5/3)
\]

are **conditional model outputs**. They are not achieved by any known
algorithm. The baseline `1.9018836` is the best heuristic per-input
general-`N` constant in the published landscape; the best proved general
bound remains `L[1/2,1]` (Lenstra–Pomerance), and the claimed `L[1/3,105]`
manuscripts do not give a competitive constant.

### 7.4 Memory and sparsity caveats

- **Memory.** Wiedemann uses `L[β]` memory, so the `2β` time row is not
  memory-limited. A dense `ω_d<2` method uses `L[2β]` memory; if memory is
  charged, its constant is pinned at `1.9019` regardless of `ω_d`. A useful
  sparse solver must use `L[β]` (or at most `L[ω_sβ]`) memory.
- **Sparsity.** The `2β` row assumes `nnz=n^{1+o(1)}`. If the solver
  densifies, or if fill-in is `Θ(n^2)`, the row rises to `3β` or worse.
  The hypothetical solver must preserve the sparsity.
- **Practicality.** The best dense MM algorithms are galactic (huge
  constants, astronomical crossover sizes). The NFS LA needs a practical
  solver at realistic `n`; no practical `ω_s<2` solver is known. The
  qualifier "practical" makes the assumption stronger, not weaker.

---

## 8. Verdict

### 8.1 The constants

| Model | `ω_s` | Constant | Binding row | Status |
|---|---:|---:|---|---|
| GNFS | `≤2` | `1.9229994` | sieve (LA slack for `ω_s<2`) | heuristic; unchanged |
| MNFS | `2` | `1.9018836` | sieve = LA | heuristic NFS |
| MNFS, hypothetical sparse LA | `1.98723` | `1.9000000` | sieve = LA | hypothetical threshold |
| MNFS, hypothetical sparse LA | `1.9` | `1.8870170` | sieve = LA | hypothetical |
| MNFS, hypothetical sparse LA | `1.8` | `1.8718761` | sieve = LA | hypothetical |
| MNFS, hypothetical sparse LA | `5/3` | `1.8595360` | sieve = LA = test | hypothetical floor |
| MNFS, hypothetical sparse LA | `<5/3` | `1.8595360` | sieve = test (LA slack) | hypothetical plateau |
| MNFS, dense `ω_d<2` | — | `1.9018836` | sieve = LA (row `2β`) | dense row pinned at `2β` |
| MNFS, Wiedemann/block Wiedemann | `2` | `1.9018836` | sieve = LA | proved LA subroutine; heuristic NFS |
| General proved bound | — | `L[1/2,1]` | — | proved (Lenstra–Pomerance) |

### 8.2 The one-paragraph answer

The survey's claim is **conditionally correct but imprecisely stated**. A
*sparse* `F_2` solver with exponent `ω_s<2` would lower the MNFS ledger to
`1.8870` at `ω_s=1.9`, `1.8719` at `1.8`, and `1.8595` at `5/3`; every
`ω_s<1.98723` beats `1.90`, and the curve is flat at `1.8595` below `5/3`.
But the **dense** matrix-multiplication exponent `ω_d<2` does not lower the
row at all: the NFS matrix is sparse, Wiedemann already achieves `2β`, and a
dense method's `n^2` memory/time pins the row at `2β`. No sparse solver with
`ω_s<2` is known or proved. GNFS is unchanged at `1.923` even in the
hypothetical: the `ω_s=2` cutoffs remain optimal and the LA row is slack.
The `1.86` number is the floor of a conditional MNFS curve, not a theorem
and not a currently achievable constant.

### 8.3 What would change the answer

1. **A practical, proved sparse `F_2` solver with `ω_s<2` and
   `L[β]` memory.** Even `ω_s=1.98` would suffice for `<1.90`;
   `ω_s=5/3` gives the `1.8595` floor. This is the direct route.
2. **A block-aware MNFS solver.** The fan matrix has `r` algebraic blocks
   coupled by the rational columns. A solver that exploits this structure
   without densifying could in principle achieve a sub-`2β` row. No such
   algorithm is known; the counting in §2.3 suggests the rational coupling
   is still `L[β]`-dimensional.
3. **A cheaper algebraic-test row.** At `ω_s=5/3` the test row binds. If
   algebraic smoothness testing were cheaper (a separate lever), the floor
   could move below `1.8595` even with the same LA solver.
4. **A different relation source.** The LA lever is confined to the NFS
   ledger. A relation source with a smaller norm exponent would change the
   whole trade-off; that is outside this note.

A proof of `ω_d<2` for dense MM would **not** be enough; it would still
leave the sparse-solver exponent at `2`. A proof of `ω_d=2` would also not
be enough. The missing object is specifically a sparse `F_2` kernel solver.

---

## 9. Reproduction

The closed forms can be checked with:

```python
import math

def tstar(w):
    return (w - 4 + math.sqrt(w*w + 16*w + 16)) / 6

def C_MNFS(w):
    w0 = (3 + math.sqrt(17)) / 4
    if w >= w0:
        t = tstar(w)
        C = (2*w*w*(1+t) / (9*t*t*(1 - t/w)**2)) ** (1/3)
    elif w >= 5/3:
        t = (w + 1) / (2*w)
        C = (2*w**5 / (9*(w - 1)**2)) ** (1/3)
    else:
        # plateau: keep the 5/3 parameters, LA row slack
        return C_MNFS(5/3)[0], 4/5
    return C, t

def C_GNFS_bind(w):
    # value if the LA row is forced to bind; not the ledger for w<2
    return (4*w**4 / (9*(w - 1)**2)) ** (1/3)

C_GNFS = (64/9) ** (1/3)   # true ledger for all w <= 2

assert abs(C_MNFS(2.0)[0] - 1.9018836118) < 1e-9
assert abs(C_MNFS(1.9)[0] - 1.8870170) < 1e-6
assert abs(C_MNFS(1.8)[0] - 1.8718761) < 1e-6
assert abs(C_MNFS(5/3)[0] - (3125/486)**(1/3)) < 1e-12
assert abs(C_MNFS(1.5)[0] - (3125/486)**(1/3)) < 1e-12
assert abs(C_GNFS - C_GNFS_bind(2.0)) < 1e-12

# threshold C_MNFS(w) = 1.90
from scipy.optimize import brentq
w90 = brentq(lambda w: C_MNFS(w)[0] - 1.90, 1.9, 2.0)
print(w90)   # 1.987230179990531

# floor
print((3125/486)**(1/3))  # 1.859535972450471
```

The parameters in the table are obtained from

\[
\beta=\frac{C}{\omega_s},\quad
\gamma=t\beta,\quad
q=\delta C=
\begin{cases}
\dfrac{3tC^2(1-t/\omega_s)}{\omega_s}, & \omega_s\ge\omega_0,\\[1.2ex]
\dfrac{\omega_s^2}{3C(1-t)}, & 5/3\le\omega_s\le\omega_0,
\end{cases}
\]

and `σ = C/q+q/2` on the lower branch, `σ = 3γ^2` on the upper branch.
For `ω_s<5/3` the table uses the `ω_s=5/3` parameters
(`t=4/5`, `β=1.115722…`, `γ=0.892577…`, `δ=1.338866…`,
`σ=1.991735…`) and leaves the LA row slack.

---

## 10. References

- D. H. Wiedemann, “Solving sparse linear equations over finite fields”,
  *IEEE Trans. Inform. Theory* **32** (1986), 54–62.
- D. Coppersmith, “Solving homogeneous linear equations over `GF(2)` via
  block Wiedemann algorithm”, *Math. Comp.* **62** (1994), 333–350.
- P. L. Montgomery, “A block Lanczos algorithm for finding dependencies
  over `GF(2)`, in *EUROCRYPT 1995*.
- E. Thomé, “Subquadratic computation of vector generating polynomials and
  improvement of the block Wiedemann algorithm”, *J. Symbolic Comput.*
  **33** (2002), 757–775.
- C. Bouillaguet and C. Delaplace, “Sparse Gaussian elimination modulo `p`:
  an update”, *CASC 2016*.
- J. Alman, R. Duan, V. Vassilevska Williams, Y. Xu, Z. Xu, R. Zhou,
  “More asymmetry yields faster matrix multiplication”, *SODA 2025*,
  arXiv:2404.16349; and the 2026 improvement `ω_d<2.371177`,
  arXiv:2608.16884.
- D. Coppersmith, “Modifications to the number field sieve”,
  *J. Cryptology* **6** (1993), 169–180.
- J. Lee and R. Venkatesan, “Rigorous analysis of a randomised number field
  sieve”, *J. Number Theory* **187** (2018), 92–159, arXiv:1805.08873.
- K. Dvijotham et al., “Fan Factories: Multiple Number Fields in
  Factorization Factories and Batch NFS”, Google DeepMind working paper,
  5 Nov 2026.
- `research/sub-190-survey.md`, `research/sub-190-search.md`,
  `research/faster-factoring-landscape.md`,
  `research/coppersmith-mnfs-constant.md`,
  `research/mnfs-r44-combination.md` (the ledger conventions and the
  `1.9019` derivation used here).

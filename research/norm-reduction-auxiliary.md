# Reducing the algebraic norm: auxiliary polynomials, multiple sides, towers

**Status.** Model-relative investigation. It separates four things that are
often conflated: the *accounting* of an NFS terminal box, *elementary*
consequences of the resultant/Mahler bounds, *average-case* density theorems
over \(N\), and the *heuristic* Dickman/fan existence assumptions. No new
general-\(N\) algorithm below MNFS is claimed, and no existing edit, ledger or
Makefile is changed. The constant \(1.5262857\ldots\) is the heuristic SNFS
constant for special-form inputs; it is **not** a general-\(N\) bound.

The short answer is:

1. The algebraic norm is the \(L[2/3]\) quantity. Its coefficient height on
   the \(DH\) scale is \(A\); SNFS sets \(A=0\) and gives \(1.5263\), GNFS has
   \(A=1/\delta\) and gives \(1.9230\), and MNFS keeps \(A=1/\delta\) and gives
   \(1.9019\) by a *fan bonus*, not by a norm reduction.
2. **Auxiliary polynomials:** a degree-\(k\) mark has rational height
   \(k/\delta\) and resultant height \(kA+\delta v\). Its exact constant is
   \[
   C_k^{\rm mark}=\left(\frac{128k}{9(k+1)}\right)^{1/3},
   \]
   minimized at \(k=1\) (the linear mark, \(1.9230\)). This is the
   higher-dimensional NFS family; auxiliary polynomials are not a route to
   SNFS.
3. **Multiple algebraic sides:** with a shared root and all sides required
   smooth, the constant is
   \([32k(1+k)/9]^{1/3}\) (\(k=2\): \(2.7734\)); with OR semantics it is the
   MNFS fan at \(1.9019\); with separate boxes it is a maximum, hence no gain.
   The shared root forces \(N\mid\operatorname{Res}(f_i,f_j)\), which forces the
   height sum.
4. **Tower of fields:** the absolute norm is a property of the minimal
   polynomial, not of the tower used to compute it. Over \(\mathbb Q\) the
   constant is \(1.9230\); the finite-field tower gain needs a small base
   field, which \(\mathbb Q\) does not have.
5. **The obstruction:** the norm is \(L[2/3]\), the factor base is
   \(L[1/3]\). An extra congruence of size \(e^{qH}\) reduces the \(DH\)-height
   by \(q/D\) but costs \(q\) in density, so it is strictly counterproductive.
   The only free reduction is a small-height polynomial with a root
   \(N^{1/d}\); for almost all \(N\) such polynomials have density zero. The
   exact interpolation model is
   \[
   \boxed{C(h)=\left(\frac{32(1+h)}{9}\right)^{1/3}},
   \]
   where \(h=1\) is the generic base-\(m\) height and \(h=0\) is SNFS.

The rest of the note derives these statements and records what is proved,
what is average-case, and what is heuristic.

---

## 1. The norm ledger

Write
\[
H=(\log N)^{1/3}(\log\log N)^{2/3},\qquad
D=\frac{H}{\log\log N},\qquad
L[c]=e^{(c+o(1))H}.
\]
Then \(\log N=D^2H\), and \(DH=L[2/3]\). The field degree is
\(d=\delta D\). A relation box has \(|a|,|b|\le e^{vH}\). Let the rational
cutoff be \(e^{rH}\), the algebraic cutoff \(e^{aH}\), and the factor-base
exponent \(b=\max(r,a)\).

The two ordinary heights on the \(DH\) scale are
\[
\text{rational: }\frac1\delta,\qquad
\text{algebraic: }A+\delta v.
\tag{1.1}
\]
The rational height is \(1/\delta\) because the root \(m\) of the base-\(m\)
polynomial has \(\log m\asymp (\log N)/d=(1/\delta)DH\). The algebraic
coefficient height is \(e^{A DH}\); the box contributes \(e^{\delta v DH}\).
The Dickman losses are
\[
s_R=\frac{1}{3\delta r},\qquad
s_A=\frac{A+\delta v}{3a}.
\tag{1.2}
\]
The supply row is
\[
2v-s_R-s_A\ge b,
\tag{1.3}
\]
and the cost row is
\[
C\ge\max(2v,\,2b).
\tag{1.4}
\]
At the optimum \(v=b=C/2\). This is the same ledger as
`coppersmith-mnfs-constant.md` §1 and
`keybreak-asymmetric-terminal-budget.md`; the only new parameter is \(A\).

### 1.1 The interpolation constant

Put \(A=h/\delta\) with \(h\ge0\), and take the common cutoff
\(b=r=a\). Then (1.3) with \(v=C/2\) gives
\[
C-b\ge
\frac{1}{3\delta b}+\frac{h/\delta+\delta C/2}{3b}
=\frac{(1+h)/\delta+\delta C/2}{3b}.
\tag{1.5}
\]
AM–GM over \(\delta\):
\[
\frac{1+h}{\delta}+\frac{\delta C}{2}
\ge \sqrt{2(1+h)C}.
\tag{1.6}
\]
With \(b=xC\),
\[
C^{3/2}x(1-x)\ge \frac{\sqrt{2(1+h)}}{3}.
\tag{1.7}
\]
Since \(x(1-x)\le1/4\), with equality at \(x=1/2\),
\[
C^{3}\ge \frac{32(1+h)}{9}.
\tag{1.8}
\]
Therefore
\[
\boxed{C(h)=\left(\frac{32(1+h)}{9}\right)^{1/3}}.
\tag{1.9}
\]
The equality point is
\[
b=v=\frac C2,\qquad
\delta=\sqrt{\frac{2(1+h)}{C}}.
\tag{1.10}
\]
The two endpoints are the familiar ones:
\[
C(1)=\left(\frac{64}{9}\right)^{1/3}=1.9229994271\ldots
\quad\text{(GNFS)},
\]
\[
C(0)=\left(\frac{32}{9}\right)^{1/3}=1.5262856567\ldots
\quad\text{(SNFS)}.
\]
The interpolation is exact inside the ledger: \(h\) is the algebraic height
in units of the generic base-\(m\) height \(1/\delta\). The whole question of
this note is whether \(h\) can be made smaller than \(1\) for a general \(N\).

| \(h\) | 0 | 0.25 | 0.50 | 0.75 | 1.00 |
|---|---:|---:|---:|---:|---:|
| \(C(h)\) | 1.526286 | 1.644141 | 1.747161 | 1.839283 | 1.922999 |

**Status.** (1.9) is **[elementary]** given the ledger (1.1)–(1.4). The
ledger itself is **[accounting]**, and the Dickman conversion is
**[heuristic]**.

---

## 2. What SNFS saves, and what it does not

### 2.1 The two polynomials

For a general \(N\), the base-\(m\) representation gives
\[
N=\sum_{i=0}^{d} c_i m^i,\qquad |c_i|\le m,\qquad
m\asymp N^{1/(d+1)},
\]
and \(f(x)=\sum c_i x^i\) satisfies \(f(m)=N\), hence \(f(m)\equiv0\pmod N\).
The coefficient height is \(e^{(1/\delta+o(1))DH}\), so \(A=1/\delta\), i.e.
\(h=1\). The algebraic norm of the element \(a-b\alpha\) is
\[
|f(a,b)|\asymp e^{(1/\delta+\delta v+o(1))DH}.
\tag{2.1}
\]
The rational norm is
\[
|a-bm|\asymp e^{(1/\delta)DH+vH+o(DH)},
\tag{2.2}
\]
whose leading height is \(1/\delta\) on the \(DH\) scale; the box term
\(vH\) is lower order because \(DH\gg H\).

One nuance: the norm bound is the Mahler measure \(M(f)\), not the
coefficient height itself. A polynomial with large coefficients but small
roots can have a small Mahler measure. But the coefficient height is at most
\(\binom{d}{\lfloor d/2\rfloor}M(f)=e^{O(d)}M(f)=e^{o(DH)}M(f)\), so a small Mahler measure
forces a coefficient height of the same order up to \(e^{o(DH)}\); the
density theorem therefore covers the small-Mahler-measure case as well. The
SNFS condition is a small Mahler measure *together with* a root
\(m\asymp N^{1/d}\) satisfying \(f(m)\equiv0\pmod N\); that combination is the
special-form condition.

For a special-form input \(N=f(m)\) with \(f\) of bounded coefficients
(\(N=m^d+c\), a Cunningham number, a cyclotomic value, etc.),
\(m\asymp N^{1/d}\) and
\[
|f(a,b)|\asymp e^{(\delta v+o(1))DH},
\tag{2.3}
\]
so \(A=0\), i.e. \(h=0\). The rational height is still
\(\log m\asymp (1/\delta)DH\). Thus **SNFS removes only the algebraic
\(1/\delta\)**; it does not remove the rational \(1/\delta\). That is why
SNFS is \(1.5263\), not smaller.

### 2.2 The rational side cannot be improved by a small polynomial

The elementary height–root trade-off is
\[
N\le |f(m)|\le (d+1)H_f\max(1,|m|)^d
\tag{2.4}
\]
whenever \(f(m)\neq0\) and \(N\mid f(m)\). In \(L\)-units with
\(H_f=e^{A DH}\) and \(m=e^{\mu DH}\), (2.4) reads
\[
\frac{A}{D}+\delta\mu\ge1-o(1).
\tag{2.5}
\]
Since \(D\to\infty\), a bounded \(A\) forces \(\mu\ge1/\delta-o(1)\):
the rational root cannot be much smaller than \(N^{1/d}\). So even a
hypothetical \(A=0\) polynomial would not reduce the rational side below
\(1/\delta\). The entire SNFS gain is the algebraic \(A=0\).

### 2.3 The special-form hypothesis is not a technicality

The SNFS polynomial is not merely a polynomial with small coefficients; it
has an **integer** root \(m\asymp N^{1/d}\) with \(f(m)=N\). Heuristically,
for a general \(N\), a small-coefficient polynomial with a root modulo \(N\)
has its root distributed uniformly modulo \(N\), so its least representative
is of size \(\asymp N\), not \(N^{1/d}\). That root would make the rational norm
\(|a-bm|\asymp e^{(\log N+o(\log N))}\), i.e. of size \(L[2/3]\), and the
smoothness loss would be on the \(DH\) scale, far above the \(L[1/3]\)
budget. This is the first form of the obstruction. It is quantified in §3.

---

## 3. Auxiliary polynomials

An auxiliary polynomial is a homogeneous mark \(P\) of degree \(k\) used
instead of the linear mark \(aX+bY\). The resultant
\(\operatorname{Res}(F,P)\) is the algebraic norm of the mark. This includes
the higher-degree marks of `keybreak-higher-degree-terminal-budget.md` and
the higher-dimensional polynomial families of the NFS literature.

### 3.1 Higher-degree marks: the exact constant

Let \(P(X)=\sum_{i=0}^{k}c_iX^i\) be primitive of degree \(k\), with
\(|c_i|\le e^{vH}\). The coefficient box has dimension \(k+1\). The rational
value is
\[
G_k(P)=Q^kP(r_0/Q)\asymp e^{(k/\delta+o(1))DH},
\tag{3.1}
\]
so its height is \(k/\delta\). The Mahler bound gives
\[
|\operatorname{Res}(F,P)|
\le M(F)^kM(P)^d
\asymp e^{(kA+\delta v+o(1))DH}.
\tag{3.2}
\]
With \(A=1/\delta\), the losses at the common cutoff \(b\) are
\[
s_R=\frac{k}{3\delta b},\qquad
s_A=\frac{k/\delta+\delta v}{3b}.
\tag{3.3}
\]
The supply row is
\[
(k+1)v-s_R-s_A\ge b,
\tag{3.4}
\]
and the cost row is
\[
C\ge\max((k+1)v,\,2b).
\tag{3.5}
\]
At the optimum \((k+1)v=2b=C\), \(b=C/2\). Then \(C-b=s_R+s_A\), i.e.
\[
C-b\ge
\frac{2k/\delta+\delta C/(k+1)}{3b}.
\tag{3.6}
\]
AM–GM:
\[
\frac{2k}{\delta}+\frac{\delta C}{k+1}
\ge 2\sqrt{\frac{2kC}{k+1}}.
\tag{3.7}
\]
With \(b=xC\),
\[
C^{3/2}x(1-x)\ge \frac{2}{3}\sqrt{\frac{2k}{k+1}}.
\tag{3.8}
\]
Since \(x(1-x)\le1/4\),
\[
C^{3}\ge \frac{64}{9}\cdot\frac{2k}{k+1}
=\frac{128k}{9(k+1)}.
\tag{3.9}
\]
Therefore
\[
\boxed{C_k^{\rm mark}
=\left(\frac{128k}{9(k+1)}\right)^{1/3}}.
\tag{3.10}
\]
For \(k=1\) this is \((64/9)^{1/3}=1.922999\), the linear mark. For
\(k=2,3\) it is \(2.116535,2.201285\); as \(k\to\infty\) it tends to
\((128/9)^{1/3}=2.422827\). This is exactly the higher-dimensional NFS
family
\[
\left(\frac{128(t-1)}{9t}\right)^{1/3},\qquad t=k+1,
\]
recorded in `sub-190-survey.md` §4.3, with \(t=2,3,4\) giving
\(1.9230,2.1165,2.2013\). The correspondence is algebraic: the mark degree
\(k\) multiplies both the rational and the algebraic losses, and the
coefficient box only grows by \(k+1\), which is not enough to compensate.

**Status.** (3.10) is **[elementary]** given the resultant/Mahler ledger
(3.1)–(3.5). The use of the resultant exponent to price smoothness is the
usual **[accounting]** assumption of the box ledger; smaller-resultant
families or better conditional smoothness would need a separate analysis
(`keybreak-higher-degree-terminal-budget.md`).

### 3.2 The lattice of polynomials with a prescribed root

Fix \(N\) and an integer \(m\) with \(\gcd(m,N)=1\). The set
\[
\mathcal L_m=\left\{f\in\mathbb Z[x]_{\le d}:
f(m)\equiv0\pmod N\right\}
\tag{3.11}
\]
is a lattice of dimension \(d+1\) and determinant \(N\): the map
\(f\mapsto f(m)\bmod N\) is a surjective linear functional, so its kernel has
index \(N\). The base-\(m\) polynomial \(f_0\) is one of its vectors, of
height
\[
H_0\asymp N^{1/(d+1)}
=e^{(1/\delta+o(1))DH}.
\tag{3.12}
\]
Minkowski gives a nonzero vector of height at most \(c_dN^{1/(d+1)}\); the
base-\(m\) vector attains this scale. The Gaussian heuristic says that for a
generic lattice of determinant \(N\) the shortest vector is of the same
scale, and that a vector shorter by a fixed factor is a special structure.
Auxiliary polynomials are other vectors of the same lattice. They cannot be
shorter than the lattice minimum; and the minimum is \(N^{1/(d+1)}\) for a
generic \(N\). A shorter vector is exactly the SNFS situation.

The perturbation \(f=f_0+Nh\) is the most common auxiliary-polynomial
construction. The \(Nh\) term has a coefficient of modulus at least \(N\)
(unless \(h=0\)), while \(f_0\) has height \(N^{1/(d+1)}=o(N)\); no
coefficient of \(f_0\) can cancel a coefficient of \(Nh\), so the height of
\(f\) is at least \(N/2\):
\[
H_f\ge\frac N2,\qquad
A=\frac{\log H_f}{DH}\ge D-o(1).
\tag{3.13}
\]
Its height exponent is therefore \(A\ge D\), not \(A=0\). The associated
algebraic norm is \(e^{(D+\delta v)DH}\), which is of size \(N^{1+o(1)}\),
and the smoothness loss is on the \(DH\) scale. Perturbation
is therefore catastrophic, not helpful. The same applies to any
\(f_0+Nh\) with \(h\ne0\): the \(N\)-multiple dominates the coefficient
height.

**Status.** The determinant/index calculation is **[elementary]**. The
Gaussian shortest-vector statement is **[heuristic]** for a fixed \(N\); it
is supported by the average-case theorem in §3.3.

### 3.3 Counting obstruction: SNFS height has density zero

The fixed-\(N\) Gaussian statement can be replaced by a rigorous
average-case theorem.

> **Theorem 1 (density of short-root polynomials).**
> Fix \(d\ge2\) and a height bound \(H\ge1\). Let \(S_d(H,X)\) be the set of
> integers \(N\le X\) for which there exist \(f\in\mathbb Z[x]\) of degree at
> most \(d\), height at most \(H\), and an integer \(m\) with
> \(1\le|m|\le X^{1/d}\), such that \(f(m)\equiv0\pmod N\) and
> \(f(m)\ne0\). Then
> \[
> |S_d(H,X)|\le (2H+1)^{d+1}X^{1/d+o(1)}.
> \tag{3.14}
> \]
> In particular, if \(H=e^{o(DH)}\) (for example, bounded \(H\)), then
> \(|S_d(H,X)|=o(X)\) for \(d\ge2\).

*Proof.* There are at most \((2H+1)^{d+1}\) choices of \(f\) and at most
\(2X^{1/d}\) choices of \(m\). For each pair, \(f(m)\) is a nonzero integer
of size at most \((d+1)HX\). The number of \(N\le X\) dividing \(f(m)\) is at
most \(\tau(|f(m)|)\le X^{o(1)}\) by the divisor bound (the case \(f(m)=0\)
contributes at most \((2H+1)^dX^{1/d}\) pairs and is absorbed). A union bound
gives (3.14). \(\square\)

**Corollary 2 (SNFS is density zero).** For fixed \(d\) and bounded \(H\),
the set of \(N\le X\) admitting an SNFS-height polynomial
\(N=f(m)\) with \(m\le X^{1/d}\) has size
\(X^{1/d+o(1)}=o(X)\). Thus almost all \(N\) have no bounded-height
polynomial representation of degree \(d\) with a root of size \(N^{1/d}\).

**Corollary 3 (partial heights).** If the height is
\(H=N^{h/(d+1)}\), the same count gives
\[
|S_d(H,X)|\le X^{h+1/d+o(1)}.
\tag{3.15}
\]
For \(h<1-1/d\), this is \(o(X)\); hence almost all \(N\) have no polynomial
of height \(N^{h/(d+1)}\) with \(h<1-1/d\) and a root of size \(N^{1/d}\).
Since \(d=\delta D\to\infty\), the excluded range is \(h<1-o(1)\).

The corollary is the precise average-case sense in which the congruence
constraints force the general constant: for almost all \(N\), the height
exponent \(h\) cannot be bounded below \(1\) by a fixed amount, so
\(C(h)\to C(1)=1.9230\). It does **not** say that a particular \(N\) has no
short polynomial; SNFS inputs are precisely the density-zero exceptional
set. A fixed-\(N\) lower bound would be a much stronger statement and is not
available.

**Status.** Theorem 1 and its corollaries are **[elementary]** (divisor
bound and union bound). The fixed-\(N\) interpretation is **[heuristic]**
(Gaussian lattice).

### 3.4 Auxiliary congruences and special-\(q\)

Suppose an auxiliary condition forces the algebraic value to be divisible by
\(Q=e^{qH}\), \(q>0\), in addition to the necessary congruences. On a
fraction \(1/Q=e^{-qH}\) of the box, the norm is divided by \(Q\), so the
algebraic height on the \(DH\) scale drops by
\[
\Delta H_A=\frac{q}{D}.
\tag{3.16}
\]
The loss \(s_A=H_A/(3a)\) therefore drops by
\[
\Delta s_A=\frac{q}{3aD}.
\tag{3.17}
\]
But the density cost is \(q\) in \(H\) units. The net change in the supply
row (1.3) is
\[
-q+\frac{q}{3aD}
=-q\left(1-\frac{1}{3aD}\right)<0.
\tag{3.18}
\]
So the auxiliary congruence is **strictly counterproductive**, for every
\(q>0\), once \(D>1/(3a)\). This is the elementary reason special-\(q\) and
auxiliary-prime tricks do not change the \(L[1/3]\) constant: they divide
the norm by an \(L[1/3]\) factor, which is a lower-order correction to an
\(L[2/3]\) norm, while the density cost is a full \(L[1/3]\) factor.

To get a leading-order reduction one would need \(q=\Theta(D)\), i.e.
\(Q=e^{\Theta(DH)}=L[2/3]\). Then the density cost is
\(e^{-\Theta(DH)}=e^{-\Theta(D)H}\), which is far above any \(L[1/3]\)
budget. The only way to get an \(L[2/3]\) reduction without this density
cost is a property of the polynomial that holds for *all* marks, i.e. a
small coefficient height. That is SNFS.

The same statement is in `keybreak-terminal-norm-floor.md` and
`keybreak-higher-degree-terminal-budget.md`: dividing out one specified
prime of logarithm \(O(H)\) changes only the lower-order term on the \(DH\)
scale.

**Status.** (3.18) is **[elementary]** given the ledger (1.3) and the
density model. It is an accounting statement, not a theorem about arbitrary
smoothness biases.

### 3.5 Verdict for auxiliary polynomials

The best auxiliary polynomial is the linear one, \(k=1\). Every \(k\ge2\)
gives a larger constant (3.10), and the \(N\)-perturbation \(f_0+Nh\) is
catastrophic. Auxiliary polynomials do not emulate the SNFS norm reduction;
they increase the effective degree/box dimension and the norm. The
density-zero theorem says a genuine SNFS-height polynomial is a special-form
property, not a general construction.

---

## 4. Multiple algebraic sides

### 4.1 The shared root is forced

A relation in the NFS is a pair \((a,b)\) with
\[
a\equiv bm\pmod N
\tag{4.1}
\]
for the root \(m\) of the field polynomial. If two fields \(f_i,f_j\) are
used in the *same* relation, they must use the same \(m\): otherwise
\(a-bm_i\equiv a-bm_j\equiv0\pmod N\) forces \((m_i-m_j)b\equiv0\pmod N\),
and for \(\gcd(b,N)=1\) this gives \(m_i\equiv m_j\pmod N\). If
\(\gcd(b,N)>1\), the gcd already gives a factor. Thus multiple algebraic
sides in one relation share the root, the rational side, and the base-\(m\)
height \(1/\delta\). Different roots require separate relations and separate
boxes, which is the max semantics of §4.5.

### 4.2 The resultant constraint and the height sum

Let \(f_1,\dots,f_k\) have a common root \(m\) modulo \(N\). For each pair,
\[
N\mid\operatorname{Res}(f_i,f_j).
\tag{4.2}
\]
Indeed, the resultant is an integer combination
\(A f_i+B f_j\), and evaluating at \(m\) gives \(0\bmod N\). The Mahler
bound gives
\[
|\operatorname{Res}(f_i,f_j)|
\le M(f_i)^{d_j}M(f_j)^{d_i}
\asymp e^{(\delta_jA_i+\delta_iA_j)D^2H}.
\tag{4.3}
\]
Hence
\[
\delta_jA_i+\delta_iA_j\ge1-o(1)
\qquad(i\ne j).
\tag{4.4}
\]
For any pair, \(A_i+A_j\ge1/\max(\delta_i,\delta_j)\). Since all
\(A_i\ge0\),
\[
\sum_iA_i\ge A_i+A_j\ge\frac{1}{\max(\delta_i,\delta_j)}
\ge\frac1{\delta},
\qquad \delta=\sum_i\delta_i.
\tag{4.5}
\]
Therefore the total algebraic height is
\[
\sum_i(A_i+\delta_iv)
\ge\frac1\delta+\delta v,
\tag{4.6}
\]
which is exactly the single-side GNFS height. Multiple algebraic sides
cannot reduce the total height below the one-side value. The bound is
attained only in the degenerate case where one \(\delta_i\to\delta\) and the
others go to zero, i.e. one algebraic side plus the rational side.

**Status.** (4.2)–(4.6) are **[elementary]** given the resultant and Mahler
bounds. The common-factor case (if \(f_i,f_j\) share a factor) reduces to a
lower-degree polynomial with the same root, or to a direct factorization;
it does not improve the bound.

**Remark (both sides algebraic).** If both sides are algebraic, of degrees
\(d_1,d_2\), the same pair-wise resultant bound applies. The minimum total
height is again \(1/\delta\) with \(\delta=\delta_1+\delta_2\), attained only
when one degree tends to zero. The degree-zero side is the rational side.
Thus the optimal NFS configuration is always one algebraic side plus one
rational side; replacing the rational side by a second algebraic side does
not reduce the total norm.

### 4.3 All-smooth semantics: the exact constant

Suppose \(k\) algebraic fields of the same degree \(d=\delta D\) share the
2D box \((a,b)\), and a relation requires **all** \(k\) norms to be
\(B\)-smooth. The losses are
\[
s_R=\frac{1}{3\delta b},\qquad
s_A=\frac{1/\delta+\delta v}{3b}
\quad\text{per field}.
\tag{4.7}
\]
The supply row is
\[
2v-s_R-ks_A\ge b,
\tag{4.8}
\]
and the cost row is \(C\ge\max(2v,2b)\) (the fields share the box; for fixed
\(k\) the extra column exponent \(\log k\) is \(o(H)\)). At the optimum
\(2v=2b=C\), \(b=C/2\). Then \(C-b=s_R+ks_A\), i.e.
\[
C-b\ge
\frac{(1+k)/\delta+k\delta C/2}{3b}.
\tag{4.9}
\]
AM–GM:
\[
\frac{1+k}{\delta}+\frac{k\delta C}{2}
\ge 2\sqrt{\frac{k(1+k)C}{2}}.
\tag{4.10}
\]
With \(b=xC\),
\[
C^{3/2}x(1-x)\ge \frac{2}{3}\sqrt{\frac{k(1+k)}{2}}.
\tag{4.11}
\]
Since \(x(1-x)\le1/4\),
\[
C^{3}\ge \frac{64}{9}\cdot\frac{k(1+k)}{2}
=\frac{32k(1+k)}{9}.
\tag{4.12}
\]
Therefore
\[
\boxed{C_k^{\rm all}
=\left(\frac{32k(1+k)}{9}\right)^{1/3}}.
\tag{4.13}
\]
For \(k=1\) this is \(1.922999\); \(k=2\) gives \(2.773445\); \(k=3\) gives
\(3.494322\). All-smooth multiple sides are strictly worse than one side.

If all \(k\) sides have SNFS height \(A=0\), the same calculation with
\(s_A=\delta v/(3b)\) gives
\[
\boxed{C_k^{\rm SNFS}=\left(\frac{32k}{9}\right)^{1/3}}.
\tag{4.14}
\]
For \(k=1\) this is \(1.526286\) (SNFS); \(k=2\) gives \(1.922999\) (GNFS);
\(k=3\) gives \(2.201285\). Two special sides are no better than one
general side; the best is always \(k=1\).

**Status.** (4.13)–(4.14) are **[elementary]** given the ledger, and
**[heuristic]** for the smoothness probabilities of the \(k\) norms.

### 4.4 OR semantics: the MNFS fan

If a relation only needs **some** field smooth, the yield is a sum of
per-field probabilities, not a product. This is Coppersmith's multiple
number field sieve. The per-field norm is still
\[
|f_i(a,b)|\asymp e^{(1/\delta+\delta v+o(1))DH},
\tag{4.15}
\]
so the fan does **not** reduce the individual norm. The ledger is
\[
2v-s_R-s_A+\eta\ge c,\qquad
c=\max(r,a+\eta),
\tag{4.16}
\]
where \(e^{\eta H}\) is the number of fields, and the cost row is
\[
C\ge\max(2v,\,2v-s_R+\eta,\,2c).
\tag{4.17}
\]
Set \(v=r=C/2\), \(a=tC/2\), \(\eta=r-a=C(1-t)/2\). Then \(c=r=C/2\),
and (4.16) becomes \(C-a\ge s_R+s_A\), i.e.
\[
C\left(1-\frac t2\right)
\ge \frac{2(1+1/t)}{3\delta C}+\frac{\delta}{3t}.
\tag{4.18}
\]
AM–GM over \(\delta\):
\[
C\left(1-\frac t2\right)
\ge \frac{2\sqrt{2(1+t)}}{3t\sqrt C},
\tag{4.19}
\]
so
\[
C^{3}\ge \frac{8(1+t)}{9t^2(1-t/2)^2}.
\tag{4.20}
\]
The minimum is at
\[
t_*=\frac{\sqrt{13}-1}{3}=0.8685170918\ldots,
\]
where
\[
C_{\rm MNFS}
=\left(\frac{92+26\sqrt{13}}{27}\right)^{1/3}
=1.9018836118\ldots.
\tag{4.21}
\]
The parameters at the optimum are
\[
r=v=0.9509418059\ldots,\quad
a=0.8259092118\ldots,\quad
\eta=0.1250325942\ldots,
\]
\[
\delta=1.4017532353\ldots,\quad
s_R=0.2500651883\ldots,\quad
s_A=0.8259092118\ldots=a.
\]
The effective algebraic column exponent is \(a+\eta=r\), so the column
count and sparse solve remain at \(C/2\), while the required supply is only
\(a+s_R+s_A\). This is the entire gain.

**Status.** (4.21) is a **[heuristic]** optimization under the NFS
smoothness/fan assumptions, the same as `coppersmith-mnfs-constant.md` §2.3.
Lee–Venkatesan give a randomized square-congruence bound at this constant;
complete factor extraction remains conditional. It is **not** a norm
reduction: the per-field norm (4.15) is unchanged.

### 4.5 Separate roots or separate boxes

If each field has its own root \(m_i\), its own rational side, and its own
box, the relations are independent. The cost is the maximum over the
per-field constants:
\[
C\ge\max_i C_i.
\tag{4.22}
\]
Adding a field cannot lower a maximum. If one field is SNFS
(\(C_i=1.5263\)) and the others are general (\(1.9230\)), the maximum is
\(1.9230\); the SNFS field alone would be better, so the others are
irrelevant. This is the terminal-dimension-barrier §5.1 "adding pairs cannot
lower a maximum" statement. No gain.

### 4.6 Direct gcd/resultant attacks

The divisibility \(N\mid\operatorname{Res}(f_i,f_j)\) does not by itself
factor \(N\): \(\gcd(\operatorname{Res},N)=N\). To get a proper factor one
would need a point \((a,b)\) where two values share a factor modulo one
prime divisor of \(N\) but not the other. For a prime \(p\mid N\), the
common-root condition modulo \(p\) is a finite set of at most \(d^2\) points
in \(\mathbb P^1(\mathbb F_p)\); the density of \((a,b)\) reducing to one of
them is \(O(d^2/p)\). To hit it for \(p\asymp N^{1/2}\) one needs a box of
size \(\gg N^{1/2}\), which is polynomial in \(N\) and far above
\(L[1/3]\). So the direct gcd/resultant route is not competitive. The same
density obstruction applies to splitting the congruence across unknown
prime factors: it requires either the factorization or a search of density
\(1/N\).

---

## 5. Tower of fields

Let \(K_0=\mathbb Q\subset K_1\subset\cdots\subset K_t=K\), and let
\(\alpha\in K\) have minimal polynomial \(F\) over \(\mathbb Q\) of degree
\(d\) and height \(e^{A DH}\). The absolute norm is
\[
N_{K/\mathbb Q}(a-b\alpha)
=\prod_{\sigma:K\hookrightarrow\mathbb C}(a-b\sigma(\alpha)),
\tag{5.1}
\]
and the Mahler bound gives
\[
|N_{K/\mathbb Q}(a-b\alpha)|
\le M(F)\cdot e^{(\delta v+o(1))DH}
=e^{(A+\delta v+o(1))DH}.
\tag{5.2}
\]
This is exactly the single-field norm (2.1). The tower structure does not
change \(F\), \(\alpha\), or the product (5.1); it only changes the order in
which the conjugates are grouped. Hence the norm size, the smoothness
probability, and the constant are unchanged:
\[
C_{\rm tower}=C(1)=1.9230
\tag{5.3}
\]
for a general \(N\).

A subtle point: the intermediate relative norms
\(N_{K_i/K_{i-1}}(a-b\alpha)\) are **algebraic integers in \(K_{i-1}\)**,
not rational integers. The only rational integer in the tower is the final
absolute norm. Therefore the tower does not produce a product of independent
*rational-integer* smoothness events; the superadditivity of \(u\log u\) for
a product of integers does not apply. If one tests the relative norms
separately, one is testing the same final integer through its algebraic
factors, and the event "the final norm is smooth" is unchanged. There is no
product of independent integer probabilities to exploit.

If the tower is used only to compute the norm faster (relative norms,
resultants, evaluation), that is an algorithmic optimization of
\(e^{o(H)}\) factors, not an \(L[1/3]\) constant change. If one uses the
tower to select an element of a subfield, the minimal polynomial has lower
degree; that is just the single-field problem at a smaller degree, whose
constant is again \(C(1)=1.9230\) for a general \(N\), not a tower gain.

The finite-field contrast is instructive. In \(\mathbb F_{q^n}\), the base
field \(\mathbb F_q\) is small, so the norm to \(\mathbb F_q\) and the tower
structure can exploit the known characteristic and subfields; this is the
source of the TNFS/exTNFS gains. Over \(\mathbb Q\), the base field is
\(\mathbb Q\), which has no proper subfield and no small characteristic.
The tower NFS for general \(p\) accordingly gives the same
\((64/9)^{1/3}\) for integer \(N\); the tower degree cancels
(`sub-190-survey.md` §4.3, §5).

**Status.** (5.1)–(5.3) are **[elementary]**. The finite-field contrast is
standard and is not an integer-factoring gain.

---

## 6. The exact obstruction and what would be needed

### 6.1 The obstruction in one paragraph

The algebraic norm is an \(L[2/3]\) quantity, of height \(A+\delta v\) on the
\(DH\) scale. The factor base is \(L[1/3]\). An auxiliary congruence of size
\(e^{qH}\) can reduce the norm by \(e^{qH}\), but that is a \(q/D\)
correction on the \(DH\) scale, while the density cost is a full \(q\) on the
\(H\) scale; by (3.18) the net is strictly negative. To get a leading-order
reduction one needs a *free* \(L[2/3]\) factor. Within this ledger, the only
free source is a polynomial with small coefficients and an integer root of
size \(N^{1/d}\): SNFS. For almost all \(N\), such polynomials have density
zero (Theorem 1).
Multiple algebraic sides cannot supply the factor either: the shared root
forces resultant divisibility, and the height sum is at least the one-side
height (4.5). A tower cannot supply it: the absolute norm is the same
integer (5.2). This is the precise sense in which the congruence constraints
force the general constant.

### 6.2 The exact model of the only working variant

The only variant that reaches \(1.5263\) is the special-form one. Its exact
model is the interpolation (1.9):

> **Model (partial SNFS).** Suppose \(N\) has a polynomial \(F\) of degree
> \(d=\delta D\), height
> \[
> H_F=N^{h/(d+1)}e^{o(DH)},\qquad 0\le h\le1,
> \]
> and an integer root \(m=N^{1/d+o(1)}\) with \(F(m)\equiv0\pmod N\).
> Then the algebraic height is \(h/\delta+\delta v\), the rational height is
> \(1/\delta\), and the constant is
> \[
> C(h)=\left(\frac{32(1+h)}{9}\right)^{1/3}.
> \]
> \(h=0\) is SNFS (\(1.526286\)); \(h=1\) is GNFS (\(1.922999\)); intermediate
> \(h\) interpolates.

For a general \(N\), the base-\(m\) polynomial has \(h=1\). Theorem 1 says
\(h<1\) is density zero. So the model is exact but the hypothesis is
special-form.

### 6.3 What would be needed to break the obstruction

A general-\(N\) breakthrough would require one of the following.

1. **A short vector in \(\mathcal L_m\) for general \(N\).** A polynomial of
   height \(N^{h/(d+1)}\), \(h<1\), with a root \(m=N^{1/d}\), for a
   positive-density set of \(N\). Theorem 1 rules this out for \(h<1-1/d\)
   on a density-one set; a construction for every \(N\) would contradict the
   counting.
2. **An \(L[2/3]\) norm reduction without an \(L[2/3]\) density cost.** This
   is what SNFS achieves through polynomial height. A new algebraic identity
   that reduces the norm for all marks would be such a source; it is
   equivalent to a small-height polynomial with a large root, i.e. to (1).
3. **A different algebraic object with a lower floor.** The one-sided index
   NFS replaces the norm by the index \([O_K:\mathbb Z[\alpha]]\). Its
   general squarefree existence floor is still \(1.923\), its constructive
   fixed-\(m\) row is \(2.201\), and only special index-form families reach
   \(1.526\) (`sub-190-survey.md` §4.4). The same height/density trade-off
   appears there.
4. **The thin-box route.** The terminal-dimension-barrier shows that an
   \(r\)-dimensional box with per-coordinate width \(g=2/r\) would give
   \((128/(9r))^{1/3}\), reaching \(1.5263\) at \(r=4\), but the pointwise
   count \(B^{rg-1}\) fails when the box side is below the request prime;
   the box guard \(g\ge1\) caps the gain at \(6^{1/3}=1.8171\) for \(r\ge3\).
   This is a different open door (thin-box equidistribution), not a norm
   reduction.

None of these is known. The honest statement is that auxiliary
polynomials, multiple sides and towers do not emulate SNFS for general
\(N\); the best general-\(N\) construction remains the MNFS fan at \(1.9019\),
and it does not reduce the norm.

### 6.4 Relation to the framework bound

Zhu–Lv–Liu prove that the standard NFS/tower framework cannot go below
\((32/9)^{1/3}=1.526286\) and cannot have exponent below \(1/3\). The
constructions here are inside that framework and respect the bound: the
mark family has constants \(\ge1.923\) for \(k\ge1\), the all-smooth sides
are \(\ge1.923\), the tower is \(1.923\), and only the special-form SNFS
model reaches \(1.5263\). The framework bound is not a lower bound for all
factoring, and it does not by itself prove that \(1.5263\) is unreachable for
general \(N\); the density theorem is the additional ingredient that says
the SNFS-height hypothesis is special-form.

### 6.5 What this does not say

- It does **not** prove a lower bound for factoring. The constants
  \(1.9019,1.9230,1.5263\) are heuristic algorithm costs, not theorems about
  all algorithms. The density theorem is a statement about the density of
  short-root polynomials, not about the difficulty of factoring.
- It does **not** prove that every \(N\) lacks an SNFS-height polynomial.
  Special-form \(N\) exist and are exactly the density-zero exceptional set.
  A fixed-\(N\) height floor is not proved; the Gaussian lattice statement is
  a heuristic.
- It does **not** rule out a different algebraic object, a non-NFS relation
  source, or a genuinely new identity that reduces the norm without a density
  cost. It rules out the three constructions named in the title, inside the
  standard resultant/box ledger.
- The model-relative KeyBreak floor \(A\ge1/\delta+3u^2/4\) is a theorem about
  that charged model, not a general NFS theorem. It is included because it
  shows the norm floor is not an artifact of the smoothness heuristic alone.

---

## 7. Comparison table

All entries are in the \(L[1/3,c]\) units, with \(H=(\log N)^{1/3}
(\log\log N)^{2/3}\). “Height” means the algebraic coefficient height on
the \(DH\) scale.

| Construction | Rational height | Algebraic height | Relation yield exponent | Constant | Status |
|---|---:|---:|---|---:|---|
| GNFS, linear mark | \(1/\delta\) | \(1/\delta+\delta v\) | \(2v-\frac{1}{3\delta b}-\frac{1/\delta+\delta v}{3b}\) | \(1.9230\) | heuristic |
| SNFS, linear mark | \(1/\delta\) | \(\delta v\) | \(2v-\frac{1}{3\delta b}-\frac{\delta v}{3b}\) | \(1.5263\) | special-form, heuristic |
| Partial height \(h\) | \(1/\delta\) | \(h/\delta+\delta v\) | \(2v-\frac{1}{3\delta b}-\frac{h/\delta+\delta v}{3b}\) | \([32(1+h)/9]^{1/3}\) | conditional on height |
| MNFS fan, linear mark | \(1/\delta\) | \(1/\delta+\delta v\) per field | \(2v-\frac{1}{3\delta r}-\frac{1/\delta+\delta v}{3a}+\eta\) | \(1.9019\) | heuristic |
| \(k\) algebraic sides, all smooth | \(1/\delta\) | \(1/\delta+\delta v\) each | \(2v-\frac{1}{3\delta b}-k\frac{1/\delta+\delta v}{3b}\) | \([32k(1+k)/9]^{1/3}\) | \(k=1\) GNFS; worse for \(k\ge2\) |
| \(k\) sides, all SNFS, all smooth | \(1/\delta\) | \(\delta v\) each | \(2v-\frac{1}{3\delta b}-k\frac{\delta v}{3b}\) | \([32k/9]^{1/3}\) | \(k=1\) SNFS; \(k\ge2\) \(\ge\) GNFS |
| Auxiliary mark degree \(k\) | \(k/\delta\) | \(k/\delta+\delta v\) | \((k+1)v-\frac{k}{3\delta b}-\frac{k/\delta+\delta v}{3b}\) | \([128k/(9(k+1))]^{1/3}\) | \(k=1\) best; worse for \(k\ge2\) |
| Tower of fields | \(1/\delta\) | \(1/\delta+\delta v\) | same as GNFS | \(1.9230\) | no change |
| Perturbation \(f_0+Nh\) | \(1/\delta\) | \(\ge D+\delta v\) | negative leading term | \(\gg1.923\) | catastrophic |
| Extra congruence \(Q=e^{qH}\) | \(1/\delta\) | \(A+\delta v-q/D\) | \(2v-q-\frac{1}{3\delta b}-s_A+\frac{q}{3aD}\) | worse for \(q>0\) | strict loss |
| Separate boxes | per field | per field | max over fields | \(\max_i C_i\) | no gain |

Two numerical tables make the comparisons concrete.

**Auxiliary mark vs. all-smooth fields.**

| \(k\) | mark \([128k/(9(k+1))]^{1/3}\) | all-smooth \([32k(1+k)/9]^{1/3}\) |
|---:|---:|---:|
| 1 | 1.922999 | 1.922999 |
| 2 | 2.116535 | 2.773445 |
| 3 | 2.201285 | 3.494322 |
| 4 | 2.249154 | 4.142977 |
| \(\to\infty\) | 2.422827 | grows |

**The interpolation model.**

| \(h\) | 0 | 0.25 | 0.50 | 0.75 | 1.00 |
|---|---:|---:|---:|---:|---:|
| \(C(h)\) | 1.526286 | 1.644141 | 1.747161 | 1.839283 | 1.922999 |

---

## 8. Proved, average-case, heuristic

| Statement | Status | Where |
|---|---|---|
| Height–root trade-off \(N\le(d+1)H_f\max(1,|m|)^d\) | **elementary** | §2.2 |
| Lattice \(\mathcal L_m\) has determinant \(N\), dimension \(d+1\) | **elementary** | §3.2 |
| Base-\(m\) height \(N^{1/(d+1)}\); \(f_0+Nh\) has height \(\ge N\) | **elementary** | §3.2 |
| Density theorem: bounded-height SNFS polynomials are density zero | **elementary** (divisor bound + union bound) | §3.3 |
| Partial-height exclusion \(h<1-1/d\) | **elementary** | §3.3 |
| Auxiliary congruence net loss \(-q(1-1/(3aD))\) | **elementary** given the ledger | §3.4 |
| Resultant divisibility \(N\mid\operatorname{Res}(f_i,f_j)\) | **elementary** | §4.2 |
| Multiple-sides height sum \(\ge1/\delta+\delta v\) | **elementary** | §4.2 |
| All-smooth constant \([32k(1+k)/9]^{1/3}\) | **elementary** given the ledger | §4.3 |
| Auxiliary-mark constant \([128k/(9(k+1))]^{1/3}\) | **elementary** given the resultant ledger | §3.1 |
| Tower norm identity and no-gain | **elementary** | §5 |
| MNFS constant \(1.9019\) | **heuristic** (smoothness/fan/rank) | §4.4 |
| GNFS \(1.9230\), SNFS \(1.5263\) | **heuristic** for the algorithm cost | §1–2 |
| Fixed-\(N\) shortest vector \(\asymp N^{1/(d+1)}\) | **heuristic** (Gaussian lattice) | §3.2 |
| Actual heights \(1/\delta\) and \((1+\ell)/\delta+\delta v\) in the KeyBreak model | **model-relative proved** | `keybreak-terminal-norm-floor.md` |
| \(A\ge1/\delta+3u^2/4\) in the charged KeyBreak private field | **model-relative proved** | `keybreak-asymmetric-terminal-budget.md` |
| Higher-degree marks \(k\ge2\) exclude \(C\le2.177\) in the charged model | **model-relative proved** | `keybreak-higher-degree-terminal-budget.md` |
| A universal lower bound for factoring | **not proved** | — |
| A fixed-\(N\) height floor (the density-one theorem does not give it) | **not proved**; special \(N\) violate any such floor | §3.3 |

The model-relative KeyBreak results are worth stating explicitly because
they give a proved norm floor inside a specific charged model. In the
charged terminal ledger one has
\[
s\ge\frac{1}{3\delta r}+\frac{A+\delta v}{3a},\qquad
2v\ge y+s,\qquad C\ge b+s,
\tag{8.1}
\]
and the private field construction charges
\[
A=\frac{1+2v_0}{\delta}\ge\frac1\delta+\frac{3u^2}{4}.
\tag{8.2}
\]
Thus \(A\) is bounded below by \(1/\delta\) in that model; the actual
normalized heights are attained from below, and selecting marks after seeing
the field does not lower them by a fixed fraction. This is a proof inside
the model, not a general NFS theorem, but it shows that the norm floor is
not an artifact of the smoothness heuristic alone.

---

## 9. Numerical verification

The constants and equality points were checked with the script below
(Python 3; no repository files touched).

```python
import math

# interpolation C(h) = (32(1+h)/9)^(1/3)
for h in [0, 0.25, 0.5, 0.75, 1.0]:
    C = (32*(1+h)/9)**(1/3)
    delta = math.sqrt(2*(1+h)/C)
    b = v = C/2
    sR = 1/(3*delta*b)
    sA = (h/delta + delta*v)/(3*b)
    assert abs(sR+sA - C/2) < 1e-12
    print(f"h={h:.2f}  C={C:.10f}  delta={delta:.6f}")

# MNFS
C = ((92 + 26*math.sqrt(13))/27)**(1/3)
t = (math.sqrt(13)-1)/3
r = v = C/2
a = t*C/2
eta = r - a
delta = math.sqrt(2*(1+t)/C)
sR = 1/(3*delta*r)
sA = (1/delta + delta*v)/(3*a)
assert abs(a + sR + sA - C) < 1e-12
print("MNFS", C, "t", t, "r", r, "a", a, "eta", eta)

# auxiliary mark degree k
for k in [1, 2, 3, 4, 10]:
    print("mark", k, (128*k/(9*(k+1)))**(1/3))
print("mark limit", (128/9)**(1/3))

# all-smooth k sides
for k in [1, 2, 3, 4]:
    print("all-smooth", k, (32*k*(1+k)/9)**(1/3))

# all-smooth k SNFS sides
for k in [1, 2, 3, 4]:
    print("all-smooth SNFS", k, (32*k/9)**(1/3))
```

The script reproduces \(1.5262857,1.9229994,1.9018836,2.1165347,
2.2012848,2.7734451\) to the displayed precision.

---

## 10. References

- D. Coppersmith, *Modifications to the number field sieve*, J. Cryptology
  **6** (1993), 169–180. DOI 10.1007/BF00198464.
- J. P. Buhler, H. W. Lenstra, Jr., and C. Pomerance, *Factoring integers
  with the number field sieve*, Lecture Notes in Math. **1554** (1993),
  50–94.
- C. Pomerance, *A Tale of Two Sieves*, Notices Amer. Math. Soc. **43**
  (1996), 1473–1485.
- J. Lee and R. Venkatesan, *Rigorous analysis of a randomised number field
  sieve*, J. Number Theory **187** (2018), 92–159; arXiv:1805.08873.
  Theorem 2.1, Theorem 2.3, Remark 2.7, Remark 4.4.
- R. Barbulescu, P. Gaudry, and T. Kleinjung, *The tower number field
  sieve*, 2015.
- Zhu, Lv, and Liu, *On the complexity formulae of the number field sieve
  and its variants*, Designs, Codes and Cryptography **94**, 51 (2026).
- O. Robinson, *An Index-Based Number Field Sieve for Integer
  Factorization*, ePrint 2026/3085.
- Research notes: `coppersmith-mnfs-constant.md` (the \(1.9019\) derivation);
  `terminal-dimension-barrier.md` (the \(r\)-dimensional box and the
  \(g\ge1\) guard); `sub-190-survey.md` (the landscape and the
  higher-dimensional NFS family); `keybreak-terminal-norm-floor.md`
  (actual height lower bounds); `keybreak-asymmetric-terminal-budget.md`
  (the charged terminal ledger and \(A\ge1/\delta\));
  `keybreak-higher-degree-terminal-budget.md` (the higher-degree mark
  ledger and the \(k\ge2\) exclusion); `cogentic-mnfs-sign-map.md` (the
  dependency/sign conditions for MNFS).

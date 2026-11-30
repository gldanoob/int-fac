# Can the function-field sieve transfer to general integers?

**Status.** Reconstruction and obstruction note. The answer is **no**: the
function-field sieve's \((32/9)^{1/3}=1.526286\) is the SNFS constant, and it
does not transfer to general \(N\). What is proved below: the
characteristic/ground-field no-go, the field-size mismatch, the failure of
reduction modulo \(N\), a fan-versus-height lemma, and a density-zero count
showing that a sub-generic-height defining polynomial exists for only
\(X^{\theta+o(1)}=o(X)\) inputs in the \(L[1/3]\) regime. What is model-level
or heuristic: the one-parameter interpolation \(C(\theta)\) between \(1.526\)
and \(1.923\), and hence the numeric constants; the density-zero count itself
is elementary. All \(L[1/3,c]\) constants are heuristic
NFS estimates, not proved factoring bounds. This note makes no claim below the
established heuristic landscape; in particular it does **not** produce a
general-\(N\) constant below \(1.90\).

## 1. Summary

- The FFS constant is not a separate mechanism. Over \(\mathbb F_q[X]\) the
  ground field is small, so every polynomial has coefficient height \(q\) on
  the algebraic-height scale. In the ledger of
  [`coppersmith-mnfs-constant.md`](coppersmith-mnfs-constant.md) this is exactly
  the SNFS branch \(A=0\), whose constant is \((32/9)^{1/3}\). In this
  accounting, FFS is SNFS applied to the special-form field size \(q^n\),
  performed in \(\mathbb F_q[X]\).
- In the same ledger the only quantity FFS/SNFS changes is the algebraic
  coefficient-height exponent \(A\): FFS/SNFS \(A=0\), GNFS
  \(A=1/\delta\). Writing \(A=\theta/\delta\) gives the interpolation
  \[
  C(\theta)=\left(\frac{32}{9}(1+\theta)\right)^{1/3},\qquad 0\le\theta\le1,
  \]
  with \(C(0)=1.526286\) (SNFS/FFS) and \(C(1)=1.922999\) (GNFS).
- To beat \(1.90\) one needs \(\theta<0.92909\): a \(7.1\%\) reduction of the
  coefficient-height exponent below the generic base-\(m\) value
  \(\theta=d/(d+1)\to1\). The generic defining polynomial has
  \(\theta=d/(d+1)=1-1/(d+1)\); no construction is known
  that gives a fixed \(\theta<1\) for general \(N\).
- Four exact obstructions, in order of strength:
  1. **Characteristic**: a unital ring map \(\mathbb F_q\to\mathbb Z/N\) forces
     \(N\mid q=p^m\), i.e. \(N=p^j\) is a power of the known prime \(p\).
     For the small \(q\) the FFS needs this is impossible; the transfer works
     only when the factorization is already known.
  2. **Field size versus \(N\)**: the FFS complexity is \(L_{q^n}\), the
     factoring problem is \(L_N\). A field of size \(N\) exists only for prime
     powers, and the FFS computes discrete logs, not factorizations.
  3. **Smoothness over \(\mathbb F_q[X]\)**: the clean Dickman law and the small
     height are characteristic-\(q\) facts. Over \(\mathbb Z[X]/(f)\) the norm
     is an integer and the height is the base-\(m\) height \(N^{1/(d+1)}\).
  4. **Reduction modulo \(N\)**: an FFS square relation is an identity modulo
     \(q\). Lifting it to \(\mathbb Z/N\) again requires a map
     \(\mathbb F_q\to\mathbb Z/N\).
- A fifth, quantitative wall: **polynomial selection**. Base-\(m\) gives height
  \(N^{1/(d+1)}\), i.e. \(\theta=d/(d+1)\to1\). Lattice/Minkowski selection of
  a polynomial with a root mod \(N\) gives the same height order
  \(N^{1/(d+1)}\), so it does not lower \(\theta\). A fixed \(\theta<1\) needs a
  height exponentially smaller than Minkowski's \(N^{1/(d+1)}\), which is the
  SNFS special-form miracle.
- **Tori/cyclotomic**: tori give \(L[1/2]\)-type methods (\(p-1\), \(p+1\),
  ECM, cyclotomic variants); they supply a one-dimensional group law, not the
  second norm side. Cyclotomic special forms \(N=\Phi_k(a)\) are an SNFS
  subclass, of density zero.
- **Subclass and fallback**: the transfer exists precisely on the SNFS class
  (constant \(1.526\)), which covers \(O(X^{1/2+o(1)})\) integers \(N\le X\),
  i.e. density zero. More generally, in the \(L[1/3]\) regime a fixed
  sub-generic \(\theta<1\) also covers only \(X^{\theta+o(1)}=o(X)\) inputs
  (§5), so even a perfect oracle for such representations would fall back to
  the best general method on almost every input. A general-\(N\) constant is
  therefore at least the fallback (MNFS \(1.9019\) or GNFS \(1.923\)); neither
  is below \(1.90\). The sub-\(1.90\) numbers in the repo come from a different
  mechanism (the higher-dimensional terminal box, \(1.8171\) guarded /
  \(1.5263\) thin), not from an FFS transfer.

## 2. The ledger and the single knob

Use the units of [`coppersmith-mnfs-constant.md`](coppersmith-mnfs-constant.md):
\[
L_N[1/3,c]=\exp\bigl((c+o(1))H\bigr),\quad
H=(\log N)^{1/3}(\log\log N)^{2/3},\quad
D=(\log N/\log\log N)^{1/3},
\]
so \(\log N=D^2H\) and heights live on the \(DH=L[2/3]\) scale. The terminal
step has rational cutoff \(e^{rH}\), per-field algebraic cutoff \(e^{aH}\),
field-count exponent \(f=\eta\), and a box of \(e^{(2v+o(1))H}\) pairs. If the
defining polynomial has coefficient height \(e^{A\cdot DH}\), the two
smoothness losses are
\[
s_R=\frac{1}{3\delta r},\qquad
s_A=\frac{A+\delta v}{3a},\qquad d=\delta D .
\tag{2.1}
\]
The supply inequality is
\[
2v-s_R-s_A+f\ge c,\qquad c=\max(r,a+f).
\tag{2.2}
\]

For a common cutoff \(b=r=a\) and \(v=C/2\), (2.2) gives
\(C-b\ge s_R+s_A\). With \(A=0\) (SNFS) the AM–GM over \(\delta\) yields
\(C\ge(32/9)^{1/3}\); with \(A=1/\delta\) (GNFS) it yields
\(C\ge(64/9)^{1/3}\). This is the derivation in §2 of
[`coppersmith-mnfs-constant.md`](coppersmith-mnfs-constant.md); the reader
should consult it for the algebra. The point here is that **the entire FFS
advantage is the value of \(A\).**

To interpolate, put \(A=\theta/\delta\), so \(A\cdot DH=\theta\,DH/\delta
=\theta\log(N^{1/d})\): the coefficient height is \(N^{\theta/d}\). Then
\[
s_R+s_A=\frac{1+\theta}{3\delta b}+\frac{\delta C}{6b}
\ge \frac{\sqrt{2(1+\theta)C}}{3b},
\]
and the same AM–GM as SNFS gives
\[
\boxed{\;C(\theta)=\left(\frac{32}{9}(1+\theta)\right)^{1/3}.\;}
\tag{2.3}
\]
This is **[model]/[heuristic]**: it is the NFS/SNFS accounting, not a theorem
about factoring. It is nevertheless the right one-line summary: the constant is
indexed by the coefficient-height exponent.

| \(\theta\) | \(0\) | \(1/3\) | \(1/2\) | \(2/3\) | \(0.8\) | \(0.9\) | \(0.92909\) | \(1\) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| \(C(\theta)\) | 1.526286 | 1.679895 | 1.747161 | 1.809612 | 1.856636 | 1.890400 | **1.900000** | 1.922999 |

The threshold for a general-\(N\) constant below \(1.90\) is
\[
\theta_*=\frac{1.90^3}{32/9}-1=0.92909375\ldots
\tag{2.4}
\]
and the MNFS value \(1.901884\) corresponds to \(\theta=0.934837\). So even a
small generic height reduction beats GNFS (\(\theta=0.99\) gives \(1.91979\)),
but crossing \(1.90\) needs a genuine \(7\%\) exponent reduction.

**Regime caveat.** (2.3) is valid for \(d=\delta D\) with \(\delta=\Theta(1)\),
so \(d\to\infty\). Fixed small degree is outside it: for \(d=2\) one has
\(\delta=2/D\to0\), the rational loss \(1/(3\delta b)\) diverges, and the
\(L[1/3,c]\) constant is not the right measure. This matters for the
"why not degree \(2\)?" objection below.

## 3. What the function-field sieve actually is

Let \(q=p^m\) be a small prime power and \(R=\mathbb F_q[X]\). Choose an
irreducible \(F\in R\) of degree \(n\), so \(\mathbb F_{q^n}=R/(F)\). The FFS
collects pairs \((a,b)\in\mathbb F_q[X]^2\) for which both \(a-bX\) and
\(a-b\alpha\) (with \(\alpha\) a root of \(F\)) are smooth, i.e. factor into
irreducibles of degree at most a cutoff. Two facts make this work:

1. **Norm = degree.** The norm of \(a-b\alpha\) is
   \(\operatorname{Res}(F,a-bX)/b^n\), a polynomial of degree \(n\); its
   "size" is \(q^{\deg}=q^n\), the field size, so the smoothness scale is the
   field size itself.
2. **Height = \(q\).** The coefficients \(a,b\) lie in \(\mathbb F_q\), so the
   coefficient height is \(q\). Since \(q=e^{o(DH)}\) (small characteristic,
   \(\log q=o((\log q^n)^{1/3}(\log\log q^n)^{2/3})\)), the exponent
   \(A=\log q/(DH)\to0\). This is exactly the SNFS hypothesis \(A=0\).

The smoothness count is clean because the number of degree-\(k\) irreducibles
over \(\mathbb F_q\) is \(\sim q^k/k\), so the Dickman law applies with
"size" \(q^{\deg}\). The resulting complexity is
\[
L_{q^n}\!\left[\tfrac13,\left(\tfrac{32}{9}\right)^{1/3}\right]
\]
for small characteristic; Adleman–Huang prove the expected-time bound
\(L_{p^n}[1/3,(32/9)^{1/3}+o(1)]\) when \(\log p<n^{1/2+\epsilon}\)
[Adleman–Huang 1999]. As the ground field grows the constant degrades toward
the large-characteristic value: the medium-prime NFS of
Joux–Lercier–Smart–Vercauteren has \(L_Q[1/3,c]\) with \(c\to(64/9)^{1/3}\)
as the characteristic grows relative to the extension degree
[Joux et al. 2006]; see also Stevenhagen's NFS notes, which state
\(c=(64/9)^{1/3}\) in general and \(c=(32/9)^{1/3}\) for special-form
integers \(n=r^e\pm s\) [Stevenhagen].

So the \((32/9)^{1/3}\) is not a property of "using polynomials." It is the
statement that the coefficient ring is a fixed finite field, i.e. \(A=0\).
Equivalently: **in the complexity accounting, FFS is SNFS applied to the
special-form field size \(q^n\).** The survey
[`sub-190-survey.md`](sub-190-survey.md) independently lists the same four
non-transfer reasons (no base field, degree versus size, no Frobenius/tower,
different problem) and records MNFS \(1.9019\) as the best per-input
general-\(N\) constant.

## 4. The four exact obstructions

### 4.1 Characteristic: no \(\mathbb F_q\)-algebra structure on \(\mathbb Z/N\)

> **Proposition 1 [proved].** Let \(q=p^m\) and \(N>1\). If there is a unital
> ring homomorphism \(\varphi\colon\mathbb F_q\to\mathbb Z/N\), then
> \(N\mid q\).
>
> *Proof.* In \(\mathbb F_q\), \(q\cdot1=0\). A unital map sends \(1\mapsto1\),
> so \(0=\varphi(q\cdot1)=q\cdot1_{\mathbb Z/N}=q\bmod N\). Hence
> \(N\mid q\). \(\square\)

The same argument applied to \(\mathbb F_q[X]/(F)\to\mathbb Z/N\) restricts to
\(\mathbb F_q\to\mathbb Z/N\), so no unital map exists unless \(N\mid q\).
The zero map (sending \(1\mapsto0\)) carries no information.

For the FFS the ground field is chosen small, \(\log q=o(DH)\). Proposition 1
then says a unital map exists only if \(N\mid q=p^m\), i.e. \(N=p^j\) is a
power of the known prime \(p\). In that case \(p\) is already known and
factoring \(N\) is trivial (an integer \(j\)-th root). Taking \(q\) larger to
force \(N\mid q\) does not help: it raises the \(L\)-parameter to \(L_{q^n}\)
with \(q^n\ge N^n\), which is not an \(L_N[1/3]\) algorithm, and \(N\mid q\)
already exhibits \(N\) as a power of the known \(p\).

**Consequence.** The FFS's char-\(q\) world and \(\mathbb Z/N\) are connected by
a unital map exactly on inputs whose prime base is already known. The transfer
is circular on hard inputs. This is the exact characteristic obstruction.

### 4.2 Field size versus \(N\)

The FFS complexity is \(L_{q^n}[1/3,c]\) in the **field size** \(q^n\). The
factoring problem is \(L_N[1/3,c']\) in the **input** \(N\). A transfer must
identify the object being processed with \(\mathbb Z/N\):

- If \(q^n=N\), then \(N\) must be a prime power. For \(N=p^k\) with \(k\ge2\),
  the base \(p\) is recovered in polynomial time by integer roots, so this is
  an easy special case; for squarefree \(N\) there is no such representation
  at all.
- Even when \(N=q^n\), FFS solves the **discrete logarithm** in
  \(\mathbb F_N\), not the factorization of \(N\). These are different
  problems; a DLP relation does not yield a divisor of \(N\).

So "field size \(=N\)" and "factor \(N\)" do not coincide. This is a category
mismatch, not a quantitative gap.

### 4.3 Smoothness over \(\mathbb F_q[X]\) does not certify integer smoothness

In \(\mathbb F_q[X]\), "\(B\)-smooth" means all irreducible factors have degree
\(\le b\), and the count is governed by \(q^{\deg}\). In \(\mathbb Z[X]/(f)\)
the norm of \(a-b\alpha\) is the integer \(b^d f(a/b)\); "smooth" means
integer-smooth, and its size is \(\asymp h\,B^d\), where \(h\) is the
coefficient height and \(B\) the sieve box.
The clean \(\mathbb F_q[X]\) count does not apply, and the small height \(q\)
becomes the base-\(m\) height \(N^{1/(d+1)}\). The polynomial ring per se gives no
gain; the gain is the smallness of the coefficient ring.

### 4.4 Reduction modulo \(N\)

An FFS relation is a polynomial identity modulo \(F\) over \(\mathbb F_q\), or
a square in \(\mathbb F_{q^n}\). To use it for \(N\), lift coefficients to
integers in \([0,q)\). The lifted identity holds **modulo \(q\)**, not modulo
\(N\):
\[
\prod_i(a_i-b_iX)-S(X)^2=q\,H(X)\quad\text{in }\mathbb Z[X].
\]
Evaluating at \(X=m\) gives a square congruence modulo \(q\) (and modulo
\(\gcd(N,q)\)), not modulo \(N\). To get a square congruence modulo \(N\) one
needs the identity in \(\mathbb Z[X]\), i.e. an NFS relation over \(\mathbb Z\),
or a ring map \(\mathbb F_q\to\mathbb Z/N\), which §4.1 forbids. The gcd step
that turns a square congruence into a factor therefore has no input.

## 5. The quantitative wall: polynomial selection

The four obstructions above are structural. There is also a sharp quantitative
statement about the only remaining hope: obtaining a defining polynomial of
sub-generic height.

**Base-\(m\) gives \(\theta=d/(d+1)\to1\).** Write \(N\) in base
\(m=\lfloor N^{1/(d+1)}\rfloor\),
\(N=\sum_{i=0}^d c_i m^i\) with \(0\le c_i<m\), and set
\(f(X)=\sum c_iX^i\). Then \(f(m)=N\), \(\deg f=d\), and
\(\operatorname{height}(f)<m=N^{1/(d+1)}\). This is polynomial-time
constructible and has
\[
A=\frac{\log N^{1/(d+1)}}{DH}=\frac{D}{d+1}=\frac1\delta\cdot\frac{d}{d+1},
\qquad
\theta=\frac{d}{d+1}=1-\frac{1}{d+1}\to1 .
\]
It is the generic GNFS polynomial; its limiting constant is
\(C(1)=(64/9)^{1/3}\).

**A sub-generic height would need a different polynomial.** To get a fixed
\(\theta<1\) one needs \(f\) of height \(N^{\theta/d}\) with
\(f(m)\equiv0\pmod N\). The natural geometry-of-numbers construction is the
lattice
\[
L_m=\{f\in\mathbb Z[X]_{\deg\le d}: f(m)\equiv0\pmod N\},
\]
of index \(N\) in \(\mathbb Z^{d+1}\). Minkowski gives a nonzero
\(f\in L_m\) of height \(O(N^{1/(d+1)})\). For \(m\sim N^{1/(d+1)}\) this
vector is not divisible by \(X-m\) (that would force height
\(\ge|m|\gg N^{1/(d+1)}\)), so \(f(m)\neq0\) and \(N\mid f(m)\). Hence lattice
selection does construct a valid defining polynomial, but its height is the
*same order* \(N^{1/(d+1)}\) as base-\(m\):
\[
A_{\rm lat}=\frac{\log N^{1/(d+1)}}{DH}
=\frac{1}{\delta}\cdot\frac{d}{d+1},
\qquad
\theta_{\rm lat}=\frac{d}{d+1}\to1 .
\]
So lattice selection does **not** lower the constant. A fixed \(\theta<1\)
would need a height exponentially smaller than Minkowski's \(N^{1/(d+1)}\);
that is the SNFS special-form phenomenon, not a polynomial-selection tweak.

> **Fan-versus-height lemma [elementary].** Let \(f\) have height \(H_f\) and
> root \(m\bmod N\) with \(|m|\approx N^{1/d}\). A nontrivial member of the
> Coppersmith fan has the form \(f^{(i)}=f+(X-m)g_i\) with \(g_i\ne0\). Then
> \[
> \operatorname{height}(f^{(i)})\ \ge\ |m|\,\operatorname{height}(g_i)-H_f
> \ \approx\ N^{1/d}-H_f .
> \]
> If \(H_f=o(N^{1/d})\) (the SNFS/FFS small-coefficient case), every
> nontrivial fan member has height \(\Omega(N^{1/d})\), i.e. \(A=1/\delta\),
> not \(0\).

This is why SNFS and MNFS do not compose for free. The MNFS fan needs
\(e^{\eta H}\) distinct polynomials with the same root; each nontrivial one
picks up the \(|m|\approx N^{1/d}\) term and loses the special-form height.
Over \(\mathbb F_q\), by contrast, \(|m|<q\) and every fan member still has
height \(q\); the advantage is closed under the fan only because the ground
field is small. Once again the obstruction is the ground ring: \(\mathbb Z\)
has no small elements of large degree.

**Coverage of bounded-height and sub-generic forms [elementary].** Fix
\(d\ge2\) and a height bound \(H\). The number of \(N\le X\) of the form
\(N=f(m)\) with \(\deg f=d\), \(\operatorname{height}(f)\le H\), is at most
\[
(2H+1)^{d+1}\,O\!\left(\left(\frac{X}{H}\right)^{1/d}\right),
\]
because \(f(m)\le X\) with \(\deg f=d\) forces
\(|m|\lesssim(X/H)^{1/d}\). For
\(H=O(1)\) and fixed \(d\) this is \(O(X^{1/d+o(1)})\); summing over
\(d\le(\log X)^{1/3}\), the dominant term is \(d=2\), so the bounded-height
SNFS class has \(O(X^{1/2+o(1)})\) elements. This is the standard SNFS
density-zero count.

In the \(L[1/3]\) regime the algorithm fixes \(d=\delta D\to\infty\) and
height \(H=N^{\theta/d}\), with an irreducible \(f\) (so \(f(m)\ne0\)) and the
root in the NFS range \(|m|\le N^{1/d+o(1)}\). Then the number of polynomials
is \((2H+1)^{d+1}\le(3H)^{d+1}=X^{\theta+o(1)}\), the number of roots is
\(X^{1/d+o(1)}\), and for each \((f,m)\) the number of divisors \(N\le X\) of
\(f(m)\) is \(X^{o(1)}\), because
\(f(m)\le(d+1)Hm^d\le X^{1+o(1)}\). Hence the number of representable
\(N\le X\) is at most
\[
X^{\theta+1/d+o(1)}=X^{\theta+o(1)},
\]
which is \(o(X)\) for every fixed \(\theta<1\). So **in the very regime where
\(C(\theta)\) is computed, a sub-generic-height representation is a
density-zero property for every \(\theta<1\), not only \(\theta=0\).** The
count does not forbid a particular specially-crafted \(N\) from having a
representation; it says a general \(N\) does not. Consequently even an oracle
that returns a sub-generic representation whenever one exists would run at
\(C(\theta)\) only on a density-zero set of inputs and must fall back to the
best general method (currently MNFS \(1.9019\) or GNFS \(1.923\)) on the rest.
The resulting per-input worst-case constant is at least that fallback, not
\(C(\theta)\).

## 6. Tori and cyclotomic representations

**Tori give \(L[1/2]\), not \(L[1/3]\).** The multiplicative group
\(\mathbb G_m(\mathbb Z/N)=(\mathbb Z/N)^\times\), the norm-one torus of a
quadratic extension (the \(p+1\) method), ECM, and cyclotomic variants all
work with a one-dimensional group law. A relation is a single element whose
order is smooth; the relevant size is \(|G|\approx N\) (or \(\approx p\)), so
the smoothness cutoff is \(N^{1/u}\) with \(u\sim\sqrt{\log N/\log\log N}\),
giving \(L[1/2]\). There is no second coordinate to trade against the first,
hence no \(L[1/3]\) trade-off. ECM is the proved representative:
\(L_p[1/2,\sqrt2]\) [Lenstra 1987].

**Cyclotomic forms are an SNFS subclass.** Writing \(N=\Phi_k(a)\) (or
\(N=\operatorname{Nm}_{K/\mathbb Q}(a)\) for \(K\) cyclotomic) is a
small-coefficient special form when \(\Phi_k\) has small coefficients and
\(\deg\Phi_k=\varphi(k)\) is not too large. It is covered by the SNFS class
(constant \(1.526\)) and has density zero by §5. Two cautions: \(\Phi_k\) does
not always have small coefficients (it can exceed \(1\) once \(k\) has several
prime factors), and \(\varphi(k)\) grows, so "cyclotomic" is not a general
representation. It is a family of special forms, not a transfer.

## 7. Subclass coverage and the general fallback

| Class | Defining data | Constant | Coverage of \(N\le X\) | Constructible? |
|---|---|---:|---|---|
| FFS / SNFS | known small \(f\), \(N=f(m)\) | \(1.526286\) | \(O(X^{1/2+o(1)})\) | given \(f\); not for arbitrary \(N\) |
| \(a^n\pm b^n\), \(\Phi_k(a)\) | the form itself | \(1.526286\) | \(O(X^{1/2+o(1)})\) | given the form |
| GNFS | base-\(m\) polynomial | \(1.922999\) | all \(N\) | yes, polynomial time |
| MNFS | base-\(m\) + fan | \(1.901884\) | all \(N\) (heuristic) | yes (heuristic supply) |
| higher-dim terminal box | \(r\ge3\) lattice | \(1.817121\) guarded / \(1.526286\) thin | model-level | **open** (see below) |
| factory/batch | shared precomputation | \(1.639\) per further integer | amortized, not per-input | batch only |

The FFS/SNFS transfer is real but covers a density-zero subclass. The
general fallback is GNFS \(1.923\), or the heuristic MNFS \(1.902\). Neither
is below \(1.90\). The only sub-\(1.90\) numbers in the repo come from other
mechanisms, **not** FFS transfers:

- the higher-dimensional terminal box of
  [`terminal-dimension-barrier.md`](terminal-dimension-barrier.md) gives
  \(6^{1/3}=1.817121\) under the box guard \(g\ge1\), or
  \((32/9)^{1/3}=1.526286\) for the thin box \(r=4\); the thin-box value needs
  a pointwise supply that fails when the box side is below the modulus, and the
  \(r\ge3\) terminal form is not constructed;
- the factorization factory's \(1.639\) is an amortized per-further-integer
  cost, not a per-input worst case.

These are different mechanisms (terminal lattice dimension, batch sharing),
orthogonal to the FFS height question.

The \(1.526\) end is also the claimed constant floor of the standard
NFS/tower framework [Zhu–Lv–Liu 2026]: the exponent floor \(1/3\) is proved;
the constant part is stated in the abstract and should be treated as claimed
unless the full proof is checked
[`sub-190-survey.md`](sub-190-survey.md). Within that framework the gap
\(1.526\to1.923\) is exactly the general-\(N\) polynomial-selection gap, not a
missing sieving step.

## 8. What is proved and what is speculative

| Statement | Status | Where |
|---|---|---|
| \(\mathbb F_{\!q}\to\mathbb Z/N\) unital \(\Rightarrow N\mid q\) | **[proved]** | Prop. 1, §4.1 |
| FFS \(L\)-parameter is the field size \(q^n\), not \(N\) | **[elementary]** | §4.2 |
| FFS relation lifts only modulo \(q\), not \(N\) | **[elementary]** | §4.4 |
| bounded-height forms cover \(O(X^{1/2+o(1)})\); sub-generic height \(\theta<1\) is density-zero in the \(L[1/3]\) regime | **[elementary]** | §5 |
| fan members lose the small height (\(|m|\approx N^{1/d}\)) | **[elementary]** | §5 lemma |
| \(C(\theta)=((32/9)(1+\theta))^{1/3}\) | **[model]/[heuristic]** | §2, from the NFS accounting |
| \(\theta_*=0.92909\) for \(1.90\) | **[arithmetic]** | §2 |
| base-\(m\) has \(\theta=d/(d+1)\to1\) | **[elementary]** | §5 |
| lattice selection gives the same \(\theta=d/(d+1)\to1\), no gain | **[elementary]** | §5 |
| sub-generic height exists for only \(o(X)\) inputs; no construction for general \(N\) | **[elementary density; open construction]** | §5 |
| tori give \(L[1/2]\), cyclotomic forms are SNFS | **[standard]** | §6 |
| FFS constant \(1.526\) is SNFS's \(A=0\) branch | **[standard]** | §3 |

The load-bearing statement is the model \(C(\theta)\) of §2, which is the
NFS/SNFS accounting, not a theorem. Given that model, the general-\(N\)
conclusion is stronger than "no known construction": §5 shows that for any
fixed \(\theta<1\) the representations exist for only \(o(X)\) inputs, so even
a perfect constructor would fall back to the best general method on almost all
inputs and could not give a general-\(N\) constant below the fallback
\(1.9019\). A construction of a \(\theta<1\) polynomial would improve a
density-zero subclass (and would be a major NFS polynomial-selection advance),
but it would not, by itself, produce a general-\(N\) constant below \(1.90\).

## 9. Verdict

**No general-\(N\) constant below \(1.90\) follows from transferring the
function-field sieve.** The exact obstructions are:

1. **Characteristic/ground field.** The FFS needs a small coefficient field
   \(\mathbb F_q\); a unital \(\mathbb F_q\)-algebra structure on \(\mathbb Z/N\)
   forces \(N\mid q=p^m\), i.e. \(N\) is a power of the known \(p\), so a
   factor is already known.
2. **Field size.** The FFS \(L\)-parameter is the field size \(q^n\); a field
   of size \(N\) exists only for prime powers, and FFS computes discrete logs,
   not factorizations.
3. **Smoothness.** The \(\mathbb F_q[X]\) Dickman law and height \(q\) are
   characteristic-\(q\) facts; over \(\mathbb Z[X]/(f)\) the height is the
   base-\(m\) height \(N^{1/(d+1)}\).
4. **Reduction.** An FFS square relation is an identity mod \(q\); transporting
   it to \(\mathbb Z/N\) needs the forbidden map of (1).
5. **Polynomial selection.** Base-\(m\) gives height \(N^{1/(d+1)}\),
   \(\theta=d/(d+1)\to1\); lattice selection gives the same order, so no gain.
   A fixed \(\theta<1\) is the SNFS special-form phenomenon, and the fan
   destroys it for general \(N\).

The \((32/9)^{1/3}\) is a statement about the special-form integer \(q^n\), not
about general integers. The transfer exists on the SNFS subclass, covers
\(O(X^{1/2+o(1)})\) of the inputs, and leaves GNFS \(1.923\) / MNFS
\(1.902\) as the general fallback. A general-\(N\) route below \(1.90\) cannot
come from sub-generic polynomial selection: by §5 those representations are
density-zero, so any such selection falls back to the general method on almost
every input. It would have to come from a genuinely new relation-collection or
linear-algebra mechanism, or from the orthogonal terminal-box/factory devices,
not from the function-field sieve.

## 10. Reproduction

```python
import math
c_ffs  = (32/9)**(1/3)                       # 1.5262856567
c_gnfs = (64/9)**(1/3)                       # 1.9229994271
c_mnfs = ((92+26*math.sqrt(13))/27)**(1/3)   # 1.9018836119
print(c_ffs, c_gnfs, c_mnfs)

C = lambda t: ((32/9)*(1+t))**(1/3)
for t in [0, 1/3, 1/2, 2/3, 0.8, 0.9, 0.92909, 0.93484, 1.0]:
    print(t, C(t))

theta_star = 1.90**3/(32/9) - 1              # 0.92909375
print(theta_star, C(theta_star))             # 1.9
```

The identity \(C(0)=(32/9)^{1/3}\), \(C(1)=(64/9)^{1/3}\) checks the
interpolation against the SNFS and GNFS values of
[`coppersmith-mnfs-constant.md`](coppersmith-mnfs-constant.md).

## References

- L. M. Adleman, *The function field sieve*, Algorithmic Number Theory
  (ANTS I), Lecture Notes in Comput. Sci. **877** (1994), 108–121.
- L. M. Adleman and M.-D. Huang, *Function field sieve method for discrete
  logarithms over finite fields*, Inform. and Comput. **151** (1999), 5–16.
  (Expected time \(L_{p^n}[1/3,(32/9)^{1/3}+o(1)]\) for
  \(\log p<n^{1/2+\epsilon}\).)
- A. Joux, R. Lercier, N. Smart, and F. Vercauteren, *The number field sieve
  in the medium prime case*, CRYPTO 2006, Lecture Notes in Comput. Sci.
  **4117** (2006), 326–344. (The constant degrades to \((64/9)^{1/3}\) as the
  characteristic grows.)
- P. Stevenhagen, *The number field sieve*, lecture notes,
  Universiteit Leiden. (\(c=(64/9)^{1/3}\) general, \((32/9)^{1/3}\) for
  special-form \(n=r^e\pm s\).)
- J. P. Buhler, H. W. Lenstra, Jr., and C. Pomerance, *Factoring integers with
  the number field sieve*, Lecture Notes in Math. **1554** (1993), 50–94.
- D. Coppersmith, *Modifications to the number field sieve*, J. Cryptology
  **6** (1993), 169–180. DOI 10.1007/BF00198464.
- O. Schirokauer, *The special function field sieve*, SIAM J. Discrete Math.
  **16** (2002), 81–98. (The special FFS matches the SNFS constant.)
- Y. Zhu, C. Lv, and J. Liu, *On the complexity formulae of the number field
  sieve and its variants*, Des. Codes Cryptogr. **94** (2026), 51. (Framework
  exponent floor; the constant floor \((32/9)^{1/3}\) is stated and should be
  treated as claimed.)
- H. W. Lenstra, Jr., *Factoring integers with elliptic curves*, Ann. of Math.
  **126** (1987), 649–673.
- Internal: [`coppersmith-mnfs-constant.md`](coppersmith-mnfs-constant.md)
  (units and the \(A=0\)/\(A=1/\delta\) derivation),
  [`terminal-dimension-barrier.md`](terminal-dimension-barrier.md)
  (the sub-\(1.90\) box numbers),
  [`sub-190-survey.md`](sub-190-survey.md) (the independent landscape survey),
  and [`faster-factoring-landscape.md`](faster-factoring-landscape.md)
  (the landscape table).

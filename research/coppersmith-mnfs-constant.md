# Coppersmith's MNFS constant in the \(L[1/3,c]\) units

**Status.** Reconstruction and comparison note. The constants \(1.902\) and \(1.923\) are heuristic NFS estimates; \(1.526\) is the heuristic SNFS estimate for special-form inputs; \(1.9431417\) is the conditional upper coefficient of the r44 algorithm in the paper's own accounting. None of the first three is a proved general-integer factoring bound, and the r44 exclusion at \(1.9431365\) is a bound for one specified model, not for factoring. This note makes no claim below \(1.923\).

## 1. Units and the terminal row

Write
\[
L_N[1/3,c]=\exp\bigl((c+o(1))H\bigr),\qquad
H=\Lambda(N)=(\log N)^{1/3}(\log\log N)^{2/3},
\]
and \(D=(\log N/\log\log N)^{1/3}\), so \(H=D\log\log N\) and \(\log N=D^2H\). A quantity \(e^{xH}\) has coefficient \(x\). Heights of the rational value and of the algebraic norm are naturally measured on the larger \(DH=L[2/3]\) scale; a smoothness loss is measured on the \(H\) scale.

The terminal step of a descent has parent \(B^{1+o(1)}\), child cutoff \(B\), and a box of \(e^{(2v+o(1))H}\) pairs. Let the rational cutoff be \(e^{rH}\), the per-field algebraic cutoff be \(e^{aH}\), and the degree be \(d=\delta D\). For a field whose polynomial has coefficient height \(A\) on the \(DH\) scale, the two ordinary heights are
\[
\text{rational: } \frac1\delta,
\qquad
\text{algebraic: } A+\delta v.
\]
The Dickman estimate gives the losses
\[
s_R\ge \frac{1}{3\delta r},
\qquad
s_A\ge \frac{A+\delta v}{3a}.
\]
(The factor \(1/3\) is the standard \(u\log u\) conversion: \(\log D\sim \tfrac13\log\log N\) and \(D\log\log N=H\).)

If \(f\) is the exponent of the number of fields, a rational-smooth point can be tested in each field. The total yield is
\[
e^{(2v-s_R-s_A+f+o(1))H}.
\]
The column exponent is
\[
c=\max(r,a+f),
\]
because each retained field charges its own algebraic base. The sparse solve charges \(2c\), and the scan charges \(2v\). Thus a full-sweep budget \(C\) must satisfy
\[
C\ge \max\{2v,\;2v-s_R+f,\;2c\},
\]
and the relation supply must satisfy
\[
2v-s_R-s_A+f\ge c. \tag{1}
\]
In the relaxed terminal ledger one drops the other rows, takes \(v\le C/2\), \(r\le C/2\), and uses the necessary consequence \(c\ge a+f\) of (1):
\[
2v\ge a+s_R+s_A. \tag{2}
\]
At the optimum \(v=r=C/2\). What remains is the choice of \(a\) relative to \(r\), and of the field count \(f\).

## 2. The three constants from one inequality

### 2.1 SNFS: small coefficients, common cutoff

For a special-form input \(N=f(m)\) with \(f\) of small coefficients, the algebraic height is \(A=0\): the norm of \(a-b\alpha\) is essentially the \(d\)-th power of the box scale, with height \(\delta v\) on the \(DH\) scale and no \(1/\delta\) term. SNFS uses one common cutoff \(b=r=a\). With \(v=C/2\), (2) becomes
\[
C\ge b+\frac{1}{3\delta b}+\frac{\delta C}{6b}.
\]
For fixed \(b\), the last two terms are minimized over \(\delta\) by AM–GM:
\[
\frac{1}{3\delta b}+\frac{\delta C}{6b}\ge \frac{\sqrt{2C}}{3b}.
\]
Hence
\[
C-b\ge \frac{\sqrt{2C}}{3b}.
\]
Put \(b=xC\):
\[
C^{3/2}x(1-x)\ge \frac{\sqrt2}{3}.
\]
Since \(x(1-x)\le 1/4\), with equality at \(x=1/2\),
\[
C^3\ge \frac{32}{9},
\qquad
C\ge \left(\frac{32}{9}\right)^{1/3}=1.5262856567\ldots
\]
The optimum is \(b=C/2\), \(\delta=\sqrt{2/C}\), and \(s_R=s_A=b\). This is the classical SNFS estimate. It uses the special-form hypothesis twice: the existence of a small-coefficient \(f\) with \(f(m)\equiv0\pmod N\), and the resulting absence of the \(1/\delta\) algebraic height.

### 2.2 GNFS: general polynomial, common cutoff

For a general input the polynomial has coefficients of height \(1/\delta\) on the \(DH\) scale, so \(A=1/\delta\). GNFS also uses one common cutoff \(b=r=a\). Now
\[
C-b\ge \frac{1}{3\delta b}+\frac{1/\delta+\delta C/2}{3b}
= \frac{2}{3\delta b}+\frac{\delta C}{6b}
\ge \frac{2\sqrt C}{3b},
\]
again by AM–GM. With \(b=xC\),
\[
C^{3/2}x(1-x)\ge \frac23,
\]
so
\[
C^3\ge \frac{64}{9},
\qquad
C\ge \left(\frac{64}{9}\right)^{1/3}=1.9229994271\ldots
\]
The optimum is \(b=C/2\), \(\delta=2/\sqrt C\), with \(s_R=1/(3\delta b)=0.2403749\ldots\) and \(s_A=(1/\delta+\delta C/2)/(3b)=0.7211248\ldots\).

This is exactly the trade-off in the paper's terminal-step barrier: a rational value of size \(M\), an algebraic norm of size \(MB^{dg}\), a factor base \(B\), and a box of area \(B^{2g}\). The paper's Proposition `prop:barrier` proves \(c\ge(64/9)^{1/3}\) *inside that accounting*, by a different parameterization. It is a proved model-relative floor, not a lower bound for factoring.

### 2.3 Coppersmith MNFS: multiple polynomials, decoupled cutoffs

Coppersmith's modification keeps one root \(m\) modulo \(N\) but uses \(e^{(\eta+o(1))H}\) irreducible polynomials \(f^{(i)}\) of the same degree with \(f^{(i)}(m)\equiv0\pmod N\). A relation is a pair \((a,b)\) such that \(a-bm\) is \(B\)-smooth and *some* \(f^{(i)}(a,b)\) is \(B'\)-smooth. Thus:

- the rational smooth value \(a-bm\) is shared by all fields;
- the per-field algebraic cutoff is \(a\), but the effective algebraic column exponent is \(a+\eta\), because each field contributes its own base;
- the rational cutoff \(r\) can exceed the per-field algebraic cutoff \(a\), which is the asymmetry that the shared rational side makes affordable.

Set \(a=tC/2\) with \(0<t\le1\), \(r=v=C/2\), and \(f=\eta=r-a\). Then \(c=\max(r,a+\eta)=r\), and (2) reads
\[
C-a\ge \frac{1}{3\delta r}+\frac{1/\delta+\delta C/2}{3a}.
\]
Substituting \(r=C/2\) and \(a=tC/2\),
\[
C\left(1-\frac t2\right)
\ge \frac{2(1+1/t)}{3\delta C}+\frac{\delta}{3t}.
\]
AM–GM over \(\delta\) gives
\[
C\left(1-\frac t2\right)
\ge \frac{2\sqrt2}{3}\frac{\sqrt{1+t}}{t\sqrt C},
\]
hence
\[
C^3\ge \frac{8(1+t)}{9t^2(1-t/2)^2}. \tag{3}
\]
The logarithmic derivative of the right side has the sign of \(3t^2+2t-4\). The minimum is at
\[
t_*=\frac{\sqrt{13}-1}{3}=0.8685170918\ldots,
\]
where
\[
C^3=\frac{92+26\sqrt{13}}{27}=6.8794197467\ldots,
\qquad
C=\left(\frac{92+26\sqrt{13}}{27}\right)^{1/3}
=1.9018836118\ldots
\]
At the optimum:
\[
r=v=\frac C2=0.9509418059\ldots,\quad
a=\frac{t_*C}{2}=0.8259092118\ldots,\quad
\eta=r-a=0.1250325942\ldots,
\]
\[
\delta=\sqrt{\frac{2(1+t_*)}{C}}=1.4017532353\ldots,\quad
s_R=0.2500651883\ldots,\quad
s_A=0.8259092118\ldots=a.
\]
The effective algebraic column exponent is \(a+\eta=r\), so the column count and the sparse solve stay at \(c=r=C/2\), while the required supply is only \(a+s_R+s_A\). This is the entire gain.

### 2.4 The field fan is essential

If one keeps a single field (\(f=0\)) but still allows \(a<r\), then \(c=r\) and (1) requires the stronger supply \(2v-s_R-s_A\ge r\), i.e. with \(v=C/2\),
\[
\frac C2\ge \frac{2(1+1/t)}{3\delta C}+\frac{\delta}{3t}.
\]
AM–GM gives
\[
C^3\ge \frac{32(1+t)}{9t^2},
\]
whose right side is decreasing in \(t\) on \((0,1]\), so the minimum is at \(t=1\), where it is \(64/9\). Thus asymmetric cutoffs alone do not improve the constant; the multiple fields are what let the algebraic cutoff drop below the rational cutoff without having to supply \(r\) algebraic relations at the lower cutoff. Equivalently, the \(+\eta\) in the yield and the \(+\eta\) in the effective algebraic base cancel in (1), and only then does the asymmetry pay.

## 3. Exactly which row and norm change

It is worth separating three mechanisms that are often conflated.

1. **Multiple polynomials / multiple fields.** This is the MNFS mechanism. It changes the *relation-yield row*: one rational smooth value is tested against \(e^{\eta H}\) algebraic norms instead of one. The rows for the shared rational table are paid once. The algebraic columns are paid per field, but their effective base is \(a+\eta\), which is balanced against \(r\).

2. **More relations per smoothness test.** This is the same mechanism seen from the supply side. The yield per rationally eligible point is multiplied by \(e^{\eta H}\). The per-field smoothness probability is still \(e^{-s_A H}\) with \(s_A=(1/\delta+\delta v)/(3a)\); the extra factor is the number of fields, not a better smoothness law.

3. **A different algebraic norm.** This is *not* what MNFS does. Each \(f^{(i)}\) still has coefficients of height \(1/\delta\) on the \(DH\) scale, so each per-field algebraic norm is still of size \(M B^{dg}\). MNFS does not shrink the individual norm. The method that shrinks the algebraic norm is SNFS, where the small coefficients remove the \(1/\delta\) term (\(A=0\)). That is a special-form-only saving and does not apply to a general \(N\).

So the correct one-line description is: **MNFS splits the common cutoff \(b\) into a rational cutoff \(r=b\) and a per-field algebraic cutoff \(a<b\), and pays for the gap \(b-a\) with \(e^{(b-a)H}\) fields; the shared rational table and the field fan make the split affordable, while the per-field algebraic norm is unchanged.**

## 4. Heuristic assumptions and proof status

The derivation in §2.3 uses the following, all standard in NFS analyses:

- **Smoothness (Dickman) heuristic.** The number of \(B\)-smooth values of size \(X\) is \(X\rho(\log X/\log B)\), and the rational and algebraic smoothness events behave independently enough for the product of the two probabilities. The \(1/3\) losses are the leading \(u\log u\) terms of this estimate.
- **Polynomial existence and height.** There are \(e^{\eta H}\) irreducible polynomials of degree \(d=\delta D\) with a common root \(m\) modulo \(N\) and coefficient height \(e^{O(DH)}\). In the randomized construction this is generated and averaged over; in the heuristic account it is assumed.
- **Rank / dependency supply.** The algebraic columns produced by the field fan contain enough independent parity directions to produce a dependency, and the resulting square congruence is nontrivial with non-negligible probability.
- **Square root and extraction.** The algebraic square root can be computed and verified, and the gcd of the two roots is proper with the usual probability.

What is actually proved:

- The constant \(1.902\) is a **heuristic optimization** under the above assumptions. It is not a proved bound for general factoring.
- Lee and Venkatesan give a randomized NFS analysis. Theorem 2.1 proves that a randomized NFS finds a square congruence in expected time \(L_N[1/3,(64/9)^{1/3}]\). Remark 2.7 and Remark 4.4 extend the same analysis to Coppersmith's multiple-polynomial sieve at \(L_N[1/3,((92+26\sqrt{13})/27)^{1/3}]\). These are proved expected-time bounds for producing a square congruence, not for producing a nontrivial factor. Theorem 2.3 obtains a nontrivial factor only under Conjecture 7.1 for semiprimes whose two prime factors are both \(3\bmod4\).
- The paper's \(1.923\) terminal-step barrier is proved *within its specified single-field, common-cutoff accounting*. It is not a lower bound for factoring, and it does not cover the multiple-field supply law of §2.3.
- The r44 coefficient \(1.9431417\) is a conditional upper bound proved on paper under RH, Dirichlet GRH, the corrected KeyBreak estimates, the Cureton–Thorner premise, and Younis's theorem. Its finite ledger is Lean-checked. It is not a lower bound, and the paper explicitly makes no claim of beating the heuristic NFS.

## 5. Comparison table

| Constant | Value | Method / model | Applies to | Proof status |
|---|---:|---|---|---|
| \((32/9)^{1/3}\) | \(1.5262856567\ldots\) | SNFS: small-coefficient \(f\), \(A=0\), common cutoff | Special-form \(N=f(m)\) with small \(f\) (e.g. \(a b^n+c\), Cunningham numbers) | Heuristic. **No general-\(N\) bound.** The special-form hypothesis is essential. |
| \((64/9)^{1/3}\) | \(1.9229994271\ldots\) | GNFS: one field, coefficients of height \(1/\delta\), common cutoff \(r=a\) | General \(N\) | Heuristic for NFS. In this paper also a proved floor inside the specified single-field terminal-step accounting (not a factoring lower bound). Lee–Venkatesan prove a randomized square congruence at this constant; fruitfulness conditional (Conjecture 7.1). |
| \(((92+26\sqrt{13})/27)^{1/3}\) | \(1.9018836118\ldots\) | Coppersmith MNFS: \(e^{\eta H}\) polynomials, shared rational side, \(a<r\), \(\eta=r-a\) | General \(N\), under the NFS heuristics | Heuristic optimization. Lee–Venkatesan Remark 2.7/4.4 give a randomized square-congruence bound at this constant; fruitfulness conditional. No proved general factoring bound. |
| \(19431417/10^7\) | \(1.9431417\) | r44 ledger: one base, 38 auxiliary ideal levels + rational entry, two residual timers | General \(N\) (every \(N\ge2\)) | Conditional upper bound proved on paper under RH, Dirichlet GRH, corrected KeyBreak estimates, CT and Younis; exact ledger certificate. **Not a lower bound for factoring.** Model exclusion at \(1.9431365\) for r44's shared-base two-timer model. |

Two cautions on the table:

- The \(1.923\) row has two meanings. As a heuristic GNFS constant it is a general-\(N\) *estimate*. As the paper's Proposition `prop:barrier` it is a *proved* lower bound on the specified single-field terminal-step accounting. Neither is a proved lower bound for factoring general integers.
- The \(1.526\) row is **not** a general-integer result. It requires a known small-coefficient polynomial \(f\) with \(f(m)\equiv0\pmod N\). For a general \(N\), the same algorithm has the larger algebraic norm and the relevant constant is \(1.923\), not \(1.526\).

## 6. Compatibility with the r44 auxiliary and timer structure

The r44 ledger is a single-base, private-row design. Its fixed constants are \(b=.85058\), \(k=1.00508\), \(t=.73778\), \(\xi=10^{-8}\), and cap \(19431417/10^7\). Its terminal/auxiliary rows are:

- a rational entry and \(38\) auxiliary ideal levels, all tying at the cap;
- the \(38\) levels are levels of **one auxiliary bank with a same-field ideal descent**, not \(38\) Coppersmith fields. Each level uses the slope in the same field with its own parent debit. The row is one algebraic norm per relation, at the common cutoff \(b\).
- two residual timers on the shared base, with timer coefficient \(1.94326\). The first and second residuals are priced by timed calls of the fixed r42 program, which calls r22, which calls r20. The second residual timer is the closest row, with headroom \(8.389162366218\cdot10^{-8}\).
- the two-timer exclusion is \(1.9431365\); the witness cap exceeds it by \(13/2500000=5.2\cdot10^{-6}\). This is a bound for r44's shared-base two-timer model, not a factoring lower bound.

The MNFS improvement is **not** compatible with this structure as certified, for three separate reasons.

1. **The auxiliary levels are not a field fan.** The \(38\) ideal levels are sequential cleanups in one field. Coppersmith's construction needs \(e^{(\eta+o(1))H}\) distinct polynomials with a common rational side, with \(\eta=0.1250326\ldots\) at the optimum. A fixed cleanup depth of \(38\) (or the nested depths \(36,37,119\)) is not \(e^{\eta H}\), and the r44 ledger charges one algebraic norm per level rather than a fan of norms per rational point. Reinterpreting the levels as Coppersmith fields would change the algorithm and every row.

2. **The timers act on a different row.** The timers price the two residual *private* coordinates by calling fixed earlier programs. They reduce the private-screen/residual charge; they do not change the terminal relation supply, the rational/algebraic cutoff split, or the number of algebraic norms per rational smooth value. They are orthogonal to the MNFS trade-off. The paper's own MNFS-track comparison makes this quantitative: with every old-row charge kept, the one-field floor is about \(1.94643\) and the several-field floor about \(1.94637\), a gain of at most \(0.0004\) as stated in the paper (the rounded floors differ by \(6\cdot10^{-5}\)). The \(1.902\) figure is a *terminal-step-only, height-free* relaxation; it is not the coefficient of the full r44 ledger.

3. **The r44 exclusion does not model multiple fields.** The exclusion at \(1.9431365\) is an exact certificate for the shared-base two-timer model. It neither realizes nor excludes the \(1.902\) terminal gain. Conversely, the \(1.902\) heuristic is not a bound that the r44 certificate contradicts; the two are statements about different cost models. No audited composition of MNFS with the r44 timers exists.

Since \(1.9431417>1.923\), the r44 design is not a competitor to GNFS in this accounting; the paper says so explicitly and makes no comparison claim beyond the numbers.

**Verdict.** The \(1.902\) improvement requires a different algorithm at the terminal step: a shared rational table (or an equivalent triple search) with \(e^{\eta H}\) polynomials, decoupled cutoffs \(a<r\), and a new supply/rank proof for the algebraic columns. The r44 auxiliary bank and residual timers do not supply that. One could in principle layer the timers on top of an MNFS terminal step, but that would need a fresh ledger, a fresh two-timer exclusion, and a re-pricing of the private rows; nothing in the r44 certificate does it. The honest statement is that the r44 design neither reaches nor refutes \(1.902\): it operates in a model where the terminal step has a common cutoff and a single algebraic norm.

## 7. What would be needed to make \(1.902\) a coefficient

- A constructive field fan: an explicit family of \(e^{\eta H}\) polynomials of degree \(\delta D\) with common root \(m\), controlled height, and an efficient way to test them at each rationally eligible point.
- A proof that the algebraic columns from the fan have enough rank to produce a dependency, and that the resulting square congruence is nontrivial with non-negligible probability. The Lee–Venkatesan randomized analysis supplies a square congruence under its assumptions; the fruitfulness step is still conditional.
- A re-pricing of every old row (private screen, admission, assembly, dependence, products, root verification) at the new parameters. The mnfstrack floor indicates that the terminal-only gain shrinks to at most \(0.0004\) once these rows are kept; a full \(1.902\) coefficient would need a different way to pay the private rows.
- A new model-relative exclusion for whatever design is proposed. The existing \(1.9431365\) certificate covers only the r44 two-timer model.

## References

- D. Coppersmith, *Modifications to the number field sieve*, J. Cryptology **6** (1993), 169–180. DOI 10.1007/BF00198464.
- J. P. Buhler, H. W. Lenstra, Jr., and C. Pomerance, *Factoring integers with the number field sieve*, Lecture Notes in Math. **1554** (1993), 50–94.
- C. Pomerance, *A Tale of Two Sieves*, Notices Amer. Math. Soc. **43** (1996), 1473–1485. (SNFS and GNFS heuristic constants.)
- J. Lee and R. Venkatesan, *Rigorous analysis of a randomised number field sieve*, J. Number Theory **187** (2018), 92–159; arXiv:1805.08873. Theorem 2.1, Theorem 2.3, Remark 2.7, Remark 4.4.
- The paper's internal MNFS track: `barriers/mnfs-track/` (one-field and several-field floors), `review/rb-mnfs-exclusion/` and `review/reviewer-mnfs-exclusion/` (the \(1.923\) private-row exclusion).
- Research notes: `keybreak-shared-terminal-prebuild.md` (height-free terminal optimum and the \(t_*\) derivation), `cogentic-mnfs-sign-map.md` (sign map and Lee–Venkatesan comparison), `keybreak-public-span-schedule.md` (why an ordinary full-box pool does not supply the target).

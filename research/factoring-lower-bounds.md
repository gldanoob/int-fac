# Factoring lower bounds and the exact status of the \(1.923\) constant

**Status.** Literature and model survey, 30 November 2026. This note creates one
new file; it edits no ledger, Lean file, or Makefile target. It separates four
things that are routinely conflated:

1. a lower bound on **all factoring algorithms**;
2. a lower bound on a **restricted class of algorithms** (generic group/ring,
   straight-line, black-box);
3. a floor inside a **parameterized cost accounting** (a row cannot be cheaper);
4. a **model-relative exclusion** for one specified device.

It also keeps **upper bounds** (algorithm runtimes) separate. The main conclusion
is that no theorem of the form "every factoring algorithm has \(c\ge 1.923\)" (or
any other \(c>0\)) exists, and that the \(1.923\) result is a floor in one
single-field accounting, not a statement about factoring.

---

## 0. Headline

* No lower bound of the form \(L_N[1/3,c]\) for any \(c>0\) is known for general
  integer factoring. The strongest general lower bound is the trivial
  \(\Omega(\log N)\) bit operations needed to read the input. Factoring is in
  \(\mathrm{NP}\cap\mathrm{coNP}\), is not known to be \(\mathrm{NP}\)-hard, and
  \(\mathrm{NP}\)-hardness would collapse the polynomial hierarchy.
* \(1.923\) is **not** a theorem for all algorithms, and **not** a theorem for
  all NFS variants. It is a theorem only inside the **single-field,
  common-cutoff, two-dimensional terminal-step accounting**, conditional on that
  accounting's norm/supply/Dickman axioms. Even there it is a floor on one row,
  not a lower bound on factoring.
* \(1.9019\) (MNFS) is an **upper** bound (heuristic; and a proved expected-time
  bound for the randomized square-congruence variant). There is **no barrier**
  excluding it. It is an explicit counterexample to any claim that all NFS-type
  methods need at least \(1.923\) (for the square-congruence problem; factor
  extraction is conditional).
* \(1.817\) is an **accounting value for a non-realizable ternary object** that
  fails the existence axiom A6 of the terminal model. For genuine \(r\ge3\)
  terminal forms the accounting gives \(2.080\) (injective rank-3 lift),
  \(2.1165\) (thin quadratic), \(2.289\) (guarded quadratic), and it increases
  with \(r\). There is no general barrier against an algorithm at \(1.817\), but
  \(1.817\) is not an established terminal constant.
* The strongest **published framework** lower bound is \(1.526286\)
  (Zhu–Lv–Liu 2026, standard NFS/tower framework), not \(1.923\). It does not
  exclude \(1.817\) or \(1.9019\).
* The strongest **numerical model-relative** bound in the repository is
  \(1.9431365\), for the r44 shared-base two-timer class. It is not a factoring
  lower bound.

---

## 1. What "lower bound" means in an \(L[1/3,c]\) discussion

Write
\[
L_N[1/3,c]=\exp\bigl((c+o(1))H\bigr),\qquad
H=(\log N)^{1/3}(\log\log N)^{2/3}.
\]
Every statement below is asymptotic in \(N\); the \(o(1)\) is not effective
(Le Gluher–Spaenlehauer–Thomé show that the NFS \(o(1)\) converges extremely
slowly [LST21]). The model of computation and the cost unit must be stated with
the constant: bit operations, ring operations, area–time, etc.

Four inequivalent claims are called "a lower bound."

| Type | Form | What it says | Example |
|---|---|---|---|
| **L1. Universal algorithm lower bound** | every algorithm for factoring runs in time \(\ge L[1/3,c]\) | a statement about the problem | **none known** for any \(c>0\) |
| **L2. Restricted-model lower bound** | every algorithm in model \(\mathcal M\) runs in time \(\ge L[1/3,c]\) | a statement about a class of algorithms | generic group/ring, straight-line; but the known bounds are not of \(L[1/3,c]\) form |
| **L3. Accounting floor** | every algorithm in a parameterized cost formula with budget \(c\) is infeasible | a statement about a *row* or a ledger | the single-field terminal floor \(1.922999\) |
| **L4. Model-relative exclusion** | every algorithm in one specified device class costs \(\ge c_0\) | a statement about one device | r44 shared-base two-timer \(1.9431365\) |
| **U. Upper bound** | some algorithm runs in time \(\le L[1/3,c]\) | a statement about an algorithm | GNFS \(1.923\), MNFS \(1.9019\) |

The \(1.923\) number is of type **L3** (and, for the randomized congruence
algorithm, also type **U**). It is never type **L1** or **L2**.

A second distinction is between a **floor** and an **exclusion**:

* a floor at \(c_0\) says "no budget below \(c_0\) is feasible in the model";
* an exclusion of \(c_0\) says "no algorithm in the model can achieve \(c_0\) or
  below";
* a ceiling at \(c_0\) says "this algorithm achieves \(c_0\)".

The same number can be a floor in one model and a ceiling in another. That is
exactly what happens to \(1.923\).

---

## 2. The general model: no \(L[1/3,c]\) lower bound is known

### 2.1 The trivial bound and the complexity class

Any algorithm must read the \(\log N\) input bits, so the only unconditional
general lower bound is
\[
\Omega(\log N)\quad\text{bit operations.}
\]
No lower bound better than \(\Omega(\log N)\) is known for any general classical
model of computation. This is not a statement about the best algorithm; it is
the absence of a lower-bound technique. Brent's survey states the position plainly: "our
knowledge of the complexity of factorisation is inadequate" [Br00].

The decision version
\[
\textsc{Factor}=\{(N,a,b): N \text{ has a prime factor } p\in[a,b]\}
\]
is in \(\mathrm{NP}\cap\mathrm{coNP}\): a factor \(p\) is an \(\mathrm{NP}\)
certificate, and the complete prime factorization (with Pratt certificates for
primality) is a \(\mathrm{coNP}\) certificate [Pr75]. If
\(\textsc{Factor}\) were \(\mathrm{NP}\)-hard, then \(\mathrm{NP}\subseteq
\mathrm{coNP}\), so \(\mathrm{NP}=\mathrm{coNP}\) and the polynomial hierarchy
collapses to \(\mathrm{NP}\). This is a barrier against proving
\(\mathrm{NP}\)-hardness, not a lower bound on \(c\). Factoring is also in
\(\mathrm{BQP}\) [Shor97]; any lower bound is therefore model-dependent, and a
classical lower bound says nothing about quantum algorithms.

### 2.2 The best rigorous upper bounds

The best proved general upper bound is still Lenstra–Pomerance
\[
L_N[1/2,1]
\]
expected time [LP92]. Deterministic bounds are larger and are not of the
\(L[1/3,c]\) form; they are upper bounds and do not constrain \(c\) in that
scale. The NFS constants are upper bounds of a different kind:

* GNFS: \(L_N[1/3,(64/9)^{1/3}]\), heuristic [BLP93; Po96];
* MNFS: \(L_N[1/3,((92+26\sqrt{13})/27)^{1/3}]\), heuristic [Cop93];
* randomized NFS: the same constants are **proved** for producing a square
  congruence under the paper's randomization, with nontrivial factor extraction
  conditional [LV18];
* SNFS: \(L_N[1/3,(32/9)^{1/3}]\), special-form \(N\) only [BLP93].

None of these is a lower bound. The classical NFS literature is explicit:
Lenstra–Lenstra–Manasse–Pollard say "We are not able to prove this run time
rigorously, and even our heuristic argument has a weak spot" [LLMP93]. The
\(1.9019\) constant is described in the same paper as the smallest value "that
can currently conjecturally be achieved" [LLMP93, introduction].

### 2.3 What this rules out

There is no theorem of any of the following forms:

* "factoring is not in \(P\)";
* "factoring is not in \(L[1/3,c]\) for some \(c\)";
* "every factoring algorithm has \(c\ge c_0\)" for any \(c_0>0\);
* "NFS is optimal among all factoring algorithms".

The last statement is a common belief, not a theorem. The survey
[sub-190-survey.md](sub-190-survey.md) reaches the same conclusion: the best
rigorous general bound is \(L[1/2,1]\), and the \(1/3\) exponent is heuristic
(or claimed in the unverified 2026 Cogentic manuscripts).

---

## 3. The single-field terminal-step accounting: what \(1.923\) actually is

### 3.1 The model

The result is Proposition 4 of the terminal-step analysis reproduced in
[terminal-dimension-barrier.md](terminal-dimension-barrier.md), §0. The model is:

* one rational side \(G(a,b)\) and one algebraic side \(F(a,b)\);
* a **common cutoff** \(B\) on both sides (the single-field, common-cutoff
  ansatz);
* a two-dimensional box \((a,b)\in[-B^g,B^g]^2\), with the box guard \(g\ge1\);
* one congruence modulo the request prime \(\ell\asymp B\), so the box contains
  \(\asymp B^{2g-1}\) lattice points;
* the norm model
  \[
  |G|\asymp M^{1+o(1)},\qquad
  |F|\asymp M^{1+2H}B^{d_f g},
  \]
  with \(d_f\sim\kappa D^{1/3}\);
* Dickman smoothness with independence across the two sides;
* one relation needed per box, and raw-draw cost equal to the inverse smoothness
  probability.

The labels in the source note are **[source]**, **[elementary]**,
**[accounting]**, **[heuristic]**. The load-bearing inputs are:

| Axiom | Content | Status |
|---|---|---|
| A1 | \(|F|\asymp M^{1+2H}B^{\beta g}\), \(\beta=d_f\) independent of the box dimension | **[accounting]**; binary case **[source]** |
| A2 | one congruence, determinant \(\ell\asymp B\) | **[elementary]** |
| A3 | expected supply \(B^{2g-1}e^{-J\Lambda}\), independent enough | **[accounting]** + **[heuristic]** |
| A4 | raw-draw cost \(u\ge J\) | **[accounting]** |
| A5 | Dickman \(\rho\) with uniform \(o(1)\) | **[heuristic]** |
| A6 | existence of the form with the required norm | **[source]** for \(r=2\); open for \(r\ge3\) |

### 3.2 The chain

With
\[
J=\frac{\kappa g}{3}+\frac{2+2H}{3\kappa b},
\]
the supply and cost constraints are
\[
(2g-1)b\ge J,\qquad u\ge J,\qquad c=b+u.
\]
At the optimum \(g=1\), \(b=u=c/2\), \(\kappa=2/\sqrt c\), and the chain
\[
g\ge\frac{1+J/b}{2}
\Longrightarrow
J(6b-\kappa)\ge \kappa b+\frac4\kappa
\Longrightarrow
u(6b-\kappa)\ge \kappa b+\frac4\kappa
\]
gives, using \(ub\le c^2/4\),
\[
\frac32c^2\ge 4\sqrt c
\Longrightarrow
c^{3/2}\ge\frac83
\Longrightarrow
c\ge\left(\frac{64}{9}\right)^{1/3}=1.922999427\ldots .
\]
The equality point is explicit: \(g=1\), \(b=u=c/2\),
\(\kappa=2/\sqrt c\). The algebra is **[elementary]** given A1–A6; the
smoothness step is **[heuristic]**.

### 3.3 What the result says, exactly

The proved statement is:

> In the single-field, common-cutoff, two-dimensional terminal-step accounting,
> with A1–A6 and one pair, no budget \(c<(64/9)^{1/3}\) is feasible.

It is a floor on the **terminal row**. It is not a statement that:
* every factoring algorithm costs at least \(1.923\);
* every NFS variant costs at least \(1.923\);
* the terminal step of every NFS variant costs at least \(1.923\);
* even the paper's own algorithm costs at least \(1.923\) (its headline is
  \(1.9431417\), and the terminal row is not the binding row).

The last point is important. The r44/KeyBreak algorithm of
[paper/randomized-one-input-factoring.typ](paper/randomized-one-input-factoring.typ)
has a conditional upper coefficient \(1.9431417\), above the terminal floor.
The terminal floor does not lower the headline because the other rows are
larger. This is the max-row argument of
[paper-t3-hybrid-check.md](paper-t3-hybrid-check.md) and
[mnfs-r44-combination.md](mnfs-r44-combination.md) §5.7.

### 3.4 The same accounting in higher dimension: abstract \(1.817\) versus genuine \(2.08\)–\(2.29\)

The same note generalizes the box to \(r\) coordinates. Under the **abstract**
A1 accounting the guarded floor becomes
\[
c\ge 6^{1/3}=1.817120593\ldots\qquad(r\ge3,\ g\ge1).
\]
This is the origin of the "\(1.817\)" entry in
[faster-factoring-landscape.md](faster-factoring-landscape.md). It is correct
for the abstract accounting object, but it is **not** the floor for a genuine
terminal form:

* a genuine quadratic \(r=3\) field norm has \(|G|\asymp M^2B^g\) and
  \(|F|\asymp M^{2(1+2H)}B^{d_fg}\), so the guarded floor is
  \[
  c\ge 12^{1/3}=2.289428485\ldots
  \]
  (thin box \(2.116535\)), above \(1.923\);
* an injective rank-3 lift that still factors through the binary pair has
  effective width \(g_s=3g/2\), giving \(9^{1/3}=2.080084\), also above
  \(1.923\);
* explicit \(r=4,5\) forms in the same family have floors
  \((6(r-1))^{1/3}=2.620741\) and \(2.884499\), increasing in \(r\).

See [terminal-3d-form.md](terminal-3d-form.md) §0/§6,
[terminal-3d-cost.md](terminal-3d-cost.md) §0/§8, and
[terminal-4d-5d.md](terminal-4d-5d.md) §0/§4. The \(6^{1/3}\) object
\(F=F_0+2GR\) satisfies the abstract norm size but has no field, no prime
ideals, no child labels and no square certification; it fails the existence
axiom A6. It is an **accounting object**, not a terminal NFS relation source.

Thus the honest statement is narrower than "\(1.923\) is the terminal floor":
it is the floor of the **2D genuine form** in this family. Higher-dimensional
genuine forms are worse, not better, in the explicit family analyzed so far.
That is a structural statement about the family, not a classification of all
possible terminal forms.

### 3.5 Multiple pairs do not lower it

The same note checks the three meanings of "\(m\) pairs":

* separate boxes: the ledger is a maximum, so adding pairs cannot lower it;
* one shared box, all pairs smooth: the floor is multiplied by \(m^{2/3}\);
* one shared box, any one pair smooth: the \(m\) factor cancels against the
  \(m\) tests, so there is no leading-order gain.

None of these is a new mechanism. Multiple fields (MNFS) are different: they
change the **relation supply**, not the number of pairs at one point. That is
the subject of §4.

---

## 4. Why \(1.923\) is not a floor for all NFS: MNFS at \(1.9019\)

Coppersmith's multiple number field sieve keeps one rational side \(x-m\) and
uses a fan of \(e^{(\eta+o(1))H}\) algebraic polynomials \(f^{(i)}\) with the
same root \(m\bmod N\). A relation is a pair \((a,b)\) such that \(a-bm\) is
\(B\)-smooth and **some** \(f^{(i)}(a,b)\) is \(B'\)-smooth. The rational cutoff
\(r\) can exceed the per-field algebraic cutoff \(a\); the gap is paid for by
the number of fields \(\eta=r-a\). The optimization gives
\[
c_{\rm MNFS}
=\left(\frac{92+26\sqrt{13}}{27}\right)^{1/3}
=1.9018836118\ldots,
\]
below \(1.923\) [Cop93; BP14; LV18, Remark 2.7].

What is the logical status?

* As a **heuristic upper bound**, MNFS is a standard NFS estimate; the original
  paper calls it conjectural [LLMP93, §9].
* As a **proved upper bound for the square-congruence problem**, Lee–Venkatesan
  extend their randomized analysis to Coppersmith's multiple polynomial sieve
  and prove an expected-time bound \(L_n[1/3,1.90188\ldots]\) for finding
  \(x^2\equiv y^2\pmod n\) [LV18, Remark 2.7]. Nontrivial factor
  extraction is conditional on their character conjecture (Conjecture 7.82),
  for semiprimes with both factors \(3\bmod4\).
* As a **lower bound**, it says nothing. It is an algorithm, not a barrier.

Consequences:

1. Any claim "all NFS-type methods need at least \(1.923\)" is false at the
   level of the square-congruence problem, because MNFS achieves \(1.9019\).
2. Any claim "the terminal step of every NFS variant needs at least \(1.923\)"
   is also unsupported: MNFS changes the relation-yield row and the cutoff
   split, so the single-field common-cutoff hypotheses do not apply.
3. The r44 max-row argument is not a counterexample to MNFS. It says: **if** you
   retain the r44 non-box rows (the 38 auxiliary ideal levels, the rational
   entry, the two residual timers), **then** replacing only the terminal row by
   an arbitrarily cheap MNFS row cannot lower the maximum below the largest
   retained row (\(1.9431416\), with the model-relative exclusion
   \(1.9431365\)). That is a statement about a combined ledger, not a barrier to
   plain MNFS. No audited composition of MNFS with the r44 devices exists
   [mnfs-r44-combination.md](mnfs-r44-combination.md) §6–§7.

The correct comparison is therefore:

| Claim | Status |
|---|---|
| GNFS heuristic \(1.923\) | upper bound |
| MNFS heuristic \(1.9019\) | upper bound |
| MNFS randomized congruence \(1.90188\) | proved upper bound (congruence only) |
| "no algorithm below \(1.923\)" | **no known theorem** |
| "no NFS variant below \(1.923\)" | **false** (MNFS is below) |

---

## 5. The \(1.817\) question: abstract accounting versus genuine forms

The number \(1.817120593=6^{1/3}\) appears in three different roles, which
should not be confused.

1. **Abstract A1 accounting.** If one assumes the norm size
   \(|F|\asymp M^{1+2H}B^{d_fg}\) and a box of dimension \(r\ge3\), the guarded
   floor is \(6^{1/3}\). This is a correct statement about the accounting object.
2. **A non-realizable ternary form.** The explicit object \(F=F_0+2GR\) realizes
   the abstract accounting but is not a field norm: it has no prime ideals, no
   child labels and no square step. It fails A6. It is not a terminal NFS
   relation source.
3. **A genuine \(r=3\) field norm.** The actual quadratic form has an extra
   \(M^{r-1}\) coefficient factor. The guarded floor is \(12^{1/3}=2.289428\),
   the thin-box floor \(2.116535\), and the injective rank-3 lift \(2.080084\).
   All are above \(1.923\).

Therefore:

* There is **no barrier against an algorithm at \(1.817\)** in the general
  sense; nothing rules out a completely different algorithm with that constant.
* But \(1.817\) is **not an established terminal constant**. It is the value of
  an abstract accounting object that does not correspond to a genuine field
  norm. In the genuine \(r\ge3\) family the floor is higher, not lower.
* The thin-box values \(1.679895\) (\(r=3\)) and \(1.526286\) (\(r=4\)) are
  likewise not realizable: the pointwise lattice count \(B^{rg-1}\) fails when
  the box side is below the modulus (\(g<1\)), and the forms that realize the
  free-width accounting are not genuine field norms. Lemma 2 of
  [terminal-dimension-barrier.md](terminal-dimension-barrier.md) §4 is the
  exact count; the average count is not a pointwise supply theorem.

So the answer to "is there a barrier against \(1.817\)?" is: **no general
barrier; and no valid terminal floor at \(1.817\) either.** The correct
terminal-floor statement in the explicit family is \(1.923\) (2D), with
\(2.080/2.1165/2.289\) for the genuine higher-dimensional variants.

---

## 6. Published lower bounds in restricted models

### 6.1 Generic group and generic ring models

**Generic group.** Nechaev [Ne94] and Shoup [Sh97] prove that any generic
algorithm for the discrete logarithm in a cyclic group of order \(N\) with
largest prime factor \(p\) needs
\[
\Omega(\sqrt p)
\]
group operations; this matches Pohlig–Hellman/Pollard rho up to constants.
Shoup explicitly notes that index-calculus algorithms are **not** generic and
that the bound "has no bearing on such algorithms" [Sh97, §1].

**Generic ring.** Aggarwal–Maurer [AM09] prove that, in the generic ring model
over \(\mathbb Z_N\), breaking RSA is equivalent to factoring: a generic ring
algorithm that computes \(e\)-th roots can be converted into a factoring
algorithm. Equivalently, under the factoring assumption, no efficient generic
ring algorithm breaks RSA. This is a **no-go for representation-blind algebraic
attacks**, not a time lower bound of the form \(L[1/3,c]\), and it does not
apply to NFS/ECM/index calculus, which exploit the binary representation and
smoothness.

A cautionary result: in the generic ring model the Jacobi symbol is equivalent
to factoring, yet the Jacobi symbol is easy non-generically [JS09]. So a
generic-model hardness result is not evidence that the problem is hard in the
standard model; it is only a lower bound for algorithms that ignore the
representation.

For factoring itself, the generic ring result is an equivalence/reduction, not
an \(\Omega(\sqrt p)\)-type time bound. The \(\Omega(\sqrt p)\) bound applies to
the discrete-log/order subproblem, not to factoring directly.

**What this gives for \(c\):** nothing directly. The lower bound is exponential
in the group size, not of the form \(L[1/3,c]\). It rules out a class of
attacks, not a constant.

### 6.2 Straight-line and integral-generic factoring

Brown [Br10] defines a straight-line factoring algorithm as a fixed sequence of
ring operations \(+,-,\times\) on \(\mathbb Z_N\), followed by a gcd. He proves
a lower bound of about \(s\) ring operations, where \(s\) is the bit length of
the prime factors (and quadratic bit operations), for random RSA-type moduli.
This class includes straight-line variants of trial division and ECM.

The bound is far too weak for cryptography and is not an \(L[1/3,c]\) bound.
It is essentially the input-read bound plus a constant. It does not exclude any
subexponential algorithm; it only says a fixed straight-line program cannot be
extremely short.

### 6.3 Black-box fields and black-box rings

Boneh–Lipton [BL96] introduce black-box fields. Over a finite field
\(\mathbb F_p\), they give subexponential algorithms for the black-box field
problem (exposing a hidden element); over \(\mathbb Q\), they show that
manipulating black-box fields is as hard as factoring. The latter is a
reduction, not a lower bound on factoring.

Altmann–Jager–Rupp [AJR08] and Jager–Rupp [JR08] study black-box ring
extraction. Jager–Rupp prove exponential lower bounds for rings of
characteristic \(n\) with \(p^2\mid n\); Altmann–Jager–Rupp give polynomial-time
reductions from factoring to black-box ring extraction. Again, these are
statements about extraction in a restricted model, not about the runtime of
factoring.

**What this gives for \(c\):** no \(L[1/3,c]\) threshold. The black-box models
exclude exactly the representation and smoothness structure that NFS uses.

### 6.4 Algebraic-model and proof-technique barriers

The standard barriers on lower-bound proofs apply:

* **Relativization** (Baker–Gill–Solovay): techniques that relativize cannot
  resolve \(P\) vs \(NP\).
* **Natural proofs** (Razborov–Rudich): a large class of circuit lower-bound
  arguments cannot prove strong circuit lower bounds.
* **Algebrization** (Aaronson–Wigderson): relativizing plus arithmetizing
  techniques cannot resolve the relevant separations.

These are barriers on **proof techniques**, not statements that factoring is
hard or easy, and they give no constant. They explain why the absence of a
general \(L[1/3,c]\) lower bound is not for want of trying. The
[quantum-alternative-models.md](quantum-alternative-models.md) §5.2 note makes
the same point for the factoring setting.

There are also algebraic-complexity lower bounds for **polynomial**
factorization. Those are lower bounds for a different problem (factoring
polynomials given by circuits or sparse representations), not for integer
factoring, and they do not yield an \(L[1/3,c]\) statement.

### 6.5 The NFS-framework lower bound (the closest published result)

Zhu, Lv and Liu [ZLL26] give complexity formulae for NFS and its variants
(tower, multiple, factory, etc.) and prove, inside the standard NFS/tower
framework (two polynomial sides, resultant, sieving, linear algebra), that the
complexity cannot be lower than
\[
L\!\left(1/3,\sqrt[3]{\frac{32}{9}}\right)
=L[1/3,1.526285657\ldots],
\]
and that the exponent cannot be below \(1/3\). The published abstract states
the \(1.526\) constant; the openly available proof excerpt (Appendix A)
establishes the exponent bound. Treat the constant part as **published but not
independently checked** unless the full proof is verified.

This is the only result known to this survey of the form "no algorithm in
framework \(\mathcal F\) has \(c<c_0\)." It has three important limitations:

1. It is a **framework** result, not a factoring lower bound. It covers the
   standard NFS/tower field construction, not arbitrary algorithms.
2. The threshold is \(1.526\), **not \(1.923\)**. It leaves the whole interval
   \([1.526,1.9019]\) open. It does not exclude \(1.817\) or \(1.9019\).
3. It says nothing about leaving the framework (e.g. one-sided index
   constructions, class-group methods, or a genuinely different relation
   source).

So the answer to "is there any known result ruling out \(c\) below a threshold
for a natural model?" is: **yes, but the threshold is \(1.526\), not
\(1.923\).** The \(1.923\) result is not a published framework theorem; it is an
accounting floor in the manuscript analyzed here.

---

## 7. Class-group methods

### 7.1 The algorithms and their upper bounds

Class-group factoring (Shanks, Seysen, Lenstra–Pomerance) works with binary
quadratic forms of discriminant \(-N\) or \(-dN\), and uses the class group
structure to produce a nontrivial square congruence. The rigorous bounds are
upper bounds:

| Method | Bound | Type |
|---|---|---|
| Lenstra–Pomerance factoring | \(L_N[1/2,1]\) expected | proved upper bound [LP92] |
| Hafner–McCurley class group, imaginary quadratic | \(L_{|\Delta|}[1/2,\sqrt2]\) | upper bound (ERH in the standard analysis) [HM89] |
| Buchmann class group, fixed degree | \(L_{|\Delta|}[1/2,1.7]\) | heuristic upper bound [Bu90] |
| Biasse–Fieker class group, general degree | \(L_{|\Delta|}[2/3+\varepsilon]\); \(L[1/2]\) for small degree | GRH + heuristics, upper bound [BF14] |
| Biasse class group, small-height defining polynomial | \(L_{|\Delta|}[1/3,c]\) in restricted classes | heuristic upper bound [Bi14] |

The last row matters: **class-group computations can reach \(L[1/3]\) in some
regimes**. There is therefore no universal "class-group barrier at \(1/2\)".
The \(1/2\) values are the best proved/heuristic upper bounds for the general
quadratic-discriminant setting, not lower bounds.

### 7.2 Is there a lower bound?

No. The only relevant lower bound is the generic-group \(\Omega(\sqrt h)\)
bound for a black-box group of order \(h\) [Sh97]. But:

* the class number of a quadratic discriminant \(-N\) is \(h\asymp\sqrt N\), so
  \(\sqrt h\asymp N^{1/4}=\exp(0.25\log N)\), which is **larger** than the
  \(L[1/2,1]\) upper bound. The generic bound therefore does not constrain the
  actual algorithms;
* the actual class-group algorithms use explicit binary quadratic forms and
  index-calculus relation collection; they are not generic group algorithms.
  The generic lower bound has no bearing on them, exactly as Shoup says for
  index calculus in finite fields.

The repository's r44 class-group transport note prices a hypothetical
class-group replacement of the auxiliary ideal rows. Its coefficients
(\(\delta/4\), \(\delta/2\), \(0\)) are conditional on an unproved
**norm-windowed short-product** theorem; they are not a lower bound
[r44-class-group-transport.md](r44-class-group-transport.md) §1–§2.

**Verdict for class groups:** the \(L[1/2]\) numbers are upper bounds, not
barriers. No known result rules out \(L[1/3]\) class-group factoring. The
generic-group lower bound is exponential in \(\log N\) and does not apply to
the index-calculus class-group algorithms.

---

## 8. Verdict table: what can and cannot be proved

| Claim | Status | Exact model / source |
|---|---|---|
| \(c\ge 1.923\) for **all** factoring algorithms | **not proved; no such theorem** | — |
| \(c\ge 1.923\) for **all** NFS variants | **false for square congruence; heuristic/conditional for factoring** | MNFS upper bound \(1.9019\) [Cop93; LV18] |
| \(c\ge 1.923\) in the **single-field, 2D, common-cutoff terminal accounting** | **theorem**, conditional on A1–A6 | [terminal-dimension-barrier.md](terminal-dimension-barrier.md) §0/§4; A5 heuristic |
| \(c\ge 1.817\) in the **abstract A1 accounting**, \(r\ge3\), \(g\ge1\) | **elementary given A1–A6** | [terminal-dimension-barrier.md](terminal-dimension-barrier.md) §4.1 |
| the floor \(1.817\) for **genuine \(r\ge3\) terminal forms** | **false** as a tight floor; genuine floors are \(2.080/2.1165/2.289\) and increase | [terminal-3d-form.md](terminal-3d-form.md) §0/§6; [terminal-4d-5d.md](terminal-4d-5d.md) §0 |
| \(c\ge 1.526286\) in the **standard NFS/tower framework** | **published**, constant part claimed; exponent \(\ge1/3\) proved in excerpt | [ZLL26] |
| \(c\ge 1.9431365\) for the **r44 shared-base two-timer class** | **proved model-relative** | [mnfs-r44-combination.md](mnfs-r44-combination.md) §6 |
| runtime \(\le L[1.9431417]\) for the **r44 algorithm** | **conditional upper bound**; not a lower bound | [paper/randomized-one-input-factoring.typ](paper/randomized-one-input-factoring.typ) |
| "no algorithm with \(c<1.9019\)" | **open**; no barrier | — |
| "no algorithm with \(c<1.817\)" | **open**; no barrier | — |
| "no algorithm with \(c<1.923\)" | **open**; no barrier | — |
| factoring \(\notin P\) | **open** | — |
| factoring \(\in \mathrm{NP}\cap\mathrm{coNP}\) | **theorem** | [Pr75] |
| factoring \(\mathrm{NP}\)-hard \(\Rightarrow\) PH collapses | **theorem** | standard |
| generic group DL needs \(\Omega(\sqrt p)\) | **theorem** | [Ne94; Sh97] |
| generic ring RSA \(\equiv\) factoring | **theorem** (reduction) | [AM09] |
| straight-line factoring needs \(\Omega(s)\) ring ops | **theorem** (weak) | [Br10] |
| black-box field over \(\mathbb Q\) as hard as factoring | **theorem** (reduction) | [BL96] |

The table's key row is the third: the \(1.923\) theorem is about the
single-field accounting, not about factoring.

---

## 9. The strongest valid lower bound and its exact model

There is no single "strongest" number, because the statements live in
incomparable models. The correct answer depends on what one is quantifying over.

### 9.1 For all algorithms

The strongest valid lower bound is
\[
\Omega(\log N)\ \text{bit operations}
\]
(the input-read bound). No \(L[1/3,c]\) lower bound is known for any \(c>0\).
There is no theorem that rules out \(c=1.9019\), \(c=1.817\), or even a
polynomial-time algorithm.

### 9.2 For the standard NFS/tower framework

The strongest published lower bound is
\[
c\ge\left(\frac{32}{9}\right)^{1/3}=1.526285657\ldots
\]
in the Zhu–Lv–Liu framework [ZLL26]. The exponent bound \(1/3\) is proved in
the available excerpt; the constant is stated in the published abstract.
This does not exclude \(1.817\) or \(1.9019\).

### 9.3 For the single-field terminal-step accounting

The strongest floor is
\[
c\ge\left(\frac{64}{9}\right)^{1/3}=1.922999427\ldots
\]
for the 2D genuine form with the common cutoff and the box guard \(g\ge1\),
conditional on A1–A6 (A5 Dickman heuristic).
If one insists on the abstract A1 accounting with \(r\ge3\), the floor is
\(6^{1/3}=1.817120593\); but that value is not realized by a genuine field
norm.

### 9.4 For the r44 two-timer class

The strongest numerical model-relative bound in the repository is
\[
c\ge 1.9431365\ldots
\]
for the shared-base two-timer class. This is a **L4** statement: it excludes a
specified timer design, not factoring. The r44 construction achieves
\(1.9431417\), so the exclusion is nearly tight (gap \(5.2\times10^{-6}\)); it is
a lower bound for that class, not an optimality theorem for it.

### 9.5 The one-sentence answer

> **The strongest valid lower bound for general factoring is only
> \(\Omega(\log N)\); the strongest published framework lower bound is
> \(1.526286\) (standard NFS/tower); the strongest single-field accounting floor
> is \(1.922999\) (2D genuine form, conditional on A1–A6); and the strongest
> model-relative floor is \(1.9431365\) (r44 two-timer class). None of these is a
> theorem that all factoring algorithms need \(c\ge1.923\).**

### 9.6 Is \(1.923\) a theorem for all algorithms, for the single-field accounting, or for a restricted model?

It is a theorem **only for the single-field, common-cutoff, 2D terminal-step
accounting**, conditional on A1–A6. In the usual complexity-theory sense it is
not a theorem about a class of algorithms at all: it is a theorem about a cost
formula for one family of terminal steps. It is also not a theorem for any of
the natural restricted *algorithmic* models (generic group/ring, straight-line,
black-box); those give different, much weaker or exponential bounds.

As an **upper** bound, \(1.923\) is a theorem for the randomized NFS
square-congruence algorithm of Lee–Venkatesan [LV18, Theorem 2.1] (factor
extraction conditional). This is the opposite direction and should not be
confused with the accounting floor.

### 9.7 Is there any barrier against \(1.817\) or \(1.9019\)?

* **Against \(1.9019\): no.** It is an upper bound of an explicit algorithm
  family; no lower-bound theorem excludes it. The only nearby "barrier" is the
  r44 max-row statement, which applies only if the r44 non-box rows are
  retained, and the r44 two-timer exclusion, which is class-specific.
* **Against \(1.817\): no general barrier.** Nothing rules out a different
  algorithm with that constant. But \(1.817\) is not an established terminal
  constant: it is the abstract A1 value for a non-norm ternary object, and the
  genuine \(r\ge3\) forms give \(2.080/2.1165/2.289\). The only "barrier" near
  \(1.817\) is the pointwise lattice count that invalidates thinner boxes; that
  is a barrier inside the terminal model, not against algorithms.

More generally, **no natural algorithmic model has a lower bound of the form
\(c\ge c_0\) for any \(c_0\)**. The generic/black-box bounds are exponential in
the group or field size, and the straight-line bound is linear in the bit
length; neither is an \(L[1/3,c]\) threshold. The only threshold result known to
this survey is the \(1.526\) NFS/tower framework bound, which is a statement
about a particular field-construction framework, not a natural algorithmic
model.

Note the direction: a floor at \(1.817\) would be *stronger* than one at
\(1.9019\) (it would exclude more algorithms). No such floor exists in any
general model, and no exclusion of either value exists.

---

## 10. What would be needed for a real barrier

A genuine lower bound on \(c\) would need a model that captures the power of
index calculus, not just ring/group operations. The known models fail in one of
two ways:

* **Generic/black-box models** exclude the representation and smoothness
  structure that NFS, ECM and class-group methods exploit. Their lower bounds
  are exponential in the group/field size, not \(L[1/3,c]\), and they have no
  bearing on index calculus [Sh97; BL96].
* **Straight-line models** include only fixed sequences of ring operations;
  their lower bounds are linear in the bit length, far weaker than the known
  algorithms [Br10].

For NFS specifically, a real barrier would be an optimality theorem for the
relation-collection/sieving framework. The only result of this kind known to
this survey is the \(1.526\) framework floor [ZLL26]; it is far below the best
known \(1.9019\), so it does not explain the \(1.90\) region. To rule out
\(1.9019\) one would need a substantially stronger framework theorem, or a
lower bound for a model that contains MNFS. Neither exists.

The proof-technique barriers (relativization, natural proofs, algebrization)
make it unlikely that a general lower bound will come from current techniques.
They do not say that factoring is hard; they say that the usual tools cannot
prove it is hard.

Open problems that would change the picture:

1. Prove that the 2D terminal floor \(1.923\) is optimal among all genuine
   \(r\)-variable terminal forms (the explicit family suggests it, but no
   classification exists).
2. Prove a framework lower bound above \(1.9019\), or extend the \(1.526\)
   theorem to a model that contains MNFS.
3. Prove a lower bound for class-group relation collection above \(L[1/2]\)
   (none is known; the generic bound does not apply).
4. Prove that the r44 two-timer exclusion extends to a natural class of
   timers, rather than one frozen design.
5. Prove a general lower bound of any superlinear form; this would already be a
   major complexity-theoretic result.

---

## 11. Status ledger

| Step / claim | Status | Where |
|---|---|---|
| 2D terminal chain \(c\ge(64/9)^{1/3}\) | **[source]** for the algebra; **[accounting]** A1–A4; **[heuristic]** A5 | `terminal-dimension-barrier.md` §0 |
| General-\(r\) A1 accounting \(c\ge(128(1+H)\rho m^2/(9r))^{1/3}\) | **[elementary]** given A1–A6 | same §2 |
| Box guard \(g\ge1\), \(c\ge6^{1/3}\) (\(r\ge3\)) | **[elementary]** given A1–A6 | same §4 |
| Genuine 3D quadratic form \(c\ge12^{1/3}\) | **[elementary]** given the form and accounting | `terminal-3d-form.md` §0/§6 |
| Injective rank-3 lift \(c\ge9^{1/3}\) | **[elementary]** given the projection count | same §4 |
| Explicit 4D/5D floors \(18^{1/3},24^{1/3}\) | **[elementary]** given the explicit family | `terminal-4d-5d.md` §0 |
| \(6^{1/3}\) realized by a genuine field norm | **false** (the object fails A6) | `terminal-3d-form.md` §3 |
| Thin-box \(1.679895/1.526286\) | **false pointwise**; average only | `terminal-dimension-barrier.md` §4 |
| MNFS \(1.9019\) | **[heuristic]** upper bound; **proved** for square congruence [LV18] | `coppersmith-mnfs-constant.md` §2 |
| MNFS + r44 rows composition | **open**; no audited composition | `mnfs-r44-combination.md` §6–§7 |
| r44 two-timer exclusion \(1.9431365\) | **proved model-relative** | same §6 |
| NFS framework lower bound \(1.526286\) | **published**, constant part claimed | [ZLL26] |
| Generic group \(\Omega(\sqrt p)\) | **theorem** | [Ne94; Sh97] |
| Generic ring RSA \(\equiv\) factoring | **theorem** (reduction) | [AM09] |
| Straight-line \(\Omega(s)\) | **theorem** (weak) | [Br10] |
| Black-box field over \(\mathbb Q\) as hard as factoring | **theorem** (reduction) | [BL96] |
| General lower bound \(> \Omega(\log N)\) | **open** | — |
| \(1.923\) for all algorithms | **not proved; no such theorem** | §2, §9.6 |
| \(1.923\) for all NFS variants | **false (square congruence); heuristic (factoring)** | §4 |
| \(1.923\) in single-field 2D accounting | **theorem**, conditional | §3 |

---

## 12. Caveats on the asymptotics

1. **The \(o(1)\) is not effective.** All \(L[1/3,c]\) statements are asymptotic.
   The NFS \(o(1)\) converges very slowly; Le Gluher–Spaenlehauer–Thomé show
   that neglecting it is questionable for practical sizes [LST21]. A statement
   "\(c=1.923\)" is not a statement about any particular \(N\).
2. **Cost units differ.** Bit operations, arithmetic operations, area–time and
   batch/amortized costs are not interchangeable. The Coppersmith factory
   \(1.638586\) is amortized per further integer; batch NFS \(1.704\) is
   area–time; neither is a per-input serial time. Do not put them in the same
   column as \(1.9019\) or \(1.923\).
3. **Heuristic versus proved.** In the NFS literature "proved" usually means
   "proved for producing a square congruence under the stated randomization,"
   not "proved to factor." Fruitfulness is a separate, usually conditional,
   step [LV18].
4. **Model-relative numbers are not comparable.** \(1.9431365\) (r44
   two-timer), \(1.922999\) (single-field terminal), \(1.526286\) (NFS
   framework), \(1.9019\) (MNFS upper bound) and \(\Omega(\sqrt p)\) (generic
   group) are statements about different objects. A table that sorts them by
   numerical value alone is misleading.

---

## 13. Sources

**Primary literature.**

* D. Coppersmith, "Modifications to the number field sieve", *J. Cryptology*
  **6** (1993), 169–180.
  [DOI](https://doi.org/10.1007/BF00198464).
* J. P. Buhler, H. W. Lenstra, Jr., C. Pomerance, "Factoring integers with the
  number field sieve", in *The Development of the Number Field Sieve*,
  Lecture Notes in Math. **1554** (1993), 50–94.
  [PDF](https://www.cs.umd.edu/~gasarch/TOPICS/factoring/1993_Book_TheDevelopmentOfTheNumberField.pdf).
* A. K. Lenstra, H. W. Lenstra, Jr., M. S. Manasse, J. M. Pollard, "The number
  field sieve", in *The Development of the Number Field Sieve*, Lecture Notes
  in Math. **1554** (1993), 11–42.
* C. Pomerance, "A tale of two sieves", *Notices Amer. Math. Soc.* **43**
  (1996), 1473–1485.
  [PDF](https://www.ams.org/notices/199612/pomerance.pdf).
* H. W. Lenstra, Jr., C. Pomerance, "A rigorous time bound for factoring
  integers", *J. Amer. Math. Soc.* **5** (1992), 483–516.
  [DOI](https://doi.org/10.1090/S0894-0347-1992-1137100-0).
* J. D. Lee, R. Venkatesan, "Rigorous analysis of a randomised number field
  sieve", *J. Number Theory* **187** (2018), 92–159.
  [DOI](https://doi.org/10.1016/j.jnt.2017.10.019),
  [arXiv:1805.08873](https://arxiv.org/abs/1805.08873).
* A. Le Gluher, P.-J. Spaenlehauer, E. Thomé, "Refined analysis of the
  asymptotic complexity of the number field sieve", *Math. Cryptology* **1**
  (2021), 71–88. [arXiv:2007.02730](https://arxiv.org/abs/2007.02730).
* Y. Zhu, C. Lv, J. Liu, "On the complexity formulae of the number field sieve
  and its variants", *Des. Codes Cryptogr.* **94**, 51 (2026).
  [DOI](https://doi.org/10.1007/s10623-025-01788-5).
* R. Barbulescu, C. Pierrot, "The multiple number field sieve for medium- and
  high-characteristic finite fields", *LMS J. Comput. Math.* **17** (2014),
  230–246. [DOI](https://doi.org/10.1112/S1461157014000369).
* P. W. Shor, "Polynomial-time algorithms for prime factorization and discrete
  logarithms on a quantum computer", *SIAM J. Comput.* **26** (1997),
  1484–1509.
  [DOI](https://doi.org/10.1137/S0097539795293172).
* R. P. Brent, "Recent progress and prospects for integer factorisation
  algorithms", *COCOON 2000*, LNCS **1858**, 3–22.
  [PDF](https://maths-people.anu.edu.au/~brent/pd/rpb196sp.pdf).

**Generic / black-box / algebraic models.**

* V. Nechaev, "Complexity of a determinate algorithm for the discrete
  logarithm", *Math. Notes* **55** (1994), 165–172.
* V. Shoup, "Lower bounds for discrete logarithms and related problems",
  *EUROCRYPT '97*, LNCS **1233**, 256–266.
  [PDF](https://www.shoup.net/papers/dlbounds1.pdf).
* D. Aggarwal, U. Maurer, "Breaking RSA generically is equivalent to
  factoring", *EUROCRYPT 2009*; *IEEE Trans. Inform. Theory* **62** (2016).
  [ePrint 2008/260](https://eprint.iacr.org/2008/260).
* D. R. L. Brown, "Lower bounds for straight line factoring", 2010.
  [ePrint 2010/047](https://eprint.iacr.org/2010/047).
* D. Boneh, R. Lipton, "Algorithms for black-box fields and their application
  to cryptography", *CRYPTO '96*, LNCS **1109**, 283–297.
  [DOI](https://doi.org/10.1007/3-540-68697-5_22).
* K. Altmann, T. Jager, A. Rupp, "On black-box ring extraction and integer
  factorization", 2008.
  [ePrint 2008/156](https://eprint.iacr.org/2008/156).
* T. Jager, A. Rupp, "Lower bounds on black-box ring extraction", 2008
  (revised 2012).
  [PDF](https://eprint.iacr.org/2008/505.pdf).
* T. Jager, J. Schwenk, "On the analysis of cryptographic assumptions in the
  generic ring model", 2009.
  [ePrint 2009/621](https://eprint.iacr.org/2009/621).
* S. Aaronson, A. Wigderson, "Algebrization: a new barrier in complexity
  theory", *ACM Trans. Comput. Theory* **1** (2009).
  [DOI](https://doi.org/10.1145/1490270.1490272).
* A. A. Razborov, S. Rudich, "Natural proofs", *J. Comput. System Sci.* **55**
  (1997), 24–35.
* T. Baker, J. Gill, R. Solovay, "Relativizations of the P =? NP question",
  *SIAM J. Comput.* **4** (1975), 431–442.
* V. R. Pratt, "Every prime has a succinct certificate", *SIAM J. Comput.*
  **4** (1975), 214–220.

**Class groups.**

* J. L. Hafner, K. S. McCurley, "A rigorous subexponential algorithm for
  computation of class groups", *J. Amer. Math. Soc.* **2** (1989), 837–850.
  [DOI](https://doi.org/10.1090/S0894-0347-1989-1002631-0).
* J. Buchmann, "A subexponential algorithm for the determination of class
  groups and regulators of algebraic number fields", *Séminaire de Théorie des
  Nombres, Paris 1988–1989*, Progr. Math. **91** (1990), 27–41.
* J.-F. Biasse, C. Fieker, "Subexponential class group and unit group
  computation in large degree number fields", *LMS J. Comput. Math.* **17**
  (2014), 385–403.
  [DOI](https://doi.org/10.1112/S1461157014000345).
* J.-F. Biasse, "Subexponential time relations in the class group of large
  degree number fields", 2014.
  [PDF](http://biasse.myweb.usf.edu/papers/subexp_rel.pdf).

**Repository notes.**

* [terminal-dimension-barrier.md](terminal-dimension-barrier.md) — the 2D
  chain, the general-\(r\) accounting, the box guard, the status ledger.
* [terminal-3d-form.md](terminal-3d-form.md) — why \(6^{1/3}\) is not a genuine
  3D field norm; the \(12^{1/3}\) and \(9^{1/3}\) values.
* [terminal-3d-cost.md](terminal-3d-cost.md) — the concrete 3D lattice sieve;
  enumeration and height barriers.
* [terminal-4d-5d.md](terminal-4d-5d.md) — explicit 4D/5D forms; the
  \((6(r-1))^{1/3}\) floors.
* [coppersmith-mnfs-constant.md](coppersmith-mnfs-constant.md) — MNFS
  \(1.9019\) in the \(L[1/3,c]\) units; what it does and does not improve.
* [mnfs-r44-combination.md](mnfs-r44-combination.md) — the r44 max-row
  argument, the two-timer exclusion \(1.9431365\), and the no-composition
  verdict.
* [r44-class-group-transport.md](r44-class-group-transport.md) — conditional
  class-group transport prices; the missing norm-windowed short-product
  theorem.
* [faster-factoring-landscape.md](faster-factoring-landscape.md) — the
  landscape table; its \(1.817\) entry is the abstract A1 accounting value,
  corrected by the 3D/4D notes above.
* [sub-190-survey.md](sub-190-survey.md) — the survey of sub-\(1.90\)
  candidates; §4.5 records the \(1.526\) framework bound with the same caveat.
* [quantum-alternative-models.md](quantum-alternative-models.md) §5 — generic
  ring, algebrization, and order-oracle barriers.
* [paper/randomized-one-input-factoring.typ](paper/randomized-one-input-factoring.typ)
  — the r44 conditional upper bound \(1.9431417\); not a lower bound.

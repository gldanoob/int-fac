# How much can smoothness techniques shave the NFS constant?

**Status.** Accounting note. It quantifies what each of the standard
smoothness/relation-side techniques can do to the *terminal* constants of
`research/coppersmith-mnfs-constant.md`: GNFS at
$(64/9)^{1/3}=1.9229994271\ldots$ and Coppersmith MNFS at
$((92+26\sqrt{13})/27)^{1/3}=1.9018836119\ldots$. The conclusion is that
**no technique in the list improves the leading constant beyond the MNFS
fan**; the best value remains $1.9018836119$, which is $0.0018836$ above
$1.90$. The fan / decoupled-cutoff mechanism is the only real reduction in
the list, and it is already counted in $1.9019$; it equals $-0.0211158$
against GNFS. Every other item is either $o(1)$ in the exponent (Dickman
refinements, CEP), a cost-only improvement (ECM, batch smoothness), or
exactly cancelled by the charge for the extra columns it creates (large
primes, additional smoothness bounds). Section 7 gives the exact deltas and
the binding term for each.

The constants here are the leading $L_N[1/3,c]$ coefficients. A technique
that reduces the exponent by $O(H\log\log\log N/\log\log N)=o(H)$ changes
no $c$; in particular, it is not a constant shave even when it is numerically
visible at cryptographic sizes. The note separates proved statements from
the NFS heuristics throughout.

## 1. The terminal inequalities and what a shave must do

Use the units of the Coppersmith note. Write
\[
L=\log N,\qquad z=\log L,\qquad D=\Bigl(\frac{L}{z}\Bigr)^{1/3},\qquad
H=Dz=L^{1/3}(\log L)^{2/3},
\]
so $DH=L^{2/3}(\log L)^{1/3}=L[2/3]$. Heights live on the $DH$ scale, and
smoothness losses on the $H$ scale. Let $\delta=d/D$ be the field degree in
$D$ units, $v$ the box half-exponent (coordinate size $e^{vH}$), $r$ and
$a$ the rational and per-field algebraic cutoff exponents, and
\[
\sigma_R=\frac1\delta,\qquad \sigma_A=\frac1\delta+\delta v
\]
the two heights on the $DH$ scale. The Dickman losses are
\[
s_R=\frac{\sigma_R}{3r},\qquad s_A=\frac{\sigma_A}{3a}.
\tag{1.1}
\]

For **GNFS** one takes a common cutoff $r=a=b$, $v=C/2$, column exponent
$c=b$, and the relaxed terminal ledger is
\[
\text{(supply)}\quad C-b\ge s_R+s_A,\qquad
\text{(work)}\quad C\ge 2b,\; C\ge 2v .
\tag{1.2}
\]
At the optimum the two rows tie, $C=2b$, and $b=s_R+s_A$. For **MNFS** one
takes $r=v=C/2$, $a=tC/2$ with $0<t\le1$, a fan of $e^{\eta H}$ fields with
$\eta=r-a$, column exponent $c=\max(r,a+\eta)=r$, and
\[
\text{(supply)}\quad C-a\ge s_R+s_A,\qquad
\text{(work)}\quad C\ge 2v=C,\; C\ge 2c=C .
\tag{1.3}
\]
Again the supply row binds at the optimum.

A technique that changes the smoothness/relation side enters only through
$s_R,s_A$ (and, if it creates columns or labels, through $c$ and the work
rows). It is useful to write the *shave factors*
\[
\alpha=\frac{s_R'}{s_R},\qquad \beta=\frac{s_A'}{s_A},
\]
with $0<\alpha,\beta\le1$ when the technique lowers a loss. Substituting
into (1.2) and repeating the AM–GM of the Coppersmith note gives the
**GNFS master formula**
\[
\boxed{\;C_{\mathrm{GNFS}}(\alpha,\beta)
=\Bigl(\frac{32}{9}\,\beta(\alpha+\beta)\Bigr)^{1/3}.\;}
\tag{1.4}
\]
For MNFS, substituting into (1.3) and optimizing over $t$ gives
\[
\boxed{\;C_{\mathrm{MNFS}}(\alpha,\beta)
=\min_{0<t\le1}
\Bigl(\frac{8}{9}\,\frac{\beta(\alpha+\beta/t)}
{t(1-t/2)^2}\Bigr)^{1/3}.\;}
\tag{1.5}
\]
At $\alpha=\beta=1$, (1.4) is $(64/9)^{1/3}$ and (1.5) is
$((92+26\sqrt{13})/27)^{1/3}$, with $t_*=(\sqrt{13}-1)/3$. These two
formulas are the whole accounting: a technique lowers $c$ only if it makes
$\alpha$ or $\beta$ bounded below $1$ by a *constant*, **and** the cost of
realising that shave is already inside (1.2)–(1.3). The rest of the note
tests each technique against that test.

**Sensitivity.** When both losses are scaled uniformly, $\alpha=\beta=\lambda$,
(1.4)–(1.5) give $C\propto\lambda^{2/3}$. The constants are therefore quite
insensitive:
\[
C_{\mathrm{GNFS}}=1.90 \iff \lambda\le0.9821135\ (\text{1.789\% shave}),
\qquad
C_{\mathrm{MNFS}}=1.90 \iff \lambda\le0.9985148\ (\text{0.1485\% shave}).
\tag{1.6}
\]
The MNFS gap to 1.90 is only $0.099\%$; this is why the question is delicate
and why it is not enough to rule out large shaves. It is necessary to rule
out *constant* shaves of any size, including a $0.15\%$ one. Shaving only
the algebraic loss needs $2.38\%$ in GNFS or $0.193\%$ in MNFS; shaving only
the rational loss needs $7.09\%$ or $0.638\%$.

## 2. Dickman refinements and the Canfield–Erdős–Pomerance estimate

The $1/3$ in (1.1) is the leading term of $u\log u$. For a number of height
$\sigma DH$ and cutoff $e^{bH}$,
\[
u=\frac{\log X}{\log B}=\frac{\sigma D}{b},\qquad
-\log\rho(u)=u\log u+u\log\log u+O(u),
\tag{2.1}
\]
and
\[
\frac{-\log\rho(u)}{H}
=\frac{\sigma}{b}\cdot
\frac{\log u+\log\log u+O(1)}{z}
=\frac{\sigma}{3b}+o(1),
\tag{2.2}
\]
because $\log u=\log(\sigma D/b)=\log D+O(1)$ and
$\log D=\tfrac13(z-\log z)+O(1)$. The first correction is
\[
-\frac{\sigma}{3b}\cdot
\frac{\log z-3\log\log u+O(1)}{z}
=-O\!\left(\frac{\sigma}{3b}\cdot\frac{\log\log\log N}{\log\log N}\right),
\tag{2.3}
\]
which is $o(1)$ relative to $H$, hence contributes nothing to $c$. The exact
$\rho$, the two-term de Bruijn expansion, and any refinement that preserves
the $u\log u$ leading term all give $\alpha=\beta=1+o(1)$ and therefore the
same constant. This is the precise sense in which "Dickman $\rho$
refinements" cannot shave the constant: they move the $o(H)$ remainder, not
the $1/3$.

The **Canfield–Erdős–Pomerance estimate** is the same statement with the
error term and range made uniform: in the range where $\log y/\log\log x\to
\infty$ one has $\Psi(x,y)=x\rho(u)\exp(o(u))$. Here $\log y=bH$ and
$\log\log x=O(z)$, so $\log y/\log\log x\asymp D\to\infty$; moreover
$u=\sigma D/b$ and $\log x=\sigma D^2z$, so $u/\log x\to0$. The terminal
step is deep inside the CEP range, and (2.2) holds with an $e^{o(H)}$ error.
CEP therefore makes the *integer* smoothness count unconditional at leading
order, without changing $c$: $\alpha=\beta=1$, $\Delta c=0$. Applying that
count to the polynomial values is the standard random-norm heuristic (in the
randomized setting Lee–Venkatesan prove the needed smoothness-counting
inputs). What remains heuristic is not the integer smoothness count but the
polynomial-fan existence, the independence of the algebraic columns, and
the fruitfulness of the square congruence (the usual NFS heuristics; see
§4 of the Coppersmith note and Lee–Venkatesan). In particular, CEP does not
turn $1.9019$ into a proved factoring bound.

**Binding term.** The $u\log u$ law itself. A refinement can only change the
$O(u)$ remainder; the coefficient $1/3$ is fixed by
$\log D\sim\tfrac13\log z$.

## 3. Large-prime variations

Large primes are the one item whose *density* gain is real and can be large.
The point of this section is that the gain is exactly consumed by the charge
for the extra labels, so the leading constant is unchanged.

### 3.1 The density law

Use the standalone estimate of `research/keybreak-rational-large-primes.md`.
For a side of height $\sigma DH$, cutoff $e^{bH}$, a cap $P=e^{tH}$ with
$t>b$, and at most $k=\kappa D$ prime factors in $(e^{bH},P]$ (with
multiplicity), the leading density loss is
\[
s(\kappa,t)=
\begin{cases}
\dfrac{\sigma-\kappa t}{3b}+\dfrac{\kappa}{3}, & \kappa t\le\sigma,\\[6pt]
\dfrac{\sigma}{3t}, & \kappa t\ge\sigma .
\end{cases}
\tag{3.1}
\]
For fixed $k=o(D)$ (one or two large primes) one has $\kappa=0$ and
$s=\sigma/(3b)$: **no leading change at all**. For $k=\kappa D$ with
$\kappa\ge\sigma/t$ the loss saturates at $\sigma/(3t)$, which is smaller
than $\sigma/(3b)$ when $t>b$. This is the apparent gain.

### 3.2 The label charge

The gain is not free. A partial relation with large-prime labels contributes
a parity vector whose coordinates are the labels. The parity matrix $E$ of
$m$ partials has at most
\[
N_{\rm lab}\le e^{tH+o(H)}
\tag{3.2}
\]
columns (there are only that many primes, resp. prime ideals, up to the
cap). Hence $\operatorname{rank}E\le N_{\rm lab}$, and the number of
independent large-prime cancellations is $m-\operatorname{rank}E$. To leave
enough relations to satisfy the $e^{cH}$ ordinary columns one needs
\[
m-\operatorname{rank}E\ge e^{cH}
\quad\Longrightarrow\quad
m\ge e^{tH}+e^{cH}.
\tag{3.3}
\]
The inequality is elementary: it uses only $\operatorname{rank}E\le N_{\rm
lab}$, not any randomness of the labels. The scan coefficient is therefore
at least
\[
\max(t,c)+s(\kappa,t)\;\ge\;\max(t,c)+\frac{\sigma}{3t},
\tag{3.4}
\]
and the best over $t\ge b$ is
\[
\min_{t\ge b}\Bigl(\max(t,c)+\frac{\sigma}{3t}\Bigr)
=
\begin{cases}
c+\dfrac{\sigma}{3c}, & c\ge\sqrt{\sigma/3},\\[6pt]
2\sqrt{\sigma/3}, & c\le\sqrt{\sigma/3}.
\end{cases}
\tag{3.5}
\]
When $c\ge\sqrt{\sigma/3}$ the minimum is at $t=c$ and equals the
*no-large-prime* value $c+\sigma/(3c)$. Large primes then buy nothing at
leading order. The condition $c<\sqrt{\sigma/3}$ is the only window in which
they could help; the next subsection shows that the terminal optima sit on
the wrong side of it.

### 3.3 Application to GNFS and MNFS

**GNFS.** At the optimum $c=b=0.9614997$, $\sigma_R=1/\delta=0.693147$,
$\sigma_A=1/\delta+\delta b=2.080357$. The stationary caps are
\[
\sqrt{\sigma_R/3}=0.480750< b,\qquad
\sqrt{\sigma_A/3}=0.832683< b.
\tag{3.6}
\]
Both sides are in the $c\ge\sqrt{\sigma/3}$ branch of (3.5). Large primes on
either side give exactly the original $1.922999$. A direct optimization of
the charged ledger over $(b,\delta,t_R,t_A)$ returns $1.922999427$; the
minimizing set includes the no-large-prime point $t_R=t_A=b=C/2$, and the
residual freedom to lower the cutoff $b$ while the caps stay at $2v=C$ leaves
the scan-bound maximum unchanged. $\Delta=0$.

**MNFS, rational side.** Here $c=r=0.9509418$ and
$\sqrt{\sigma_R/3}=\sqrt{1/(3\delta r)}=0.487645<r$. Same branch, $\Delta=0$.
The rational primes are shared across the fan, so the label count is the
total $e^{tH}$, but the column exponent $r$ is still above the stationary
cap.

**MNFS, algebraic side.** This is the delicate case, and it is where a naive
accounting would wrongly show a gain. The labels are *prime ideals in one
field*. A prime ideal of $f^{(i)}$ cannot cancel against a prime ideal of
$f^{(j)}$ for $i\ne j$: the fan splits the partials $e^{\eta H}$ ways, so
the per-field partial count is $m/e^{\eta H}$ and the per-field label count
is $e^{t_A H}$. The matching condition becomes
\[
m/e^{\eta H}\ge e^{t_A H}
\quad\Longrightarrow\quad
Y\ge\eta+t_A,
\qquad Y=2v-s_R-s_A'+\eta .
\tag{3.7}
\]
The $+\eta$ in the yield and the $+\eta$ in the charge cancel, leaving
\[
2v\ge t_A+s_R+s_A',
\tag{3.8}
\]
which is the same form as the GNFS large-prime charge. At the MNFS optimum
\[
s_A=a,\qquad \sigma_A=3a^2,\qquad
\sqrt{\sigma_A/3}=a=0.8259092 .
\tag{3.9}
\]
The stationary cap is *exactly the algebraic cutoff*. Choosing $t_A>a$
therefore only increases $t_A+\sigma_A/(3t_A)$, and $t_A=a$ reproduces the
original supply $C-a\ge s_R+s_A$. $\Delta=0$ exactly, not merely
numerically. This is the cleanest statement of the obstruction: **the MNFS
optimum already sits at the stationary point of the large-prime trade-off,
so there is no window in which algebraic large primes pay.**

If one drops the field-locality (i.e. pretends a prime ideal can be matched
across fields, or that the label charge is absent), the best *density* shave
uses the largest matchable cap $t=2v$: a prime above the squared box
coordinate cannot occur at two primitive points of the box, so
$t\le2v$. With $r=v$ this gives $s'=\sigma/(3\cdot2v)=s/2$, i.e.
$\alpha=\beta=1/2$. The resulting ceiling is
\[
C_{\mathrm{GNFS}}(1/2,1/2)=(16/9)^{1/3}=1.2114137\ldots
\tag{3.10}
\]
That number is **not achievable**. It measures only how much the label
charge eats; the charge is $e^{tH}$ and is not optional. In MNFS the
unpaid number is still lower, but it is even less meaningful because the
fan and the labels compete for the same partials. I record (3.10) only to
make the cancellation quantitative, not as a candidate constant.

**Binding term.** The label count $e^{tH}$ in (3.3), equivalently the rank
bound $\operatorname{rank}E\le N_{\rm lab}$. The density gain
$\sigma/(3b)\to\sigma/(3t)$ is exactly the cost of collecting $e^{tH}$
partials. Fixed $k=o(D)$ gives no gain even before the charge, because
$\kappa=0$ in (3.1).

**Proof status.** The density upper bound (3.1) is the Rankin/CEP bound and
is proved in the relevant range (the lower-bound construction in
`keybreak-rational-large-primes.md` also proves the matching leading
density). The rank bound (3.3) is elementary. The only heuristic ingredient
is that the algebraic norms behave like random integers of the same height
for the density estimate, which is the standard NFS random-norm heuristic.
The *no-gain* direction does not need the matching to succeed; it only needs
$\operatorname{rank}\le\#$labels.

## 4. ECM-based smoothness testing

ECM finds a factor $p$ in expected time
$L_p[1/2,\sqrt2]=\exp(\sqrt2\sqrt{\log p\,\log\log p})$. For a factor up to
$B=e^{bH}$,
\[
\log(\text{ECM cost})
=\sqrt2\sqrt{bH\log(bH)+O(1)}
=O(\sqrt b\,\sqrt D\,z)=o(H),
\tag{4.1}
\]
since $\sqrt D\,z/(Dz)=z/\sqrt D\to0$. Testing a candidate for
$B$-smoothness by ECM, or splitting its cofactor after sieving, therefore
costs $e^{o(H)}$ per candidate. It changes the *work* row by an $e^{o(H)}$
factor, not the density, and not the leading coefficient of the scan or the
solve. $\alpha=\beta=1$, $\Delta c=0$.

One might try to use ECM to afford a much larger effective cutoff. If the
cutoff is raised to $b$ on the $H$ scale, ECM still costs $e^{o(H)}$ for
fixed $b$; but the column exponent becomes $c=b$, and the solve row $2c$
grows linearly in $b$. The terminal inequality (1.2) then balances exactly
as before; ECM cannot beat the column charge. If ECM is used to accept a
medium factor as a large prime, that is the large-prime variation of §3, and
(3.3) applies.

**Binding term.** The smoothness density $e^{-sH}$; ECM only affects the
$e^{o(H)}$ cofactorisation factor. **Proved** from the ECM complexity bound
(and standard ECM heuristics for the expected time); $\Delta=0$ within the
model.

## 5. Batch smoothness

Batch smoothness testing (product trees and batched gcds, Bernstein) tests
$n$ candidates of size $X$ against $B$ in
$O(n\log^2X)$ arithmetic plus $e^{o(H)}$ factor-base work. The number of
$B$-smooth candidates is unchanged; only the per-candidate test cost moves
from one polynomial-time procedure to another. In the ledger the scan is
already counted as $e^{2vH}$, and
\[
e^{2vH}\cdot e^{o(H)}=e^{2vH+o(H)},
\tag{5.1}
\]
so the scan coefficient $2v$ is unchanged. $\alpha=\beta=1$, $\Delta c=0$.

The same remark applies to faster cofactorisation, product-tree remainder
trees, and "batch ECM": they are rearrangements of the $e^{o(H)}$ testing
work, not changes in the smoothness law. They can be important at practical
sizes, but they cannot move a leading $L[1/3,c]$ coefficient.

The **batch/factory** setting is different and must be kept separate. There
the precomputation is amortised over many inputs and the per-further-integer
constant is
\[
\Bigl(\frac{20+8\sqrt6}{9}\Bigr)^{1/3}=1.6385862342\ldots
\]
(Coppersmith's factory; the landscape note rounds it to $1.639$, and
`batch-average-faster.md` gives the exact form). That is an amortised,
non-uniform constant, not a per-input shave of the terminal row, and it must
not be combined with the per-input $1.9019$. The batch note's own analysis
makes the same point as this section: the per-target floor is a joint
table/testing/linear-algebra floor, and "free algebraic smoothness testing
alone would still leave the linear algebra at $1.638586$". This note makes
no claim about the factory setting.

**Binding term.** The scan coefficient $2v$; batch testing only multiplies
by $e^{o(H)}$. **Proved** from the batch-gcd complexity.

## 6. Multiple smoothness bounds

There are three inequivalent readings. They give $\Delta=0$, the MNFS value,
and $\Delta=0$ respectively.

**(a) Decoupled rational/algebraic bounds, one field.** This is
$r\ne a$. The Coppersmith note's §2.4 shows that with a single field the
column exponent is $c=r$ and the supply requires the stronger
$2v-s_R-s_A\ge r$; asymmetric cutoffs alone give $(64/9)^{1/3}$, i.e.
$\Delta=0$. The asymmetry pays only when the fan supplies $e^{\eta H}$
algebraic tests per rational point and the algebraic column charge
$a+\eta$ is balanced against $r$.

**(b) Decoupled bounds with the fan.** This is exactly Coppersmith MNFS.
The optimum has $\eta=r-a$, $c=r$, and
\[
C_{\mathrm{MNFS}}=1.9018836\ldots,\qquad
\Delta=-0.0211158\quad\text{against GNFS}.
\tag{6.1}
\]
This is the **only** genuine leading-constant reduction in the whole list.
It is a heuristic optimization (the fan existence, the algebraic-column
rank, and the fruitfulness are not proved), and it is already the MNFS
baseline. It must not be counted a second time as a separate "multiple
bounds" improvement. In the $B_1/B_2$ bookkeeping of
`research/mnfs-r44-combination.md`, the rational columns $L[\beta]$ and the
per-field algebraic columns $L[\eta]L[\gamma]=L[\beta]$ combine to a matrix
of dimension $L[\beta]$; the fan does not create a second independent block,
it only lets the two cutoffs differ while the total column exponent stays at
the larger bound.

**(c) Per-field different bounds, or a union of several cutoffs.** If field
$i$ has cutoff $a_i$ and fan exponent $\eta_i$, the yield is a sum
$\sum_i e^{(2v-s_R-s_A(a_i)+\eta_i)H}$, dominated by the largest exponent,
while the column charge is $\max_i(a_i+\eta_i)$. Replacing the fan by the
single field attaining the largest yield does not decrease the yield and
does not increase the column charge, so a single optimal $(a,\eta)$ is at
least as good; splitting the fan over several cutoffs cannot improve the
maximum. A union of cutoffs $B_1<\cdots<B_k$ has factor base $B_k$ and
density that of $B_k$-smooth values, i.e. the same as the largest bound
alone. Multi-level sieving is a work rearrangement, not a density gain.
$\Delta=0$.

**Binding term.** The column charge $c=\max(r,a+\eta)$ and the per-field
base. The fan rebalances $r$ and $a$; it does not create a second independent
source of relations. **Status:** (a) and (b) are the Coppersmith accounting,
heuristic for the fan; (c) is elementary given the accounting.

## 7. Summary: exact deltas and the binding term

Write $\Delta$ against the GNFS baseline $C_G=1.9229994271$. The MNFS row is
the baseline $C_M=1.9018836119$.

| Technique | What it changes | Best constant | $\Delta$ vs $C_G$ (leading) | Below 1.90? | Binding term | Status |
|---|---|---:|---:|:---:|---|---|
| GNFS baseline | — | 1.9229994271 | 0 | no | $s_A$, row $2c$ | heuristic |
| MNFS baseline | fan + split $r,a$ | 1.9018836119 | $-0.0211158152$ | no | $s_A=a$, row $2c$ | heuristic |
| Dickman $\rho$ refinement | $s\to s(1+o(1))$ | 1.9229994271 / 1.9018836119 | 0 | no | $u\log u$ coefficient $1/3$ | expansion proved; NFS use heuristic |
| Canfield–Erdős–Pomerance | same, uniform error | 1.9229994271 / 1.9018836119 | 0 | no | same | CEP proved in range |
| Large primes, $k=o(D)$ | none at leading order | 1.9229994271 / 1.9018836119 | 0 | no | $\kappa=0$ in (3.1) | proved density |
| Large primes, $k=\kappa D$ | density down, labels up | 1.9229994271 / 1.9018836119 | 0 | no | label count $e^{tH}$, rank bound | elementary + CEP upper bound |
| ECM testing | $e^{o(H)}$ test cost | 1.9229994271 / 1.9018836119 | 0 | no | density $e^{-sH}$ | proved cost |
| Batch smoothness | $e^{o(H)}$ test cost | 1.9229994271 / 1.9018836119 | 0 | no | scan $2v$ | proved cost |
| Multiple bounds, no fan | $r\ne a$, one field | 1.9229994271 | 0 | no | $c=r$ | heuristic |
| Multiple bounds, with fan | same as MNFS baseline | 1.9018836119 | $-0.0211158152$ | no | $c=r$, $s_A=a$ | heuristic |
| Per-field / union bounds | dominated by one bound | 1.9229994271 / 1.9018836119 | 0 | no | $\max_i(a_i+\eta_i)$ | elementary |

The **best constant achievable by any listed technique is**
\[
\boxed{\;C=1.9018836119\ldots\;} \qquad(\text{MNFS}),
\]
which is
\[
C-1.90=0.0018836119\ldots\quad(\text{0.0990\% above 1.90}).
\]
No technique in the list pushes below $1.90$. The forbidden "unpaid" value
$(16/9)^{1/3}=1.2114137$ is not an algorithm; it is the density-only ceiling
before the label charge of §3.2 is paid.

Only the large-prime family has a large gap between an unpaid density
ceiling and its charged value. For Dickman/CEP, ECM, and batch testing the
two coincide, because those techniques do not change the smoothness density
at all. The fan's unpaid ceiling is not even well posed: dropping the
per-field column charge would let the fan exponent $\eta$ grow without
bound, so there is no finite "free fan" constant to quote. That degeneracy
is itself the reason the column charge, not the density, is the binding term
in MNFS.

The sensitivity (1.6) is worth repeating in this table's light. MNFS is only
$0.1485\%$ (in the uniform-loss metric) above the $1.90$ line, so an
apparently tiny constant shave would cross it. The table rules out such a
shave not by size but by kind: every listed mechanism is either
$o(1)$-in-$H$, cost-only, or exactly charged. That is the real content of
"no technique pushes below 1.90."

## 8. What would actually be needed

To lower the leading constant one needs a constant-factor reduction
$\alpha,\beta\le1$ whose cost is **outside** the terminal ledger. Four
routes are visible, and none is a smoothness/relation-side technique in the
list:

1. **A smaller norm.** SNFS-type small coefficients set $A=0$ and remove the
   $1/\delta$ term in $\sigma_A$, giving $(32/9)^{1/3}=1.5263$. This is
   special-form only; for general $N$ the height term is present. The
   smoothness techniques of this note do not shrink the norm.
2. **A higher-dimensional terminal box.** Under the paper's norm growth and
   the box guard $g\ge1$, $r\ge3$ gives $6^{1/3}=1.8171$; the unguarded
   thin-box values $1.6799$ ($r=3$) and $1.5263$ ($r=4$) fail the pointwise
   lattice count. This is a different terminal inequality, and the existence
   of an explicit $r\ge3$ form is open (see `terminal-dimension-barrier.md`).
   It is not one of the six techniques audited here, and it does not compose
   with the r44 ledger automatically.
3. **A fan with no per-field column charge.** The MNFS gain is limited by the
   charge $a+\eta$ per field. If algebraic columns could be shared across
   distinct number fields (they cannot: different fields have different
   prime ideals), the fan would give a free $e^{\eta H}$ and the constant
   would drop far below $1.90$. This is precisely the unpaid ceiling of
   (3.10), and it is not realisable with distinct fields.
4. **A smoothness law better than $u\log u$ at leading order.** CEP shows
   that in this range the density is $x\rho(u)(1+o(1))$ with
   $\log\rho(u)=-u\log u(1+o(1))$. A constant improvement would contradict
   that asymptotic, not refine it.

The one combination that is *not* excluded by this note is a genuinely new
relation source that changes the supply row itself (more independent
relations per unit scan, with the column charge paid). That is the
Coppersmith fan mechanism, and it is already at $1.9019$. Anything below
$1.90$ would have to improve on the fan *and* pay for it, or change the norm
or the box dimension; smoothness testing alone cannot do it.

Parallel notes reach the same boundary from other directions and are
consistent with the audit here: `research/mnfs-k-optimization.md` shows the
fan infimum is exactly $1.9018836118$, and that any fixed finite fan gives
$(64/9)^{1/3}$; `research/multiple-rational-sides.md` shows a rational-side
fan of size $e^{\theta H}$ adds $\theta$ to both the supply and the scan, so
$\theta$ cancels; `research/sub-190-survey.md` and
`research/sub-190-search.md` find no published per-input general-$N$ method
below $1.90$. The present note is the smoothness-side audit behind those
conclusions: the relation-side techniques listed in the task cannot supply
the missing $0.0018836$.

## 9. Cautions

- **Do not double count.** The $-0.0211158$ is the entire multiple-bounds /
  fan gain. Adding "decoupled cutoffs" and "MNFS" separately would count it
  twice. Likewise, "large primes" and "ECM cofactorisation" are the same
  large-prime mechanism when ECM is used to find the large factor; count it
  once, under §3.
- **Do not read $o(1)$ as zero at finite $N$.** The Dickman correction (2.3)
  is negative and can be numerically comparable to the $0.099\%$ MNFS gap at
  cryptographic sizes. That is a finite-size effect in the $o(H)$ term, not
  a reduction of $c$; extrapolating it as a constant would be wrong. The
  asymptotic statement is $\Delta c=0$.
- **Model relativity.** The no-gain results are statements about the
  terminal ledger (1.2)–(1.3), with the standard random-norm and
  column-independence heuristics. They are not lower bounds for factoring.
  The r44 coefficient $1.9431417$ is a different ledger; lowering the
  terminal row does not lower that maximum (see
  `terminal-dimension-barrier.md` §8 and `paper-t3-hybrid-check.md`).
- **Proved vs heuristic.** CEP and the ECM/batch complexity bounds are
  theorems. The density law (3.1) is proved in range. The rank bound (3.3)
  is elementary. The constants $1.922999$ and $1.901884$ are heuristic NFS
  optimizations; Lee–Venkatesan prove randomized square-congruence bounds at
  these constants, but the fruitfulness of the congruence remains
  conditional (§4 of `coppersmith-mnfs-constant.md`).

## 10. Reproduction

The closed forms (1.4)–(1.5), the optima, and the large-prime check:

```python
import math
from scipy.optimize import minimize_scalar, minimize

C_G = (64/9)**(1/3)                       # 1.9229994270765445
C_M = ((92+26*math.sqrt(13))/27)**(1/3)   # 1.9018836118648392

def C_gnfs(a,b):                          # (1.4)
    return ((32/9)*b*(a+b))**(1/3)

def C_mnfs(a,b):                          # (1.5)
    f = lambda t: (8/9)*b*(a+b/t)/(t*(1-t/2)**2)
    r = minimize_scalar(f, bounds=(1e-9,1-1e-12), method='bounded')
    return r.fun**(1/3)

assert abs(C_gnfs(1,1)-C_G) < 1e-14
assert abs(C_mnfs(1,1)-C_M) < 1e-13

# required uniform shave to reach 1.90
lam_G = (1.90/C_G)**1.5                   # 0.98211347
lam_M = (1.90/C_M)**1.5                   # 0.99851478

# GNFS optimum and stationary large-prime caps
dG, bG = 2/math.sqrt(C_G), C_G/2
sRG = 1/(3*dG*bG); sAG = (1/dG+dG*bG)/(3*bG)
assert abs(sRG+sAG-bG) < 1e-14
assert (1/dG/3)**0.5 < bG and ((1/dG+dG*bG)/3)**0.5 < bG

# MNFS optimum: sigma_A = 3 a^2, so the algebraic large-prime cap
# t_A = sqrt(sigma_A/3) equals a exactly.
t  = (math.sqrt(13)-1)/3
r, a, d = C_M/2, ((math.sqrt(13)-1)/3)*C_M/2, math.sqrt(2*(1+t)/C_M)
sigA = 1/d + d*r
assert abs(sigA - 3*a*a) < 1e-12
assert abs(1/(3*d*r) + (1/d+d*r)/(3*a) - (C_M-a)) < 1e-13

print(C_G, C_M, C_G-C_M, C_M-1.90, lam_G, lam_M)
```

The charged large-prime optimization gives $1.922999427$ for GNFS (the
minimizing set includes the no-large-prime point $t_R=t_A=b=C/2$) and
$1.9018836$ for MNFS (at $t_A=a=0.8259092$). The unpaid ceiling is
$(16/9)^{1/3}=1.2114137$.

## References

- D. Coppersmith, *Modifications to the number field sieve*, J. Cryptology
  **6** (1993), 169–180. DOI 10.1007/BF00198464.
- E. R. Canfield, P. Erdős, and C. Pomerance, *On a problem of Oppenheim
  concerning "factorisatio numerorum"*, J. Number Theory **17** (1983),
  1–28. DOI 10.1016/0022-314X(83)90002-1.
- J. D. Lee and R. Venkatesan, *Rigorous analysis of a randomised number
  field sieve*, J. Number Theory **187** (2018), 92–159; arXiv:1805.08873.
- A. K. Lenstra, H. W. Lenstra, Jr., M. S. Manasse, and J. M. Pollard,
  *The number field sieve*, STOC 1990; and the large-prime variation in
  *The development of the number field sieve*, Lecture Notes in Math.
  **1554** (1993).
- H. W. Lenstra, Jr., *Factoring integers with elliptic curves*, Ann. of
  Math. **126** (1987), 649–673.
- D. J. Bernstein, *Fast gcd and batch smoothness testing* (and the
  batch/product-tree literature); see also *Rethinking the number field
  sieve* (2000).
- Internal: `research/coppersmith-mnfs-constant.md` (the terminal ledger and
  the $1.9019$ derivation), `research/keybreak-rational-large-primes.md`
  (the large-prime density law and the geometry/matching obstruction),
  `research/terminal-dimension-barrier.md` (the dimension route and the
  $6^{1/3}$ guarded value), `research/faster-factoring-landscape.md`
  (the landscape and the $1.639$ amortised factory constant),
  `research/mnfs-k-optimization.md` (the exact fan optimization),
  `research/multiple-rational-sides.md` (rational fans cancel),
  `research/batch-average-faster.md` and `research/factory-batch-r44.md`
  (the exact $1.638586$ amortised constant), and
  `research/sub-190-survey.md` / `research/sub-190-search.md` (the broader
  sub-$1.90$ search).

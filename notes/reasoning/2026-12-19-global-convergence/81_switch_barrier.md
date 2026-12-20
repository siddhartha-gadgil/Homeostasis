# Rapid transfer without a regulator reserve

Use the [physical rates](04_execution_trace.md), writing R for total
regulator. Fix compact positive ranges for $A,B,C,D,F,N,O$.
There is a finite K depending only on these ranges such that
global convergence holds when
\[
 \boxed{\quad C\le B\left(\frac D F+\frac{F+O}{B+F}\right),
           \qquad m(C-B)\le BO,\quad}                          \tag{1}
\]
\[
       \min\{J,\ b\min(E,R)J/(I+J),\ k\min(E,R)\}\ge K .         \tag{2}
\]
The ratios of the two totals and the two association rates are
unrestricted. As usual allow arbitrary nonnegative starts when
$m>0$ and impose the totals with the stationary boundary exception
above threshold when $m=0$. For $C\le B$ the second test in (1)
is automatic, and for $O\ge B,\ C\le B$ both are automatic.
For instance $B=F=O=1,D=2$ allows $C=3$ up to $m=1/2$
with arbitrary fixed positive A and N.

The regulator reserve used in [80](80_rapid_growth.md) can fail
here. We allow the free regulator to run out and the transfer
flux to switch between the two supplies. The rate test prevents
a positive output velocity from being sustained in the limiting
equations. The rapid binding of output in (2) is used in this step.

## Reduction and two projections

Suppose failures occur with the minimum in (2) tending to infinity.
Dilution stays bounded by [40](40_diameter.md). The seven rates
and m can be taken convergent. The ratio $E/R$ cannot diverge by
[74](74_output_graph.md) and $R/E$ cannot diverge by 80, since
$S/E\to0$ in that note. Use E as unit of concentration, multiplying
b,k by the original E. Hence $E=1$, R stays in a compact positive
range, and $k,J,bJ/(I+J)$ tend to infinity. Work on compact
interior omega sets disjoint from equilibrium as in 04. Stars
denote the positive equilibrium. Put
\[
       P=p+c,\quad W=r+c,\quad j=Jc,\quad d=P-W=p-r .
\]
The equations include
\[
 P'=Ft-j-mP,\quad W'=Oh+mR-j-mW,\quad
 d'=Ft-Oh-mR-md,\quad (a+h)'=Bz-Aa-m(a+h).                  \tag{3}
\]
In particular $j_*$ stays bounded, $c_*\to0$ and
$p_*r_*=(I+J+m)j_* /(bJ)\to0$. Also $a_*y_*\to0$.
Take equilibrium limits. We claim $j_*,h_*,a_*$ are bounded
below by positive constants. First z has positive limit. Otherwise
the equilibrium balances for t and $a+h$ give $t=a=0$ in the
limit, hence $j=h=0$, $p=E,r=0,y=R$. This violates the
[shifted bound](06_logarithm.md)
\[
 y\le S+(1+\alpha)a+z+\tfrac D{D+F}t+(\alpha+\beta)h,\qquad
 S=A\alpha/(k\beta),\quad
 \alpha=CF/(B(D+F)),\quad \beta=O/(N+O).
\]
Thus t also has positive limit. From $j_*\le Ft_*$ and
$j_*=(O+m)h_*+my_*$,
\[
 (A+m)a_*\ge
 \left(B-\frac{mCF}{(D+F+m)(O+m)}\right) z_* .
\]
The bracket stays positive by (1), as checked below. Hence
$y_*\to0$. A vanishing limiting j would now force $h=0,r=R$,
$p=0$, contradicting $Ft=j+mP$. This proves the claim.

Let M be the maximum absolute deviation from equilibrium in any
of the eight species on the set. All estimates below are relative
to M even if $M\to0$. Write $\Delta$ for deviations. In particular
$d'=O(M)$. Set
\[
 \phi(d)=(d+\sqrt{d^2+4p_*r_*})/2,\quad
 e=p-\phi(d),\qquad c_1=c-c_* .
\]
The identity $b(pr-p_*r_*)=\sigma e$ has
$\sigma=b(r+\phi)\ge b\sqrt{p_*r_*}$. Subtracting equilibrium,
\[
 \binom{e}{c_1}'=
 \begin{pmatrix}-\sigma&I+m\\ \sigma&-(I+J+m)\end{pmatrix}
 \binom{e}{c_1}+\binom{F\Delta t-m\Delta P-\phi'd'}0 .
\]
For $K_c=I+J+m$, left multiplication of this Metzler matrix by
$(1,1-J/(2K_c))$ gives $(-J\sigma/(2K_c),-J/2)$.
Both losses diverge uniformly since
$J\sigma/K_c\ge\sqrt{bJ j_*/K_c}$.
The weighted sum of absolute values therefore satisfies a
scalar decay inequality with forcing $O(M)$, giving
$|e|+|c_1|=o(M)$ on complete trajectories. In particular
\[
       P=\phi(d)+c_*+\xi,\qquad \xi=e+c_1=o(M).
\]

For the other binding pair use the corrected difference
$D_1=a-y-\xi$. Its derivative is $O(M)$ since
$(y+h+P)'=Ft-Oh-m(y+h+P)$ and (3) holds. With
$\psi=(D_1+\sqrt{D_1^2+4a_*y_*})/2$ and $e_a=a-\psi$ we have
\[
 e_a'=-k(y+\psi)e_a+k\psi\xi+O(M).
\]
At any maximum of $|e_a|\ge\gamma M$ for fixed $\gamma>0$,
$y+\psi\ge\max(\psi,\psi-D_1+e_a-\xi)$.
If $e_a>0$ this is at least $\sqrt{a_*y_*}$ eventually.
If $e_a<0$, $\psi\ge|e_a|$ and
$y+\psi\ge\psi-D_1-\psi-|\xi|$, so
$2(y+\psi)\ge\psi-D_1-|\xi|$ there. Thus in either case
$k(y+\psi)\to\infty$ since $k\sqrt{a_*y_*}\to\infty$.
The $\xi$ term is negligible relative to the damping at such
a maximum, a contradiction. Therefore $e_a=o(M)$.

Divide deviations by M and translate through maximizing points.
The projected pairs are Lipschitz functions of their respective
differences with opposite monotonicities, passing through zero
in deviations. The differences, $a+h,t$ and $z+P$ have derivatives
$O(M)$ by (3) and the linear balances. Consequently we obtain,
on compact time intervals, a nonzero bounded Lipschitz whole-line
limit in the seven species other than c. In this limit the
normalized deviations of p,r are nondecreasing and nonincreasing
functions of their difference. The balances pass by integration
after adding P to z and to $y+h$. No bound on $J\Delta c$ was
used.

## The output velocity at a switch

We show the normalized y deviation vanishes identically. If
$M\to0$, the actual a stays bounded below, and
$|\psi-D_1-y_*|=y_*|\psi-a_*|/\psi=o(M)$ proves this directly.
Otherwise take M bounded away from zero and use **absolute**
limiting concentrations in this section. They satisfy
\[
 pr=ay=0,\quad p=d_+,\quad r=(-d)_+,\qquad
      a+h+z+t+p=E,\quad r+y+h=R .
\]
Equations (3) hold almost everywhere with $P=p,W=r$ and
$j=Ft-p'-mp$. Also
\[
 t'=Cz-(D+F+m)t,\qquad z'=Aa+Dt+j-(B+C+m)z+mE,\qquad
 (y+h)'=j-Oh-m(y+h).
\]
Thus $j=Ft$ on $d<0$ and $j=Oh+mR$ on $d>0$.
On $d=0$ the same formulas agree almost everywhere since the
derivative of d vanishes almost everywhere there.

Use the quantities
\[
       U=Ft-Oh-Bz-my,\qquad V=mh-Bz .
\]
When $y>0$, $a=0$ and $h'=Bz-mh$ almost everywhere.
Then $y'=U$ for $d<0$ and $y'=V$ for $d>0$. At $d=0$,
$U-V=d'$ since $y+h=R$. In particular the active value can
only jump downwards at a crossing. We need the bounds on U,V
even while $y=0$, where $y'=0$ almost everywhere.

Write $L=(D+F)(1+B/F)$ and
$G=B(L-B)+BO-(B+F)C\ge0$ by (1).
On $d\le0$ where $U>0$ one has $y'\ge0,\ h'\ge Bz-mh$.
Indeed at $y=0$ the h derivative is $Ft-Oh-mh=Bz-mh+U$.
Hence
\[
 U'\le -(L+m)U-Gz-LOh-(L+m)my-B(Aa+mE) .
\]
On $d\ge0$ where $V>0$ one has $h'\le0$ since either
$y>0$ or $h=R$. Thus
\[
 V'\le -(B+C)V-(BO-m(C-B))h
          -B(Aa+Dt+m(R-h)+m(E-z-h)).
\]
Every subtracted term is nonnegative. The inequalities with
$U,V$ equal to zero also hold on the respective faces.

For detail at accumulated switches, define the active positive
part to be $U_+$ for $d<0$, $V_+$ for $d>0$ and
$\min(U_+,V_+)$ at zeros of d. Multiply by $e^{\rho t}$,
$0<\rho\le\min(L+m,B+C)$. The resulting function is nonincreasing
on each open component away from the zero set. At an isolated
zero with $d'\ne0$ the chosen value is the right limit, at most
the left limit by $U-V=d'$. At every nonisolated zero or zero
with $d'=0$ the two weighted values agree. More explicitly take
the closed set $Z=\{d=d'=0\}$. Off Z there are only finitely many
crossings on each compact subinterval, so monotonicity holds on
each complementary interval up to its endpoints in Z. On Z use
the locally Lipschitz function $e^{\rho t}U_+$, whose derivative
is nonpositive almost everywhere on Z. Integrate it between two
points of Z, summing the nonpositive endpoint differences over
the intervening complementary intervals. This proves the assertion
without a finiteness assumption on switches. Boundedness in the
infinite past now forces the active positive part to be zero.

Thus y is nonincreasing. A backward limit trajectory has constant
y. Such translate limits satisfy the same equations by compactness
and the integrated balances eliminating j. Suppose this constant
is positive. On $d\le0$ we have $U=0$ almost everywhere there,
so the U inequality at zero gives $m=h=0$ almost everywhere
on that set. Then $h'=Bz$ forces $z=0$ there almost everywhere,
and $U=0$ forces $t=0$, impossible by the enzyme total with
$a=p=0$. On $d>0$ we have $V=0$, and the V inequality forces
$m=0$ since $R-h=y>0$. Also $t=z=0$, so $z'=Oh$ forces $h=0$.
The shifted bound passed to the limit gives $y=0$, again
impossible. Here each use of a derivative on a level set is
almost everywhere. Hence the backward limit of y is zero and
so is y itself. This proves the claimed vanishing deviation
since $y_*\to0$.

## No remaining oscillation

Return to the normalized limit. Apply the first frequency test
of [44](44_fast_limits.md) with the residence time parameter
$c=0$. For clarity, its input, called C there, is now the
normalized flux deviation $J_1=F\Delta t/M-(\partial+m)\Delta p/M$
in limiting variables, defined almost everywhere. The notation
means using the limits of the divided deviations before taking
the derivative. The input is bounded. In the notation of 44,
$G H=J_1$, $KT=(L_a G-qhs)J_1/G$ with $s=m+\partial$,
$G=1+hs$, $L_a=q+as$ and K as there. The two outputs
$-sP,-sR_f$ for free p,r deviations therefore have multipliers
\[
            1-\frac{L_a G-qhs}{KG},\qquad 1-\frac1G .
\]
They are proper stable and their real cross product is strictly
positive off zero by the [specialized check](computations/verify_switch_barrier.py).
Its integral over a trajectory interval is bounded above by an
endpoint difference since $P R_f,P'R_f'\le0$ by the graph.
For constant inputs all signals are constant, and the graph
excludes every nonzero constant by 44. Indeed for $m>0$ the
second multiplier is positive and $KG>L_a G-qhs$ at $s=m$,
while at zero dilution the totals give the same strict sign to
the two deviations for a nonzero constant flux.

The [cutoff proof of 44](44_fast_limits.md) applies with the
following regularity detail. The two proper filters require no
derivative of $J_1$ for the bounded cutoff error. Plancherel
therefore gives a square-integrable filtered derivative
$\partial^j(1+\partial)^{-k}J_1$ for suitable integers $k>j>0$.
Take k large enough for uniform continuity, so this signal
decays at both ends. Translates of the concentrations have
locally uniform subsequential limits. The corresponding inputs
converge distributionally and weakly against integrable tests
by the p balance and uniform boundedness. Thus the filtered
derivative vanishes on each translate limit at either end,
forcing a constant input and hence zero signals. It follows
that all concentrations in deviations decay at both ends.
Now $(P-R_f)'$ tends to zero by (3), so $P',R_f'$ tend to zero
in essential supremum by the Lipschitz graph. The p balance
gives the same decay for $J_1$. The cutoff errors and endpoint
differences consequently tend to zero on repeating Plancherel,
forcing the filtered derivative to vanish on the whole line.
The resulting zero solution contradicts the nonzero normalized
limit. This proves (1)–(2).

The [symbolic checker](computations/verify_switch_barrier.py)
also verifies the projection loss, equilibrium inequality, two
face bounds and switching identity. It uses SymPy with assertions
enabled. The dynamical arguments are analytical.

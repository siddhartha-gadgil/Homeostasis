# Majority productive removal at every transfer speed

**Theorem.** In the [closed exchange theorem](120_modal.md)
replace $N\ge4O$ by $N\ge O/2$. In detail, fix positive compact
ranges for $B/A,C/D,F,O$. At zero growth, sufficiently large
$\min(A,D)$ gives global convergence for every positive
$I,J,b,k,E,R$ and $N\ge O/2$, with the boundary classification
of [04](04_execution_trace.md).

The fraction of removal encounters ending in dephosphorylation
can now be as high as two thirds. This permits the catalytic
exit to be twice as frequent as the unproductive one. This is
a sufficient condition. We do not infer the fraction in cells.

## Two simultaneous bounds

Use 120 through (3). Thus $E=O=1$ in physical units, $J\le1$
by [121](121_rapid_growth.md), and we need only treat
$1/5\le\beta\le2/3$. Work at limiting parameters for constants.
Write $a=a_1,d=d_1$ and index the two input pairs by i,
using $k_i,l_i$ for their unsigned coefficients. Set
\[
 H_0=\beta^2q(1-q),\qquad R_0=(1-a)/d,\qquad
 A_i=\frac{k_i R_0+l_i}{1+H_0(k_i a/d-l_i)},\qquad
 A_0=\max_i A_i .
\]
Start with
\[
              L=1+H_0 A_0,\qquad D=R_0-(a/d)H_0 A_0 .
\]
Here D denotes the bound in 120, not the exchange rate.
The denominators in $A_i$ are positive, so
$A_0=\max_i(k_iD+l_iL)$, and $dD+aL=1$.
We will show
\[
 D>q,\qquad k_iD-l_iL+s(D-q)>0,                              \tag{1}
\]
and, for every $p\ge s$ and $z\ge0$,
\[
 \int_0^z e^{(p-1)t}\,dt-r(e^{pz}-1)<2D/A_0,\qquad
                      r=(D-q)/A_0 .                          \tag{2}
\]

To see sufficiency, denote the propagation factors of 120 by
$E_h,B_h$ and keep the current s in them. For $E_h\ge k_i B_h$
the gap below D in (5) of 120 before errors is at least a
positive constant times $1-E_h$ by (1) and
$B_h\le(1-E_h)/s$ in view of $J\le1$. Here if $k_iD-l_iL$
is nonnegative use $D>q$ directly. For the other sign we need
\[
                2DE_h+(D-q)(1-E_h)-A_0 B_h>0 .
\]
Replacing I by zero increases $B_h$. Then multiplication by
$1/(A_0 E_h)$ gives exactly (2) with $p=s/J,\ z=Jh$.
The gap in this second test is uniformly positive at fixed
limiting $q,\beta$ over all $0\le J\le1$ and ages. Indeed
at $J=0$ the integral defining $B_h$ is zero, and as $h\to\infty$
we have $B_h\to0$ uniformly by splitting at $h/2$ and using
$J e^{-Jh/2}\le 2/(eh)$ on the second part. This compactness
argument also permits small changes of s.

Now decrease D slightly while keeping L fixed and recompute
$A_0=\max_i(k_iD+l_iL)$. Both tests persist and we have
$dD+aL<1,\ 1+H_0 A_0<L$. After normalization as in 120, (2)
and (3) there give $\|Z_1\|<L,\ \|V\|<1$ with fixed margins
for all late systems. Hence $\|W\|=D$. The two gap estimates
absorb the errors in (5) there, since $B_h=O(1-E_h)$.
The same last-event averaging contradicts this maximum.

## Optimizing over the age

Return to the original bounds before the strict decrease.
The derivative of the left side of (2) is
$e^{pz}(e^{-z}-pr)$. For $pr\ge1$ the maximum is zero.
For $pr<1$ it is attained at $z=-\log(pr)$ and equals
\[
 r+\frac{1-r^{1-p}p^{-p}}{1-p}
\]
with value $r-1-\log r$ for $p=1$.
Put $\kappa=(D+q)/A_0$. When $1-(1-p)\kappa\le0$,
(2) is automatic since then $p<1$. Otherwise it suffices
and is necessary for this interior maximum that
\[
 \log r>
      \frac{p\log p}{1-p}
        +\frac{\log(1-(1-p)\kappa)}{1-p}.                    \tag{3}
\]
At one the right side is $-1-\kappa$. The first summand
decreases in p by $\log p\le p-1$. The second increases in p
and decreases in $\kappa$, as seen by writing it as
$-\int_0^\kappa(1+(p-1)t)^{-1}\,dt$.

The [checker](computations/verify_sharp_age.py) establishes
(1) and $\kappa\ge1/2,\ r\ge1/2-q$. Thus for $0<p\le1/40$
we have $q\le p/(1-2p/3)$ and
\[
 \log r\ge-\log 2-\frac{2q}{1-2q}\ge-\log 2-2.2p .
\]
The right side of (3) is at most
$-3.5p-\log 2+p/(1-p)$ using $\log40>3.5$ and
$\log(1+p)\le p$. This gives strictness.

## Reproducible enclosure for larger p

Run the checker with assertions enabled, SymPy and python-flint.
For each candidate $A_i$ used in place of $A_0$, it proves the
polynomial inequalities separately on the entire rectangle
$0\le q\le1,\ 1/5\le\beta\le2/3$. Factors q are cancelled
only where $q>0$ suffices. Numerator and denominator signs use
the convex hull property of tensor Bernstein coefficients.
Subdivision at the midpoint uses exact rational averages.

For (3) express $\kappa,r$ over a common positive denominator.
On each box, ratios of corresponding Bernstein coefficients
give lower bounds $\kappa_-,r_-$ since the denominator
coefficients are positive. It suffices to check
\[
 \max(1/40,q_{\min}/(1+2q_{\min}/3))\le p\le1/r_- .
\]
On a subinterval use the left endpoint for the first summand
and the right endpoint and $\kappa_-$ for the second. If its
logarithm has nonpositive argument even there, the automatic
case applies throughout. Otherwise compare this upper bound
strictly with $\log r_-$ by Arb ball arithmetic. Subdivide on
inconclusive comparisons. The two runs finish with 6 and 28
parameter boxes respectively. This proves (2) and completes
the argument.

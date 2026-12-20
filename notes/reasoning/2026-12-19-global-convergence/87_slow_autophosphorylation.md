# Slow autophosphorylation and the two remaining directions

Fix compact positive ranges for $A,B,C,D,I,J,N,O$ in the
[physical notation](04_execution_trace.md) and finite upper bounds
on $bE,kE$. There is a common $\delta>0$ such that
\[
                         0<F<\delta
\]
implies global convergence for **every regulator total R and every
dilution rate**. In particular $bR,kR$ can diverge, and neither
association rate needs a positive lower bound. Use arbitrary
nonnegative starts for positive growth and the classification in 04
at zero growth, with only the stationary boundary exception above
threshold.

F is conversion of ATP-bound EnvZ to phosphorylated EnvZ. Slowing
that step also moves the closed output set point, proportional to
$F/(k(D+F))$. The result allows the OmpR total to track that moving
threshold from either side, and allows association and dilution to
become slow on independent scales. It gives no numerical cutoff or
uniform response time.

The topological step is the [basin boundary argument](36_transverse.md).
A failure forces an invariant set where tangent areas cannot decay
uniformly exponentially. We show that at most two slow directions
remain. Where both do, the area they span has strictly negative
growth after a correction for the other directions. This avoids
assuming a globally smooth two-dimensional reduction.

## What can survive on fixed time intervals?

Scale concentrations to $E=1$, absorbing E into b and k. Suppose
failures occur along a sequence with $F\to0$. Take the compact
invariant supports of 36. Dilution is bounded by [40](40_diameter.md).
Pass to limits of the bounded parameters along subsequences. Write
\[
 P=p+c,\quad u=y+h,\quad g=br,\quad v=bp,\quad w=ka,\quad q=ky .
\]
On the supports $m(P+u)\le F$ by maximizing $P+u$, whose derivative
is $Ft-Oh-m(P+u)$. Also by [06](06_logarithm.md),
\[
 q\le A\alpha/\beta+k((1+\alpha)a+z+\theta t+(\alpha+\beta)h),
 \qquad
 \alpha=CF/(B(D+F)),\quad\theta=D/(D+F),\quad\beta=O/(N+O).
\]
Thus q and $ku=q+kh$ are bounded. Moreover
\[
 (g+bc)'=b(Oh-Jc+mu)
\]
is uniformly bounded. After arbitrary time translations and passing
to subsequences, g either diverges uniformly on compact intervals
or stays locally bounded. In the latter case all enzyme species, ku
and g have locally uniformly convergent subsequences by their equations.
In the former case $p'=Ft+Ic-(g+m)p$ gives $p\to0$ locally uniformly
by comparison on slightly larger intervals. P and the remaining
enzyme species other than c, and ku, have bounded derivatives, so
$c=P-p$ also has a locally uniform limit.

In every resulting whole-line limit **$q=c=h=0$ and $g,v,w$ are
constant**, allowing infinite g. Here are the details.

* In the infinite g case $P=c$ in the limit, so $P'=-(J+m)P$
  forces both zero. For finite g, $P'=-Jc-mP$ forces $P=0$ if
  limiting m is positive. In either of these cases
  $(ku)'=-kOh-mku$ in the limit. If m is positive this gives
  $ku=0$. For zero m the argument below for the past limit of ku
  applies directly.
* For finite g and zero m, $P'=-Jc$ gives $c\to0$ at the past end
  by integrability and bounded derivative. Also
  $(ku)'=k(Jc-Oh)$ implies ku has a past limit by integrability of
  the positive term and boundedness. These same conclusions hold
  when c vanishes identically at zero m. If limiting k is zero the
  displayed bound gives $q=ku=0$. Otherwise every translated limit
  at the past end has $c=h=0$ and constant ku. A positive ku would
  force $a=0$ by $h'=qa-(N+O)h$, then $z=t=0$ by the a and z
  equations, contradicting the bound on q. Thus ku tends to zero
  in the past.
* To exclude a later transfer pulse when g is finite and $m=0$,
  first suppose limiting k is positive. Then $u\to0$ in the past
  of the limit, and $g+b(c+u)$ is a finite constant. If that
  constant is zero, $g=0$ and c vanishes by its equation.
  Otherwise g has a positive past limit, so the past limit of P
  is zero by $c'=gp-(I+J)c$ and $c\to0$. Thus $P=0$ throughout.
  When limiting k is zero, $q=0$ implies $h=0$ by boundedness on
  the whole line. Then $g+bc$ has derivative $-bJc$ and a finite
  past limit. If this is zero g vanishes, and otherwise the same
  argument forces $P=0$.

Consequently c vanishes, ku vanishes and so do q and h. For finite
g the derivative of $g+bc$ vanishes since $mu\le F$ before passage
to the limit. The nucleotide species now solve a constant linear
system with constant total $1-P$ and constant source. Differences
at fixed total decay exponentially by irreducibility of the
three-state nucleotide chain, so the bounded whole-line solution is
constant. This proves the assertion. In particular $q=o(1)$ uniformly
and $g/(1+g),v,w$ vary by $o(1)$ on every fixed length interval.


## Away from two slow directions

Use linear variations in the fixed class. The coefficients for
the binding fluxes are $g\,\delta p+v\,\delta r$ and
$q\,\delta a+w\,\delta y$. Remove the scalar dilution shift for
now. At $F=q=0$ use the [coordinates of 40](40_diameter.md) with
$u_2=0$, replacing the secant slopes there by the actual derivatives.
The closed block on rows 3 through 6 is
\[
 u_3'=-gu_3+v(u_6-u_3)+I(u_4-u_3),\quad u_4'=J(u_3-u_4),
 \quad u_5'=w(u_4-u_5)+N(u_6-u_5),\quad u_6'=O(u_5-u_6).
\]
The remaining block is the stable nucleotide chain at fixed total
when these four rows are zero. For constant finite coefficients the
display is a Markov generator with absorption at rate g from row 3.
The pairs 3,4 and 5,6 each communicate internally. If $g+v+w>0$
at most one nonabsorbed closed class remains, so at most one simple
zero eigenvalue survives and every other eigenvalue has negative
real part. This follows also by exponentiating for one unit of time,
using strict positivity on each closed class and strict loss from
each transient row. At infinite g delete row 3 and use $u_3=0$,
with the same conclusion. Restoring m shifts every eigenvalue by
$-m$. Therefore the area propagator decays exponentially in each
frozen limit with
\[
                D_0=m+g/(1+g)+v+w>0 .
\]

More precisely, on any region $D_0\ge d>0$ we can choose a fixed
duration T giving arbitrarily small area norm for all sufficiently
late members of the sequence. Indeed for finite limiting g the
propagators converge on fixed intervals to the frozen ones. At
infinite g row 3 decays to zero away from the initial instant,
with integral norm tending to zero on each fixed interval. To see
this, row 3 has damping at least g and bounded other coefficients,
and all other equations have bounded coefficients including the
column of row 3. Scalar comparison and Gronwall give a common
finite-interval bound, then the stated decay and convergence of
the remaining rows. This works also before taking $F,q$ to zero,
since fixing $u_2=0$ merely subtracts $Fu_1$ from each row.
Thus the unit-time matrix of the frozen system is continuous on
the compactified parameter set, at infinity including the initial
projection deleting row 3. Its exterior square has spectral radius
strictly below one on the indicated closed region. A common integer
power makes all norms arbitrarily small by compactness and
submultiplicativity. The translated-limit argument transfers this
bound to actual intervals starting in the region.

## At the double zero eigenvalue

Here is a common local norm, needed because the time for mixing can
diverge. In the next formulas all species and pools denote variations,
while $g,v,w,q$ are still coefficients. Put
\[
 \ell=J/(I+J),\quad \beta=O/(N+O),\quad
 X=P-\ell c,\qquad U=u+\ell c-\beta h .
\]
Omit the uniform dilution shift. Then
\[
 X'=Ft-\ell(gp+vr),\qquad
 U'=\ell(gp+vr)-\beta(qa+wy).
\]
At $F=g=v=w=q=0$ these two coordinates are constant. Let
$\pi=(B/A,1,C/D)/(1+B/A+C/D)$ in order a,z,t. Take fast
coordinates $Z=(c,h,z+\pi_z X,t+\pi_t X)$. At the origin of
these five coefficients $Z'=HZ$ with H uniformly exponentially
stable. Indeed c,h decay independently and the other two coordinates
have the stable nucleotide block. In particular at $Z=0$,
\[
     p=X,\quad r=-U,\quad y=U,\quad (a,z,t)=-\pi X .
\]
The coefficient q alone adds only multiples of $qa$ to the U and
Z equations, and a is a linear function of X and Z alone.

For two variations use wedge notation for determinants of rows.
Group the fifteen entries into
\[
 S=X\wedge U,\qquad T_1=X\wedge Z,\qquad
 T_2=(U\wedge Z,Z\wedge Z),
\]
taking distinct pairs in the last group. In the fast spaces use
quadratic norms for the unperturbed generators $H$ and
$H\oplus H^{[2]}$ with logarithmic norms at most $-2c_0<0$.
They can be chosen uniformly equivalent to Euclidean norms by
integrating squared propagated length to infinity over the compact
family. They depend only on the fixed first-order rates.

Write $d_1=F+g+v+w$. For $d_1+q$ sufficiently small, upper right
derivatives satisfy, with uniform positive constants $a_0$ and K,
\[
\begin{aligned}
 D^+|S|&\le -a_0 d_1 |S|+K d_1(|T_1|+|T_2|)+Kq|T_1|,\\
 D^+|T_1|&\le-c_0|T_1|+K d_1(|S|+|T_2|),\\
 D^+|T_2|&\le-c_0|T_2|+K(d_1+q)(|S|+|T_1|).
\end{aligned}
\]
Indeed the S coefficient is exactly
$-F\pi_t-\ell(g+v)-\beta w$ by the trace on $Z=0$.
The q term in its equation uses only $X\wedge a$.
In the $T_1$ equation the q term likewise uses only $X\wedge a$,
hence only $T_1$ itself. All remaining perturbation entries are
bounded by linearity of the additive compound. Dilution adds
$-2m$ on every diagonal and can be restored throughout.

Choose a small fixed $\eta>0$ with $\eta K<a_0/4$.
For $L=|S|+\eta|T_1|$ shrink the neighbourhood so that
\[
 D^+L\le -a_0d_1|S|/2-\eta c_0|T_1|/2+2K d_1|T_2|.
\]
Now take the norm $\max(L,M|T_2|)$ for a sufficiently large
fixed M. When L is active the last term is absorbed by the negative
terms, using $d_1\le1$. When the second entry is active shrink the
neighbourhood again so its derivative is at most $-c_0M|T_2|/2$.
Thus the norm decays at rate at least a constant times F throughout
this neighbourhood, including ties.

## Joining the estimates

Use this same norm everywhere, uniformly equivalent to the original
area norm. Choose d positive so small that $D_0\le 2d$ is inside
the local estimate for late members, since $F,q=o(1)$. Choose T by
the outer estimate for $D_0\ge d$ to give contraction by at least
a factor two in this norm. If $D_0<d$ initially it remains below
$2d$ over T by the translated-limit result, giving contraction by
$\exp(-cFT)$ for some uniform $c>0$. Iteration proves uniform
exponential area decay for each sufficiently late system on its
support. This contradicts [36](36_transverse.md), since wedging a
transverse variation with the velocity there costs only bounded
factors for each fixed system. This completes the proof.


The [symbolic check](computations/verify_autophosphorylation.py)
verifies the slow trace, the fast diagonal blocks and the dependence
on q. The compactness and norm arguments are analytical.

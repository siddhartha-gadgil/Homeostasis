# Global convergence from abundance, phosphorylation and two kinetic comparisons

Use [04](04_execution_trace.md), E,R for sensor and regulator totals,
I for transfer dissociation, b,k for transfer and removal association.
Put $K=N+O$, $\alpha=CF/(B(D+F))$ and $\beta=O/K$.

**Theorem.** Suppose there is a positive equilibrium (automatic for
positive dilution). With stars for its concentrations suppose
\[
 R\ge30E,\qquad \tfrac15\le x=(y_*+h_*)/R\le\tfrac3{10},
 \qquad \alpha\le\tfrac12,\qquad K\ge50m.
\]
Every nonnegative start tends to that equilibrium, with just the
stationary boundary exception on the closed class at zero dilution.
No bound on either association rate or on transfer complex turnover
is required. The output test uses total phosphorylated regulator.
It can be checked from the unique positive steady state.

The first two inequalities are motivated by separate experiments
of [Cai and Inouye](https://pubmed.ncbi.nlm.nih.gov/11973328/) and
[Barbieri et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC3646996/).
The third compares productive ATP capture to ADP binding at free
sensor. The last compares the entire removal complex exit rate to
dilution. We have no joint calibration. Compare
[Saloff-Coste and Zúñiga](https://arxiv.org/abs/1004.2296)
on time inhomogeneous Markov chains. We derive the estimates directly.

## The measured pools

As in 04 and 36 it suffices to exclude a compact invariant interior
set on the prescribed totals disjoint from the equilibrium. Take an
invariant probability on it. Write $\Delta$ for equilibrium deviations,
norms for root mean square and $s=\partial+m$.
Let $\xi=(z,a,h,t,p,c)$ be the sensor vector and G the column
generator of its reactions without growth, holding free y,r at
equilibrium. Its edges are
\[
 z\overset B\to a,\ a\overset A\to z,\quad
 a\overset{ky_*}\to h,\ h\overset K\to a,\quad
 z\overset C\to t,\ t\overset D\to z,\ t\overset F\to p,\quad
 p\overset g\to c,\ c\overset I\to p,\ c\overset J\to z,\quad
 g=br_* .
\]
Thus $(m-G)\xi_*=mE e_z$. Choose a row l and scalar
$\lambda$ satisfying
\[
 lG=J e_c^\top-O e_h^\top-\lambda{\bf1}^\top,\qquad l_z=0.
\]
Explicitly
\[
 l_h=l_a+\beta+\lambda/K,\quad
 l_a=(\lambda+ky_*(\beta+\lambda/K))/A,\quad
 l_c=-1+\lambda(1+I/g)/J,\quad l_p=l_c+\lambda/g,\quad
 l_t=(\lambda+F l_p)/(D+F),\quad B l_a+C l_t=-\lambda .
\]
The final equation is strictly increasing in $\lambda$ after moving
all terms left. At zero its left side is nonpositive since
$ky_*\beta\le A\alpha$. Indeed [06](06_logarithm.md) gives
$k\beta a_*(S-y_*)=m(E+y_*-L_*)$ for closed set point S
and the L of that note, with $L_*\le(1+\alpha)E<E+y_*$.
Consequently $\lambda\ge0$, $-1\le l_c\le l_p\le0$,
$-1\le l_t\le0$, and $0\le l_a\le\alpha$ by the last equation.

Now put $L=l\xi-h,\ M=L+c+h,\ W=y-L=R-r-M$.
With $q=k(\beta+\lambda/K)$ the exact balance reads
\[
 sW=\lambda E-qa\Delta y+(\lambda p/r_*)\Delta r .
\]
Thus $\lambda E=m W_*\le m(y_*+E)$. The coefficient ranges
of L and M lie respectively in
$[-1,\alpha+\lambda/K]$ and $[-1,1+\alpha+\lambda/K]$.
Use dimensionless bounds
\[
 e=1/30,\quad \rho=x+e,\quad B_0=3e/2+\rho/50,\quad
 B_1=B_0+e,\qquad A_0=B_0+\rho e.
\]
The oscillations of L and M over the sensor simplex are at
most $RB_0,RB_1$ respectively.

On the compact set,
\[
                  |\Delta y|\le RA_0,\qquad |\Delta r|\le RB_1 .       \tag{1}
\]
Indeed for $d(t)=\lambda p(t)/r_*$ we have
\[
 (\partial+m+qa+d)\Delta W=-qa\Delta L-d\Delta M,\qquad
 d\le \rho(m+d).
\]
The latter follows from $d\le m(y_*+E)/r_*$ and
$r_*+y_*+E\ge R$. At extrema of $\Delta W$ it is a convex
combination of $0,-\Delta L,-\Delta M$ with last weight
at most $\rho$. Adding $\Delta L$ at any time gives the first
bound by $|\Delta(M-L)|\le E$. Adding $\Delta M$ gives the
second since $|\Delta M(t)-\Delta L(u)|\le RB_0+E$ for any t,u.
This includes $m=\lambda=0$ since a is strictly positive.

## Two sensor inputs

Put $Z_i=\Delta\xi_i/\xi_{i*}$ and $T=\max_i\|Z_i\|$.
Measure the two inputs in concentration units,
\[
 U=(1+Z_a)\Delta y,\qquad V=-(1+Z_p)\Delta r .
\]
With $\eta_a=Z_a\Delta y,\ \eta_p=-Z_p\Delta r$ we have
$U=\Delta W+\Delta L+\eta_a,\ V=\Delta W+\Delta M+\eta_p$,
$s\Delta W=-uU-vV$ for $u=qa_*,\ v=\lambda p_*/r_*$.
Therefore
\[
 (s+u+v)U=s\Delta L+(s+v)\eta_a-v(\Delta(M-L)+\eta_p),
\quad
 (s+u+v)V=s\Delta M+(s+u)\eta_p+u(\Delta(M-L)-\eta_a).
\]
Each ratio of operators on the right to $s+u+v$ has gain at
most one in root mean square, and the v term has gain at most
$\rho$ by (1)'s proof. These frequency estimates use the spectral
theorem for time translation on the invariant probability space,
with derivative represented by $i\omega$. Equivalently apply
Plancherel to long smooth time cutoffs, integrating over initial
states and letting the cutoff length tend to infinity.
Since the sensor deviations sum to zero we may center the
coefficients of each linear form at their midrange, giving
$\|\Delta L\|\le RB_0 T/2,\ \|\Delta M\|\le RB_1 T/2$ and
$\|\Delta(M-L)\|\le ReT/2$. Consequently
\[
 \|U\|\le RT(B_0/2+A_0+\rho(e/2+B_1)),\qquad
 \|V\|\le RT(3B_1/2+e/2+A_0).                              \tag{2}
\]

## A uniform frequency bound for the sensor

Write $s=m+i\omega$ in frequency formulas and $Q=(s-G)^{-1}$.
We claim for j=h,p and every i
\[
 |(\delta_{ij}-s Q_{ij})\xi_{j*}/\xi_{i*}|\le 1.011.           \tag{3}
\]
At zero frequency and zero growth interpret by continuity.
For off-diagonal entries it suffices to bound $|sQ_{jj}|$.
Indeed $D_*^{-1}(G-m)D_*$ for $D_*=\mathrm{diag}(\xi_*)$
has nonnegative off-diagonal entries and nonpositive row sums
by the equilibrium equation. Its resolvent column j at $i\omega$
has maximum modulus at j by the maximum principle (propagate a
tie along the irreducible graph). Thus it remains to bound
$|sQ_{jj}|$ and $|1-sQ_{jj}|$.

Here use the original chain G, and $\Phi_{ij}$ for the Laplace
transform at s of the time to hit j from i. Take $\omega\ge0$ by
conjugation and $s\ne0$. Let the cone be the arguments from
$-\arctan(1/7)$ to $\pi/2$, including zero. If three complex
numbers are in the lower half disk of diameter $[0,1]$, one minus their
product lies in this cone. Indeed their arguments in the lower
half disk are $-\theta_i$, with moduli at most $\cos\theta_i$.
For the application all three are in this lower half disk.
If the sum of angles exceeds $\pi$, the product modulus is at
most $\cos^3(\pi/3)=1/8$ by concavity of log cosine. Otherwise
the product has nonpositive imaginary part. Here and below
the disk assertion is used only for the lower half disk.

In particular $1-\Phi_{cp}$ and $1-\Phi_{tz}$ belong to the cone:
\[
 \Phi_{cp}=\frac I{I+J}\frac{I+J}{s+I+J}
 +\frac J{I+J}\frac{I+J}{s+I+J}\Phi_{zt}\Phi_{tp},
\quad
 \Phi_{tz}=\frac D{D+F}\frac{D+F}{s+D+F}
 +\frac F{D+F}\frac{D+F}{s+D+F}\Phi_{pc}\Phi_{cz}.
\]
These follow by conditioning on the first jump and passing through
the indicated intermediate states. The four individual passage
transforms on the right are in the lower half disk. Before hitting
their target the accessible chains are respectively on
$\{z,a,h\},\{t,z,a,h\},\{p\},\{c,p\}$, each a reversible tree
killed only from the starting vertex. Each transform is therefore
a convex mixture of $d/(s+d)$ for positive d. Indeed it is
the killing rate times the starting diagonal resolvent, which
has a positive spectral expansion by diagonal symmetrization,
normalized by the hitting probability one at zero.

The same cone contains $1-\Phi_{ah}$. In fact
\[
 1-\Phi_{za}=\frac{s+C(1-\Phi_{tz})}{B+s+C(1-\Phi_{tz})},
 \qquad
 1-\Phi_{ah}=\frac{s+A(1-\Phi_{za})}{ky_*+s+A(1-\Phi_{za})}.
\]
Both follow by first jumps, and $z/(b+z)$ for $b>0$ moves
the argument toward zero. Finally
\[
 Q_{pp}=1/(s+g(1-\Phi_{cp})),\qquad
 Q_{hh}=1/(s+K(1-\Phi_{ah})).
\]
The angle between s and the other summand is at most
$\pi/2+\arctan(1/7)$. Hence either summand divided by their
sum has modulus at most $\sqrt{50}/7<1.011$, by projecting
perpendicularly to the smaller summand when the angle is obtuse.
This proves (3).

## Closing both reactions

The exact deviation equation is
\[
 (s-G)\Delta\xi
 =-G e_h h_*(1+m/K)U/y_* -G e_p p_* V/r_* .
\]
Indeed $ka_* y_*=(K+m)h_*$ and $g=br_*$. On the zero-sum
subspace the resolvent has no pole even at zero. By (3) and
the same frequency argument as in (2),
\[
 T\le1.011((1+m/K)\|U\|/y_*+\|V\|/r_*).
\]
Since $y_*/R\ge x-e,\ r_*/R\ge1-\rho$, (2) gives $T\le H(x)T$,
where
\[
 H(x)=1.011\left(
 \frac{1.02(B_0/2+A_0+\rho(e/2+B_1))}{x-e}
 +\frac{3B_1/2+e/2+A_0}{1-\rho}\right).
\]
This function is convex. The first numerator is quadratic with
positive value at e, the second affine with positive value at
$1-e$, so division leaves affine terms and positive multiples
of reciprocal affine functions. Both endpoint values ($2831826839/2875000000$ and $6735619/8000000$) are below
0.99. Thus $T=0$, and (2) forces both inputs to vanish. This
puts the invariant probability at equilibrium, a contradiction.

## Lean progress on the sensor bound

EnvZSensorDisk proves the geometric part of (3) algebraically. For
lower disk factors x,y,z and w=xy, twice the squared norm of w is at
most |w|+Re w by the disk bounds and Re(x conjugate y)≤|w|.
If Im(wz)>0 then Re w<0 and |w| |z|≤−Re w by squaring the imaginary
part inequality and using |z|²≤Re z. Hence 2|w|≤1−|z| and |wz|≤1/8.
Sensor.triple_sector follows, and Sensor.sector_squares proves the
squared factor 50/49 by completing squares. Sensor.passage and
Sensor.Sector.extend verify the two scalar recursion steps. Next
instantiate the return formulas for the six-state chain, prove the
column bound and use the finite-window endpoint method for the
measured-pool estimates. The full theorem of this note remains informal.

## Lean verification of the two sensor columns

EnvZReturn eliminates the two branches algebraically. A return from
a reversible edge with exit rate b, excursion rate c and return x
is b/(b+s+c(1−x)). If x belongs to the lower disk so does the new
return. For the directed branch, the defect is a convex combination
of the one-factor and three-factor defects. Further elimination
preserves the sector. Multiplying the six balance equations by the
resulting coefficients proves phospho_load and removal_load directly.

EnvZColumn proves the maximum principle in the equilibrium weights by
propagating strict deficits. EnvZSensorGain proves sensor_gain, for
the two simultaneous input amplitudes a=(1+m/K)U/y* and b=V/r*.
At nonzero s, injectivity of the balance operator follows by applying
the single-column bound to zero input. At s=0, subtract the multiple
of the weight vector matching the removal coordinate. The maximum
principle then forces the remainder to vanish. Conservation fixes
the multiple, and projection gives the bound separately for each
input. This checks (3) in its driven form, with the zero mode included.

EnvZSensorInputs verifies frozen_weights and physical_rows for every
positive equilibrium and every state on its sensor class. The two
nonlinear flux differences are exact. Next convert these algebraic
results to integrated estimates and control the two substrate signals.

## Integrated gain on arbitrary finite windows

Sensor.physical_gain in EnvZSensorWindow now gives, for every c>1.011,
every positive equilibrium and m≥0, a finite constant for each sensor
coordinate such that its unnormalized L² deviation norm is bounded by
c times its equilibrium concentration times the sum of the two input
norms, plus that constant. The constant works on every interval for
every path solving the equations in a fixed compact observation space
on the equilibrium totals. There is no abundance hypothesis here.

Sensor.robust_gain charges additive errors in the six equations by
compactifying the frequency. Joint normalization of both inputs and
all six deviations gives strict slack on the zero-error locus, including
infinite frequency where the six deviations vanish. The mass constraint
is exact. Sensor.gram_gain applies this to the compressed derivative.
Cauchy-Schwarz against the output magnitudes sums the modes without
a factor of sqrt(2) on the two inputs. Sensor.window_gain attaches
the endpoint values to the signals and corrects the derivatives by
the half traces. The errors live only in the two endpoint coordinates
and are uniformly bounded by compactness.

This removes the need for an invariant measure for the sensor estimate.
The strict numerical margin in 175 and 176 permits a gain slightly above
1.011. The feedback and eventual pool estimates still need verification.

## Free-pool displacement at every cluster point

EnvZPotential solves the sensor Poisson equations explicitly and proves
the exact compensated balance. A direct sign proof uses
Oh + m(h+y) ≤ Ft ≤ α Bz = α Aa + α m(a+h) at equilibrium.
When y≥αE this implies (O+m)h≤αAa. Since k a y=(K+m)h
and O≤K, it gives the required k y β≤α A.

EnvZPoolRange proves the extremum inequalities with the transfer
share ρ. EnvZPoolBarrier treats zero dilution by the same W. There
λ=0 and W'=−kβ a(y−y*), so W is nonincreasing above y*+E.
Any state with y<R or p<E starts strictly below R+E. A cluster
state with a=0 would force z=h=t=c=r=0 by nonnegative complete
trajectories, hence p=E,y=R and W=R+E, a contradiction.

EnvZPoolCluster proves Sensor.measured_pools for every cluster point
of a single nonnegative trajectory on prescribed totals with positive
reference equilibrium and the closed exception just stated. For
R≥30E, f=(y*+h*)/R in [1/5,3/10] and α≤6/5 it gives (1) with
B₀=(1+α)/30+ρδ, ρ=f+1/30 and δ=m/K as in note 176. No bound
on δ is needed for this step. Next extend the bounds with arbitrarily
small slack to the tail and close the gain argument.

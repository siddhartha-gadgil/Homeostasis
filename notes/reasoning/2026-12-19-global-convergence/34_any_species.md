# Convergence of a single species suffices, for every species

Use physical amounts and [physical rates](04_execution_trace.md), with
positive totals, all rates positive and $m\ge0$ as in [the problem](01_problem_formalization.md).
For any of the eight species, existence of its limit implies convergence
of the full trajectory. In particular on a nonstationary periodic orbit
every species would oscillate. This extends the qualitative conclusion of
[the uniform variance bound](31_output.md) from free OmpR-P to all
the hidden states. A [compactness argument](35_gap.md) gives the quantitative extension.

Indeed on the compact omega set the chosen species is constant. By the
[boundary analysis](04_execution_trace.md) we need only treat interior
sets on the prescribed totals. It suffices to find an equilibrium there
by [local attraction](../2026-12-19-growth-stability/05_final_manuscript.md).
Take an invariant probability measure by time averaging. Write brackets
for expectation, $\delta$ for centering and $s=m+\partial_t$. Work on
the support, where trajectories are complete. An identity in mean square
between continuous functions holds throughout the support. In particular
if all derivatives vanish, we are done. No ergodicity is required.

## Linear identities

Put $K_t=D+F$, $K_h=N+O$, $K_c=I+J$ and
$G=s+C-CD/(s+K_t)$. The balances imply
\[
\begin{aligned}
 B\delta z&=(s+A)\delta a+s\delta h,&
 (s+K_t)\delta t&=C\delta z,&
 (G+B)\delta z&=A\delta a+J\delta c,\\
 F\delta t&=s\delta p+(s+J)\delta c,&
 O\delta h&=s\delta r+(s+J)\delta c,\\
 (s+K_c)\delta c&=b\delta(pr),&
 (s+K_h)\delta h&=k\delta(ay).
\end{aligned}
\]
Use both totals freely. As in [the output proof](31_output.md), stable
filters and derivatives on these smooth signals admit frequency analysis
by the spectral theorem. At $s=m+\mathrm i\omega$, $\omega>0$, G has
strictly positive real and imaginary parts. If a polynomial in s annihilates
a signal, every bounded complete trajectory of that signal is a finite
trigonometric sum, by the elementary constant-coefficient ODE solution.
This also applies to rational equations after clearing denominators.

## Either free reactant of phosphotransfer is constant

If p is constant, express $\delta r=(s+K_c)\delta c/(bp)$.
If r is constant, express $\delta p=(s+K_c)\delta c/(br)$.
In either case the displayed balances now give t,h,z,a as linear filters
of c in that order (all signals centred). The remaining z equation is
a nonzero rational equation in s on $\delta c$. Indeed its left side
has order three for p constant and four for r constant, whereas the
right has order at most two and three respectively. Consequently on
each trajectory c has finite spectrum, and so do all the other signals
by the identities, boundedness and totals.

Suppose c has a highest positive frequency on some trajectory.
At this frequency denote amplitudes by species letters. Then
$a\ne0$. Otherwise $(G+B)z=Jc$, so $|Ft|<J|c|$,
impossible for p constant. For r constant we would have
$s(s+J)(G+B)=BOJ$ by $Bz=sh$ and $Oh=(s+J)c$.
The three factors have arguments in $(0,\pi/2]$ with sum strictly
between zero and $3\pi/2$, excluding this equality.
Also $y=-r-c-h\ne0$. For constant r, $h/c=(s+J)/O$.
For constant p, $r/c=(s+K_c)/(bp)$ and $h/c=(s r/c+s+J)/O$.
In each case $(r+h)/c$ has positive imaginary part.
Thus ay has a nonzero coefficient at twice the highest frequency.
The h equation prohibits this. So c is constant along the trajectory,
and boundedness and the same balances force all species constant.

## Constant ADP-bound EnvZ

If a is constant, $B\delta z=s\delta h$ and
$J\delta c=(G+B)s\delta h/B$. Put $L=ka$.
The h and $y+h$ equations give
\[
   J\delta c=\left(s(s+K_h)/L+s+O\right)\delta h .
\]
These two expressions differ as operators (evaluate at $s=0$).
Hence h, z, t and c have finite spectrum along every complete trajectory.
The p and r equations give finite sums too, since boundedness eliminates
secular terms at zero dilution. At the highest positive frequency of h,
c is nonzero and both p and r amplitudes are nonzero by the same two
contradictions just used for $a=0$ amplitude. Now pr has a doubled
frequency, impossible by the c equation. Constant h along the trajectory
again gives stationarity by boundedness and the balances.

## Constant dephosphorylation complex

If h is constant, $ay$ is constant, so $[\delta a\,\delta y]\le0$.
The balances give
\[
     \big((s+A)G+Bs\big)\delta a=Bs\delta y .
\]
The left multiplier has imaginary part at least $(A+B)\omega$ and
is positive at zero frequency. Its real part may be negative, but
\[
 \Re\big(\bar s((s+A)G+Bs)\big)
 =(|s|^2+Am)\Re G+A\omega\Im G+B|s|^2 .
\]
Hence the transfer from y to a has strictly positive real part at
every nonzero frequency and nonnegative real part at zero.
The covariance inequality forces $\dot y=0$, and
[the output estimate](31_output.md) or the balances give stationarity.


## Constant transfer complex

If c is constant then $s\delta r=O\delta h$.
Eliminating z gives
\[
  \delta a=-\frac1O\frac{s^2}{s+K(s)}\delta r,\qquad
  K(s)=\frac{AG(s)}{G(s)+B}.
\]
For $\omega>0$ write $K=u+\mathrm i v$. Then $u,v>0$ and
$m v\le\omega u$, since
$G/s=1+CF/(K_t s)+CD/(K_t(s+K_t))$
has nonpositive imaginary part and
$K=A(|G|^2+BG)/|G+B|^2$.
Consequently
\[
 |s+K|^2\Im\frac{s^2}{s+K}
 =\omega(m^2+\omega^2)+2m\omega u+(\omega^2-m^2)v>0.
\]
Thus $[a\dot r]\le0$ (strict for nonzero temporal variation in r).

On the other hand, put $d=\dot r$ and $\lambda=1+m/O$.
At fixed r, $h=h_0(r)+d/O$ by the r balance and hence
$y=y_0(r)-d/O$ with $y_0'=-\lambda$. Here $h_0,y_0$ are the affine
values at $d=0$, strictly positive on the entire range by taking the
minimum and maximum of r on the support, where d vanishes.
The y balance gives
\[
 k[a d]=[(Jc+Nh)d/y]-[(\log y)'d].
\]
The first term is nonnegative since $(Jc+Nh)/y$ is increasing in d
at fixed r and any function of r alone integrates to zero against d.
The second contribution is
\[
 [(\log y)d']=-O[(\log y)y']-O\lambda[(\log y)d]\ge0
\]
since the first average vanishes and $\log y$ decreases in d.
Thus $\dot r=0$, reducing to the constant reactant argument along
each trajectory.

## Constant free or ATP-bound EnvZ

These two cases are equivalent by the stable t equation.
Suppose z,t are constant and write $x=\delta c$, $g=J/A$.
There are centred smooth signals u,v satisfying
\[
 su=x,\quad sv=u,\quad
 \delta a=-gx,\quad \delta h=gx+Ju,\quad
 \delta p=-x-Ju,\quad \delta r=-x+(Og-J)u+OJv .
\]
Indeed define u from h and v from r by these formulas. The z,
$a+h$ and r balances and the enzyme total give the rest, also
at zero dilution. Put $d=\dot u=x-mu$.
Pair $\dot x=bpr-(K_c+m)c$ with d. We have
$[\dot x d]=m[d^2]$ and $[cd]=[d^2]$. Write
$p=p_0(u)-d$ and $r=r_0(u)+OJv-d$ with affine functions
$p_0(u)=[p]-(J+m)u$ and $r_0(u)=[r]+(Og-J-m)u$.
Then
\[
 (K_c+2m)[d^2]=b[pr d]
   =bOJ[p_0(u)v d]-b[(p_0(u)+r)d^2]\le0 .
\]
Indeed $p_0$ is positive throughout the range by the extrema of u
where d vanishes. Take an increasing primitive Q of $p_0$ there,
extended increasingly to the real line. Integration by parts yields
\[
 [p_0(u)v d]=-[Q(u)\dot v]
           =-[(Q(u)-Q(mv))\dot v]\le0
\]
since $u=mv+\dot v$. Hence $d=0$, so c is constant along each
trajectory and the preceding argument applies there (or use the
formulas above and boundedness of v).

The remaining case of constant y follows from
[the original variance estimate](31_output.md). This proves the claim.

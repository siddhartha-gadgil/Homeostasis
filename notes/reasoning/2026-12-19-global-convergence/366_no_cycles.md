# 366. A Green theorem criterion on compact sets and exclusion of slow-transfer cycles

[Chemical theorem](lean/NetSlowCoreAperiodic.lean). Fix A,B,C,D,F,N,O>0
in the notation of [361](361_slow_certificate.md) and 0<l≤M.
There is a δ>0 such that if l≤kE≤M and J<δ then every nonnegative
periodic solution is constant. All rates and totals are positive.
Allow every dilution m>0. For m=0 require R>Y and the prescribed
totals. In particular no comparison between J and bE is required,
and U can tend to zero independently. The threshold is uniform in
regulator dosage. The result excludes sustained periodic oscillation
of the entire state, even if a measured output alone would miss an
oscillation in a bound complex. It allows damped transients.

More generally every complete trajectory on an admissible compact
invariant core is constant or injective. A global stability proof
still needs to exclude nonconstant injective complete trajectories.

## A planar criterion without differentiating an extension

[Theorem](lean/NetSlowCoreJordan.lean). Let z=(v,c) and (f,g) be
continuous observables on a topological space. On a compact set S suppose

    c(y)=c(x), v(y)≥v(x)  implies  f(y)−f(x)≤A(v(y)−v(x)),
    v(y)=v(x), c(y)≥c(x)  implies  g(y)−g(x)≤B(c(y)−c(x)),

where A+B<0. There is no simple closed absolutely continuous curve
whose position and velocity at each time are z(x) and (f(x),g(x))
for some x in S. The checked statement uses the ordinary derivative
at every time, which suffices for the smooth trajectories here.

The significance of the hypothesis is that it only compares parallel
secants on the observed set. In particular the enclosed region can
lie outside this set.

### Approximation

Subtract Av from f. The result is nonincreasing on horizontal fibers.
[For each pair](lean/NetSlowCoreApprox.lean) an affine function on
the plane with nonpositive horizontal derivative interpolates both
values. Use the transverse coordinate if the heights differ, and
otherwise use the given slope condition.

To patch these functions, [smooth the maximum](lean/NetSlowCoreSoft.lean)
by (x+y+sqrt((x−y)²+e²))/2 for e>0. This is nondecreasing in both
arguments and lies between max(x,y) and max(x,y)+e. Hence it preserves
the directional order. For a prescribed continuous upper barrier on a
compact set, two functions strictly below it can be merged while
remaining strictly below it, using their positive uniform margin.
Any strict lower bounds on either patch persist. This proves the
[compact gluing lemma](lean/NetSlowCoreGlue.lean) by finite subcover.
Negating both function and direction gives the minimum version.

For fixed x merge the pair interpolants over y by smooth minima,
keeping the lower tolerance at x and achieving the upper tolerance
everywhere. Merge the results over x by smooth maxima with the upper
tolerance fixed. Restore Av. This gives a global C¹ function F within
ε of f on S with [horizontal derivative at most A](lean/NetSlowCoreDirection.lean).
Similarly obtain G with vertical derivative at most B.

### Flux

Tau Ceti's [Jordan flux identity](lean/NetSlowCoreGreen.lean)
(`TauCeti.Green.green_ac_flux_jordan`) and positivity of the area
of the inside give

    |∮ F dc − G dv| ≥ −(A+B) area(inside) > 0.

This bound is independent of ε. But the integrand on a trajectory is
(F−f)g−(G−g)f, so the absolute flux is at most
ε times duration times max_S(|f|+|g|), a contradiction.

## Returning to the chemical system

[365](365_corrected_output.md) gives A=J/4 and B=−J/2. The
[sign estimates](lean/NetSlowCoreSignFailure.lean) now apply to
every admissible compact invariant core under failure of global stability.
The corrected chart is injective there. The
[projected trajectory is C¹](lean/NetSlowCoreTurn.lean), so the
[planar criterion](lean/NetSlowCoreNoLoop.lean) excludes simple loops.

If a regular state repeats, its [first positive return](lean/NetSlowCoreReturn.lean)
exists by the nonzero derivative and compactness on a finite interval.
Uniqueness of the original ODE shifts an earlier repeated pair back to
the starting state, contradicting first return. A stationary state
forces a constant orbit. In the globally stable case uniform attraction
on compact sets already [collapses every admissible core](lean/NetSlowCoreRepeat.lean)
by starting complete paths sufficiently far in the past.

Finally, the range of a [periodic solution](lean/NetSlowCoreCycle.lean)
is a compact invariant core. At positive growth the two
[total balances](lean/NetSlowCoreCycleTotal.lean) force the prescribed
totals by taking extrema. At zero growth any encounter with the
absorbing corner makes the trajectory constant by uniqueness. This
proves the chemical theorem including periodic paths with multiple
traversals.

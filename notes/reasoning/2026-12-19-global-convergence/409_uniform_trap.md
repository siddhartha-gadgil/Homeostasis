# Uniform output trapping on the entire core

[trap_uniform](lean/NetSlowCoreAxisTrapUniform.lean) fixes the
exchange window P of [396](396_uniform_slow.md). For every δ>0 there
is ε>0 such that if KE<ε(N+O) and global stability fails, every
point of every admissible compact invariant core satisfies

    |y−Y| ≤ δY.

The test includes positive growth and the closed problem with R>Y,
excluding cores meeting the absorbing corner in the latter case.
[408](408_relative_growth.md) already localized equilibrium. The
extension to all recurrent states controls the feedback term between
two moving states. This is conditional on failure and supplies no
bound on initial transients.

## A transfer estimate using the available acceptor

Take δ≤1 and B=δY. By 396 assume the effective speed is at least
s>0. By 408 we can assume R≥Y−B/4 and m/(KβE) arbitrarily small.
These conditions hold automatically in the closed case.

Maximize the critical reading plus a multiple of the passage time
functional from [188](188_copy_projection.md). If y<Y−B somewhere,
the [tilted maximum](lean/NetSlowCoreAxisTrap.lean) has free acceptor
at least R−Y+B/2. Retaining R in this bound is crucial since a large
regulator pool can compensate for very slow association. Put

    L=b(R−Y+B/2).

For E≤Y, R+E≤(1+8/δ)(R−Y+B/2). The passage weights then obey

    w.p−w.a = 1/J+(I+J)/(LJ) ≤ (2+8/δ)/s.

This [estimate](lean/NetSlowCoreAxisPassageTime.lean) bounds the
passage weights, their sum M and the source coefficient N₀ by
[constants depending only on P,s,δ](lean/NetSlowCoreAxisPassageBound.lean).

Choose a positive d≤1 so that dN₀≤δ/2 and tilt by d KβY.
The tilt is at most P⁵. By [the dosage bound](lean/NetSlowCoreAxisPassageDose.lean)
the error in locating the maximum is at most B/2. If
m<(d/3)KβE, dilution cannot offset the [strict decrease](lean/NetSlowCoreAxisPassageRange.lean)
at the maximum. The opposite output bound follows from the
minimum of the critical reading.

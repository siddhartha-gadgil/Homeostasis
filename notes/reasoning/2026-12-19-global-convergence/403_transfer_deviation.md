# Transfer flux deviations at arbitrary growth

[pulse_flux](lean/NetSlowCoreAxisPulseFlux.lean) compares the net binding
flux L=bpr−Ic with two scalar inputs on a compact invariant core.
For deviations from a positive equilibrium and sup norms,

    (J+m)‖Δc‖ ≤ ‖ΔL‖ ≤ max(‖FΔt−mΔp‖, ‖OΔh−mΔr‖).

At an absolute peak of Δc the first inequality follows from c'=0.
At a [signed extremum of L](lean/NetSlowCoreAxisPulseRows.lean),
orient by the sign of ΔL. If the second inequality fails, both
oriented p' and r' are strictly negative since

    p'=FΔt−mΔp−ΔL,    r'=OΔh−mΔr−ΔL.

The oriented c' is nonnegative. Also p>0 since p=0 on an entire
nonnegative trajectory forces p'=0. Thus L'=brp'+bpr'−Ic' cannot vanish.

Take M bounding the absolute deviations in Z=a+z+t+h and u=y+h.
The [pool estimates](lean/NetSlowCoreAxisPulsePools.lean) give
‖Δc‖≤M, ‖Δp‖,‖Δr‖≤2M, ‖Δt‖≤qM and ‖Δh‖≤(1+q)M, where
q=2C/(D+F+m). Consequently [pulse_rate](lean/NetSlowCoreAxisPulseRate.lean)
bounds the two flux deviations by [(F+O)(1+q)+2m]M, and the
velocities of p,r,c by twice that. The bounds apply even as all
three transfer rates diverge. The estimate controls delivery JΔc.
It does not impose a bound on the derivative of that flux.

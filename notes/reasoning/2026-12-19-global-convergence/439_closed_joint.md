# Joint excursions at zero growth

[core_joint](lean/NetSlowCoreBoundaryCore.lean) extends the invariant
set step of [304](304_joint.md) to nonnegative growth. Take a nonempty
compact invariant set on the prescribed totals, excluding the positive
equilibrium and, at zero growth, with positive critical stock throughout.
For either sign there is a state where **both** the amount h of removal
complex and the formation flux kay differ strictly from their equilibrium
values in that direction.

In the [maximum argument](lean/NetSlowCoreBoundaryPeak.lean) dilution
need no longer provide strict decay. If a positive common maximum is
attained, D cannot reach it because of the loss from the equilibrium
amount of phosphorylated EnvZ times the association rate. This rules
out contact successively for V and Z and then for T and W. Thus a
one-sided h still orders all five readings. At zero growth the balance
in [304](304_joint.md) has K equal to zero. At an extremum the
remaining term forces the free output to equal its equilibrium value
since ADP-bound EnvZ is positive. The signed deviation of V is now
nonnegative by the sign of h, so it vanishes and
[contact](lean/NetSlowCoreBoundaryOrder.lean) gives equilibrium.
Finally on either extremum of h its formation flux is proportional to
h, giving the [joint sign](lean/NetSlowCoreBoundaryJoint.lean).

This is a necessary condition on any recurrent obstruction. Uniform
late observation windows over families of parameters and the separate
free-output conclusion in [169](169_crossings.md) are further steps.

# Stability throughout a titration is an open property

Fix the eleven positive kinetics, growth and OmpR supply. Suppose that
every positive EnvZ supply gives global stability. [AreaSeries.open_series](lean/AreaSeries.lean)
proves that one neighbourhood in these thirteen parameters preserves
this conclusion simultaneously for every positive EnvZ supply. There
is no equality hypothesis in this statement.

Write $t=E/(1+E)$. In the open interval, joint openness from
[278](278_open.md) gives a neighbourhood of each point on the dose
curve. At zero the strict low-dose test
$\mathrm{slope}(k)t<m(1-t)$ holds by positive growth. Use
Critical.Copy.Center.linear_global. At one multiply the two
[high-dose tests](280_gain.md) by $1-t$, equivalently replacing
$(E,R)$ by $(t,R(1-t))$ in those homogeneous inequalities. Their
left sides vanish and their right sides are strictly positive.
Continuity therefore supplies open neighbourhoods at both ends.
The tube lemma on the compact interval gives one neighbourhood
of the kinetic vector, growth and OmpR supply working for the full
dose range. Neither endpoint needs an equilibrium.

A second tube argument gives a common radius over a compact set of
such experiments (series_radius). In particular [279](279_center.md)
gives center_series at the seven equal rates. This removes all bounds
on the titrated EnvZ amount from the compact perturbation theorem.
The width and relaxation time are not estimated. The result does
not control the approach to zero growth.

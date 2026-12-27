# Removing the growth ceiling and regulator floor

[AreaSpan.uniform_span](lean/AreaSpan.lean) fixes a compact family of
positive reference kinetics satisfying the seven equalities of [279](279_center.md),
a growth floor $a>0$ and regulator ceiling $B>0$. One positive radius
permits independent kinetic perturbations for **all** $m\ge a$,
$0<R\le B$ and $E>0$ at once.

Indeed [280](280_gain.md) gives stability at any kinetics when
$(A+J)\max(b,l)R<m^2$ by $r_*+y_*\le R$.
Use the compact rectangle $0\le t\le 1/a$, $0\le R\le B$ with
$t=1/m$. On the two added edges the open test
$(A+J)\max(b,l)Rt^2<1$ holds. Everywhere else use full-dose
openness from [281](281_series.md). The tube lemma gives a common
neighbourhood of the reference family, which contains a thickening
by compactness. The high growth and low regulator edges require
no limiting equilibrium.

This is uniform stability coverage for a collection of constant
experiments. The radius can depend on the chosen reference family,
$a$ and $B$. It implies neither a uniform relaxation time nor
convergence under time-varying growth.

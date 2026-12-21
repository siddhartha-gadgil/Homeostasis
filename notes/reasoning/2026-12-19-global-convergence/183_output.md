# 183. Reciprocal decay in the free output

[Lean source](../../../LeanTheory/Design/EnvZOutputTail.lean), Critical.output_tail.

The lower bound from 182 transfers to free OmpR-P through a finite time
observation inequality. At time s in [t−1,t], use u=t−s. Add three terms
to the deficit R−y(s), proportional to u a, u² z and u³ T. Their successive
derivatives in time cancel the production terms from the next pool.
The integrating factor in observe absorbs losses at a constant bounded
rate M. At t−1 the resulting probe bounds q W from below for some q>0.
At t it is exactly the deficit. Thus

    q W(t−1) ≤ exp(M) (R−y(t)).

At the threshold this rules out exponential decay of the measured model
output even if all initial regulator is phosphorylated and only the enzyme
distribution is perturbed. This is an idealized undiluted model statement.

Critical.assay_tail transfers the bound to total phosphorylated regulator
using the exact flux into r+c. Multiplication by an integrating factor
and the mean value theorem over a unit time interval suffice.

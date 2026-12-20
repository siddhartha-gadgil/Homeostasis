# Secant feedback and the danger of arbitrary switching

At zero growth use [flux time and ratios](15_four_stage.md). Write
capital letters now for deviations of ratios from one. The association
deviations are exactly
\[
 U=P+(1+P)R,\qquad V=A+(1+A)Y .
\]
Use amount deviations $rR,yY$ for the free ligands. The resulting
linear system has two variable coefficients $(1+P)/r,(1+A)/y$.
For every positive fixed choice the generator on the class is Hurwitz.
Indeed it is the linearized closed model with equilibrium capacities
r,y replaced by the reciprocals of those choices, with all other
capacities and fluxes unchanged. Apply the [frequency proof](22_frequency.md).
This is a family of realizable linearizations, unlike a general vertex
of a Jacobian enclosure.

Even with the first gain fixed at one this family need not be stable
under switching. Set
$(a,z,t,p,c,h,q,d,i,n)=(.01,1,100,.01,10,10,.01,10,100,.01)$.
For second gain v use coordinates $A,Z,T,rR,C,H$. The totals determine
$pP=-aA-zZ-tT-cC-hH$ and $yY=-rR-cC-hH$. Denote the resulting
matrix by $M(v)$. The [ball arithmetic check](computations/verify_switch.py)
gives
\[
 \operatorname{tr}\big(\exp(1000 M(.001))\exp(3 M(1000))\big)<-39 .
\]
Thus the spectral radius exceeds $39/6$. Repetition gives growth.
The same strict inequality persists for smooth positive approximations
to this switching law by continuous dependence in the integral norm.
For background on this distinction see
[Liberzon and Morse](https://liberzon.csl.illinois.edu/research/survey.pdf).

These are external schedules. In the actual system a first gain fixed
at one would force constant P. For a compact interior invariant measure
that condition actually forces equilibrium, as shown in [the single-species theorem](34_any_species.md).

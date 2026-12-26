# Dilution discounts the competition cost

Use [263](263_competition.md) hypotheses except for the competition ceiling.
Write G=z+t+p+c, U=p+c, P=y+h, and T=Ft for equilibrium throughput.
Define

    s = [m(U+P)/T] [G/E].

Global asymptotic stability with attraction uniform on compact sets follows if

    4 + (1−s)(n−4) ≤ R/(5E).

Indeed T=wG and swE=m(U+P) in 254. Thus this is the same s as in
the balance. The two corrections in 263 have weights s and 1−s.
Keeping these weights through the peak comparison gives exactly the
same proof with c=5s+(1−s)(1+n). The test implies 5cE≤5E+R.
It includes the old criterion since 4≤R/(5E).

The discount is largest when dilution consumes most of the phosphate
supply and little EnvZ is in the ADP stock. For E=m=1, R=35 take
(a,z,t,p,r,c,y,h)=(.035,.213,.25,.25,25.3,.25,9.448,.002).
Here T=10.5, G=.963, m(U+P)=9.95 and n=35. Both branch rates
exceed the previous release comparisons and 25Oh>Jc. This example
is a model construction. The result still needs an occupancy test
and does not cover arbitrary competition at fixed s<1.

See BalanceRow.weighted_correction, BalanceRow.weighted_peak,
weighted_competition and weighted_example in
[EnvZDrivenFastCompetition.lean](../../../LeanTheory/Design/EnvZDrivenFastCompetition.lean).

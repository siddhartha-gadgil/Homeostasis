# All competition ratios at one percent removal occupancy

Under the assumptions of [269](269_band.md) on positivity,
abundance and output, the condition 400h≤a can be replaced by

    100h≤a,    or sufficiently 30kR≤Q=N+O+m.

The conclusion is again global asymptotic stability including
uniform attraction on compact sets. The ratio compares the EnvZ
removal complex to uncomplexed ADP-bound EnvZ, not total sensor.
No experimental calibration of this comparison is asserted.

## Proof

Keep 269's reductions and notation. For B=(V+C₀)/r>0 put D₀=EB.
As before X≤D₀, Y≤2D₀, T,C₀≤3D₀ and B≤1.2. The removal
gain from 267 now yields two bounds

    H≤0.043(1+0.76)D₀≤0.08D₀,
    nH≤0.064naB+0.5D₀.

For the second, use 266's n(X−H)≤0.585naB+11.5D₀ and
naV/R≤0.76naB. The residual correction is at most 2.83D₀.
Hence at its absolute peak u with sign ε, εΔW≥(r−5.83E)B,
εΔP≥(r−8.66E)B and εΔy≥1.4yB.

Retain θ in the corrections at the signed balance peak and in Z.
By the ATP and donor quarter estimates,

    (1−θ)Y+θjC₀+lT ≤ (2.75−2θ)D₀,
    K=θ(Y+jC₀)+(γ−l)T ≤ (3+2.75θ)D₀.

Using r≥23.16E+0.16δE in the comparison of 269 gives

    ε[Z(z)−Z(u)] ≥ (11.5+2θ)D₀ ≥ 2K+2D₀.

Thus with d=−εΔ(a+h)(u), nd+2D₀≤|ΔZ(z)|−K. Apply the
signed estimate of 266 as in 269 with J₀=w+n(A+m):

    J₀E(nd+2D₀) ≤ n[EnAH+0.55w·1.44G·D₀].

Since EnA≤1.02J₀G and wE≤J₀(a+h), the extra 2D₀ covers the
0.5D₀ in nH twice, first here and then when bounding d+H.
In particular E(nd+0.5D₀)≤0.9naGB. With c=0.9a/E this gives
d≤cGB and d+H≤(1.02−c)aB.

For ε=1 and B≤0.1, the latter bound gives a(u)≥0.73a.
For larger B, the gap gives n(a+h)(u)≥0.83na+0.5D₀ since
11.5D₀≥E+0.5D₀. Subtract nh(u)≤nh+0.064naB+0.5D₀ to
get the same lower bound. The product and dilution contradiction
of 269 now applies. B=0 gives recovery as before.

At E=m=1, R=35 the constructed example has
(a,z,t,p,r,c,y,h)=(.5,.096,.1,.1,25.35,.2,9.446,.004).
The ratio h/a=.008 exceeds the earlier ceiling. Here n=20,
A=1, Ft=20.08, Oh=10.33, and the new kinetic test holds.

See [reserve_gap, reserve_stock and reserve_output](../../../LeanTheory/Design/EnvZDrivenCoincident.lean)
and [one_percent_global, one_percent_test and one_percent_example](../../../LeanTheory/Design/EnvZDrivenBandGlobal.lean).

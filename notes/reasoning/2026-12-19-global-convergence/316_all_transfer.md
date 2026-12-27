# Every positive transfer association rate at fixed background

**Theorem.** In the family of 315 with all other rates and both totals
fixed, global asymptotic stability with compact-uniform attraction holds
for every b > 0. See NetAllTransfer.Fixed.all_transfer in Crossing.Net.
The cutoff b ≥ 10 remains sufficient for the concentration conclusions
of 315. The split at 3/5 is purely a proof choice. The compact-uniform
conclusion is at each fixed b. No uniformity of relaxation as b varies
is asserted.

## Large and intermediate association

For b ≥ 3/5 the same balances as 315 give p ≤ 132c/204, 99 ≤ y+h ≤ 140
and y ≥ 94 at equilibrium. Use 300 ≤ λ ≤ 700 and 80 ≤ ν ≤ 900
(NetMid.moderate). Use the donor test with B=160 as before, weights
(180000,440,460), and freeze the explicit b in the donor damping at
3/5. All eight corners pass the five pivots (NetFixedBox.check).
This proof supersedes the stability argument in 315.

## Small association

For 0 < b ≤ 3/5 use the complex deviation C in place of the donor
deviation. Let P be the pooled OmpR-P deviation as in 311. Use half of

    P²+200 C²+16 H²+18000 X²+90 Y²+75 U².

On stationary support 0 ≤ g=br ≤ 300 and 0 ≤ y ≤ 160. The equilibrium
balances give 0 ≤ bp* ≤ 132c*/340 and 1.1a* ≤ 0.21 E. Therefore the
two uncancelled terms in the derivative satisfy

    (130−200bp*)PC+(32a*−10)PH
    ≤ (13/16)P²+8450 C²+80 H²

by the bounds 130 and 10 on the absolute coefficients. Dropping
the additional losses 200bp*C² and 32a*H², the negative derivative is
at least (3/16)P² plus

    (112+32y)H²+23580X²+(17950+200g)C²+9900U²+12150Y²
    −(1800+32y)XH−15750XY−11700YC−(9750−200g)UC−9915UY.

The same pivots pass at the four corners in g,y. Interpolation and
stationary polarization finish the proof. See NetSlow.slow_box and
NetSlowRow.slow_row. In particular the result does not presume that
phosphorylation stays in the stimulated range as association weakens.

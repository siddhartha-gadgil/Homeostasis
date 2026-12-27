# Length review of notes/envz-growth.tex

I reviewed revision 99f6ac2. Two fresh pdfLaTeX passes gave **272 pages**. The source contains 380 numbered statements, including 225 regular theorem environments, and 374 Lean reference blocks. **Section 46 alone spans pp. 131–250**, with 188 statements under the heading “A two-variable convergence test from the binding reactions.” Its scope now extends to measurement, identifiability, several different stability methods and relaxation times. The strongest occupancy test appears only on p. 245.

**Recommendation.** Keep one complete reference version. Shorten some superseded arguments and consolidate examples. A substantial reduction in reading time comes from giving the biological results a short route through the paper, with the supporting estimates grouped by proof method and explicitly linked. I would avoid a target page count for the full proofs.

## Edits in order of priority

1. **Condense the high-competition partition branch, lines 17964–18086.** Its assumptions include the same positive-growth, abundance and phosphorylation band as the final theorem (18092–18100), together with 100 h* ≤ a* and an extra competition condition. The final theorem requires only 16 h* ≤ a*. Its kinetic corollary likewise suffices for the stronger kinetic test at 18044–18060. The partition argument supplies no cited step to the final proof. The latter uses the earlier mixed-maximum estimate at 18244 and the signed stock estimate at 18199. Preserve those. Give the partition case and its high-flux example a brief remark with their Lean links. A trial PDF with this change took 271 pages, saving one page. Keep the direct proof in a supplementary section if its different method is a goal in itself.

2. **Merge the two competition tests, 17499–17687.** Prove the weighted bound first. The unweighted one follows because 4+(1−s)(n−4) lies between 4 and n, and I/(5E) ≥ 7. Keep the shared stock bound explicit for later reuse. The Lean implementation already derives competition_global from weighted_competition (EnvZDrivenFastCompetition.lean, lines 272–303). This should save a few paragraphs and clarify the argument. Do not delete both proofs. The final sixteenth_global invokes competition_global, return_global and throughput_global at EnvZDrivenReweighted.lean, lines 626–637. These are real proof dependencies even though their statements are weaker. The early coupled proof (16926–17049) can similarly be recast as intermediate estimates for throughput (17203–17257), retaining the fast-release response, cap and contrast estimates.

3. **Consolidate the constructed examples.** At 17361–17384 and 17474–17497, both families set E=m=1, I=35, z*=t*=u, D=U=N=1, F=31/u and C=2+F. Put the shared rate reconstruction once and tabulate the distinct choices and the test each separates. Across Section 46 keep representative exact constructions and examples establishing strict separation or unbounded ratios. Retain all Lean links and enough data to reconstruct each example, possibly in an appendix. A diagnostic build suppressing the proof bodies of 43 illustrative propositions from 12523 onward while leaving statements and links gave 264 pages. That eight-page saving is an upper benchmark for this tactic. Tables retaining the data would save less.

4. **Shorten the alternative argument at 2671–2709.** The all-unit neighbourhood follows by continuity of rate normalization from the explicit first box in the independent-association theorem at 3406–3422. Keep the statement and biological interpretation. Link the alternative quadratic proof and checker as a method note. Adjust the forward reference at 3408 so the independent theorem states the conclusion or refers explicitly to the boundary convention. This trims exposition, but in a trial build the page count stayed at 272.

5. **Centralize repeated caveats and the common stability conclusion.** The exact paired citation CI,BWS occurs 28 times. Keep the distinction between measurements from different experiments at 140–147, 226 onward and at the final test (18112–18120). Within a sequence of examples, retain only the additional unmeasured quantity or kinetic issue. Define the full positive-growth stability conclusion once before a group of related theorems. Preserve distinctions among closed classes, arbitrary initial totals, uniformity on compact sets at fixed parameters, and quantitative decay. Keep the interpretation of free versus total OmpR-P.

## Navigation and completeness

Within Section 46 use numbered divisions or a linked contents page for flux and transient bounds (9349), measurement-based tests (9830), identifiability (12698), binding and dilution (13061), occupancy and flux tests (14059), the common occupancy theorem and supporting estimates (16799), and relaxation time (18373). Put the statement and experimental limitations of the final occupancy theorem before its long proof chain. A reader following that result should be able to skip the independent periodic-input chapter (7951–8717), the rare-ADP limit (18523 onward) and the constructed example catalogue. An appendix or companion proof volume can shorten the main narrative markedly while preserving all material in the reference version.

Keep the distinct scarcity results at 2444 and 4584 despite their identical headings. The former is a Lean-verified cutoff uniform in transfer association at positive growth. The latter is a dimensionless small-occupancy regime including zero growth. The compact-flow and finite-interval rare-ADP proofs likewise deliver different conclusions. The final convergence proof at 19781 uses both.

The length largely reflects the number of genuinely different hypotheses, outputs and mechanisms. The local all-rate result, near-threshold law, occupancy test, near-equal kinetic family, periodic response and identifiability answer different questions. Distinguishing rigorous quantitative estimates, analytical arguments and fully formalized theorems is valuable. Even a diagnostic build dropping all 374 Lean reference blocks produced 258 pages. Removing the links would sacrifice verifiability for about 5% of the length. A separate layout-only trial with 3pt paragraph spacing and footnote-size reference blocks without extra small skips gave 263 pages. These figures are independent experiments and should not be added. All diagnostic builds were made in /tmp with no changes to repository files.

## Addendum, 27 December 2026 — revision a91e099

Two fresh pdfLaTeX passes produced **280 pages**, up eight since 99f6ac2. The final log had no unresolved references or overfull boxes. There are 395 numbered statements, up 15. Section 46 still occupies 120 pages (139–258). The largest expansion is Section 44, now eight pages (126–133), up from four. The earlier recommendations for Section 46 remain the highest priority.

**Shorten the route to the equal-rate theorem.** State the three peak tests once (5900–5913), use the separate-maxima proof (5960–5974) in place of the parallel comparison at 5921–5931, and refer back to the tests at 6020–6026. At 6135–6240 present the output and exit cases as lemmas for the cover at 6298–6336. Their stability conclusions at equality are now subsumed, but their estimates do real work. In particular, the large-growth branch of `AreaAll.all_growth` uses `Face.one_fiftieth` (AreaAll.lean, line 22). Put this independent bound before the six-minima argument to make the proof order clear. Retain the norm estimate and the short backward-integration argument at 6120–6128. The latter supplies a strict peak margin for the nearby-rate limit through growth 1/8, beyond the range used in the new six-minima proof.

**Organize the conditional results by what is fixed.** Give Section 44 a short roadmap distinguishing a last failure over varying supplies (8771), a last failure at the original supplies (8883–8905), and the analytical result for every minimal set, including possible zero growth (9012–9054). Explain cyclic matching once, then describe the extra uniform estimates needed in each proof. The common probability measure strengthens separate scalar tests by making all identities hold simultaneously. The two removal comparisons at 8974–9000 control different kinetic ranges. Both concern detection of a hypothetical obstruction. Neither is a stability condition by itself.

**Preserve the experimental distinctions.** The finite, error-tolerant readout test at 2971–3036 and the any-species limit test at 3352–3378 address different data. Likewise the compact-family radius, the all-dose result and the unrestricted analytical neighbourhood have different uniformity guarantees. No entire new proof chain appears disposable. The clearest savings are a few repeated statements and proof sketches. Larger savings still require grouping examples and separating the biological reading path from the technical development.

## 2026-12-27 follow-up at 6c5de8c

Two fresh pdfLaTeX passes gave **285 pages**, up five from a91e099, with **404 numbered statements**, up nine. Section 43 grew by three pages and Section 46 by two. I found no newly disposable proof chain.

- **Section 43, lines 8333–8495.** Give the autonomous results a separate subsection so readers can follow the forced problem across this detour. Keep both arguments. Joint excursions support the net flux comparison even when measurements occur at different times. The sampling estimate from Section 13 supplies the circulation bound used in the storage inequality. Keep the stationary measure and regression criteria beside that inequality. The earlier uniform crossing result also covers zero growth and compact parameter ranges.
- **Section 44, lines 8974–9008 and 9041–9068.** State the common separation, time averaging and projected support argument once. Spell out what changes for tangent vectors modulo velocity and for covectors on the subspace preserving totals. These give different detection criteria for pools and individual binding reactions.
- **Section 46, lines 11913–12000.** Present the simple stimulated comparison as a corollary of EnvZScaledPools.high_pool with (G,L) = (2,0.4). Retain its interpretation without transfer or occupancy measurements. Keep the joint delivery time and dilution bound and the example at 11955–11965 that defeats every earlier scaled allowance. Group the examples sharing m = E = 1, I = 35 and x = 9/35 in one table with their Lean links and the tests each rules out.

These edits should save a few paragraphs. Section 46 still spans 122 pages, so reorganizing that section remains the best way to shorten the path to the biological conclusions.

## 2026-12-27 follow-up at 66c5436

Two fresh pdfLaTeX passes gave **288 pages** and the source has **409 numbered statements**. All three additional pages fall in Section 46 (pp. 142–266).

1. **Fix a symbol collision first.** At 9835, d = n/C. Rename d = wK+j at 9871–9872 locally. The bound on 500dYP at 9877 needs n/C, as in NetSpare.lean line 48.
2. **Keep the broad stability proofs.** Independent variation (9802–9886) allows arbitrary b, k and U under growth, supply and kinetic inequalities. The earlier association theorem (3494) includes zero growth. The occupancy theorem (18439) admits arbitrary positive kinetics within the measured band and occupancy cutoff. Conversely, the new turnover corollary permits unbounded h*/a* within the band. Readers would benefit from a short comparison of these choices. The earlier high-competition partition proof (18316–18432) remains the clearest candidate for condensation.
3. **Separate shared steps from alternative certificates.** NetWhole.lean uses the stationary obstruction, reserve and zero-variance argument. The intervening matrix tests have independent value. Their common example family (9775–9800) has B = 0.211, outside the new bound of 0.21 at unit growth, and separates the tests. Keep the witnesses. State the stationary contradiction once, then cross-reference it. The narrower turnover corollary already takes the short route via the supply inequality. Its output and occupancy estimates add biological predictions beyond stability.

I found no newly redundant long proof. Most of the added length comes from proving coverage of distinct kinetic regimes and identifying which measurements can distinguish them.

## 2026-12-27 follow-up at 1b01466

The symbol collision noted above has been corrected. The following line
numbers refer to this revision. The page savings come from earlier trial
builds. The reviewer did not rebuild this revision.

- **Condense “High competition across sensor partitions” (18652–18774).**
  Keep a remark, the example and the Lean links. Under the same growth,
  abundance and output assumptions, “One additional occupancy test”
  (18780–18797) relaxes 100h ≤ a to 16h ≤ a and drops the competition
  condition. The earlier trial saved one page. Preserve the mixed maximum
  argument from the preceding subsection, used at 18932.
- **Prove the dilution-weighted competition bound once** (18187–18375)
  and deduce the abundance test as a corollary. Keep the shared estimates
  and signed feedback calculation. This should save a few paragraphs.
- **Group examples by their common rate construction**, starting at
  18049–18073 and 18162–18186. Tabulate the hypotheses each separates.
  Expect a few pages across the section. The earlier eight-page saving
  required omitting 43 example proofs altogether.

The serial delivery bound (3525–3564) forces phosphorylation below
5.14%. The turnover result (10198 onward) places it at 24–30%. The
release-flux test (12548–12576) allows unbounded h/a. These distinctions
matter when choosing a theorem from measurements. Keep the proofs and
put a guide to the occupancy theorem and its measurement requirements
before the supporting arguments. The three-equilibrium result in
[333](reasoning/2026-12-19-global-convergence/333_panels.md) also
belongs in that guide because it replaces hidden sensor measurements
with multiple observations under a common growth rate and kinetics.

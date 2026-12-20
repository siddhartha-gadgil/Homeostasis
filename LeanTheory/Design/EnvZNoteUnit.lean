/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZNoteContraction
public import LeanTheory.Design.EnvZOptimum
public import Mathlib.Topology.Instances.Matrix

/-!
# EnvZ–OmpR under growth at unit rates: global convergence

Unit rates, `E = 1`, `0 < I ≤ 1`. Main results: `unit_small` (`0 < m ≤ 1`), `unit_converges`
(every `m > 0`; `m > 1` is `contraction`), `unit_global` (unique positive equilibrium, and every
trajectory that stays nonnegative converges to it).

Static part (`0 < m ≤ 1`).
In the coordinates `v = (δa, δz, δt, δc, δh, δr)`, with `δp`, `δy` eliminated through the pools,
the error equation without dilution is `v̇ = blk G H L M v`, where `G = p⋆`, `H = r(t)`,
`L = y(t)`, `M = a⋆` (`blk`). The rational matrix `Qm` (from `verify_unit.py`) satisfies

* `Vq_lower`: `Vq v = vᵀ Qm v ≥ qlow · ‖v‖₂²` with `qlow = 1/10` (exact `LDLᵀ` of `Qm − qlow·I`);
* `deriv_nonpos`: `(Qm v) · blk G H L M v ≤ 0` whenever `(G, M)` lies in the triangle with
  vertices `(1,0), (0,1/6), (0,1/2)` and `(L, H)` in the triangle with vertices
  `(0,0), (1,0), (0,1)`. Proof: an exact sum-of-squares identity at each of the nine vertex pairs
  (`vtx_ij`; at `(G,M) = (1,0)`, `(L,H) = (1,0)` one pivot vanishes) and affineness of the form.
* `unit_bounds`: at unit rates with `0 < m ≤ 1`, `I ≤ 1`, the positive equilibrium satisfies
  `2a⋆ ≤ 1 − p⋆ ≤ 6a⋆`.

Dynamic part. `dF_eq` is the exact error equation off the pools:
`v̇ = blk p⋆ r y a⋆ v − m v + (E_x − 1) r u₁ + (I_x − I) a⋆ u₂`. Along a nonnegative state
`r + y ≤ I_x ≤ 1 + |I_x − I| =: s`, so `deriv_nonpos` applies at `(r/s, y/s)`; affineness in
`(r, y)` (`fq_affine`) and the pool terms give `V̇ ≤ −2mV + Rf` (`deriv_bound`), where `Rf` is a
sum of pool deviations times continuous functions of the state. The trajectory stays in a compact
box, so `Rf → 0`, and the comparison lemma gives `V → 0`.
-/

@[expose] public section
noncomputable section

namespace LeanTheory.CRN.Design.Growth.Unit

open Matrix

/-- The Lyapunov matrix of `verify_unit.py`. -/
def Qm : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1521, 627, 163, 511, 1512, 503;
     627, 632, 348, 488, 916, 361;
     163, 348, 358, 317, 408, 391/2;
     511, 488, 317, 640, 892, 1145/2;
     1512, 916, 408, 892, 2045, 1783/2;
     503, 361, 391/2, 1145/2, 1783/2, 3209/4]

theorem Qm_symm : Qmᵀ = Qm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Qm]

/-- The Lyapunov function `vᵀ Qm v`. -/
def Vq (v : Fin 6 → ℝ) : ℝ := v ⬝ᵥ (Qm *ᵥ v)

/-- The error field without dilution in coordinates `(δa, δz, δt, δc, δh, δr)`. -/
def blk (G H L M : ℝ) (v : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let f := G*v 5 - H*(v 0+v 1+v 2+v 3+v 4)
  let g := L*v 0 - M*(v 5+v 3+v 4)
  ![-v 0+v 1+2*v 4-g, v 0-2*v 1+v 2+v 3, v 1-2*v 2, f-2*v 3, g-2*v 4, v 4+v 3-f]

/-- The form `(Qm v) · blk G H L M v`, expanded. -/
def fq (G H L M v0 v1 v2 v3 v4 v5 : ℝ) : ℝ :=
  (1521*v0 + 627*v1 + 163*v2 + 511*v3 + 1512*v4 + 503*v5)*(-v0+v1+2*v4-(L*v0 - M*(v5+v3+v4))) +
    (627*v0 + 632*v1 + 348*v2 + 488*v3 + 916*v4 + 361*v5)*(v0-2*v1+v2+v3) +
    (163*v0 + 348*v1 + 358*v2 + 317*v3 + 408*v4 + (391/2)*v5)*(v1-2*v2) +
    (511*v0 + 488*v1 + 317*v2 + 640*v3 + 892*v4 + (1145/2)*v5)*((G*v5 - H*(v0+v1+v2+v3+v4))-2*v3) +
    (1512*v0 + 916*v1 + 408*v2 + 892*v3 + 2045*v4 + (1783/2)*v5)*((L*v0 - M*(v5+v3+v4))-2*v4) +
    (503*v0 + 361*v1 + (391/2)*v2 + (1145/2)*v3 + (1783/2)*v4 +
        (3209/4)*v5)*(v4+v3-(G*v5 - H*(v0+v1+v2+v3+v4)))

theorem fq_eq (G H L M : ℝ) (v : Fin 6 → ℝ) :
    (Qm *ᵥ v) ⬝ᵥ blk G H L M v = fq G H L M (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  simp [Qm, blk, fq, mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-! ### The nine vertex certificates -/

set_option maxHeartbeats 1000000 in
-- expansion of an explicit 6×6 quadratic form
theorem vtx_00 (v0 v1 v2 v3 v4 v5 : ℝ) : fq 1 0 0 0 v0 v1 v2 v3 v4 v5 ≤ 0 := by
  have e : fq 1 0 0 0 v0 v1 v2 v3 v4 v5 = -((894:ℝ)*((1:ℝ)*v0 + ((-145:ℝ)/596)*v1 +
      ((-81:ℝ)/298)*v2 + ((-85:ℝ)/1788)*v3 + ((25:ℝ)/596)*v4 + ((67:ℝ)/894)*v5)^2 +
      ((281413:ℝ)/1192)*((1:ℝ)*v1 + ((71974:ℝ)/281413)*v2 + ((65751:ℝ)/281413)*v3 +
      ((87759:ℝ)/281413)*v4 + ((-42256:ℝ)/281413)*v5)^2 + ((80626708:ℝ)/281413)*((1:ℝ)*v2 +
      ((104224391:ℝ)/322506832)*v3 + ((99747515:ℝ)/322506832)*v4 + ((-20793053:ℝ)/322506832)*v5)^2 +
      ((675984412073:ℝ)/3870081984)*((1:ℝ)*v3 + ((150715977621:ℝ)/675984412073)*v4 +
      ((-98445661867:ℝ)/675984412073)*v5)^2 + ((76979532102824:ℝ)/675984412073)*((1:ℝ)*v4 +
      ((4565805599747:ℝ)/76979532102824)*v5)^2 +
      ((16482059167946711:ℝ)/76979532102824)*((1:ℝ)*v5)^2) := by
    unfold fq; ring
  rw [e, neg_nonpos]
  positivity

set_option maxHeartbeats 1000000 in
-- expansion of an explicit 6×6 quadratic form
theorem vtx_01 (v0 v1 v2 v3 v4 v5 : ℝ) : fq 1 0 1 0 v0 v1 v2 v3 v4 v5 ≤ 0 := by
  have e : fq 1 0 1 0 v0 v1 v2 v3 v4 v5 = -((903:ℝ)*((1:ℝ)*v0 + ((-362:ℝ)/903)*v1 +
      ((-17:ℝ)/42)*v2 + ((-233:ℝ)/903)*v3 + ((-229:ℝ)/903)*v4 + ((-509:ℝ)/3612)*v5)^2 +
      ((129923:ℝ)/903)*((1:ℝ)*v1 + ((-48805:ℝ)/259846)*v2 + ((-50399:ℝ)/259846)*v3 +
      ((-49309:ℝ)/259846)*v4 + ((-371179:ℝ)/519692)*v5)^2 + ((27931345:ℝ)/129923)*((1:ℝ)*v2 +
      ((2429432:ℝ)/27931345)*v3 + ((-147743:ℝ)/55862690)*v4 + ((-60573811:ℝ)/111725380)*v5)^2 +
      ((17020269413:ℝ)/111725380)*((1:ℝ)*v3 + ((2085384489:ℝ)/17020269413)*v4 +
      ((-9552826951:ℝ)/17020269413)*v5)^2 + ((7417862546261:ℝ)/68081077652)*((1:ℝ)*v4 +
      ((-1:ℝ)/2)*v5)^2) := by
    unfold fq; ring
  rw [e, neg_nonpos]
  positivity

set_option maxHeartbeats 1000000 in
-- expansion of an explicit 6×6 quadratic form
theorem vtx_02 (v0 v1 v2 v3 v4 v5 : ℝ) : fq 1 1 0 0 v0 v1 v2 v3 v4 v5 ≤ 0 := by
  have e : fq 1 1 0 0 v0 v1 v2 v3 v4 v5 = -((902:ℝ)*((1:ℝ)*v0 + ((-75:ℝ)/451)*v1 +
      ((-713:ℝ)/3608)*v2 + ((-19:ℝ)/3608)*v3 + ((167:ℝ)/3608)*v4 + ((-383:ℝ)/7216)*v5)^2 +
      ((176366:ℝ)/451)*((1:ℝ)*v1 + ((193125:ℝ)/352732)*v2 + ((36522:ℝ)/88183)*v3 +
      ((30486:ℝ)/88183)*v4 + ((-157477:ℝ)/352732)*v5)^2 + ((951102135:ℝ)/2821856)*((1:ℝ)*v2 +
      ((347472713:ℝ)/951102135)*v3 + ((52193471:ℝ)/190220427)*v4 +
      ((-140147849:ℝ)/634068090)*v5)^2 + ((1330866941273:ℝ)/7608817080)*((1:ℝ)*v3 +
      ((208797637195:ℝ)/1330866941273)*v4 + ((-889902379257:ℝ)/2661733882546)*v5)^2 +
      ((128627113623752:ℝ)/1330866941273)*((1:ℝ)*v4 + ((-94655765832477:ℝ)/257254227247504)*v5)^2 +
      ((51534583840120503:ℝ)/514508454495008)*((1:ℝ)*v5)^2) := by
    unfold fq; ring
  rw [e, neg_nonpos]
  positivity

set_option maxHeartbeats 1000000 in
-- expansion of an explicit 6×6 quadratic form
theorem vtx_10 (v0 v1 v2 v3 v4 v5 : ℝ) : fq 0 0 0 (1/6) v0 v1 v2 v3 v4 v5 ≤ 0 := by
  have e : fq 0 0 0 (1/6) v0 v1 v2 v3 v4 v5 = -((894:ℝ)*((1:ℝ)*v0 + ((-145:ℝ)/596)*v1 +
      ((-81:ℝ)/298)*v2 + ((-173:ℝ)/3576)*v3 + ((49:ℝ)/1192)*v4 + ((281:ℝ)/3576)*v5)^2 +
      ((281413:ℝ)/1192)*((1:ℝ)*v1 + ((71974:ℝ)/281413)*v2 + ((565445:ℝ)/1688478)*v3 +
      ((697493:ℝ)/1688478)*v4 + ((378515:ℝ)/1688478)*v5)^2 + ((80626708:ℝ)/281413)*((1:ℝ)*v2 +
      ((360288043:ℝ)/967520496)*v3 + ((346857415:ℝ)/967520496)*v4 + ((8648293:ℝ)/60470031)*v5)^2 +
      ((2492739801691:ℝ)/11610245952)*((1:ℝ)*v3 + ((1045347690103:ℝ)/2492739801691)*v4 +
      ((295090862536:ℝ)/2492739801691)*v5)^2 + ((1098970207434164:ℝ)/7478219405073)*((1:ℝ)*v4 +
      ((210407403532403:ℝ)/2197940414868328)*v5)^2 +
      ((163305682647510207:ℝ)/4395880829736656)*((1:ℝ)*v5)^2) := by
    unfold fq; ring
  rw [e, neg_nonpos]
  positivity

set_option maxHeartbeats 1000000 in
-- expansion of an explicit 6×6 quadratic form
theorem vtx_11 (v0 v1 v2 v3 v4 v5 : ℝ) : fq 0 0 1 (1/6) v0 v1 v2 v3 v4 v5 ≤ 0 := by
  have e : fq 0 0 1 (1/6) v0 v1 v2 v3 v4 v5 = -((903:ℝ)*((1:ℝ)*v0 + ((-362:ℝ)/903)*v1 +
      ((-17:ℝ)/42)*v2 + ((-935:ℝ)/3612)*v3 + ((-919:ℝ)/3612)*v4 + ((-124:ℝ)/903)*v5)^2 +
      ((129923:ℝ)/903)*((1:ℝ)*v1 + ((-48805:ℝ)/259846)*v2 + ((-14895:ℝ)/519692)*v3 +
      ((-12715:ℝ)/519692)*v4 + ((-25061:ℝ)/259846)*v5)^2 + ((27931345:ℝ)/129923)*((1:ℝ)*v2 +
      ((22491769:ℝ)/111725380)*v3 + ((2495711:ℝ)/22345076)*v4 + ((-4516159:ℝ)/55862690)*v5)^2 +
      ((286456011059:ℝ)/1340704560)*((1:ℝ)*v3 + ((127043851005:ℝ)/286456011059)*v4 +
      ((34861762612:ℝ)/286456011059)*v5)^2 + ((137571358787396:ℝ)/859368033177)*((1:ℝ)*v4 +
      ((77985457074631:ℝ)/550285435149584)*v5)^2 +
      ((84962413632711447:ℝ)/2201141740598336)*((1:ℝ)*v5)^2) := by
    unfold fq; ring
  rw [e, neg_nonpos]
  positivity

set_option maxHeartbeats 1000000 in
-- expansion of an explicit 6×6 quadratic form
theorem vtx_12 (v0 v1 v2 v3 v4 v5 : ℝ) : fq 0 1 0 (1/6) v0 v1 v2 v3 v4 v5 ≤ 0 := by
  have e : fq 0 1 0 (1/6) v0 v1 v2 v3 v4 v5 = -((902:ℝ)*((1:ℝ)*v0 + ((-75:ℝ)/451)*v1 +
      ((-713:ℝ)/3608)*v2 + ((-1:ℝ)/164)*v3 + ((1:ℝ)/22)*v4 + ((-357:ℝ)/7216)*v5)^2 +
      ((176366:ℝ)/451)*((1:ℝ)*v1 + ((193125:ℝ)/352732)*v2 + ((125774:ℝ)/264549)*v3 +
      ((107666:ℝ)/264549)*v4 + ((-58492:ℝ)/264549)*v5)^2 + ((951102135:ℝ)/2821856)*((1:ℝ)*v2 +
      ((1102953958:ℝ)/2853306405)*v3 + ((843437884:ℝ)/2853306405)*v4 +
      ((-693120307:ℝ)/5706612810)*v5)^2 + ((1812243307006:ℝ)/8559919215)*((1:ℝ)*v3 +
      ((1356553798421:ℝ)/3624486614012)*v4 + ((-110107019183:ℝ)/7248973228024)*v5)^2 +
      ((1001011783204325:ℝ)/7248973228024)*((1:ℝ)*v4 + ((-2705980124649:ℝ)/2002023566408650)*v5)^2 +
      ((1230169372915481183:ℝ)/32032377062538400)*((1:ℝ)*v5)^2) := by
    unfold fq; ring
  rw [e, neg_nonpos]
  positivity

set_option maxHeartbeats 1000000 in
-- expansion of an explicit 6×6 quadratic form
theorem vtx_20 (v0 v1 v2 v3 v4 v5 : ℝ) : fq 0 0 0 (1/2) v0 v1 v2 v3 v4 v5 ≤ 0 := by
  have e : fq 0 0 0 (1/2) v0 v1 v2 v3 v4 v5 = -((894:ℝ)*((1:ℝ)*v0 + ((-145:ℝ)/596)*v1 +
      ((-81:ℝ)/298)*v2 + ((-179:ℝ)/3576)*v3 + ((47:ℝ)/1192)*v4 + ((275:ℝ)/3576)*v5)^2 +
      ((281413:ℝ)/1192)*((1:ℝ)*v1 + ((71974:ℝ)/281413)*v2 + ((302441:ℝ)/562826)*v3 +
      ((346457:ℝ)/562826)*v4 + ((240131:ℝ)/562826)*v5)^2 + ((80626708:ℝ)/281413)*((1:ℝ)*v2 +
      ((151839261:ℝ)/322506832)*v3 + ((147362385:ℝ)/322506832)*v4 + ((19466869:ℝ)/80626708)*v5)^2 +
      ((1068457216097:ℝ)/3870081984)*((1:ℝ)*v3 + ((671601973413:ℝ)/1068457216097)*v4 +
      ((386994941356:ℝ)/1068457216097)*v5)^2 + ((193662304684636:ℝ)/1068457216097)*((1:ℝ)*v4 +
      ((125164146855765:ℝ)/387324609369272)*v5)^2 +
      ((57432143403802367:ℝ)/774649218738544)*((1:ℝ)*v5)^2) := by
    unfold fq; ring
  rw [e, neg_nonpos]
  positivity

set_option maxHeartbeats 1000000 in
-- expansion of an explicit 6×6 quadratic form
theorem vtx_21 (v0 v1 v2 v3 v4 v5 : ℝ) : fq 0 0 1 (1/2) v0 v1 v2 v3 v4 v5 ≤ 0 := by
  have e : fq 0 0 1 (1/2) v0 v1 v2 v3 v4 v5 = -((903:ℝ)*((1:ℝ)*v0 + ((-362:ℝ)/903)*v1 +
      ((-17:ℝ)/42)*v2 + ((-941:ℝ)/3612)*v3 + ((-925:ℝ)/3612)*v4 + ((-251:ℝ)/1806)*v5)^2 +
      ((129923:ℝ)/903)*((1:ℝ)*v1 + ((-48805:ℝ)/259846)*v2 + ((907:ℝ)/3004)*v3 +
      ((159091:ℝ)/519692)*v4 + ((30421:ℝ)/129923)*v5)^2 + ((27931345:ℝ)/129923)*((1:ℝ)*v2 +
      ((48039851:ℝ)/111725380)*v3 + ((38026637:ℝ)/111725380)*v4 + ((4128941:ℝ)/27931345)*v5)^2 +
      ((132215415393:ℝ)/446901520)*((1:ℝ)*v3 + ((92282334731:ℝ)/132215415393)*v4 +
      ((18876854374:ℝ)/44071805131)*v5)^2 + ((26345886106334:ℝ)/132215415393)*((1:ℝ)*v4 +
      ((40212309023187:ℝ)/105383544425336)*v5)^2 +
      ((34115685723145903:ℝ)/421534177701344)*((1:ℝ)*v5)^2) := by
    unfold fq; ring
  rw [e, neg_nonpos]
  positivity

set_option maxHeartbeats 1000000 in
-- expansion of an explicit 6×6 quadratic form
theorem vtx_22 (v0 v1 v2 v3 v4 v5 : ℝ) : fq 0 1 0 (1/2) v0 v1 v2 v3 v4 v5 ≤ 0 := by
  have e : fq 0 1 0 (1/2) v0 v1 v2 v3 v4 v5 = -((902:ℝ)*((1:ℝ)*v0 + ((-75:ℝ)/451)*v1 +
      ((-713:ℝ)/3608)*v2 + ((-7:ℝ)/902)*v3 + ((79:ℝ)/1804)*v4 + ((-9:ℝ)/176)*v5)^2 +
      ((176366:ℝ)/451)*((1:ℝ)*v1 + ((193125:ℝ)/352732)*v2 + ((52730:ℝ)/88183)*v3 +
      ((46694:ℝ)/88183)*v4 + ((-8692:ℝ)/88183)*v5)^2 + ((951102135:ℝ)/2821856)*((1:ℝ)*v2 +
      ((136002844:ℝ)/317034045)*v3 + ((321503174:ℝ)/951102135)*v4 +
      ((-16702853:ℝ)/211356030)*v5)^2 + ((58248562553:ℝ)/211356030)*((1:ℝ)*v3 +
      ((109764703273:ℝ)/174745687659)*v4 + ((86649337659:ℝ)/232994250212)*v5)^2 +
      ((191737837541635:ℝ)/1048474125954)*((1:ℝ)*v4 + ((26661594735441:ℝ)/69722850015140)*v5)^2 +
      ((67564276868588677:ℝ)/557782800121120)*((1:ℝ)*v5)^2) := by
    unfold fq; ring
  rw [e, neg_nonpos]
  positivity

/-! ### Convexity -/

/-- **The derivative form is nonpositive on the product of triangles.** -/
theorem deriv_nonpos {G H L M : ℝ} (hG : 0 ≤ G) (h1 : 2 * M ≤ 1 - G) (h2 : 1 - G ≤ 6 * M)
    (hL : 0 ≤ L) (hH : 0 ≤ H) (hLH : L + H ≤ 1) (v : Fin 6 → ℝ) :
    (Qm *ᵥ v) ⬝ᵥ blk G H L M v ≤ 0 := by
  rw [fq_eq]
  set v0 := v 0; set v1 := v 1; set v2 := v 2; set v3 := v 3; set v4 := v 4; set v5 := v 5
  have l2 : 0 ≤ 3*(1-G)/2 - 3*M := by linarith
  have l3 : 0 ≤ 3*M - (1-G)/2 := by linarith
  have u1 : 0 ≤ 1 - L - H := by linarith
  have key : fq G H L M v0 v1 v2 v3 v4 v5 =
      G * ((1-L-H) * fq 1 0 0 0 v0 v1 v2 v3 v4 v5 + L * fq 1 0 1 0 v0 v1 v2 v3 v4 v5
        + H * fq 1 1 0 0 v0 v1 v2 v3 v4 v5)
      + (3*(1-G)/2 - 3*M) * ((1-L-H) * fq 0 0 0 (1/6) v0 v1 v2 v3 v4 v5
        + L * fq 0 0 1 (1/6) v0 v1 v2 v3 v4 v5 + H * fq 0 1 0 (1/6) v0 v1 v2 v3 v4 v5)
      + (3*M - (1-G)/2) * ((1-L-H) * fq 0 0 0 (1/2) v0 v1 v2 v3 v4 v5
        + L * fq 0 0 1 (1/2) v0 v1 v2 v3 v4 v5 + H * fq 0 1 0 (1/2) v0 v1 v2 v3 v4 v5) := by
    unfold fq; ring
  rw [key]
  have i0 := vtx_00 v0 v1 v2 v3 v4 v5; have i1 := vtx_01 v0 v1 v2 v3 v4 v5
  have i2 := vtx_02 v0 v1 v2 v3 v4 v5; have i3 := vtx_10 v0 v1 v2 v3 v4 v5
  have i4 := vtx_11 v0 v1 v2 v3 v4 v5; have i5 := vtx_12 v0 v1 v2 v3 v4 v5
  have i6 := vtx_20 v0 v1 v2 v3 v4 v5; have i7 := vtx_21 v0 v1 v2 v3 v4 v5
  have i8 := vtx_22 v0 v1 v2 v3 v4 v5
  have s1 : (1-L-H) * fq 1 0 0 0 v0 v1 v2 v3 v4 v5 + L * fq 1 0 1 0 v0 v1 v2 v3 v4 v5
      + H * fq 1 1 0 0 v0 v1 v2 v3 v4 v5 ≤ 0 := by
    have := mul_nonpos_of_nonneg_of_nonpos u1 i0
    have := mul_nonpos_of_nonneg_of_nonpos hL i1
    have := mul_nonpos_of_nonneg_of_nonpos hH i2
    linarith
  have s2 : (1-L-H) * fq 0 0 0 (1/6) v0 v1 v2 v3 v4 v5 + L * fq 0 0 1 (1/6) v0 v1 v2 v3 v4 v5
      + H * fq 0 1 0 (1/6) v0 v1 v2 v3 v4 v5 ≤ 0 := by
    have := mul_nonpos_of_nonneg_of_nonpos u1 i3
    have := mul_nonpos_of_nonneg_of_nonpos hL i4
    have := mul_nonpos_of_nonneg_of_nonpos hH i5
    linarith
  have s3 : (1-L-H) * fq 0 0 0 (1/2) v0 v1 v2 v3 v4 v5 + L * fq 0 0 1 (1/2) v0 v1 v2 v3 v4 v5
      + H * fq 0 1 0 (1/2) v0 v1 v2 v3 v4 v5 ≤ 0 := by
    have := mul_nonpos_of_nonneg_of_nonpos u1 i6
    have := mul_nonpos_of_nonneg_of_nonpos hL i7
    have := mul_nonpos_of_nonneg_of_nonpos hH i8
    linarith
  have := mul_nonpos_of_nonneg_of_nonpos hG s1
  have := mul_nonpos_of_nonneg_of_nonpos l2 s2
  have := mul_nonpos_of_nonneg_of_nonpos l3 s3
  linarith

/-! ### Positivity of the form -/

/-- The lower constant. -/
def qlow : ℝ := 1/10

theorem qlow_pos : 0 < qlow := by norm_num [qlow]

set_option maxHeartbeats 1000000 in
-- expansion of an explicit 6×6 quadratic form
/-- `Vq v ≥ qlow · Σ vᵢ²` (exact `LDLᵀ` of `Qm − qlow·I`). -/
theorem Vq_lower (v : Fin 6 → ℝ) : qlow * ∑ i, v i ^ 2 ≤ Vq v := by
  have e : Vq v - qlow * ∑ i, v i ^ 2 =
      ((15209:ℝ)/10)*((1:ℝ)*v 0 + ((6270:ℝ)/15209)*v 1 + ((1630:ℝ)/15209)*v 2 +
          ((5110:ℝ)/15209)*v 3 + ((15120:ℝ)/15209)*v 4 + ((5030:ℝ)/15209)*v 5)^2 +
          ((56792771:ℝ)/152090)*((1:ℝ)*v 1 + ((42707220:ℝ)/56792771)*v 2 +
          ((42180220:ℝ)/56792771)*v 3 + ((44512040:ℝ)/56792771)*v 4 +
          ((23366390:ℝ)/56792771)*v 5)^2 + ((73417198709:ℝ)/567927710)*((1:ℝ)*v 2 +
          ((30487159770:ℝ)/73417198709)*v 3 + ((14693176080:ℝ)/73417198709)*v 4 +
          ((14800542005:ℝ)/73417198709)*v 5)^2 + ((176157483706491:ℝ)/734171987090)*((1:ℝ)*v 3 +
          ((16348999531240:ℝ)/25165354815213)*v 4 + ((204519729456575:ℝ)/176157483706491)*v 5)^2 +
          ((51819856130169037:ℝ)/251653548152130)*((1:ℝ)*v 4 +
          ((21349387193589695:ℝ)/51819856130169037)*v 5)^2 +
          ((1515926592723683555887:ℝ)/7254779858223665180)*((1:ℝ)*v 5)^2  := by
    simp [Vq, Qm, qlow, mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  have : 0 ≤ Vq v - qlow * ∑ i, v i ^ 2 := by rw [e]; positivity
  linarith

/-! ### The equilibrium triangle -/

/-- **`2a⋆ ≤ 1 − p⋆ ≤ 6a⋆`** at unit rates, `E = 1`, `I ≤ 1`, `0 < m ≤ 1`. -/
theorem unit_bounds {m I : ℝ} {xs : Fin 8 → ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hI : I ≤ 1)
    (hx : PositiveSteady (fun _ => 1) m 1 I xs) :
    2 * xs 0 ≤ 1 - xs 3 ∧ 1 - xs 3 ≤ 6 * xs 0 := by
  have pos := hx.1
  have he : xs = ![xs 0,xs 1,xs 2,xs 3,xs 4,xs 5,xs 6,xs 7] := by
    funext i; fin_cases i <;> rfl
  have hs := hx.2
  rw [he, balances hm] at hs
  obtain ⟨hh,hz,ht,hc,_,hp,hE,hI'⟩ := hs
  simp only [one_mul] at hh hz ht hc hp
  have a0 := pos 0; have z0 := pos 1; have t0 := pos 2; have p0 := pos 3
  have r0 := pos 4; have c0 := pos 5; have y0 := pos 6; have h0 := pos 7
  have hy : xs 6 ≤ 1 := by linarith
  -- `2h ≤ a`
  have h2 : 2 * xs 7 ≤ xs 0 := by nlinarith
  -- `(1+m)(t+c) ≤ z`
  have tc : (1+m) * (xs 2 + xs 5) ≤ xs 1 := by nlinarith
  constructor
  · nlinarith
  · have key : (1+m) * (1 - xs 3) ≤ (1+m) * (6 * xs 0) := by
      have e1 : (1+m) * (1 - xs 3) = (1+m)*(xs 0 + xs 1 + xs 7) + (1+m)*(xs 2 + xs 5) := by
        rw [hE]; ring
      rw [e1, hz]
      rw [hz] at tc
      nlinarith [mul_nonneg hm.le h0.le, mul_nonneg (sub_nonneg.2 hm1) h0.le,
        mul_nonneg (mul_nonneg hm.le hm.le) h0.le, mul_nonneg hm.le a0.le,
        mul_nonneg (sub_nonneg.2 hm1) a0.le, mul_nonneg (mul_nonneg hm.le (sub_nonneg.2 hm1)) a0.le]
    exact le_of_mul_le_mul_left key (by linarith)


/-! ### The error equation at unit rates -/

open Filter Topology Set

/-- Deviation coordinates `(δa, δz, δt, δc, δh, δr)`. -/
def dv (x xs : Fin 8 → ℝ) : Fin 6 → ℝ :=
  ![x 0 - xs 0, x 1 - xs 1, x 2 - xs 2, x 5 - xs 5, x 7 - xs 7, x 4 - xs 4]

/-- The field in the coordinates `(a, z, t, c, h, r)`. -/
def dF (F : Fin 8 → ℝ) : Fin 6 → ℝ := ![F 0, F 1, F 2, F 5, F 7, F 4]

/-- Unit vectors of the pool-mismatch terms. -/
def u1 : Fin 6 → ℝ := ![0, 0, 0, 1, 0, -1]
def u2 : Fin 6 → ℝ := ![-1, 0, 0, 0, 1, 0]

/-- **The error equation at unit rates** (exact, off the pools): with `G = p⋆`, `H = r`,
`L = y`, `M = a⋆`, `v̇ = blk G H L M v − m v + (E_x − 1) H u₁ + (I_x − I) M u₂`. -/
theorem dF_eq {m I : ℝ} {xs : Fin 8 → ℝ} (hxs : Steady (fun _ => 1) m 1 I xs)
    (x : Fin 8 → ℝ) :
    dF (growthField (fun _ => 1) m 1 I x) =
      blk (xs 3) (x 4) (x 6) (xs 0) (dv x xs) - m • dv x xs +
        (poolE x xs * x 4) • u1 + (poolI x xs * xs 0) • u2 := by
  have e := steady_eqs hxs
  rw [growthField_eq] at e
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e4 := e 4; have e5 := e 5
  have e7 := e 7
  simp only [Fin.isValue, Matrix.cons_val] at e0 e1 e2 e4 e5 e7
  funext i
  fin_cases i <;> simp only [dF, Fin.isValue, growthField_eq, Nat.succ_eq_add_one, Nat.reduceAdd,
      neg_mul, one_mul, cons_val_zero, cons_val_one, cons_val, Fin.zero_eta, blk, dv, neg_sub,
      smul_cons, smul_eq_mul, Matrix.smul_empty, sub_cons, head_cons, tail_cons, sub_self,
      zero_empty, poolE, u1, mul_zero, mul_one, mul_neg, add_cons, add_zero, empty_add_empty,
      poolI, u2, Pi.add_apply, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | linear_combination e0 | linear_combination e1 | linear_combination e2
    | linear_combination e5 | linear_combination e7 | linear_combination e4

/-- The derivative form along the error equation. -/
theorem form_eq {m I : ℝ} {xs : Fin 8 → ℝ} (hxs : Steady (fun _ => 1) m 1 I xs)
    (x : Fin 8 → ℝ) :
    (Qm *ᵥ dv x xs) ⬝ᵥ dF (growthField (fun _ => 1) m 1 I x) =
      fq (xs 3) (x 4) (x 6) (xs 0) (x 0 - xs 0) (x 1 - xs 1) (x 2 - xs 2) (x 5 - xs 5)
          (x 7 - xs 7) (x 4 - xs 4) - m * Vq (dv x xs) +
        poolE x xs * x 4 * ((Qm *ᵥ dv x xs) ⬝ᵥ u1) +
        poolI x xs * xs 0 * ((Qm *ᵥ dv x xs) ⬝ᵥ u2) := by
  rw [dF_eq hxs, dotProduct_add, dotProduct_add, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, fq_eq, Vq, dotProduct_comm (dv x xs)]
  simp [dv, smul_eq_mul, mul_assoc]

/-- Derivative of `Vq` along a curve. -/
theorem hasDerivWithinAt_Vq {e : ℝ → Fin 6 → ℝ} {e' : Fin 6 → ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt e e' s t) :
    HasDerivWithinAt (fun r => Vq (e r)) (2 * ((Qm *ᵥ e t) ⬝ᵥ e')) s t := by
  have hc : ∀ i, HasDerivWithinAt (fun r => e r i) (e' i) s t := hasDerivWithinAt_pi.mp h
  have hPe : ∀ i, HasDerivWithinAt (fun r => (Qm *ᵥ e r) i) ((Qm *ᵥ e') i) s t := by
    intro i
    simp only [mulVec, dotProduct]
    exact HasDerivWithinAt.fun_sum fun j _ => (hc j).const_mul (Qm i j)
  have := HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ => (hc i).mul (hPe i)
  simp only [Vq, dotProduct]
  convert this using 1
  have hsym : e t ⬝ᵥ (Qm *ᵥ e') = (Qm *ᵥ e t) ⬝ᵥ e' := by
    rw [dotProduct_mulVec, ← vecMul_transpose, Qm_symm]
  have h2 : (∑ i, (e' i * (Qm *ᵥ e t) i + e t i * (Qm *ᵥ e') i)) =
      e' ⬝ᵥ (Qm *ᵥ e t) + e t ⬝ᵥ (Qm *ᵥ e') := by
    simp only [dotProduct, Finset.sum_add_distrib]
  rw [h2, hsym, dotProduct_comm e']
  simp only [dotProduct]
  ring

theorem continuous_dv (xs : Fin 8 → ℝ) : Continuous fun x : Fin 8 → ℝ => dv x xs := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [dv, Fin.isValue, Fin.zero_eta, cons_val_zero, Fin.mk_one,
      cons_val_one, Fin.reduceFinMk, cons_val] <;> fun_prop

theorem continuous_Vq : Continuous Vq := by
  unfold Vq
  exact continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

/-! ### Boundedness along nonnegative trajectories -/

/-- A continuous function of a trajectory confined to a box is bounded. -/
theorem isBoundedUnder_comp {x : ℝ → Fin 8 → ℝ} {B : ℝ}
    (hB : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i ∧ x t i ≤ B) {φ : (Fin 8 → ℝ) → ℝ} (hφ : Continuous φ) :
    IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun t => φ (x t)) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : Fin 8 → ℝ)) (b := fun _ => B)).exists_bound_of_continuousOn
      hφ.continuousOn
  refine isBoundedUnder_of_eventually_le (a := C) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact hC (x t) ⟨fun i => (hB t ht i).1, fun i => (hB t ht i).2⟩

theorem abs_pool_le {e : ℝ → ℝ} {m : ℝ} (hm : 0 < m) (hcont : ContinuousOn e (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt e (-m * e t) (Ici t) t) {t : ℝ} (ht : 0 ≤ t) :
    |e t| ≤ |e 0| := by
  rw [eq_exp_of_right_deriv hcont hd t ht, abs_mul, Real.abs_exp]
  have : Real.exp (-m * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  exact mul_le_of_le_one_right (abs_nonneg _) this


/-! ### The pointwise derivative bound -/

/-- `∂fq/∂H` (the form is affine in `H`). -/
def Afq (x xs : Fin 8 → ℝ) : ℝ :=
  fq 0 1 0 0 (x 0 - xs 0) (x 1 - xs 1) (x 2 - xs 2) (x 5 - xs 5) (x 7 - xs 7) (x 4 - xs 4) -
    fq 0 0 0 0 (x 0 - xs 0) (x 1 - xs 1) (x 2 - xs 2) (x 5 - xs 5) (x 7 - xs 7) (x 4 - xs 4)

/-- `∂fq/∂L`. -/
def Bfq (x xs : Fin 8 → ℝ) : ℝ :=
  fq 0 0 1 0 (x 0 - xs 0) (x 1 - xs 1) (x 2 - xs 2) (x 5 - xs 5) (x 7 - xs 7) (x 4 - xs 4) -
    fq 0 0 0 0 (x 0 - xs 0) (x 1 - xs 1) (x 2 - xs 2) (x 5 - xs 5) (x 7 - xs 7) (x 4 - xs 4)

/-- The remainder created by the pool mismatch; it is a sum of terms
`(pool deviation) × (continuous function of the state)`. -/
def Rf (xs x : Fin 8 → ℝ) : ℝ :=
  2 * (|poolI x xs| / (1 + |poolI x xs|)) * (x 4 * Afq x xs + x 6 * Bfq x xs) +
    poolE x xs * (2 * x 4 * ((Qm *ᵥ dv x xs) ⬝ᵥ u1)) +
    poolI x xs * (2 * xs 0 * ((Qm *ᵥ dv x xs) ⬝ᵥ u2))

theorem fq_affine (G H L M H' L' v0 v1 v2 v3 v4 v5 : ℝ) :
    fq G H L M v0 v1 v2 v3 v4 v5 = fq G H' L' M v0 v1 v2 v3 v4 v5 +
      (H - H') * (fq 0 1 0 0 v0 v1 v2 v3 v4 v5 - fq 0 0 0 0 v0 v1 v2 v3 v4 v5) +
      (L - L') * (fq 0 0 1 0 v0 v1 v2 v3 v4 v5 - fq 0 0 0 0 v0 v1 v2 v3 v4 v5) := by
  unfold fq; ring

/-- **Pointwise Lyapunov inequality at unit rates** (`0 < m ≤ 1`, `I ≤ 1`), for every
nonnegative state `x`, on or off the pools: `V̇ ≤ −2m V + Rf`. -/
theorem deriv_bound {m I : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hI : I ≤ 1) {xs : Fin 8 → ℝ}
    (hxs : PositiveSteady (fun _ => 1) m 1 I xs) (x : Fin 8 → ℝ) (hn : ∀ i, 0 ≤ x i) :
    2 * ((Qm *ᵥ dv x xs) ⬝ᵥ dF (growthField (fun _ => 1) m 1 I x)) ≤
      -(2 * m) * Vq (dv x xs) + Rf xs x := by
  obtain ⟨hb1, hb2⟩ := unit_bounds hm hm1 hI hxs
  have hI1 := steady_poolI hm.ne' hxs.2
  set s := 1 + |poolI x xs| with hs
  have hs0 : 0 < s := by positivity
  have hsum : x 4 + x 6 ≤ s := by
    have : poolI x xs = (x 4 - xs 4) + (x 5 - xs 5) + (x 6 - xs 6) + (x 7 - xs 7) := rfl
    have := le_abs_self (poolI x xs)
    have := hn 5; have := hn 7
    linarith
  have hneg := deriv_nonpos (G := xs 3) (H := x 4 / s) (L := x 6 / s) (M := xs 0)
    (hxs.1 3).le hb1 hb2 (div_nonneg (hn 6) hs0.le) (div_nonneg (hn 4) hs0.le)
    (by rw [← add_div, div_le_one hs0]; linarith) (dv x xs)
  rw [fq_eq] at hneg
  simp only [dv, Matrix.cons_val] at hneg
  rw [form_eq hxs.2, fq_affine (xs 3) (x 4) (x 6) (xs 0) (x 4 / s) (x 6 / s)]
  have e1 : x 4 - x 4 / s = |poolI x xs| / s * x 4 := by field_simp; ring
  have e2 : x 6 - x 6 / s = |poolI x xs| / s * x 6 := by field_simp; ring
  rw [e1, e2]
  unfold Rf Afq Bfq
  rw [← hs]
  nlinarith [hneg]

/-! ### Coordinates from the form -/

theorem tendsto_of_sq_le {w V : ℝ → ℝ} (hV : Tendsto V atTop (𝓝 0))
    (h : ∀ t, 0 ≤ t → qlow * w t ^ 2 ≤ V t) : Tendsto w atTop (𝓝 0) := by
  have h2 : Tendsto (fun t => w t ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _) ?_
      (by simpa using hV.div_const qlow)
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [le_div_iff₀ qlow_pos, mul_comm]
    exact h t ht
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  simp only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq_eq_abs] at h3
  exact (tendsto_zero_iff_abs_tendsto_zero w).2 h3

/-! ### Convergence for `0 < m ≤ 1` -/

/-- **Unit rates, `0 < m ≤ 1`.** With `E = 1` and `I ≤ 1`, every trajectory that stays
nonnegative converges to the positive equilibrium. -/
theorem unit_small {m I : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hI : I ≤ 1) {xs : Fin 8 → ℝ}
    (hxs : PositiveSteady (fun _ => 1) m 1 I xs) {x : ℝ → Fin 8 → ℝ}
    (hx : GrowthTrajectory (fun _ => 1) m 1 I x) (hnn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i) :
    Tendsto x atTop (𝓝 xs) := by
  have hxp : ∀ i, 0 < xs i := hxs.1
  obtain ⟨hb1, hb2⟩ := unit_bounds hm hm1 hI hxs
  have hE1 := steady_poolE hm.ne' hxs.2
  have hI1 := steady_poolI hm.ne' hxs.2
  have hpE := hx.tendsto_poolE hm hxs.2
  have hpI := hx.tendsto_poolI hm hxs.2
  -- a box containing the trajectory
  set B := 1 + I + |poolE (x 0) xs| + |poolI (x 0) xs| with hB
  have hbox : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i ∧ x t i ≤ B := by
    intro t ht i
    have bE := abs_pool_le hm (hx.continuousOn_poolE xs)
      (fun _ hs => hx.hasDerivWithinAt_poolE hm.ne' hxs.2 hs) ht
    have bI := abs_pool_le hm (hx.continuousOn_poolI xs)
      (fun _ hs => hx.hasDerivWithinAt_poolI hm.ne' hxs.2 hs) ht
    have n := hnn t ht
    have n0 := n 0; have n1 := n 1; have n2 := n 2; have n3 := n 3; have n4 := n 4
    have n5 := n 5; have n6 := n 6; have n7 := n 7
    have lE := le_abs_self (poolE (x t) xs)
    have lI := le_abs_self (poolI (x t) xs)
    have a0 := abs_nonneg (poolE (x 0) xs); have a1 := abs_nonneg (poolI (x 0) xs)
    have hI0 : 0 ≤ I := by
      rw [hI1]; have := hxp 4; have := hxp 5; have := hxp 6; have := hxp 7; positivity
    have dE : poolE (x t) xs = (x t 0 - xs 0) + (x t 1 - xs 1) + (x t 2 - xs 2) +
      (x t 3 - xs 3) + (x t 5 - xs 5) + (x t 7 - xs 7) := rfl
    have dI : poolI (x t) xs = (x t 4 - xs 4) + (x t 5 - xs 5) + (x t 6 - xs 6) +
      (x t 7 - xs 7) := rfl
    refine ⟨n i, ?_⟩
    fin_cases i <;> simp <;> linarith
  -- the remainder
  set R : ℝ → ℝ := fun t => Rf xs (x t) with hR
  have hRt : Tendsto R atTop (𝓝 0) := by
    have c1 : Tendsto (fun t => 2 * (|poolI (x t) xs| / (1 + |poolI (x t) xs|))) atTop (𝓝 0) := by
      have := ((hpI.abs).div ((hpI.abs).const_add 1) (by norm_num)).const_mul 2
      simpa using this
    have k1 := c1.zero_mul_isBoundedUnder_le (isBoundedUnder_comp hbox (φ := fun x =>
        x 4 * (fq 0 1 0 0 (x 0 - xs 0) (x 1 - xs 1) (x 2 - xs 2) (x 5 - xs 5)
            (x 7 - xs 7) (x 4 - xs 4) - fq 0 0 0 0 (x 0 - xs 0) (x 1 - xs 1)
            (x 2 - xs 2) (x 5 - xs 5) (x 7 - xs 7) (x 4 - xs 4)) +
          x 6 * (fq 0 0 1 0 (x 0 - xs 0) (x 1 - xs 1) (x 2 - xs 2) (x 5 - xs 5)
            (x 7 - xs 7) (x 4 - xs 4) - fq 0 0 0 0 (x 0 - xs 0) (x 1 - xs 1)
            (x 2 - xs 2) (x 5 - xs 5) (x 7 - xs 7) (x 4 - xs 4))) (by unfold fq; fun_prop))
    have hcQ : Continuous fun x : Fin 8 → ℝ => Qm *ᵥ dv x xs :=
      continuous_const.matrix_mulVec (continuous_dv xs)
    have k2 := hpE.zero_mul_isBoundedUnder_le (isBoundedUnder_comp hbox
      (φ := fun x => 2 * x 4 * ((Qm *ᵥ dv x xs) ⬝ᵥ u1))
      (by fun_prop))
    have k3 := hpI.zero_mul_isBoundedUnder_le (isBoundedUnder_comp hbox
      (φ := fun x => 2 * xs 0 * ((Qm *ᵥ dv x xs) ⬝ᵥ u2))
      (by fun_prop))
    have := (k1.add k2).add k3
    simp only [add_zero] at this
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp only [hR, Rf, Afq, Bfq]
  -- the Lyapunov function
  have hdv : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => dv (x s) xs)
      (dF (growthField (fun _ => 1) m 1 I (x t))) (Ici t) t := by
    intro t ht
    refine hasDerivWithinAt_pi.2 fun i => ?_
    fin_cases i
    · exact (hx.comp 0 ht).sub_const _
    · exact (hx.comp 1 ht).sub_const _
    · exact (hx.comp 2 ht).sub_const _
    · exact (hx.comp 5 ht).sub_const _
    · exact (hx.comp 7 ht).sub_const _
    · exact (hx.comp 4 ht).sub_const _
  have hVnn : ∀ v, 0 ≤ Vq v := fun v =>
    le_trans (mul_nonneg qlow_pos.le (Finset.sum_nonneg fun i _ => sq_nonneg (v i))) (Vq_lower v)
  have hV := tendsto_zero_of_right_deriv_le (f := fun t => Vq (dv (x t) xs))
    (f' := fun t => 2 * ((Qm *ᵥ dv (x t) xs) ⬝ᵥ dF (growthField (fun _ => 1) m 1 I (x t))))
    (g := R) (c := 2 * m) (by positivity)
    (continuous_Vq.comp_continuousOn ((continuous_dv xs).comp_continuousOn hx.continuousOn))
    (fun t ht => hasDerivWithinAt_Vq (hdv t ht))
    (fun t _ => hVnn _)
    (fun t ht => deriv_bound hm hm1 hI hxs (x t) (hnn t ht))
    hRt
  -- every coordinate of `dv` tends to `0`
  have hc : ∀ j : Fin 6, Tendsto (fun t => dv (x t) xs j) atTop (𝓝 0) := by
    intro j
    refine tendsto_of_sq_le hV fun t _ => le_trans ?_ (Vq_lower _)
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => dv (x t) xs i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)) qlow_pos.le
  have c0 := hc 0; have c1 := hc 1; have c2 := hc 2; have c3 := hc 3; have c4 := hc 4
  have c5 := hc 5
  simp only [dv, Matrix.cons_val] at c0 c1 c2 c3 c4 c5
  rw [tendsto_pi_nhds]
  intro i
  rw [← tendsto_sub_nhds_zero_iff]
  fin_cases i
  · exact c0
  · exact c1
  · exact c2
  · change Tendsto (fun t => x t 3 - xs 3) atTop (𝓝 0)
    have := hpE.sub (((((c0.add c1).add c2).add c3).add c4))
    simp only [sub_zero, add_zero] at this
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp only [poolE]
    ring
  · exact c5
  · exact c3
  · change Tendsto (fun t => x t 6 - xs 6) atTop (𝓝 0)
    have := hpI.sub ((c5.add c3).add c4)
    simp only [sub_zero, add_zero] at this
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp only [poolI]
    ring
  · exact c4

/-! ### All dilution rates -/

/-- **Unit rates, every `m > 0` (paper Prop. 9.6), for a given positive equilibrium.** With
`E = 1` and `I ≤ 1`, every trajectory that stays nonnegative converges to `x⋆`. For `m > 1`
this is `contraction`, because `p⋆ + a⋆ ≤ 1` and `r⋆ + y⋆ ≤ I ≤ 1`. -/
theorem unit_converges {m I : ℝ} (hm : 0 < m) (hI : I ≤ 1) {xs : Fin 8 → ℝ}
    (hxs : PositiveSteady (fun _ => 1) m 1 I xs) {x : ℝ → Fin 8 → ℝ}
    (hx : GrowthTrajectory (fun _ => 1) m 1 I x) (hnn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i) :
    Tendsto x atTop (𝓝 xs) := by
  rcases le_or_gt m 1 with hm1 | hm1
  · exact unit_small hm hm1 hI hxs hx hnn
  · refine contraction (fun _ => one_pos) hm hxs ?_ hx hnn
    have hE1 := steady_poolE hm.ne' hxs.2
    have hI1 := steady_poolI hm.ne' hxs.2
    have p := hxs.1
    have := p 0; have := p 1; have := p 2; have := p 3; have := p 4; have := p 5
    have := p 6; have := p 7
    have hα : 1 * xs 3 + 1 * xs 0 ≤ 1 := by linarith
    have hβ : 1 * xs 4 + 1 * xs 6 ≤ 1 := by linarith
    have h0 : 0 ≤ 1 * xs 3 + 1 * xs 0 := by positivity
    have h1 : (1 * xs 3 + 1 * xs 0) * (1 * xs 4 + 1 * xs 6) ≤ 1 := by
      nlinarith [mul_le_mul hα hβ (by positivity) zero_le_one]
    nlinarith

/-- **Unit rates (paper Prop. 9.6).** For all positive rates equal to `1`, `E = 1`,
`0 < I ≤ 1` and every `m > 0`, there is a unique positive equilibrium, and every trajectory
that stays nonnegative converges to it. -/
theorem unit_global {m I : ℝ} (hm : 0 < m) (hI0 : 0 < I) (hI : I ≤ 1) :
    ∃! xs, PositiveSteady (fun _ => 1) m 1 I xs ∧
      ∀ x : ℝ → Fin 8 → ℝ, GrowthTrajectory (fun _ => 1) m 1 I x →
        (∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i) → Tendsto x atTop (𝓝 xs) := by
  obtain ⟨xs, hxs, huniq⟩ := unique_equilibrium (k := fun _ => 1) (fun _ => one_pos) hm one_pos hI0
  exact ⟨xs, ⟨hxs, fun x hx hnn => unit_converges hm hI hxs hx hnn⟩,
    fun ys hys => huniq ys hys.1⟩


end LeanTheory.CRN.Design.Growth.Unit

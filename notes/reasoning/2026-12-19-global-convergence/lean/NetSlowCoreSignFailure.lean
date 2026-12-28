import NetSlowCoreUniformScale
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
open Critical.Cut
variable {b g d f w q t H C D Q T h lo hi : ℝ}
variable {B V β : ℝ}
variable {A K : ℝ}

def chart (k : Nine.Rates) (b g d β : ℝ) (x : Species) :=
  (corrected k b g d β x,x 5)

theorem chart_embedding (hs : Core k m E R S) (proj : PlaneBound S K)
    (sgn : Signs k m E R b g d β S) :
    Topology.IsEmbedding (fun x : S => chart k b g d β x) := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hs.compact
  have cont : Continuous (fun x : S => chart k b g d β x) :=
    (show Continuous (chart k b g d β) by
      unfold chart corrected lag read Cut.total
      fun_prop).comp continuous_subtypeVal
  refine (cont.isClosedEmbedding ?_).isEmbedding
  intro x y eq
  apply (plane_embedding hs proj).injective
  have av : corrected k b g d β x = corrected k b g d β y := congrArg Prod.fst eq
  have ac : (x : Species) 5 = (y : Species) 5 := congrArg Prod.snd eq
  have l := (sgn x x.property y y.property).1
  dsimp only [distance] at l
  rw [av,ac,sub_self,sub_self,abs_zero,zero_add,mul_zero,add_zero] at l
  exact Prod.ext (sub_eq_zero.mp (abs_nonpos_iff.mp l)) ac

set_option maxHeartbeats 1800000 in
theorem sign_all (hk : ∀ i, 0 < k i) (plo : 0 < lo) (phi : 0 < hi) :
    ∃ δ b g d β : ℝ, 0 < δ ∧ 0 < b ∧ 0 < g ∧ 0 < d ∧ 0 < β ∧
      ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
      lo ≤ j 8*E → j 8*E ≤ hi → j 7 < δ → ¬ ClassGlobal j m E R →
      ∀ S, Core j m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W j z) →
        Signs j m E R b g d β S ∧
        Topology.IsEmbedding (fun x : S => chart j b g d β x) := by
  obtain ⟨δ,K,pδ,pK,failures⟩ := plane_all hk plo phi
  obtain ⟨A,C,H,pa,pc,ph,scale⟩ := uniform_scale hk phi
  let d := 1/k 0
  let g := k 1*d/k 2
  let b := k 3*g/k 4
  let β := k 10/(k 9+k 10)
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h9 := hk 9
  have h10 := hk 10
  have pd : 0 < d := by unfold d; positivity
  have pg : 0 < g := by unfold g; positivity
  have pb : 0 < b := by unfold b; positivity
  have pβ : 0 < β := by unfold β; positivity
  let s := max K (shiftCost A H K (b+g+d))
  let B := errorCost A C H K (b+g+d) (k 10)
  have ps : 0 < s := pK.trans_le (le_max_left _ _)
  have pB : 0 < B := by unfold B errorCost; positivity
  let ε := min (1/hi) (min (1/(2*s)) (1/(8*B)))
  have pe : 0 < ε := by unfold ε; positivity
  obtain ⟨σ,pσ,bnd⟩ := plane_limit hk plo phi pe
  refine ⟨min δ σ,b,g,d,β,lt_min pδ pσ,pb,pg,pd,pβ,?_⟩
  intro j hj eq E R m he hr hm hy low cap small fail S hs hw
  obtain ⟨proj,_⟩ := failures j hj eq E R m he hr hm hy low cap
    (small.trans_le (min_le_left _ _)) fail S hs hw
  obtain ⟨r,a⟩ := bnd j hj eq E R m he hr hm hy low cap (small.trans_le (min_le_right _ _)) fail
  simp only [ε,le_min_iff] at r
  obtain ⟨u,v,w⟩ := r
  have n := mul_pos (hj 5) (add_pos hr he)
  have sc := scale j hj eq E R m he hm cap (by linarith only [u,n,hj 6]) a S hs hw
  have e0 : j 0 = k 0 := congrFun eq 0
  have e1 : j 1 = k 1 := congrFun eq 1
  have e2 : j 2 = k 2 := congrFun eq 2
  have e3 : j 3 = k 3 := congrFun eq 3
  have e4 : j 4 = k 4 := congrFun eq 4
  have e9 : j 9 = k 9 := congrFun eq 9
  have e10 : j 10 = k 10 := congrFun eq 10
  have sg : Signs j m E R b g d β S := by
    refine signs hj he hr hm hs pb pg pd pβ ?_ ?_ ?_ ?_ ?_ sc proj ps.le
      (le_max_left _ _) (le_max_right _ _) ?_ ?_ ?_
    · unfold β; rw [div_le_one (add_pos h9 h10)]; linarith only [h9]
    · rw [e0]; unfold d; field_simp
    · rw [e2,e1]; unfold g; field_simp
    · rw [e4,e3]; unfold b; field_simp
    · rw [e9,e10]; unfold β; field_simp
    · have z : j 7 ≤ 1/(2*s) := by linarith only [v,n,hm,hj 6]
      linarith only [(le_div_iff₀ (by positivity : 0 < 2*s)).mp z]
    · have z : 2*(j 5*(R+E)) ≤ 1/(2*s) := by linarith only [v,hm,hj 6,hj 7]
      intro x hx y hy'
      linarith only [(le_div_iff₀ (by positivity : 0 < 2*s)).mp z,
        mul_le_mul_of_nonneg_right (pair_total hj hs hx hy') ps.le]
    rw [e10]
    have z : j 7 ≤ 1/(8*B) := by linarith only [w,n,hm,hj 6]
    change B*j 7 ≤ _
    linarith only [(le_div_iff₀ (by positivity : 0 < 8*B)).mp z]
  exact ⟨sg,chart_embedding hs proj sg⟩

#print axioms chart_embedding
theorem sign_failure (hk : ∀ i, 0 < k i) (plo : 0 < lo) (phi : 0 < hi) :
    ∃ δ b g d β : ℝ, 0 < δ ∧ 0 < b ∧ 0 < g ∧ 0 < d ∧ 0 < β ∧
      ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
      lo ≤ j 8*E → j 8*E ≤ hi → j 7 < δ → ¬ ClassGlobal j m E R →
      ∃ S, Core j m E R S ∧ (m = 0 → ∀ z ∈ S, 0 < Critical.W j z) ∧
        ¬ S.Subsingleton ∧ Signs j m E R b g d β S ∧
        Topology.IsEmbedding (fun x : S => chart j b g d β x) := by
  obtain ⟨δ,b,g,d,β,pδ,pb,pg,pd,pβ,run⟩ := sign_all hk plo phi
  refine ⟨δ,b,g,d,β,pδ,pb,pg,pd,pβ,?_⟩
  intro j hj eq E R m he hr hm hy low cap small fail
  have core : ∃ S, Core j m E R S ∧ (m = 0 → ∀ z ∈ S, 0 < Critical.W j z) ∧
      ¬ S.Subsingleton := by
    by_contra! h
    exact fail (class_global hj he hr hm hy (fun s hs hw => h s hs hw))
  obtain ⟨S,hs,hw,nt⟩ := core
  exact ⟨S,hs,hw,nt,run j hj eq E R m he hr hm hy low cap small fail S hs hw⟩

#print axioms sign_all
#print axioms sign_failure
end SlowCore
end
end GlobalEnvZ.Crossing.Net

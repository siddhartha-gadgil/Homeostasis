import NetSlowCoreCapacityChart
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}

set_option maxHeartbeats 1400000 in
theorem capacity_global (hk : ∀ i, 0 < k i) (pm : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
      j 8*capacity j E R ≤ M*j 7 → j 7 < δ → Cut.ClassGlobal j m E R := by
  obtain ⟨δ,A,C,H,K,D,pδ,pa,pc,ph,pK,pD,run⟩ := capacity_chart hk pm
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
  refine ⟨min δ (min (1/(2*s)) (min (1/(4*D*s)) (1/(8*B)))),by positivity,?_⟩
  intro j hj eq E R m he hr hm hy cap small
  simp only [lt_min_iff] at small
  obtain ⟨l,v,r,w⟩ := small
  by_contra fail
  apply fail
  apply Cut.class_global hj he hr hm hy
  intro S hs hw
  by_contra ns
  obtain ⟨sc,proj,pairs⟩ := run j hj eq E R m he hr hm hy cap l fail S hs hw ns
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
    · linarith only [(lt_div_iff₀ (by positivity : 0 < 2*s)).mp v]
    · intro x hx y hy'
      have bound := (pair_total hj hs hx hy').trans pairs
      linarith only [(lt_div_iff₀ (by positivity : 0 < 4*D*s)).mp r,
        mul_le_mul_of_nonneg_right bound ps.le]
    rw [e10]
    change B*j 7 ≤ _
    linarith only [(lt_div_iff₀ (by positivity : 0 < 8*B)).mp w]
  have emb := chart_embedding hs proj sg
  have pl := mul_pos pK (hj 7)
  have steady (y : Species) (hy' : y ∈ S) : velocity j m E R y = 0 := by
    obtain ⟨z,hz,mem,dz⟩ := hs.lift y hy'
    have con : ∀ t, z t = z 0 := by
      by_contra nc
      have lt (a r : ℝ) (e : z a = z r) (l : a < r) : False :=
        nc (path_fixed hs mem dz (unrepeatable hj hs sg emb mem dz l e))
      exact rigid hj he hr hm hs hw pl proj sg emb mem dz
        (fun a r e => le_antisymm (le_of_not_gt (lt r a e.symm)) (le_of_not_gt (lt a r e)))
    have e : z = fun _ => z 0 := funext con
    have h := dz 0
    rw [hz] at h
    exact h.unique (by rw [e]; exact hasDerivAt_const _ _)
  exact ns (fun u hu v hv => stationary_unique hj he hr hm hs hw hu hv (steady u hu) (steady v hv))


#print axioms capacity_global
end
end GlobalEnvZ.Crossing.Net.SlowCore

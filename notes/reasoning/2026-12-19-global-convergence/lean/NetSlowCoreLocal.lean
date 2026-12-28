import NetSlowCoreDichotomy
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

set_option maxHeartbeats 1600000 in
theorem local_limit {hi ε : ℝ} (hk : ∀ i, 0 < k i) (phi : 0 < hi) (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y j < R) →
      j 8*E ≤ hi → j 7 < δ → ¬ Cut.ClassGlobal j m E R →
      ∀ S, Core j m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W j z) → ¬ S.Subsingleton →
      ∃ F : ℝ, 0 ≤ F ∧ m+j 7+j 6+2*F ≤ ε ∧ poolSize k hi*max m (j 5*E) ≤ j 7 ∧
        ∀ x ∈ S, ∀ y ∈ S, j 5*(x 4+y 3) ≤ F := by
  obtain ⟨C,D,η,pc,pD,pη,supply⟩ := supply_range hk phi
  obtain ⟨A,B,H,_,_,ph,scale⟩ := uniform_scale hk phi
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
  let G := min (1/C) (ε/10)
  have pG : 0 < G := by unfold G; positivity
  let α := min (min η (1/hi)) (min (G/64) (min (G/(2*k 10*C))
    (min (G/64/D) (G/32/(1+H*(b+g+d))))))
  have pa : 0 < α := by unfold α; positivity
  obtain ⟨δ,pδ,run⟩ := exit_small hk phi pa
  refine ⟨δ,pδ,?_⟩
  intro j hj eq E R m he hr hm hy cap small fail S hs hw ns
  obtain ⟨l,a,bnd⟩ := run j hj eq E R m he hr hm hy cap small fail
  have h : m+j 7 ≤ α := by linarith only [l,hj 6]
  simp only [α,le_min_iff] at h a l
  obtain ⟨mob,free⟩ := supply j hj eq E R m he hr hm cap h.1.1 S hs hw
  have sc := scale j hj eq E R m he hm cap h.1.2 bnd S hs hw
  have e0 : j 0 = k 0 := congrFun eq 0
  have e1 : j 1 = k 1 := congrFun eq 1
  have e2 : j 2 = k 2 := congrFun eq 2
  have e3 : j 3 = k 3 := congrFun eq 3
  have e4 : j 4 = k 4 := congrFun eq 4
  have e9 : j 9 = k 9 := congrFun eq 9
  have e10 : j 10 = k 10 := congrFun eq 10
  refine ⟨4*G,by positivity,by linarith only [l.2.1,show G ≤ ε/10 from min_le_right _ _,pe],bnd,?_⟩
  refine local_pairs hj hm he hs hw ns pb pg pd pβ ?_ ?_ ?_ ?_ ?_
    (fun z hz => (sc z hz).output) pc pG mob free ?_ ?_ a.2.1 ?_ ?_ ?_
  · unfold β; rw [div_le_one (add_pos h9 h10)]; linarith only [h9]
  · rw [e0]; unfold d; field_simp
  · rw [e2,e1]; unfold g; field_simp
  · rw [e4,e3]; unfold b; field_simp
  · rw [e9,e10]; unfold β; field_simp
  · exact (le_div_iff₀ pc).mp (min_le_left _ _)
  · linarith only [l.2.1,pG]
  · rw [e10]
    exact (le_div_iff₀ (by positivity : 0 < 2*k 10*C)).mp a.2.2.1
  · rw [mul_comm]
    exact (le_div_iff₀ pD).mp h.2.2.2.1
  exact (le_div_iff₀ (by positivity : 0 < 1+H*(b+g+d))).mp a.2.2.2.2

#print axioms local_limit
end
end GlobalEnvZ.Crossing.Net.SlowCore

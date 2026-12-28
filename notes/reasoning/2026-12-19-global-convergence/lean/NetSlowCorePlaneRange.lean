import NetSlowCorePlaneLow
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

set_option maxHeartbeats 1800000 in
theorem plane_local (hk : ∀ i, 0 < k i) (phi : 0 < hi) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 < L ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 ≤ m → j 8*E ≤ hi →
      ∀ F : ℝ, 0 ≤ F → m+j 7+j 6+2*F ≤ ε →
      ∀ S, Core j m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W j z) →
        (∀ x ∈ S, ∀ y ∈ S, j 5*(x 4+y 3) ≤ F) → PlaneBound S (L*(m+j 7)) := by
  let f := 1/(k 9+k 10)
  let d := (1+k 8*ceiling k*f)/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h5 := hk 5
  have h6 := hk 6
  have h7 := hk 7
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have hc := ceiling_pos hk
  have pf : 0 < f := by unfold f; positivity
  have pd : 0 < d := by unfold d; positivity
  have pg : 0 < g := by unfold g; positivity
  have pb : 0 < b := by unfold b; positivity
  let C := (b+g+d+f)*(b+g)/b
  let Q := 1/(2*(b+g+d+f))
  let T := (4*(b+g)+2*(2*(b+g+d)+f)*hi*C)/Q
  have pc : 0 < C := by unfold C; positivity
  have pQ : 0 < Q := by unfold Q; positivity
  have pT : 0 < T := by unfold T; positivity
  let ε := min (min (1/hi) (b/T)) (min (Q/8) (Q*b/(8*T*k 10)))
  refine ⟨ε,T/b,by unfold ε; positivity,by positivity,?_⟩
  intro j hj eq E R m he hm cap F pF slow S hs hw pairs
  have e0 : j 0 = k 0 := congrFun eq 0
  have e1 : j 1 = k 1 := congrFun eq 1
  have e2 : j 2 = k 2 := congrFun eq 2
  have e3 : j 3 = k 3 := congrFun eq 3
  have e4 : j 4 = k 4 := congrFun eq 4
  have e9 : j 9 = k 9 := congrFun eq 9
  have e10 : j 10 = k 10 := congrFun eq 10
  have scale : j 8*ceiling j = k 8*ceiling k := by
    rw [← scaled_ceiling hj,eq,scaled_ceiling hk]
  have ph := add_pos_of_nonneg_of_pos hm (hj 7)
  have sm : m+j 7 ≤ ε := by linarith only [slow,hj 6,pF]
  have u : ε ≤ Q/8 := (min_le_right _ _).trans (min_le_left _ _)
  simp only [ε,le_min_iff] at sm
  obtain ⟨⟨a,t⟩,_,o⟩ := sm
  have cost : Q*T = 4*(b+g)+2*(2*(b+g+d)+f)*hi*C := by unfold T; field_simp
  rw [div_mul_eq_mul_div]
  refine plane_low hj he hm hs hw rfl pb pg pd pf ?_ ?_ ?_ ?_
    (C := C) (by unfold C; exact le_of_eq (mul_div_cancel₀ _ pb.ne').symm)
    ?_ ?_ pT pQ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e9,e10]; unfold f; field_simp
  · rw [e0,scale]; unfold d; field_simp
  · rw [e2,e1]; unfold g; field_simp
  · rw [e4,e3]; unfold b; field_simp
  · intro x hx y hy
    linarith only [u,slow,hm,pQ,pairs x hx y hy]
  · exact (mul_le_mul_of_nonneg_right cap ph.le).trans (by rw [mul_comm]; exact (le_div_iff₀ phi).mp a)
  · rw [mul_comm]; exact (le_div_iff₀ pT).mp t
  · unfold Q; apply le_of_eq; field_simp
  · linarith only [cost,pb,pg,show 0 < 2*(2*(b+g+d)+f)*hi*C by positivity]
  · linarith only [u,slow,hm,hj 6,pF]
  · rw [e10]
    linarith only [(le_div_iff₀ (by positivity : 0 < 8*T*k 10)).mp o]
  linarith only [cost,pb,pg,mul_le_mul_of_nonneg_right cap (by positivity : 0 ≤ 2*(2*(b+g+d)+f)*C)]

theorem pair_total (hk : ∀ i, 0 < k i) (hs : Core k m E R S) (hx : x ∈ S) (hp : p ∈ S) :
    k 5*(x 4+p 3) ≤ k 5*(R+E) := by
  have a : p 0+p 1+p 2+p 3+p 5+p 7 = E := congrFun (hs.totals p hp) 0
  have r : x 4+x 5+x 6+x 7 = R := congrFun (hs.totals x hx) 1
  have nx := hs.nonneg x hx
  have np := hs.nonneg p hp
  have lim : x 4+p 3 ≤ R+E := by linarith only [a,r,np 0,np 1,np 2,np 5,np 7,nx 5,nx 6,nx 7]
  exact mul_le_mul_of_nonneg_left lim (hk 5).le

theorem plane_range (hk : ∀ i, 0 < k i) (phi : 0 < hi) :
    ∃ ε L : ℝ, 0 < ε ∧ 0 < L ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → j 8*E ≤ hi →
      m+j 7+j 6+2*j 5*(R+E) ≤ ε →
      ∀ S, Core j m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W j z) →
        PlaneBound S (L*(m+j 7)) := by
  obtain ⟨ε,L,pe,pl,run⟩ := plane_local hk phi
  refine ⟨ε,L,pe,pl,?_⟩
  intro j hj eq E R m he hr hm cap slow S hs hw
  apply run j hj eq E R m he hm cap (j 5*(R+E)) (mul_pos (hj 5) (add_pos hr he)).le
    (by linarith only [slow]) S hs hw
  exact fun x hx y hy => pair_total hj hs hx hy

#print axioms plane_local
#print axioms plane_range
end SlowCore
end
end GlobalEnvZ.Crossing.Net

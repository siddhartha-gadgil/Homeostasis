import RadiiAugment
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d L : ℝ} {x p : Species} {S : Set Species}

variable {N t : ℝ}

theorem Shift.global (a : Shift k m M N d L t) (cap : k 10 ≤ m*N) (full : max (M+d) N ≤ L) (he : 0 < E) (hr : 0 < R) :
    Robust.good (k,m,E,R) := by
  have v : Robust.valid (k,m,E,R) := ⟨a.pos,a.growth,he,hr⟩
  obtain ⟨p,hp,_⟩ := Growth.unique_equilibrium a.pos a.growth he hr
  apply Robust.good_of_isolated v
  intro S h x hx y hy
  have eq := a.singleton (Area.of_core h ⟨x,hx⟩) hp (safe_full a.pos a.growth cap _) (fun z hz => full_reserve full (fun i => (hp.1 i).le) ((Area.of_core h ⟨x,hx⟩).nn z hz))
  exact (eq x hx).trans (eq y hy).symm

theorem adjusted (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (scale : firstRate k m ≤ k 10+m)
    (small : 2*(k 0*(k 0+k 1)+k 1*firstRate k m) ≤ m^2) :
    Shift k m (firstRate k m/m) (secondRate k m/m) ((delivery k m)/((delivery k m)+k 7+m))
      (max (firstRate k m/m+(delivery k m)/((delivery k m)+k 7+m)) (secondRate k m/m)) (k 10/k 0) := by
  have o := hk 10
  have a := hk 0
  have b := hk 1
  have p : 0 < firstRate k m := by
    have := delivery_pos hk hm
    have := hk 7
    unfold firstRate serial
    positivity
  have q : secondRate k m = k 10 := max_eq_left (by linarith)
  refine ⟨frame hk hm,div_mul_cancel₀ _ a.ne',?_,?_⟩
  · rw [q]
    apply div_lt_div_of_pos_left o a
    by_contra! hi
    linarith only [small,mul_pos b p,mul_pos a b,pow_le_pow_left₀ hm.le hi 2,sq_pos_of_pos hm]
  rw [q]
  field_simp
  linarith only [small]

theorem cancellation (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (scale : firstRate k m ≤ k 10+m)
    (small : 2*(k 0*(k 0+k 1)+k 1*firstRate k m) ≤ m^2)
    (he : 0 < E) (hr : 0 < R) : Robust.good (k,m,E,R) :=
  (adjusted hk hm scale small).global
    (by rw [mul_div_cancel₀ _ hm.ne']; exact le_max_left _ _) le_rfl he hr

theorem fast_removal (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (speed : 2*m ≤ k 10) (release : 2*k 0 = m)
    (binding : 4*k 1*(k 10+m/2) ≤ m^2)
    (limit : (delivery k m) ≤ k 10 ∨ k 7 ≤ k 10)
    (he : 0 < E) (hr : 0 < R) :
    Robust.good (k,m,E,R) ∧ m^2 < 2*(k 0*secondRate k m+k 1*firstRate k m) := by
  have f := delivery_pos hk hm
  have j := hk 7
  have o := hk 10
  have b := hk 1
  have p : firstRate k m ≤ k 10 := by
    unfold firstRate serial
    apply max_le
    · rw [div_le_iff₀ (by positivity)]
      rcases limit with h|h
      · linarith only [mul_le_mul_of_nonneg_right h j.le,mul_pos o f,mul_pos o hm]
      linarith only [mul_le_mul_of_nonneg_left h f.le,mul_pos o j,mul_pos o hm]
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_pos o hm]
  constructor
  · apply cancellation hk hm (by linarith) _ he hr
    rw [show k 0 = m/2 by linarith]
    linarith only [binding,mul_le_mul_of_nonneg_left p b.le]
  rw [show secondRate k m = k 10 from max_eq_left (by linarith)]
  have pp : 0 < firstRate k m := by unfold firstRate serial; positivity
  linarith only [mul_pos b pp,mul_le_mul_of_nonneg_left speed hm.le,
    congrArg (fun x => x*k 10) release,sq_pos_of_pos hm]

#print axioms Shift.global
#print axioms adjusted
#print axioms cancellation
#print axioms fast_removal
end
end GlobalEnvZ.Width.Radii

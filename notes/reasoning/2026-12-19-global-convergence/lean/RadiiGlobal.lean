import RadiiCore
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d L : ℝ} {x p : Species} {S : Set Species}

variable {N : ℝ}

theorem Test.global (t : Test k m M N d L) (he : 0 < E) (hr : 0 < R) :
    Robust.good (k,m,E,R) := by
  have v : Robust.valid (k,m,E,R) := ⟨t.pos,t.growth,he,hr⟩
  obtain ⟨p,hp,_⟩ := Growth.unique_equilibrium t.pos t.growth he hr
  apply Robust.good_of_isolated v
  intro S h x hx y hy
  have eq := t.singleton (Area.of_core h ⟨x,hx⟩) hp
  exact (eq x hx).trans (eq y hy).symm

def serial (k : Nine.Rates) (m : ℝ) := delivery k m*k 7/(delivery k m+k 7+m)

def firstRate (k : Nine.Rates) (m : ℝ) :=
  max (serial k m) (k 7*k 10/(k 7+m))

def secondRate (k : Nine.Rates) (m : ℝ) :=
  max (k 10) (firstRate k m-m)

theorem frame (hk : ∀ i, 0 < k i) (hm : 0 < m)
    : Frame k m (firstRate k m/m) (secondRate k m/m) ((delivery k m)/((delivery k m)+k 7+m))
      (max (firstRate k m/m+(delivery k m)/((delivery k m)+k 7+m)) (secondRate k m/m)) := by
  have f := delivery_pos hk hm
  have j := hk 7
  have o := hk 10
  let P := firstRate k m
  let Q := secondRate k m
  let t := (delivery k m)/((delivery k m)+k 7+m)
  have po : k 10 ≤ Q := le_max_left _ _
  have pm : P-m ≤ Q := le_max_right _ _
  have p : 0 < P := lt_of_lt_of_le (by positivity : 0 < (delivery k m)*k 7/((delivery k m)+k 7+m)) (le_max_left _ _)
  have q := o.trans_le po
  have a : k 7*t ≤ P := by
    unfold t
    rw [← mul_div_assoc,mul_comm (k 7)]
    exact le_max_left _ _
  have b : k 7*k 10 ≤ P*(k 7+m) := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  have e : t*((delivery k m)+k 7+m) = (delivery k m) := div_mul_cancel₀ _ (by positivity)
  have ep : m*(P/m) = P := by field_simp
  have eq : m*(Q/m) = Q := by field_simp
  refine ⟨hk,hm,div_pos p hm,by positivity,le_trans (le_add_of_nonneg_right (by positivity)) (le_max_left _ _),
    (div_le_one (by positivity)).mpr (by linarith),?_,?_,?_,div_pos q hm,?_⟩
  · change (delivery k m)*(1-t) ≤ m*(P/m+t)
    linarith only [a,e,ep]
  · change k 7*(max (P/m+t) (Q/m)-P/m) ≤ m*(P/m)
    rw [ep]
    rcases max_choice (P/m+t) (Q/m) with u|u
    · rw [u]; linarith only [a]
    rw [u]
    apply le_of_mul_le_mul_left _ hm
    have v : k 7*Q ≤ P*(k 7+m) := by
      change k 7*max (k 10) (P-m) ≤ _
      rcases max_choice (k 10) (P-m) with g|g
      · rwa [g]
      rw [g]
      linarith only [mul_pos j hm,mul_pos p hm]
    linarith only [v,congrArg (fun x => k 7*x) ep,congrArg (fun x => k 7*x) eq]
  · exact Or.inl (po.trans eq.ge)
  · apply le_of_mul_le_mul_left _ hm
    change m*(P/m) ≤ m*(Q/m+1)
    linarith only [ep,eq,pm]

theorem criterion (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (h : 2*(k 0*secondRate k m+k 1*firstRate k m) ≤ m^2) :
    Test k m (firstRate k m/m) (secondRate k m/m) ((delivery k m)/((delivery k m)+k 7+m))
      (max (firstRate k m/m+(delivery k m)/((delivery k m)+k 7+m)) (secondRate k m/m)) := by
  refine ⟨frame hk hm,?_,le_rfl,?_⟩
  · rw [mul_div_cancel₀ _ hm.ne']; exact le_max_left _ _
  let P := firstRate k m
  let Q := secondRate k m
  have ep : m*(P/m) = P := by field_simp
  have eq : m*(Q/m) = Q := by field_simp
  apply le_of_mul_le_mul_left _ hm
  change m*(2*(k 0*(Q/m)+k 1*(P/m))) ≤ m*m
  change 2*(k 0*Q+k 1*P) ≤ m^2 at h
  linarith only [h,congrArg (fun x => k 1*x) ep,congrArg (fun x => k 0*x) eq]

theorem all_totals (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (h : 2*(k 0*secondRate k m+k 1*firstRate k m) ≤ m^2)
    (he : 0 < E) (hr : 0 < R) : Robust.good (k,m,E,R) :=
  (criterion hk hm h).global he hr

#print axioms Test.global
#print axioms criterion
#print axioms all_totals
end
end GlobalEnvZ.Width.Radii

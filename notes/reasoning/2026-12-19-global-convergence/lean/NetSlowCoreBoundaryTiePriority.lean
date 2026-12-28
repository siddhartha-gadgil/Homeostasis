import NetSlowCoreBoundaryTieCompact
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
namespace Envelope
variable {ι : Type} [Fintype ι]

variable {X : Type} [MetricSpace X] {K : Set X}

theorem priority (hc : IsCompact K) (w d : ι → X → ℝ) (cw : ∀ i, Continuous (w i))
    (cd : ∀ i, Continuous (d i)) (nw : ∀ x ∈ K, ∀ i, 0 ≤ w i x)
    (pos : ∀ x ∈ K, ∃ i, 0 < w i x) (weak : ι)
    (hit : ∀ x ∈ K, ∀ i, (∀ j, w j x ≤ w i x) →
      d i x < 0 ∨ (i = weak ∧ ∃ j, j ≠ weak ∧ w j x = w i x)) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∀ x ∈ K, ∀ i, (∀ j, c j*w j x ≤ c i*w i x) →
      0 < c i*w i x ∧ d i x < 0 := by
  classical
  have g : ∀ᶠ n : ℕ in atTop, ∀ i, i ≠ weak → ∀ x ∈ K,
      (∀ j, w j x ≤ (1+1/((n:ℝ)+1))*w i x) → d i x < 0 := by
    apply eventually_all.mpr
    intro i
    by_cases e : i = weak
    · exact Eventually.of_forall fun _ h => (h e).elim
    exact (margin hc w d cw cd i (fun x hx m =>
      (hit x hx i m).resolve_right fun h => e h.1)).mono fun _ h _ => h
  obtain ⟨n,h⟩ := g.exists
  let r := 1+1/((n:ℝ)+1)
  have pr : 1 < r := by unfold r; simp; positivity
  let c (i : ι) := if i = weak then (1:ℝ) else r
  have ge (i) : 1 ≤ c i := by unfold c; split <;> linarith
  have pc (i) := zero_lt_one.trans_le (ge i)
  refine ⟨c,pc,?_⟩
  intro x hx i mx
  obtain ⟨l,pl⟩ := pos x hx
  have p := (mul_pos (pc l) pl).trans_le (mx l)
  refine ⟨p,?_⟩
  have m (j) := (le_mul_of_one_le_left (nw x hx j) (ge j)).trans (mx j)
  by_cases ei : i = weak
  · subst i
    simp [c] at p mx m
    rcases hit x hx weak m with neg|⟨_,j,ne,eq⟩
    · exact neg
    have a := mx j
    rw [ite_eq_right ne,eq] at a
    exact (not_lt_of_ge a (lt_mul_of_one_lt_left p pr)).elim
  exact h i ei x hx (by simpa [c,ei,r] using m)

end Envelope
end Rim
#print axioms Rim.Envelope.priority
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

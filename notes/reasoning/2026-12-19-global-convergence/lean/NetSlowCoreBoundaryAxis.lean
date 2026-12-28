import NetSlowCoreBoundaryNear
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor

def weights (k : Nine.Rates) := (ratio k,τ k,β k)

def stock (a : ℝ × ℝ × ℝ) (x : Species) :=
  (1+a.1)*x 0 + x 1 + a.2.1*x 2 + x 5 + (1+a.1+a.2.2)*x 7 + x 4

theorem weights_cont (hk : ∀ i, 0 < k i) : ContinuousAt weights k := by
  have a := (mul_pos (hk 1) (add_pos (hk 3) (hk 4))).ne'
  have b := (add_pos (hk 3) (hk 4)).ne'
  have c := (add_pos (hk 9) (hk 10)).ne'
  unfold weights ratio τ β
  fun_prop (disch := assumption)

theorem moving_axis (hk : ∀ i, 0 < k i) (v : Profile k E) :
    ∃ δ > (0:ℝ), ∀ᶠ l in 𝓝 k, ∀ d : Species, ‖d‖ = 1 → envzCons d = 0 →
      v.B δ d d ≤ 0 → 0 < d 0 * Critical.W l d ∧ d 6 * Critical.W l d < 0 := by
  obtain ⟨δ,pd,axis⟩ := v.open_axis hk
  let D := unit ∩ {d | v.B δ d d ≤ 0}
  have c : Continuous (fun d => v.B δ d d) := by unfold Profile.B Critical.pair Critical.W; fun_prop
  have cp : IsCompact D := compact_unit.inter_right (isClosed_le c continuous_const)
  let f := fun q : (ℝ × ℝ × ℝ) × Species =>
    max (-(q.2 0 * stock q.1 q.2)) (q.2 6 * stock q.1 q.2)
  have cf : Continuous f := by unfold f stock; fun_prop
  have ev := Robust.uniform_near (x := weights k) cp f cf (by
    intro d hd
    have u := axis d (by simpa using hd.1.1) hd.1.2 hd.2
    exact max_lt (neg_neg_of_pos u.1) u.2)
  refine ⟨δ,pd,?_⟩
  filter_upwards [(weights_cont hk).eventually ev] with l hl d nd td bd
  have u := max_lt_iff.mp (hl d ⟨⟨by simpa using nd,td⟩,bd⟩)
  exact ⟨neg_neg_iff_pos.mp u.1,u.2⟩

#print axioms moving_axis
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

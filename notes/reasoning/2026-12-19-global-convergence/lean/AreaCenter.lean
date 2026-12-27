import FaceGlobal
import AreaPhysical
import RobustLimit
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
open Priced.Equal (rates)
noncomputable section

variable {b I J l m E R : ℝ} {S : Set Species}


variable {k : Nine.Rates}

theorem center (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (e : EqualSeven k) : Across k m := by
  have f := hk 4
  apply scale_across (inv_pos.mpr f)
  rw [normalize hk e]
  apply across_of_cover (by norm_num : (1:ℝ) ≤ 50) Priced.Face.fiftieth (div_pos (hk 5) f)
    (div_pos (hk 6) f) (div_pos (hk 7) f) (div_pos (hk 8) f) (mul_pos (inv_pos.mpr f) hm)
  rcases le_total (k 7/k 4) (3/100) with h|h
  · exact .inl h
  exact .inr (.inl (by linarith [div_pos (hk 6) f]))

theorem center_global (hk : ∀ i, 0 < k i) (e : EqualSeven k)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R) (closed : m = 0 → k 4/k 8 < R) :
    ∃ x, Growth.PositiveSteady k m E R x ∧ envzCons x = ![E,R] ∧
      Chemical.Stable k m E R x := by
  rcases hm.eq_or_lt with h|h
  · subst m
    have f := hk 4
    have c := inv_pos.mpr f
    have hy : 1/(k 8/k 4) < R := by simpa [one_div] using closed rfl
    obtain ⟨x,hx,tx,_,stable⟩ := Priced.Dual.closed_transfer (div_pos (hk 5) f)
      (div_pos (hk 6) f) (div_pos (hk 7) f) (div_pos (hk 8) f) he hy
    rw [← normalize hk e] at hx stable
    refine ⟨x,⟨hx.1,?_⟩,tx,scale_stability c (by rwa [mul_zero])⟩
    have a : velocity ((k 4)⁻¹ • k) ((k 4)⁻¹*0) E R x = 0 := by
      rw [mul_zero]
      exact funext hx.2
    rw [scale_field,smul_eq_zero] at a
    exact fun i => congrFun (a.resolve_left c.ne') i
  obtain ⟨x,hx⟩ := Growth.equilibrium_exists hk h he hr
  exact ⟨x,hx,Critical.equilibrium_totals h x hx.2,center hk h e E R x hx⟩

theorem center_radius {K : Set Robust.Params} (hc : IsCompact K)
    (h : ∀ p ∈ K, Robust.valid p ∧ EqualSeven p.1) :
    ∃ ε > 0, ∀ p ∈ K, ∀ q : Robust.Params, dist q p < ε → Robust.valid q ∧ Robust.good q := by
  apply Robust.compact_radius hc
  intro p hp
  obtain ⟨v,e⟩ := h p hp
  obtain ⟨x,hx⟩ := Growth.equilibrium_exists v.1 v.2.1 v.2.2.1 v.2.2.2
  exact ⟨v,x,hx,center v.1 v.2.1 e _ _ x hx⟩

#print axioms center
#print axioms center_global
#print axioms center_radius
end
end GlobalEnvZ.Area

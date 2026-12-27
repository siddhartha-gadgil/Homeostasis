import AreaPeak
import Mathlib.Topology.Maps.Proper.Basic

namespace GlobalEnvZ.Area
open Nine Set Filter Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {S : Set X} {d : X → X → ℝ} {r : ℝ}

/-- The reference point in the compact set is free to move with the comparison orbit. -/
def tube (S : Set X) (d : X → X → ℝ) (r : ℝ) : Set X :=
  {y | ∃ x ∈ S, d x y ≤ r}

theorem tube_closed (hs : IsCompact S) (hd : Continuous (Function.uncurry d)) :
    IsClosed (tube S d r) := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hs
  have h : IsClosed {p : S × X | d p.1 p.2 ≤ r} :=
    isClosed_le (hd.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)) continuous_const
  convert isClosedMap_snd_of_compactSpace _ h using 1
  ext y
  simp [tube,Set.mem_image]

theorem tube_induction {T : Set X} (ht : IsClosed T) {z : ℝ → X}
    (hz : ContinuousOn z (Ici 0)) (h0 : z 0 ∈ T)
    (step : ∀ t, 0 ≤ t → z t ∈ T → ∀ᶠ u in 𝓝[>] t, z u ∈ T) :
    ∀ t, 0 ≤ t → z t ∈ T := by
  intro t ht'
  have c : IsClosed (z ⁻¹' T ∩ Icc 0 t) := by
    rw [inter_comm]
    exact (hz.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc ht
  exact c.Icc_subset_of_forall_mem_nhdsWithin h0 (fun u hu => step u hu.2.1 hu.1)
    (show t ∈ Icc 0 t from ⟨ht',le_rfl⟩)

/-- A compact set with an inward-pointing tube separated from the target
cannot meet the closure of the target's basin. -/
theorem exclude_basin {B : Set X} {p : X} (hs : IsCompact S)
    (hd : Continuous (Function.uncurry d)) (hr : 0 < r)
    (zero : ∀ x ∈ S, d x x = 0) (sep : ∀ x ∈ S, r < d x p)
    (paths : ∀ y ∈ B, ∃ z : ℝ → X, z 0 = y ∧ ContinuousOn z (Ici 0) ∧
      Tendsto z atTop (𝓝 p) ∧
      ∀ t, 0 ≤ t → ∀ x ∈ S, d x (z t) = r →
        ∀ᶠ u in 𝓝[>] t, z u ∈ tube S d r) :
    Disjoint S (closure B) := by
  rw [Set.disjoint_left]
  intro x hx hcl
  have hc : Continuous (d x) := hd.comp (continuous_const.prodMk continuous_id)
  obtain ⟨y,hy,hyB⟩ := mem_closure_iff.mp hcl {y | d x y < r}
    (isOpen_lt hc continuous_const) (show d x x < r by rw [zero x hx]; exact hr)
  obtain ⟨z,hz,c,lim,inward⟩ := paths y hyB
  have closed := tube_closed (r := r) hs hd
  have h0 : z 0 ∈ tube S d r := ⟨x,hx,by rw [hz]; exact le_of_lt hy⟩
  have step (t : ℝ) (ht : 0 ≤ t) (h : z t ∈ tube S d r) :
      ∀ᶠ u in 𝓝[>] t, z u ∈ tube S d r := by
    obtain ⟨w,hw,hw'⟩ := h
    rcases hw'.eq_or_lt with he|hl
    · exact inward t ht w hw he
    have ct : Continuous (d w) := hd.comp (continuous_const.prodMk continuous_id)
    have td : Tendsto z (𝓝[>] t) (𝓝 (z t)) :=
      (c t ht).mono (fun _ hu => ht.trans (le_of_lt hu))
    filter_upwards [(ct.continuousAt.tendsto.comp td).eventually (gt_mem_nhds hl)]
      with u hu using ⟨w,hw,le_of_lt hu⟩
  obtain ⟨w,hw,hw'⟩ := closed.mem_of_tendsto lim
    ((eventually_ge_atTop 0).mono (fun t ht => tube_induction closed c h0 step t ht))
  exact (sep w hw).not_ge hw'

#print axioms exclude_basin

end
end GlobalEnvZ.Area

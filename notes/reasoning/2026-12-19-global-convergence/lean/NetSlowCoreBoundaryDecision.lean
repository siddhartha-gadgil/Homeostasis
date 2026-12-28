import NetSlowCoreBoundarySchedule
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor
variable {D : Set Robust.Params} {z : ℝ → Species}

theorem quiet {T : Finset ℝ} (nt : ∀ t ∈ T, 0 ≤ t) {ε : ℝ} (pe : 0 < ε)
    (lim : Tendsto z atTop (𝓝 p)) :
    ∀ᶠ b in atTop, ¬excursions k m p z T ε b s := by
  have g := (Crossing.cont (k := k) (s := s) (p := p)).continuousAt.tendsto.comp lim
  have e : Crossing.signal k p s p < ε := by simpa [Crossing.signal] using pe
  obtain ⟨u,hu⟩ := eventually_atTop.mp (g.eventually (gt_mem_nhds e))
  filter_upwards [eventually_ge_atTop u] with b hb h
  obtain ⟨t,ht,a⟩ := h.1
  exact a.not_ge (le_of_lt (hu _ (hb.trans (le_add_of_nonneg_right (nt t ht)))))

theorem detector (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > (0:ℝ),
      ∀ {k : Nine.Rates} {m E R : ℝ} {p : Species} {z : ℝ → Species},
        (k,m,E,R) ∈ D → (m = 0 → Growth.Y k < R) →
        Growth.PositiveSteady k m E R p → envzCons p = ![E,R] →
        Sensor.admissible m E R (z 0) →
        (∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t) →
        ∀ᶠ b in atTop, (¬Tendsto z atTop (𝓝 p) ↔
          excursions k m p z T ε b 1 ∧ excursions k m p z T ε b (-1)) := by
  classical
  obtain ⟨A,na,e,pe,j⟩ := schedule hc hv one_ne_zero
  obtain ⟨B,nb,d,pd,o⟩ := schedule hc hv (s := -1) (by norm_num)
  have nt : ∀ t ∈ A ∪ B, 0 ≤ t := fun t ht => (Finset.mem_union.mp ht).elim (na t) (nb t)
  refine ⟨A ∪ B,nt,min e d,lt_min pe pd,?_⟩
  intro k m E R p z hd hy hp tp start dz
  by_cases h : Tendsto z atTop (𝓝 p)
  · filter_upwards [quiet (k := k) (m := m) (s := 1) nt (lt_min pe pd) h] with b hb
    exact ⟨fun bad => (bad h).elim,fun a => (hb a.1).elim⟩
  have fail : Failure k m E R p z := ⟨hv _ hd,hy,hp,tp,start,dz,h⟩
  filter_upwards [j hd fail,o hd fail] with b jb ob
  exact ⟨fun _ => ⟨jb.mono Finset.subset_union_left (min_le_left _ _),
    ob.mono Finset.subset_union_right (min_le_right _ _)⟩,fun _ => h⟩

#print axioms quiet
#print axioms detector
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

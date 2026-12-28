import NetSlowCoreBoundaryDonorMoves
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Five
open Sensor
def indices : Set (Fin 8) := {1,2,5,6,7}

theorem moves {i : Fin 8} (hi : i ∈ indices) : varies (fun x => x i) := by
  simp only [indices,Set.mem_insert_iff,Set.mem_singleton_iff] at hi
  rcases hi with a|a|rfl|rfl|rfl
  · exact Donor.moves (.inl a)
  · exact Donor.moves (.inr a)
  · exact Transfer.moves
  · exact free_varies
  rintro ⟨k,m,E,R,p⟩ S ⟨c,ne⟩ h y
  obtain ⟨x,hx⟩ := ne
  obtain ⟨_,hk,hm,he,hp,tp,_⟩ := h x hx
  have out : p ∉ S := fun a => (h p a).2.2.2.2.2.2.2 rfl
  have hw : m = 0 → ∀ w ∈ S, 0 < Critical.W k w :=
    fun e w i => (h w i).2.2.2.2.2.2.1 e
  obtain ⟨l,hl,a⟩ := core_joint hk hm he hp tp c ⟨x,hx⟩ hw out one_ne_zero
  obtain ⟨r,hr,b⟩ := core_joint hk hm he hp tp c ⟨x,hx⟩ hw out (s := -1) (by norm_num)
  by_contra! bad
  linarith only [bad l hl,bad r hr,(lt_min_iff.mp a).1,(lt_min_iff.mp b).1]

variable {z : ℝ → Species}

theorem limit {i : Fin 8} (hi : i ∈ indices) (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y k < R) (hp : Growth.PositiveSteady k m E R p)
    (tp : envzCons p = ![E,R]) (start : Sensor.admissible m E R (z 0))
    (dz : ∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t)
    {y : ℝ} (lim : Tendsto (fun t => z t i) atTop (𝓝 y)) :
    Tendsto z atTop (𝓝 p) ∧ y = p i := by
  have l : Tendsto z atTop (𝓝 p) := by
    by_contra bad
    exact no_flat ⟨⟨hk,hm,he,hr⟩,hy,hp,tp,start,dz,bad⟩ _ (continuous_apply i) (moves hi) lim
  exact ⟨l,tendsto_nhds_unique lim ((continuous_apply i).continuousAt.tendsto.comp l)⟩


variable {D : Set Robust.Params}
theorem uniform_readings (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > (0:ℝ),
      ∀ {k : Nine.Rates} {m E R : ℝ} {p : Species} {z : ℝ → Species},
        (k,m,E,R) ∈ D → (m = 0 → Growth.Y k < R) →
        Growth.PositiveSteady k m E R p → envzCons p = ![E,R] →
        Sensor.admissible m E R (z 0) →
        (∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t) →
        ∀ᶠ b in atTop, ∀ i ∈ indices, (Tendsto z atTop (𝓝 p) ↔
            ∀ t ∈ T, dist (z (b+t) i) (z b i) ≤ ε) := by
  have c : Continuous (Function.uncurry (fun (i : Fin 8) (x : Species) => x i)) :=
    continuous_prod_of_discrete_left.mpr fun i => continuous_apply i
  obtain ⟨T,nt,e,pe,test⟩ := change_test hc hv (Set.toFinite indices).isCompact
    (fun i x => x i) c (fun _ hi => moves hi)
  refine ⟨T,nt,e,pe,?_⟩
  intro k m E R p z hd hy hp tp start dz
  by_cases h : Tendsto z atTop (𝓝 p)
  · obtain ⟨B,hB⟩ := Metric.tendsto_atTop.mp h (e/2) (by positivity)
    filter_upwards [eventually_ge_atTop B] with b hb i _
    refine ⟨fun _ t ht => (dist_le_pi_dist _ _ i).trans ?_,fun _ => h⟩
    linarith only [hB b hb,hB (b+t) (hb.trans (le_add_of_nonneg_right (nt t ht))),
      dist_triangle_right (z (b+t)) (z b) p]
  filter_upwards [test hd ⟨hv _ hd,hy,hp,tp,start,dz,h⟩] with b hb i hi
  obtain ⟨t,ht,a⟩ := hb i hi
  exact ⟨fun r => (h r).elim,fun r => (a.not_ge (r t ht)).elim⟩


end Five
#print axioms Five.limit
#print axioms Five.uniform_readings
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

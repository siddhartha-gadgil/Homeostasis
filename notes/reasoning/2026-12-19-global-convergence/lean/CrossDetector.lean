import CrossDwell
namespace GlobalEnvZ.Crossing
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Flat Sensor
variable {z : ℝ → Species} {K : Set Species}


def episode (k : Nine.Rates) (p : Species) (z : ℝ → Species) (T : Finset ℝ)
    (ε d b s : ℝ) :=
  ∃ t ∈ T, ∀ u ∈ Icc (b+t) (b+t+d), ε < s*(z u 7-p 7) ∧ ε < s*(flux k (z u)-flux k p)

theorem crossings (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > (0:ℝ), ∃ d > (0:ℝ),
      ∀ z : ℝ → Species, 0 ≤ z 0 →
        (∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t) →
        ¬Tendsto z atTop (𝓝 p) →
        ∀ᶠ b in atTop, episode k p z T ε d b 1 ∧ episode k p z T ε d b (-1) := by
  classical
  obtain ⟨A,ha,e,pe,u,pu,a⟩ := dwell hk hm he hr hp (s := 1) one_ne_zero
  obtain ⟨B,hb,f,pf,v,pv,c⟩ := dwell hk hm he hr hp (s := -1) (by norm_num)
  refine ⟨A ∪ B,fun t ht => (Finset.mem_union.mp ht).elim (ha t) (hb t),
    min e f,lt_min pe pf,min u v,lt_min pu pv,?_⟩
  intro z hz hd bad
  obtain ⟨w,_,_,nw,uniq⟩ := initial_value k m E R hk hm.le he hr _ hz
  have r : Run k m E R z := ⟨fun t ht => by rw [uniq z rfl hd ht]; exact nw _ ht,hd⟩
  filter_upwards [a z r bad,c z r bad] with b ab cb
  obtain ⟨t,ht,lt⟩ := ab
  obtain ⟨l,hl,ll⟩ := cb
  refine ⟨⟨t,Finset.mem_union_left _ ht,fun i hi => ?_⟩,⟨l,Finset.mem_union_right _ hl,fun i hi => ?_⟩⟩
  · exact lt_min_iff.mp ((min_le_left e f).trans_lt
      (lt i ⟨hi.1,hi.2.trans (add_le_add le_rfl (min_le_left _ _))⟩))
  exact lt_min_iff.mp ((min_le_right e f).trans_lt
    (ll i ⟨hi.1,hi.2.trans (add_le_add le_rfl (min_le_right _ _))⟩))

#print axioms crossings

/-- The measured deviations may come from either channel at any delayed sample. -/
def reliable (k : Nine.Rates) (p : Species) (z : ℝ → Species) (T : Finset ℝ)
    (ε d b : ℝ) (a : ℝ → ℝ) :=
  ∀ t ∈ T, ∃ u ∈ Icc (b+t) (b+t+d),
    |a t - (z u 7-p 7)| ≤ ε ∨ |a t - (flux k (z u)-flux k p)| ≤ ε

theorem detector (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > (0:ℝ), ∃ d > (0:ℝ),
      ∀ z : ℝ → Species, 0 ≤ z 0 →
        (∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t) →
        ∀ᶠ b in atTop, ∀ a, reliable k p z T (ε/2) d b a →
          (Tendsto z atTop (𝓝 p) ↔ ∀ t ∈ T, a t ≤ ε) ∧
          (Tendsto z atTop (𝓝 p) ↔ ∀ t ∈ T, -ε ≤ a t) := by
  obtain ⟨T,nt,e,pe,d,pd,c⟩ := crossings hk hm he hr hp
  refine ⟨T,nt,e/2,half_pos pe,d,pd,?_⟩
  intro z hz hd
  by_cases l : Tendsto z atTop (𝓝 p)
  · have cf : Continuous (flux k) := by unfold flux; fun_prop
    obtain ⟨A,hA⟩ := Metric.tendsto_atTop.mp ((continuous_apply (A := fun _ : Fin 8 => ℝ) 7).continuousAt.tendsto.comp l)
      (e/4) (by positivity)
    obtain ⟨B,hB⟩ := Metric.tendsto_atTop.mp (cf.continuousAt.tendsto.comp l) (e/4) (by positivity)
    filter_upwards [eventually_ge_atTop A,eventually_ge_atTop B] with b ba bb a r
    have both (t) (ht : t ∈ T) : - (e/2) ≤ a t ∧ a t ≤ e/2 := by
      obtain ⟨u,hu,err⟩ := r t ht
      have bu := (le_add_of_nonneg_right (nt t ht)).trans hu.1
      have v : dist (z u 7) (p 7) < e/4 := hA _ (ba.trans bu)
      have w : dist (flux k (z u)) (flux k p) < e/4 := hB _ (bb.trans bu)
      rw [Real.dist_eq,abs_lt] at v w
      rcases err with err|err <;> rw [abs_le] at err <;> constructor <;> linarith
    exact ⟨iff_of_true l (fun t h => (both t h).2),iff_of_true l (fun t h => (both t h).1)⟩
  filter_upwards [c z hz hd l] with b h a r
  constructor
  · apply iff_of_false l
    intro quiet
    obtain ⟨t,ht,up⟩ := h.1
    obtain ⟨u,hu,err⟩ := r t ht
    rcases err with err|err <;> rw [abs_le] at err <;> linarith only [up u hu,err,quiet t ht,pe]
  apply iff_of_false l
  intro quiet
  obtain ⟨t,ht,dn⟩ := h.2
  obtain ⟨u,hu,err⟩ := r t ht
  rcases err with err|err <;> rw [abs_le] at err <;> linarith only [dn u hu,err,quiet t ht,pe]

#print axioms detector

end
end GlobalEnvZ.Crossing

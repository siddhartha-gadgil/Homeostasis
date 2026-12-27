import NetLate
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


open Flat Sensor
variable {z : ℝ → Species}

/-- The comparison time need only tend to infinity. -/
theorem criterion (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (hp : Growth.PositiveSteady k m E R p) (hs : s ≠ 0) (r : Run k m E R z)
    (u d : ℝ → ℝ) (hu : Tendsto u atTop atTop)
    (hd : ∀ᶠ t in atTop, d t ∈ Icc 0 m) :
    Tendsto z atTop (𝓝 p) ↔ ∀ ε > (0:ℝ), ∀ᶠ t in atTop,
      s*(net k (z t)-net k p) ≤ ε+d t*(s*(z (u t) 7-p 7)) := by
  constructor
  · intro h ε hε
    have cf : Continuous (fun v : Species => s*(net k v-net k p)) := by unfold net; fun_prop
    have cg : Continuous (fun v : Species => m*(s*(v 7-p 7))) := by fun_prop
    have hf := (cf.continuousAt.tendsto.comp h).eventually
      (gt_mem_nhds (show s*(net k p-net k p) < ε/2 by simpa using half_pos hε))
    have hg := (cg.continuousAt.tendsto.comp (h.comp hu)).eventually
      (lt_mem_nhds (show -(ε/2) < m*(s*(p 7-p 7)) by simpa using half_pos hε))
    filter_upwards [hf,hg,hd] with t a b c
    change s*(net k (z t)-net k p) < ε/2 at a
    change -(ε/2) < m*(s*(z (u t) 7-p 7)) at b
    rcases le_total 0 (s*(z (u t) 7-p 7)) with v|v
    · linarith only [a,hε,mul_nonneg c.1 v]
    linarith only [a,b,mul_le_mul_of_nonpos_right c.2 v]
  intro h
  by_contra bad
  obtain ⟨ε,hε,T,hT⟩ := late_flux hk hm he hp hs r bad
  obtain ⟨b,hb⟩ := eventually_atTop.mp
    (((h ε hε).and hd).and (hu.eventually (eventually_ge_atTop T)))
  obtain ⟨t,ht,l⟩ := hT b
  obtain ⟨⟨a,c⟩,v⟩ := hb t ht
  exact (l (u t) v (d t) c).not_ge a

#print axioms criterion
end
end GlobalEnvZ.Crossing.Net

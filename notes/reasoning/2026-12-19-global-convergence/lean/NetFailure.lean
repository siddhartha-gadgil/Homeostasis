import NetProbability
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


theorem failure (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R) :
    ¬ Robust.good (k,m,E,R) ↔ ∃ δ > (0:ℝ), Witness k m E R δ := by
  obtain ⟨p,hp⟩ := Growth.equilibrium_exists hk hm he hr
  have eq : Robust.good (k,m,E,R) ↔ ∀ ε > (0:ℝ), ∃ F : Species → ℝ, ContDiff ℝ 1 F ∧
      ∀ x ∈ pool E R, (speed k m x)^2 ≤ fderiv ℝ F x (velocity k m E R x)+ε := by
    constructor
    · intro h ε pe
      obtain ⟨F,c,l⟩ := (exact_test hk hm he hr).mp h ε pe
      exact ⟨F,c.of_le (by norm_num),l⟩
    intro h
    apply global_of_storage hk hm he hr
    intro ε pe
    obtain ⟨F,c,l⟩ := h ε pe
    exact ⟨F,c.differentiable (by norm_num),fun x nn mass _ => l x ⟨nn,mass⟩⟩
  rw [eq]
  constructor
  · intro h
    push Not at h
    obtain ⟨δ,pd,b⟩ := h
    refine ⟨δ,pd,(dual hm hp pd.le).mp ?_⟩
    intro F c
    obtain ⟨x,hx,l⟩ := b F c
    exact ⟨x,hx,l.le⟩
  rintro ⟨δ,pd,w⟩ h
  obtain ⟨F,c,l⟩ := h (δ/2) (half_pos pd)
  obtain ⟨x,hx,v⟩ := (dual hm hp pd.le).mpr w F c
  unfold rate at v
  linarith only [v,l x hx,pd]

#print axioms failure
end
end GlobalEnvZ.Crossing.Net

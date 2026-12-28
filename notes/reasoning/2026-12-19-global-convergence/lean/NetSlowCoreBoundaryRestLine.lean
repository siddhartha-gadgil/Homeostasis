import NetSlowCoreBoundaryShapeRange
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Eight
open Critical Sensor
variable {D : Set Robust.Params}

theorem rest_line (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) (i j : Fin 8) :
    ∃ K > (0:ℝ), ∀ {k : Nine.Rates} {m E R : ℝ}, (k,m,E,R) ∈ D →
      ∃ (y : Species) (a : ℝ), y ∈ pool E R ∧ |a| ≤ K ∧
        ∀ x ∈ pool E R, velocity k m E R x = 0 → x i-y i = a*(x j-y j) := by
  obtain ⟨K,hK,bd⟩ := slope_bound hc hv i j
  refine ⟨K,hK,?_⟩
  intro k m E R hd
  obtain ⟨hk,hm,he,hr⟩ := hv _ hd
  have cy : corner E R ∈ pool E R := by
    constructor
    · intro b
      fin_cases b <;> simp [corner,show 0 ≤ E from he.le,show 0 ≤ R from hr.le]
    funext b
    fin_cases b <;> simp [envzCons,corner]
  by_cases hy : m = 0 → Growth.Y k < R
  · obtain ⟨p,hp,tp⟩ := steady hk hm he hr hy
    have u : p ∈ pool E R := ⟨fun b => (hp.1 b).le,tp⟩
    rcases (show 0 ≤ m from hm).eq_or_lt with e|e
    · subst m
      have v : velocity k 0 E R p = 0 := funext hp.2
      refine ⟨corner E R,_,cy,bd hd u v,?_⟩
      intro x hx vx
      rcases at_rest hk le_rfl he hr hp tp hx vx with rfl|⟨_,rfl⟩
      · rw [formula hk he u v i,formula hk he u v j,← mul_assoc,
          div_mul_cancel₀ _ (nonzero hk (hp.1 3) j)]
      simp
    refine ⟨p,0,u,by simpa using hK.le,?_⟩
    intro x hx vx
    rw [(at_rest hk hm he hr hp tp hx vx).resolve_right (fun a => e.ne' a.1)]
    simp
  push Not at hy
  obtain ⟨rfl,low⟩ := hy
  refine ⟨corner E R,0,cy,by simpa using hK.le,?_⟩
  intro x hx vx
  rw [below_rest hk he hr low hx vx]
  simp

end Eight
#print axioms Eight.rest_line
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

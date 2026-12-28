import NetSlowCoreBoundaryEnvelopePull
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

variable {W : ι → Pair → ℝ} {F : Pair → ℝ}

theorem directional (h : Weight F) (u w : Pair) :
    HasDerivAt (fun t : ℝ => F (u + t • w)) (fderiv ℝ F u w) 0 := by
  have d : HasDerivAt (fun t : ℝ => u + t • w) w 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add u)
  exact (h.smooth.differentiable one_ne_zero u).hasFDerivAt.comp_hasDerivAt_of_eq 0 d
    (by simp)

theorem euler (h : Weight F) (u : Pair) : fderiv ℝ F u u = 4*F u := by
  have d := directional h u u
  have e : (fun t : ℝ => F (u + t • u)) = fun t => (1+t)^4 * F u := by
    ext t
    rw [← h.joint,add_smul,one_smul]
  rw [e] at d
  simpa using d.unique ((((hasDerivAt_id' (0:ℝ)).const_add 1).pow 4).mul_const (F u))

def impulse (r : Fin 8) (v : Species) (u : Pair) : Pair := (u.1 r • v,u.2 r • v)

def Reset (W : ι → Pair → ℝ) (r : Fin 8) (v : Species) :=
  ∀ u i, ConvexOn ℝ univ (fun t : ℝ => W i (u + t • impulse r v u)) ∧
    ∃ j, W i (u + impulse r v u) ≤ W j u

omit [Fintype ι] in
theorem reset_rate (h : ∀ i, Weight (W i)) {r : Fin 8} {v : Species}
    (b : Reset W r v) {u : Pair} {i : ι} (mx : ∀ j, W j u ≤ W i u) :
    fderiv ℝ (W i) u (impulse r v u) ≤ 0 := by
  obtain ⟨c,j,l⟩ := b u i
  have e := c.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1)
    zero_lt_one (directional (h i) u _)
  exact e.trans (by simpa [slope] using sub_nonpos.mpr (l.trans (mx j)) :
    slope (fun t : ℝ => W i (u + t • impulse r v u)) 0 1 ≤ 0)

end Envelope
end Rim
#print axioms Rim.Envelope.reset_rate
#print axioms Rim.Envelope.euler
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

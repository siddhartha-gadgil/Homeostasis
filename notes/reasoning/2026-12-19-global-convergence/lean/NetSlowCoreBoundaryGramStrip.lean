import NetSlowCoreBoundaryGramCore
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open LeanTheory.CRN Matrix Growth.Jacobian
variable (P : Robust.Form)

def strip (a : ℝ × ℝ) (R d y : ℝ) := donor a.1 a.2 + substrate (R-d-y) y

theorem strip_fill {C : Set Species} (h : Convex ℝ C) (a : ℝ × ℝ)
    {Y d y : ℝ} (pe : 0 < E) (py : 0 < Y)
    (dd : 0 ≤ d) (de : d ≤ E) (ny : 0 ≤ y) (uy : y ≤ Y)
    (test : ∀ i ∈ ({0,E} : Set ℝ), ∀ j ∈ ({0,Y} : Set ℝ), strip a R i j ∈ C) :
    strip a R d y ∈ C := by
  have step (x u : Species) {b M : ℝ} (pm : 0 < M) (nb : 0 ≤ b) (bm : b ≤ M)
      (z : x ∈ C) (l : x + M • u ∈ C) : x + b • u ∈ C := by
    simpa using triangle h x u 0 pm nb le_rfl (by simpa using bm) z l (by simpa)
  have yadd (i b : ℝ) : strip a R i 0 + b • substrate (-1) 1 = strip a R i b := by
    ext j; fin_cases j <;> simp [strip,substrate,donor,smul_eq_mul] ; ring
  have dadd (b : ℝ) : strip a R 0 y + b • substrate (-1) 0 = strip a R b y := by
    ext j; fin_cases j <;> simp [strip,substrate,donor,smul_eq_mul] ; ring
  have fill (i) (hi : i ∈ ({0,E} : Set ℝ)) : strip a R i y ∈ C := by
    rw [← yadd]
    exact step _ _ py ny uy (test i hi 0 (by simp)) (by rw [yadd]; exact test i hi Y (by simp))
  rw [← dadd]
  exact step _ _ pe dd de (fill 0 (by simp)) (by rw [dadd]; exact fill E (by simp))

end Rim
#print axioms Rim.strip_fill
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

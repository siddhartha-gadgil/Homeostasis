import NetSlowCoreBoundaryWindowExcessSteady
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Excess
variable {q M : ℝ}

def weights (U : ℝ) : Six := ![3,4,100,U,24,10]

def Checks (k : Nine.Rates) (m : ℝ) (v u : Species) (w : Six) (i : Fin 6) :=
  ∃ g h a y, 0 ≤ h ∧ 0 ≤ a ∧ 0 ≤ y ∧ Window.split k u v g h a y ∧ cost k m g h a y w i < 0

theorem ordinary (h : Hyp k E R q) (hm : 0 ≤ m)
    (c : Core k m E R S) (st : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (r : Ref k m E R v) (hu : u ∈ S) {U : ℝ} (ub : U ≤ 110) (i : Fin 6)
    (i2 : i ≠ 2) (i3 : i ≠ 3) : Checks k m v u (weights U) i := by
  have hk := h.hk
  have n := c.nonneg u hu
  refine ⟨k 5*v 4,k 5*u 3,k 8*v 0,k 8*u 6,mul_nonneg (hk 5).le (n 3),
    (mul_pos (hk 8) (r.hp.1 0)).le,mul_nonneg (hk 8).le (n 6),
    by constructor <;> ring,?_⟩
  obtain ⟨b,g,_⟩ := ref_bounds h hm r
  have p := donor h hm c st hu
  have d : 60*u 3 ≤ v 4 := by linarith
  have z := h.kinetic.choose_spec
  fin_cases i <;> first | contradiction | norm_num [cost,weights]
  · linarith only [z.off,z.phos,h.pq,hm,g,mul_le_mul_of_nonneg_left d (hk 5).le]
  · linarith only [z.transfer,z.phos,hm,h.pq]
  · linarith only [mul_le_mul_of_nonneg_left ub (hk 0).le,z.adp,z.release,hm,h.pq]
  linarith only [z.select,hk 2,hm]

end Excess

end Window
end Rim
#print axioms Rim.Window.Excess.ordinary
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

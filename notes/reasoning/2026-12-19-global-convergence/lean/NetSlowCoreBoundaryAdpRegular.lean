import NetSlowCoreBoundaryAdpFirst
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Modes
variable {z : ℝ → Species} {V : Submodule ℂ Signal}
namespace Path
variable (g : Path k m E R z)
include g
variable {b : ℝ}

theorem adp_reg (f : ∀ t, z t 0 = b) :
    X z 7 ∈ regular (space z) ∧ W k m E R z 7 ∈ regular (space z) ∧
      W k m E R z 1-W k m E R z 6 ∈ regular (space z) := by
  let U := space z
  let H := regular U
  have a : X z 0 ∈ H := by
    rw [show X z 0 = fun _ => (b:ℂ) by funext t; simp [X,f]]
    exact creg U _
  have j : W k m E R z 7 =
      (k 1:ℂ) • X z 1 - (k 0:ℂ) • X z 0 - (m:ℂ) • (X z 0+X z 7) := by
    have e := eq0 k m E R z
    rwa [show W k m E R z 0 = 0 by funext t; simp [W,g.stop f],zero_add] at e
  have h : X z 7 ∈ regular (space z) := by
    rw [g.reg,j]
    exact U.sub_mem (U.sub_mem (U.smul_mem _ (xmem z _)) (U.smul_mem _ (xmem z _)))
      (U.smul_mem _ (U.add_mem (xmem z _) (xmem z _)))
  have w : W k m E R z 7 ∈ H := by
    rw [j]
    exact H.sub_mem (H.sub_mem (H.smul_mem _ g.free) (H.smul_mem _ a))
      (H.smul_mem _ (H.add_mem a h))
  have e : W k m E R z 6 =
      (k 7:ℂ) • X z 5 - (k 10:ℂ) • X z 7 - (m:ℂ) • (X z 6+X z 7)-W k m E R z 7 := by
    funext t
    simp [W,X,velocity,envz_field]
    ring
  have y : X z 6 ∈ regular (space z) := by
    rw [g.reg,e]
    exact U.sub_mem (U.sub_mem (U.sub_mem (U.smul_mem _ (xmem z _)) (U.smul_mem _ (xmem z _)))
      (U.smul_mem _ (U.add_mem (xmem z _) (xmem z _)))) ((g.reg 7).mp h)
  refine ⟨h,w,?_⟩
  rw [eq1,e]
  have q := H.add_mem (H.sub_mem (H.smul_mem (k 0:ℂ) a)
    (H.smul_mem ((k 1:ℂ)+↑(k 2)+↑m) g.free)) (H.smul_mem (k 3:ℂ) g.atp)
  convert H.add_mem (H.add_mem (H.add_mem (H.add_mem q (creg U ((m:ℂ)*↑E)))
    (H.smul_mem (k 10:ℂ) h)) (H.smul_mem (m:ℂ) (H.add_mem y h))) w using 1
  abel

end Path
end Modes
#print axioms Modes.Path.adp_reg
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

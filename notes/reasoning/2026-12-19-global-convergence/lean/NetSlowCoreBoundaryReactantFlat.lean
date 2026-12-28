import NetSlowCoreBoundaryReactant
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Modes
variable {z : ℝ → Species} {V : Submodule ℂ Signal}
namespace Path
variable (g : Path k m E R z)
include g

theorem reactant {i : Fin 8} (idx : i = 3 ∨ i = 4) {b : ℝ} (pb : 0 < b)
    (flat : ∀ t, z t i = b) : ∀ t, z t = z 0 := by
  let U := space z
  let H := regular U
  have aux (A : Submodule ℂ Signal) (p : X z 3 ∈ A) (r : X z 4 ∈ A) (c : X z 5 ∈ A) :
      W k m E R z 5 ∈ A := by
    rw [← add_sub_cancel_right (W k m E R z 5)
      (((k 6:ℂ)+↑(k 7)+↑m) • X z 5),eq6]
    refine A.sub_mem (A.smul_mem _ ?_) (A.smul_mem _ c)
    rcases idx with rfl|rfl
    · rw [show X z 3*X z 4 = (b:ℂ) • X z 4 by funext t; simp [X,flat]]
      exact A.smul_mem _ r
    rw [show X z 3*X z 4 = (b:ℂ) • X z 3 by funext t; simp [X,flat,mul_comm]]
    exact A.smul_mem _ p
  have w := aux U (xmem z _) (xmem z _) (xmem z _)
  have c := (g.reg 5).mpr w
  have p : X z 3 ∈ regular (space z) := by
    rw [g.reg,← add_sub_cancel_right (W k m E R z 3) (W k m E R z 5),eq3]
    exact U.sub_mem (U.sub_mem (U.sub_mem (U.smul_mem _ (xmem z 2)) (U.smul_mem _ (xmem z 5)))
      (U.smul_mem _ (U.add_mem (xmem z 3) (xmem z 5)))) w
  have r : X z 4 ∈ regular (space z) := by
    rw [g.reg,← add_sub_cancel_right (W k m E R z 4) (W k m E R z 5),eq4]
    exact U.sub_mem (U.add_mem (U.sub_mem (U.sub_mem (U.smul_mem _ (xmem z 7))
      (U.smul_mem _ (xmem z 5))) (U.smul_mem _ (U.add_mem (xmem z 4) (xmem z 5)))) (cmem z _)) w
  have w₅ := aux H p r c
  have w₄ : W k m E R z 4 ∈ H := by
    rcases idx with rfl|rfl
    · exact g.r_deriv pb flat w₅
    rw [show W k m E R z 4 = 0 by funext t; simp [W,g.stop flat]]
    exact H.zero_mem
  apply g.finish c
  apply remove (g.rates 10).ne'
  have e := eq4 k m E R z
  rw [show (k 10:ℂ) • X z 7 = W k m E R z 4 + W k m E R z 5 -
      (fun _ => (m:ℂ)*↑R) + (m:ℂ) • (X z 4+X z 5) + (k 7:ℂ) • X z 5 by rw [e]; abel]
  exact H.add_mem (H.add_mem (H.sub_mem (H.add_mem w₄ w₅) (creg U _))
    (H.smul_mem _ (H.add_mem r c))) (H.smul_mem _ c)

end Path
end Modes
#print axioms Modes.Path.reactant
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

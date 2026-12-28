import NetSlowCoreBoundaryPhasorZero
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Modes
variable {z : ℝ → Species} {V : Submodule ℂ Signal}
def X (z : ℝ → Species) (i : Fin 8) : Signal := fun t => z t i
def W (k : Nine.Rates) (m E R : ℝ) (z : ℝ → Species) (i : Fin 8) : Signal :=
  fun t => velocity k m E R (z t) i

theorem diffX (dz : ∀ t, HasDerivAt z (velocity k m E R (z t)) t) (i : Fin 8) (t : ℝ) :
    HasDerivAt (X z i) (W k m E R z i t) t :=
  (hasDerivAt_pi.mp (dz t) i).ofReal_comp

theorem eq0 (k : Nine.Rates) (m E R : ℝ) (z : ℝ → Species) :
    W k m E R z 0+W k m E R z 7 = (k 1 : ℂ) • X z 1 - (k 0 : ℂ) • X z 0 - (m:ℂ) • (X z 0+X z 7) := by
  funext t
  simp [W,X,velocity,envz_field]
  ring

theorem eq1 (k : Nine.Rates) (m E R : ℝ) (z : ℝ → Species) :
    W k m E R z 1 = (k 0 : ℂ) • X z 0 - ((k 1 : ℂ)+(k 2 : ℂ)+(m:ℂ)) • X z 1 + (k 3 : ℂ) • X z 2 + (k 7 : ℂ) • X z 5 + (fun _ => (m:ℂ)*↑E) := by
  funext t
  simp [W,X,velocity,envz_field]
  ring

theorem eq2 (k : Nine.Rates) (m E R : ℝ) (z : ℝ → Species) :
    W k m E R z 2 = (k 2 : ℂ) • X z 1 - ((k 3 : ℂ)+(k 4 : ℂ)+(m:ℂ)) • X z 2 := by
  funext t
  simp [W,X,velocity,envz_field]
  ring

theorem eq3 (k : Nine.Rates) (m E R : ℝ) (z : ℝ → Species) :
    W k m E R z 3+W k m E R z 5 = (k 4 : ℂ) • X z 2 - (k 7 : ℂ) • X z 5 - (m:ℂ) • (X z 3+X z 5) := by
  funext t
  simp [W,X,velocity,envz_field]
  ring

theorem eq4 (k : Nine.Rates) (m E R : ℝ) (z : ℝ → Species) :
    W k m E R z 4+W k m E R z 5 = (k 10 : ℂ) • X z 7 - (k 7 : ℂ) • X z 5 - (m:ℂ) • (X z 4+X z 5) + (fun _ => (m:ℂ)*↑R) := by
  funext t
  simp [W,X,velocity,envz_field]
  ring

theorem eq5 (k : Nine.Rates) (m E R : ℝ) (z : ℝ → Species) :
    W k m E R z 4+W k m E R z 5+W k m E R z 6+W k m E R z 7 = (fun _ => (m:ℂ)*↑R) - (m:ℂ) • (X z 4+X z 5+X z 6+X z 7) := by
  funext t
  simp [W,X,velocity,envz_field]
  ring

theorem eq6 (k : Nine.Rates) (m E R : ℝ) (z : ℝ → Species) :
    W k m E R z 5+((k 6 : ℂ)+(k 7 : ℂ)+(m:ℂ)) • X z 5 = (k 5 : ℂ) • (X z 3*X z 4) := by
  funext t
  simp [W,X,velocity,envz_field]
  ring

theorem eq7 (k : Nine.Rates) (m E R : ℝ) (z : ℝ → Species) :
    W k m E R z 7+((k 9 : ℂ)+(k 10 : ℂ)+(m:ℂ)) • X z 7 = (k 8 : ℂ) • (X z 0*X z 6) := by
  funext t
  simp [W,X,velocity,envz_field]
  ring

end Modes
#print axioms Modes.diffX
#print axioms Modes.eq7
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

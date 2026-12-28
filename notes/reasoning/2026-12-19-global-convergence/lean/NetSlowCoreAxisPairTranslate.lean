import NetSlowCoreAxisPairReject
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}


open Critical.Copy
variable {ν δ : ℝ}

def translated (X : Copy.Rows) (r a : ℝ) (i : Copy.Row) := X i/r+a

theorem translate_flow (k : Nine.Rates) (X : Copy.Rows) (r a g b D z : ℝ) (i : Copy.Row) :
    Copy.flow k g b (D/r) (z/r) (translated X r a) i = Copy.flow k g b D z X i/r := by
  fin_cases i <;> norm_num [Copy.flow,translated] <;> ring

def pairVelocity (k : Nine.Rates) (m E R M p : ℝ) (u v : Species) (i : Copy.Row) :=
  let r := normScale k M p (u-v)
  let X := Copy.lift k (u-v)
  let F := Copy.flow k (k 5*u 4) (k 5*v 3) (Copy.D k (u-v)) (Copy.feedback k u v) X
  F i/r-(m+pairRate k m E R M p u v/r)*(X i/r)

theorem pair_translate (hk : ∀ i, 0 < k i) (pm : 0 < M)
    (tot : envzCons (u-v) = 0) (p : ℝ) (i : Copy.Row) :
    let r := normScale k M p (u-v)
    (Copy.lift k (velocity k m E R u-velocity k m E R v) i*r -
      Copy.lift k (u-v) i*pairRate k m E R M p u v)/r^2 + k 7*(u-v) 5/r =
      pairVelocity k m E R M p u v i := by
  intro r
  have h := (Copy.lift_eq (m := m) (E := E) (R := R) hk u v tot).2 i
  have pr : 0 < normScale k M p (u-v) := pair_radius_pos pm _ _
  unfold r pairVelocity
  rw [h]
  field_simp
  ring

#print axioms translate_flow
#print axioms pair_translate
end
end GlobalEnvZ.Crossing.Net.SlowCore

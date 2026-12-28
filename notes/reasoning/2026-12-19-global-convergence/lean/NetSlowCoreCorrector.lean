import NetSlowCoreBalance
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

def twist (z w : Species) := Cut.total w*z 7+Cut.total z*w 7

def budget (k : Nine.Rates) (m E R ε L : ℝ) (v u : Species) :=
  let z := u-v
  workFactor k v z*(k 7*z 5)+L*(53*(speed k E R)^2*demand u v-(k 7*z 5)^2)-
    dissipation k v z-2*m*k 8*chain k z-ε*twist z (velocity k m E R u)

def adjusted (k : Nine.Rates) (ε L : ℝ) (v : Species) (F : Species → ℝ) (u : Species) :=
  storage k v (u-v)+L*F u-ε*(Cut.total (u-v)*(u-v) 7)

set_option maxHeartbeats 1400000 in
theorem corrector (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hv : v ∈ pool E R)
    (eq : velocity k m E R v = 0) (pl : 0 ≤ L) (ε : ℝ) :
    ∃ F : Species → ℝ, Continuous F ∧ ∀ u ∈ pool E R,
      0 < v 6+(u-v) 6 → 0 < shifted v (u-v) →
      ∀ x : ℝ → Species, x 0 = u → HasDerivAt x (velocity k m E R u) 0 →
      ∃ d, HasDerivAt (fun r => adjusted k ε L v F (x r)) d 0 ∧ d ≤ budget k m E R ε L v u := by
  obtain ⟨F,cf,df⟩ := transfer_storage hk hm hv (by rw [eq]; rfl)
  refine ⟨F,cf.continuous,?_⟩
  intro u hu hy hs x hx dx
  have dz : HasDerivAt (fun r => x r-v) (velocity k m E R u) 0 := dx.sub_const v
  have dv : vel k m E R u v = velocity k m E R u := by simp [vel,eq]
  obtain ⟨d,dd,bd⟩ := storage_balance hk hm (hv.1 0) (hv.1 6) hy hs
    (x := fun r => x r-v) (t := 0) (by rw [dv]; exact dz) (by rw [hx])
  have f : HasDerivAt (fun r => F (x r)) (rate k m E R F u) 0 := by
    have e := ((cf.differentiable (by decide)) (x 0)).hasFDerivAt.comp_hasDerivAt 0 dx
    rw [hx] at e
    exact e
  have a (i : Fin 8) := hasDerivAt_pi.mp dz i
  have g : HasDerivAt (fun r => Cut.total (x r-v)*(x r-v) 7)
      (twist (u-v) (velocity k m E R u)) 0 := by
    have e := ((a 6).add (a 7)).mul (a 7)
    simp only [Pi.add_apply,hx] at e
    exact e
  refine ⟨_,(dd.add (f.const_mul L)).sub (g.const_mul ε),?_⟩
  unfold budget
  dsimp only
  have b : (k 7*(u-v) 5)^2+rate k m E R F u ≤ 53*(speed k E R)^2*demand u v := df u hu
  linarith only [bd,mul_le_mul_of_nonneg_left b pl]

#print axioms corrector

end
end GlobalEnvZ.Crossing.Net.SlowCore

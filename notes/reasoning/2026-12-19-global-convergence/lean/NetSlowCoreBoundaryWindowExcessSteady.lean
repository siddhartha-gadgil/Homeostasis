import NetSlowCoreBoundaryWindowExcessSetup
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

structure Ref (k : Nine.Rates) (m E R : ℝ) (v : Species) : Prop where
  hp : Growth.PositiveSteady k m E R v
  tv : envzCons v = ![E,R]

theorem ref_bounds (h : Hyp k E R q) (hm : 0 ≤ m) (r : Ref k m E R v) :
    3*E ≤ v 4 ∧ 25*q ≤ k 5*v 4 ∧ k 8*v 6 ≤ q/5 ∧ (m ≤ q → 3*E/4 ≤ v 0) := by
  have hk := h.hk
  have n := r.hp.1
  have c : Core k m E R {v} := by
    refine ⟨isCompact_singleton,?_,?_,?_⟩
    · rintro _ rfl; exact r.tv
    · rintro _ rfl i; exact (n i).le
    intro w hw
    rw [show w = v from hw]
    refine ⟨fun _ => v,rfl,fun _ => rfl,?_⟩
    intro t
    rw [show velocity k m E R v = 0 from funext r.hp.2]
    exact hasDerivAt_const _ _
  have st : m = 0 → ∀ w ∈ ({v} : Set Species), 0 < Critical.W k w := by
    rintro _ _ rfl
    obtain ⟨a,b,d,_⟩ := Critical.coeff hk
    unfold Critical.W
    have := n 0
    have := n 1
    have := n 2
    have := n 4
    have := n 5
    have := n 7
    positivity
  have b := stock h hm c st (show v ∈ ({v} : Set Species) from rfl)
  have z := h.kinetic.choose_spec
  obtain ⟨t,cc,o,y,_,a⟩ := Fast.equilibrium_flux z hm (E := E) (R := R) r.hp
  refine ⟨b.1,b.2,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (n 0)
    linarith only [y,mul_le_mul_of_nonneg_left
      (show 15*v 2 ≤ v 0 by linarith only [t,o,n 2]) h.pq.le]
  intro sm
  have p := donor h hm c st (show v ∈ ({v} : Set Species) from rfl)
  have e : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun r.tv 0
  have zz : 20*v 1 ≤ 2*v 0+v 7 := by
    apply le_of_mul_le_mul_left _ h.pq
    linarith only [a,mul_le_mul_of_nonneg_right z.release (n 0).le,
      mul_le_mul_of_nonneg_right z.adp (n 1).le,mul_le_mul_of_nonneg_right sm (add_pos (n 0) (n 7)).le]
  linarith only [e,p,t,o,cc,zz,n 0]

end Excess

end Window
end Rim
#print axioms Rim.Window.Excess.ref_bounds
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

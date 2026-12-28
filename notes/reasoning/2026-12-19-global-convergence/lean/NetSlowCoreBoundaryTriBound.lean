import NetSlowCoreBoundaryTriEnergy
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Transfer

def storage (b f m Q : ℝ) (p C : Vec) (r : ℝ) (v : Vec) :=
  let u := solve b f (pin r-p*v)
  energy b f m Q p C r u (v-m • u-C)

theorem storage_bound {b f d a Q : ℝ} {p C w : Vec} {v : ℝ → Vec} {r : ℝ → ℝ}
    (hb : 0 < b) (hf : 0 < f) (hp : ∀ i, 0 < p i) (hm : 0 ≤ m)
    (dv : HasDerivAt v w s) (dr : HasDerivAt r d s)
    (eq : p*w = pin (d+m*r s)-act b f (v s)-m • (p*v s)+act b f C)
    (o : a = v s 0-d-m*r s-Q) :
    ∃ l, HasDerivAt (fun i => storage b f m Q p C (r i) (v i)) l s ∧ a*d ≤ l := by
  let u := fun i => solve b f (pin (r i)-p*v i)
  let D := fun i => v i-m • u i-C
  obtain ⟨du,dd,g⟩ := change hb hf dv dr eq
  exact ⟨_,energy_deriv (u := u) (D := D) b f m Q p C dr du dd,
    gain_bound (D := D s) hb hf hp hm (inverse hb hf _) rfl g o⟩

theorem storage_cont (b f m Q : ℝ) (p C : Vec) (v : Species → Vec) (hv : Continuous v) :
    Continuous (fun x => storage b f m Q p C (x 4) (v x)) := by
  have l : Continuous (fun x : Species => pin (x 4)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [pin] <;> fun_prop
  let u := fun x : Species => solve b f (pin (x 4)-p*v x)
  have hu : Continuous u := by
    have w : Continuous (fun x : Species => pin (x 4)-p*v x) :=
      l.sub (continuous_const.mul hv)
    have t : Continuous (solve b f) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [solve] <;> fun_prop
    exact t.comp w
  have hd : Continuous (fun x => v x-m • u x-C) := by fun_prop
  change Continuous (fun x => energy b f m Q p C (x 4) (u x) (v x-m • u x-C))
  unfold energy P I
  fun_prop

end Transfer
#print axioms Transfer.storage_bound
#print axioms Transfer.storage_cont
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

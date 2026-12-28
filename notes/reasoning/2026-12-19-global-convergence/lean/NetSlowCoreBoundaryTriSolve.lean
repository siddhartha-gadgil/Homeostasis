import NetSlowCoreBoundaryTriMetric
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Transfer
variable {b f d : ℝ} {p C w : Vec} {v : ℝ → Vec} {r : ℝ → ℝ}

theorem solve_deriv (b f : ℝ) (dv : HasDerivAt v w s) :
    HasDerivAt (fun i => solve b f (v i)) (solve b f w) s := by
  have h := hasDerivAt_pi.mp dv
  have a := ((h 0).add (h 1)).add (h 2)
  have t := a.add (((h 1).add (h 2)).div_const b)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact a
  · exact t
  · exact t.add ((h 2).div_const f)

theorem change (hb : 0 < b) (hf : 0 < f) (dv : HasDerivAt v w s) (dr : HasDerivAt r d s)
    (eq : p*w = pin (d+m*r s)-act b f (v s)-m • (p*v s)+act b f C) :
    let u := fun i => solve b f (pin (r i)-p*v i)
    let D := fun i => v i-m • u i-C
    HasDerivAt u (D s) s ∧ HasDerivAt D (w-m • D s) s ∧
      p*(w-m • D s) = pin d-act b f (D s)-m • (p*D s) := by
  intro u D
  have g : act b f (D s) = pin d-p*w := by
    rw [eq]
    have a : act b f (D s) = act b f (v s)-m • act b f (u s)-act b f C := by
      funext i
      fin_cases i <;> simp [D,act] <;> ring
    rw [a,show act b f (u s) = pin (r s)-p*v s from inverse hb hf _]
    funext i
    fin_cases i <;> simp [pin,Matrix.vecHead,Matrix.vecTail] <;> ring
  have du : HasDerivAt u (D s) s := by
    have l : HasDerivAt (fun i => pin (r i)) (pin d) s := by
      apply hasDerivAt_pi.mpr
      intro i
      fin_cases i
      · exact dr
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_const _ _
    have j : HasDerivAt (fun i => p*v i) (p*w) s :=
      hasDerivAt_pi.mpr fun i => (hasDerivAt_pi.mp dv i).const_mul (p i)
    rw [show D s = solve b f (pin d-p*w) from inject hb hf (g.trans (inverse hb hf _).symm)]
    exact solve_deriv b f (l.sub j)
  refine ⟨du,(dv.sub (du.const_smul m)).sub_const C,?_⟩
  rw [g]
  funext i
  simp
  ring

end Transfer
#print axioms Transfer.change
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

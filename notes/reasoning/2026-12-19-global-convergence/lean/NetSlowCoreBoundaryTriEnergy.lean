import NetSlowCoreBoundaryTriSolve
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Transfer
variable {b f d : ℝ} {p C w : Vec} {v : ℝ → Vec} {r : ℝ → ℝ}

theorem halfI (b f : ℝ) (dv : HasDerivAt v w s) :
    HasDerivAt (fun i => I b f (v i) (v i)/2) (I b f w (v s)) s := by
  have h := hasDerivAt_pi.mp dv
  have j := (h 1).sub (h 0)
  have l := (h 2).sub (h 1)
  unfold I
  convert ((((h 0).mul (h 0)).add ((j.const_mul b).mul j)).add
    ((l.const_mul f).mul l)).div_const 2 using 1
  simp only [Pi.sub_apply]
  ring

theorem halfP (p : Vec) (dv : HasDerivAt v w s) :
    HasDerivAt (fun i => P p (v i) (v i)/2) (P p w (v s)) s := by
  have h := hasDerivAt_pi.mp dv
  have j (i) := ((h i).const_mul (p i)).mul (h i)
  unfold P
  convert (((j 0).add (j 1)).add (j 2)).div_const 2 using 1
  ring

def energy (b f m Q : ℝ) (p C : Vec) (r : ℝ) (u D : Vec) :=
  -(P p D D/2) + m*(u 0*r-I b f u u/2-m*(P p u u/2)-P p u C) +
    (C 0-Q)*r-m*r*r/2

theorem energy_deriv {u D : ℝ → Vec} {l : Vec} (b f m Q : ℝ) (p C : Vec)
    (dr : HasDerivAt r d s) (du : HasDerivAt u (D s) s) (dd : HasDerivAt D l s) :
    HasDerivAt (fun i => energy b f m Q p C (r i) (u i) (D i))
      (-P p (D s) l + m*(D s 0*r s+u s 0*d-I b f (D s) (u s)-
        m*P p (D s) (u s)-P p (D s) C) + (C 0-Q)*d-m*r s*d) s := by
  have j (i) := ((hasDerivAt_pi.mp du i).const_mul (p i)).mul_const (C i)
  have pc : HasDerivAt (fun t => P p (u t) C) (P p (D s) C) s :=
    ((j 0).add (j 1)).add (j 2)
  have t := (((((hasDerivAt_pi.mp du 0).mul dr).sub (halfI b f du)).sub
    ((halfP p du).const_mul m)).sub pc).const_mul m
  unfold energy
  convert ((((halfP p dd).neg.add t).add (dr.const_mul (C 0-Q))).sub
    (((dr.const_mul m).mul dr).div_const 2)) using 1
  unfold P
  ring

end Transfer
#print axioms Transfer.energy_deriv
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

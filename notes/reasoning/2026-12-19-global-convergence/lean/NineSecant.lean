import NineBase
import LeanTheory.Design.EnvZCriticalGlobal
import LeanTheory.Design.EnvZPoolDistance
import LeanTheory.Design.EnvZOptimum

namespace GlobalEnvZ.Nine
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
noncomputable section
abbrev Species := Fin 8 → ℝ
variable {k : Rates} {x y : Species} {m E R : ℝ}

def pick (x : Species) : X := vec (x 0) (x 1) (x 2) (x 7) (x 5+x 4) (x 5)

theorem pick_deriv {y : ℝ → Species} {t : ℝ} {v : Species} (hd : HasDerivAt y v t)
    (x : Species) : HasDerivAt (fun s => pick (y s-x)) (pick v) t := by
  have h := hasDerivAt_pi.mp (hd.sub_const x)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact h 0
  · exact h 1
  · exact h 2
  · exact h 7
  · exact (h 5).add (h 4)
  · exact h 5

def frozen (k : Rates) (L G H M : ℝ) : X →L[ℝ] X :=
  matrix k L + G • (projection 0 - ContinuousLinearMap.id ℝ X) +
    H • (projection 1 - ContinuousLinearMap.id ℝ X) +
    M • (projection 2 - ContinuousLinearMap.id ℝ X)

def secant (k : Rates) (x y : Species) : X →L[ℝ] X :=
  frozen k (k 8*x 6) (k 5*y 4) (k 5*x 3) (k 8*y 0)

theorem secant_step (q : Config k) (hm : 0 ≤ m) (hx : Growth.PositiveSteady k m E R x)
    (hy : 0 ≤ y) : Flow.Safe q.shape.ball (secant k x y) := by
  have h := q.base_safe (mul_pos (q.pos 8) (hx.1 6)).le
    (capture q.pos hm hx q.test.ja q.test.flux)
  have h₀ := (q.shape.safe 0).scale (mul_nonneg (q.pos 5).le (hy 4))
  have h₁ := (q.shape.safe 1).scale (mul_pos (q.pos 5) (hx.1 3)).le
  have h₂ := (q.shape.safe 2).scale (mul_nonneg (q.pos 8).le (hy 0))
  exact Flow.Safe.add q.shape.cv (Flow.Safe.add q.shape.cv (Flow.Safe.add q.shape.cv h h₀) h₁) h₂

theorem frozen_apply (k : Rates) (L G H M : ℝ) (x : X) :
    frozen k L G H M x = base k L x + G • (update 0 x-x) +
      H • (update 1 x-x) + M • (update 2 x-x) := rfl

theorem difference (k : Rates) (m E R : ℝ) (ht : envzCons y = envzCons x) :
    pick (velocity k m E R y - velocity k m E R x) =
      secant k x y (pick (y-x)) - m • pick (y-x) := by
  have h0 := congrFun ht 0
  have h1 := congrFun ht 1
  simp [envzCons] at h0 h1
  have hp : y 3 = x 0+x 1+x 2+x 3+x 5+x 7-y 0-y 1-y 2-y 5-y 7 := by linarith
  have hy : y 6 = x 4+x 5+x 6+x 7-y 4-y 5-y 7 := by linarith
  rw [secant,frozen_apply]
  ext i
  fin_cases i <;> simp [pick,velocity,envz_field,base,vec,update,K,hp,hy] <;> ring!

#print axioms secant_step
#print axioms difference
end
end GlobalEnvZ.Nine

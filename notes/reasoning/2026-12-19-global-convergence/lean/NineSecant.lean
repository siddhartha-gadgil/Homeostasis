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

/-- Inputs shared by different choices of the six-dimensional Lyapunov ball.
The linear functional W is used for the kernel at zero growth. -/
structure Witness (k : Rates) where
  pos : ∀ i, 0 < k i
  shape : Shape
  ball : Set X
  body : Flow.Body ball
  drift : ∀ L x, shape.W (base k L x) = shape.β*(L-Lmax k)*x 0

def Witness.SafeAt (q : Witness k) (x : Species) : Prop :=
  ∀ y : Species, 0 ≤ y → Flow.Safe q.ball (secant k x y)

/-- A single body valid for all positive steady states and totals. -/
structure Certificate (k : Rates) extends Witness k where
  ja : k 7 ≤ k 0
  flux : k 2*k 4 ≤ k 1*k 10
  safe : ∀ j, Flow.Safe ball (fun x => projection j x - x)
  base_safe : ∀ {L : ℝ}, 0 ≤ L → L ≤ Lmax k → Flow.Safe ball (base k L)

def Config.cert (q : Config k) : Certificate k :=
  ⟨⟨q.pos,q.shape,q.shape.ball,q.shape.body,q.drift⟩,q.test.ja,q.test.flux,
    q.shape.safe,q.base_safe⟩

theorem secant_step (q : Certificate k) (hm : 0 ≤ m) (hx : Growth.PositiveSteady k m E R x)
    (hy : 0 ≤ y) : Flow.Safe q.ball (secant k x y) := by
  have h := q.base_safe (mul_pos (q.pos 8) (hx.1 6)).le
    (capture q.pos hm hx q.ja q.flux)
  have h₀ := (q.safe 0).scale (mul_nonneg (q.pos 5).le (hy 4))
  have h₁ := (q.safe 1).scale (mul_pos (q.pos 5) (hx.1 3)).le
  have h₂ := (q.safe 2).scale (mul_nonneg (q.pos 8).le (hy 0))
  exact Flow.Safe.add q.body.cv (Flow.Safe.add q.body.cv (Flow.Safe.add q.body.cv h h₀) h₁) h₂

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

/-- Either exact factorization of the bilinear transfer term is admissible.
With reverse true the free regulator coefficient is frozen at equilibrium. -/
def oriented (reverse : Bool) (k : Rates) (x y : Species) : X →L[ℝ] X :=
  frozen k (k 8*x 6) (k 5*(if reverse then x else y) 4)
    (k 5*(if reverse then y else x) 3) (k 8*y 0)

theorem oriented_difference (reverse : Bool) (k : Rates) (m E R : ℝ)
    (ht : envzCons y = envzCons x) :
    pick (velocity k m E R y - velocity k m E R x) =
      oriented reverse k x y (pick (y-x)) - m • pick (y-x) := by
  cases reverse
  · exact difference k m E R ht
  have h0 := congrFun ht 0
  simp [envzCons] at h0
  have hp : y 3 = x 0+x 1+x 2+x 3+x 5+x 7-y 0-y 1-y 2-y 5-y 7 := by linarith
  have h1 := congrFun ht 1
  simp [envzCons] at h1
  have hy : y 6 = x 4+x 5+x 6+x 7-y 4-y 5-y 7 := by linarith
  rw [oriented,frozen_apply]
  ext i
  fin_cases i <;> simp [pick,velocity,envz_field,base,vec,update,K,hp,hy] <;> ring!

#print axioms secant_step
#print axioms difference
end
end GlobalEnvZ.Nine

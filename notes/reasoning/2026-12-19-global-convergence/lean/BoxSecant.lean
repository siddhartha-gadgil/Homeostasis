import ConvexFlow
import BoxInvariant
import LeanTheory.Design.EnvZCriticalGlobal
import LeanTheory.Design.EnvZPoolDistance
import LeanTheory.Design.EnvZOptimum

namespace GlobalEnvZ.Box
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
noncomputable section

abbrev Species := Fin 8 → ℝ
variable {k : Kinetics} {x y : Species} {E R m : ℝ}

theorem ball (h : Rates k) : Flow.Body (body k) :=
  ⟨convex k,neighborhood h,compact k⟩

def reaction (j : Fin 3) (v : X) : X := proj j v - v

theorem reaction_step (k : Kinetics) (j : Fin 3) : Flow.Safe (body k) (reaction j) := by
  refine ⟨1,one_pos,fun v hv => ?_⟩
  simpa [reaction] using projections k j v hv

def frozen (k : Kinetics) (L G H M : ℝ) : X → X :=
  base k L + G • reaction 0 + H • reaction 1 + M • reaction 2

theorem frozen_step (h : Rates k) {L G H M : ℝ} (hl : 0 ≤ L) (hu : L ≤ cap k)
    (hg : 0 ≤ G) (hh : 0 ≤ H) (hm : 0 ≤ M) :
    Flow.Safe (body k) (frozen k L G H M) := by
  have hs : Flow.Safe (body k) (base k L) := ⟨1/10,by norm_num,base_step h hl hu⟩
  apply Flow.Safe.add (convex k) _ ((reaction_step k 2).scale hm)
  apply Flow.Safe.add (convex k) _ ((reaction_step k 1).scale hh)
  exact Flow.Safe.add (convex k) hs ((reaction_step k 0).scale hg)

def operator (k : Kinetics) (L G H M : ℝ) : X →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun := frozen k L G H M
    map_add' := by
      intro x y
      ext i
      fin_cases i <;> simp [frozen,base,mat,reaction,proj] <;> ring!
    map_smul' := by
      intro c x
      ext i
      simp only [frozen,Pi.smul_apply,Pi.add_apply,reaction,Pi.sub_apply]
      fin_cases i <;> simp [base,mat,proj] <;> ring! }

def pick (x : Species) : X := ![x 0,x 1,x 2,x 7,x 5,x 4]

def secant (k : Kinetics) (x y : Species) : X →L[ℝ] X :=
  operator k (k 8*x 6) (k 5*y 4) (k 5*x 3) (k 8*y 0)

theorem secant_step (h : Rates k) (hm : 0 ≤ m) (hx : Growth.PositiveSteady k m E R x)
    (hy : 0 ≤ y) : Flow.Safe (body k) (secant k x y) :=
  frozen_step h (mul_pos (h.pos 8) (hx.1 6)).le (capture h hm hx)
    (mul_nonneg (h.pos 5).le (hy 4)) (mul_pos (h.pos 5) (hx.1 3)).le
    (mul_nonneg (h.pos 8).le (hy 0))

theorem difference (h : Rates k) (m E R : ℝ) (ht : envzCons y = envzCons x) :
    pick (velocity k m E R y - velocity k m E R x) =
      secant k x y (pick (y-x)) - m • pick (y-x) := by
  have h0 := congrFun ht 0
  have h1 := congrFun ht 1
  simp [envzCons] at h0 h1
  have hp : y 3 = x 0+x 1+x 2+x 3+x 5+x 7-y 0-y 1-y 2-y 5-y 7 := by linarith
  have hy : y 6 = x 4+x 5+x 6+x 7-y 4-y 5-y 7 := by linarith
  change _ = frozen k (k 8*x 6) (k 5*y 4) (k 5*x 3) (k 8*y 0) (pick (y-x)) - _
  ext i
  fin_cases i <;> simp [pick,velocity,envz_field,frozen,base,mat,reaction,proj,h.a,hp,hy] <;> ring!

#print axioms secant_step
#print axioms difference
end
end GlobalEnvZ.Box

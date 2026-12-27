import VariationClass
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}
namespace Model
variable (q : Model k E R (region m E R)) {ι : Type} [Fintype ι]

theorem move_regular : ContDiff ℝ 2 (Function.uncurry q.move) :=
  (q.regular.comp (f := fun p : ℝ × Species => (p.1,m,p.2)) (by fun_prop)).snd

def clock : Flow ℝ Species :=
  ⟨q.move,q.move_regular.continuous,q.move_add,by simp [move]⟩

def push (t : ℝ) (x : Species) := fderiv ℝ (q.clock t) x

theorem push_add (t s : ℝ) (x : Species) :
    q.push (t+s) x = (q.push t (q.move s x)).comp (q.push s x) :=
  Flow.fderiv_add (ϕ := q.clock) (q.move_diff _ _) (q.move_diff _ _)

@[simp] theorem push_zero (x : Species) : q.push 0 x = ContinuousLinearMap.id ℝ Species := by
  rw [push,Flow.map_zero,fderiv_id]

theorem push_regular : ContDiff ℝ 1 (Function.uncurry q.push) := by
  have a : ContDiff ℝ 2 (Function.uncurry (fun p : ℝ × Species => q.move p.1)) :=
    q.move_regular.comp (f := fun p : (ℝ × Species) × Species => (p.1.1,p.2)) (by fun_prop)
  exact a.fderiv contDiff_snd (by norm_num)

def pull (x : Species) (z : Covector Species) (t : ℝ) : Covector Species :=
  z.comp (q.push (-t) (q.move t x))

theorem pull_regular (x : Species) (z : Covector Species) : ContDiff ℝ 1 (q.pull x z) := by
  have a : ContDiff ℝ 1 (fun t : ℝ => q.move t x) :=
    (q.move_regular.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp
      (f := fun t : ℝ => (t,x)) (by fun_prop)
  exact contDiff_const.clm_comp (q.push_regular.comp
    (f := fun t : ℝ => (-t,q.move t x)) (by fun_prop))

theorem pairing_const (x v : Species) (z : Covector Species) (t : ℝ) :
    q.pull x z t (q.push t x v) = z v := by
  have e := Flow.fderiv_neg_comp (ϕ := q.clock) (t := t) (x := x)
    (q.move_diff _ _) (q.move_diff _ _)
  exact congrArg z (DFunLike.congr_fun e v)

theorem pull_add (x : Species) (z : Covector Species) (t s : ℝ) :
    q.pull x z (t+s) = q.pull (q.move s x) (q.pull x z s) t := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨u,hu⟩ := q.move_onto (t+s) x v
  change q.push (t+s) x u = v at hu
  rw [← hu,q.pairing_const,q.push_add]
  exact ((q.pairing_const x u z s).symm.trans
    (q.pairing_const (q.move s x) (q.push s x u) (q.pull x z s) t).symm)

#print axioms pull_add

end Model
end
end GlobalEnvZ.Variation

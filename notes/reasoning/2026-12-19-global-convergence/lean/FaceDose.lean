import FaceMerge
import FaceExit
namespace GlobalEnvZ.Priced.Face
open Nine LeanTheory.CRN.Design
open Equal (rates)
noncomputable section

variable {k : Nine.Rates} {n b I J l m E R y : ℝ}

/-- A target attained at a positive, globally asymptotically stable equilibrium. -/
def Reaches (k : Nine.Rates) (m E R y : ℝ) :=
  ∃ x, Growth.PositiveSteady k m E R x ∧ x 6 = y ∧ Chemical.Stable k m E R x

theorem reaches_iff (hn : 1 ≤ n) (cover : Cover n)
    (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l) (hm : 0 < m)
    (test : 1/n ≤ J+I ∨ (J ≤ 3/100 ∧ 3/4 ≤ l*y)) :
    Reaches (rates b I J l) m E R y ↔ Growth.Achieves (rates b I J l) m E R y := by
  have hp := Equal.pos hb hi hj hl
  constructor
  · rintro ⟨x,hx,hy,_⟩
    exact ⟨x,hx,hy⟩
  rintro ⟨x,hx,hy⟩
  refine ⟨x,hx,hy,?_⟩
  have tx := Critical.equilibrium_totals hm x hx.2
  have t0 := congrFun tx 0
  have t1 := congrFun tx 1
  simp [envzCons] at t0 t1
  have he : 0 < E := by
    linarith only [t0,hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5,hx.1 7]
  have hr : 0 < R := by linarith only [t1,hx.1 4,hx.1 5,hx.1 6,hx.1 7]
  rcases test with fast|slow
  · obtain ⟨z,hz,_,hs⟩ := one_rate hn cover hb hi hj hl hm.le he hr
      (fun h => (hm.ne' h).elim) (fast.trans (le_max_left _ _))
    rwa [(Growth.unique_equilibrium hp hm he hr).unique hx hz]
  rw [← hy] at slow
  exact (slow_high hb hi hj hl hm.le he hr hx tx slow.1 slow.2).1

theorem two_doses (hn : 1 ≤ n) (cover : Cover n)
    (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l) (hm : 0 < m)
    (test : 1/n ≤ J+I ∨ (J ≤ 3/100 ∧ 3/4 ≤ l*y))
    (hy : 0 < y) (hd : 0 < Growth.D (rates b I J l) m y)
    (hr : Growth.minimum (rates b I J l) m y < R) :
    ∃ A B : ℝ, 0 < A ∧ A < B ∧ ∀ E, Reaches (rates b I J l) m E R y ↔ E = A ∨ E = B := by
  obtain ⟨A,B,hA,hB,he⟩ := Growth.two_abundances (Equal.pos hb hi hj hl) hm hy hd hr
  exact ⟨A,B,hA,hB,fun E => (reaches_iff hn cover hb hi hj hl hm test).trans (he E)⟩

theorem minimum_dose (hn : 1 ≤ n) (cover : Cover n)
    (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l) (hm : 0 < m)
    (test : 1/n ≤ J+I ∨ (J ≤ 3/100 ∧ 3/4 ≤ l*y))
    (hy : 0 < y) (hd : 0 < Growth.D (rates b I J l) m y) :
    let k := rates b I J l
    (∀ E R, Reaches k m E R y → Growth.minimum k m y ≤ R) ∧
    (∀ E, Reaches k m E (Growth.minimum k m y) y ↔
      E = Growth.enzyme k m y (Growth.best k m y)) := by
  obtain ⟨lower,atMin⟩ := Growth.threshold (Equal.pos hb hi hj hl) hm hy hd
  exact ⟨fun E R h => lower E R ((reaches_iff hn cover hb hi hj hl hm test).mp h),
    fun E => (reaches_iff hn cover hb hi hj hl hm test).trans (atMin E)⟩

#print axioms minimum_dose
#print axioms two_doses
end
end GlobalEnvZ.Priced.Face

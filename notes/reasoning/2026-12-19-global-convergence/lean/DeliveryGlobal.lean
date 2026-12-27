import DeliveryBound

namespace GlobalEnvZ.Priced.Delivery
open Nine Set Flow LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Filter Topology
open Equal (rates)
noncomputable section

variable {L G I J b l m E R : ℝ} {x : Species}

def Region (J G I : ℝ) :=
  J ≤ 2 ∨ (G-1)*(J-1) ≤ I ∨ I ≤ G

theorem choose (hl : 0 ≤ L) (hl' : J ≤ 2 → L ≤ 1) (hg : 0 ≤ G)
    (hj : 1 ≤ J) (hi : 0 ≤ I) (hr : Region J G I) : Nonempty (Control L J G I) := by
  by_cases h : (G-1)*(J-1) ≤ I
  · exact ⟨fromSlow hl hg hj hi h⟩
  have high : 1 ≤ G := by
    by_contra! hn
    exact h ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn.le) (sub_nonneg.mpr hj)).trans hi)
  by_cases hj' : J ≤ 2
  · have le : I ≤ G-1 := by
      linarith only [mul_le_of_le_one_right (sub_nonneg.mpr high) (show J-1 ≤ 1 by linarith),h]
    exact ⟨middle ⟨hl,hl' hj'⟩ ⟨hj,hj'⟩ hi le⟩
  exact ⟨rapid hl (le_of_not_ge hj') hi high ((hr.resolve_left hj').resolve_left h)⟩

def original (L J G I : ℝ) := drift L J G I - loss L • (id : X → X)

theorem Control.safe (p : Control L J G I) : Safe p.ball (original L J G I) := by
  rcases le_or_gt L 1 with h|h
  · simpa [original,loss,max_eq_right (sub_nonpos.mpr h),min_eq_left h] using p.base
  convert Safe.add p.body.cv p.base ((p.excess h).scale (sub_nonneg.mpr h.le)) using 1
  funext z
  ext i
  fin_cases i <;> simp [original,loss,drift,B,Z,P,U,D,vec,min_eq_right h.le,
    max_eq_left (sub_nonneg.mpr h.le),-mul_eq_zero] <;> ring!

theorem safeAt (p : Control (l*x 6) J (b*x 4) I) (hb : 0 < b) (hl : 0 < l)
    (y : Species) (hy : 0 ≤ y) :
    Safe p.ball (oriented true (rates b I J l) x y -
      loss (l*x 6) • ContinuousLinearMap.id ℝ X : X →L[ℝ] X) := by
  have h := Safe.add p.body.cv (Safe.add p.body.cv p.safe
    (p.q.scale (mul_nonneg hb.le (hy 3)))) (p.h.scale (mul_nonneg hl.le (hy 0)))
  convert h using 1
  funext z
  change frozen (rates b I J l) (l*x 6) (b*x 4) (b*y 3) (l*y 0) z - loss (l*x 6) • z = _
  rw [frozen_apply]
  ext i
  simp only [original,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,id_eq,smul_eq_mul]
  fin_cases i <;> simp [drift,B,Z,P,U,Q,H,vec,Nine.base,rates,K,update,-mul_eq_zero] <;> ring_nf!
  simp

def Decay (k : Nine.Rates) (m E R u : ℝ) (x : Species) :=
  ∃ S : Set X, Body S ∧ ∀ (y : ℝ → Species) (a b : ℝ), a ≤ b →
    (∀ t ∈ Icc a b, HasDerivAt y (velocity k m E R (y t)) t) →
    (∀ t ∈ Icc a b, 0 ≤ y t) → (∀ t ∈ Icc a b, envzCons (y t) = envzCons x) →
    Real.exp ((m-u)*b) * gauge S (pick (y b-x)) ≤ Real.exp ((m-u)*a) * gauge S (pick (y a-x))

theorem of_control (hb : 0 < b) (hi : 0 < I) (hj : 1 ≤ J) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady (rates b I J l) m E R x)
    (tx : envzCons x = ![E,R]) (p : Control (l*x 6) J (b*x 4) I) :
    Chemical.Stable (rates b I J l) m E R x ∧
      Decay (rates b I J l) m E R (loss (l*x 6)) x ∧ (0 < m → loss (l*x 6) < m) := by
  have hp := Equal.pos hb hi (zero_lt_one.trans_le hj) hl
  have bound := capture_bound hm hx
  let q := witnessOfBody hp p.body
  have safe := safeAt p hb hl
  refine ⟨?_,⟨p.ball,p.body,?_⟩,fun h => loss_lt h bound.2⟩
  · rcases hm.eq_or_lt with h|h
    · subst m
      have hz : loss (l*x 6) = 0 := by
        have : l*x 6 ≤ 1 := by simpa using bound.2
        simp [loss,max_eq_right (sub_nonpos.mpr this)]
      have support : Supports (rates b I J l) x := by
        refine ⟨q,?_⟩
        simpa [hz,q,witnessOfBody] using safe
      exact support.stable le_rfl he hr hx tx
    have hat := attractor_shift q (reverse := true) safe (loss_lt h bound.2) hx tx
    have above : m = 0 → Growth.Y (rates b I J l) < R := fun hz => (h.ne' hz).elim
    have hu := Critical.uniform hp hm he hr above x hat
    refine ⟨?_,hu,Critical.stable hp hm he hr above x hat hx tx⟩
    intro y hy hd
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨T,_,hT⟩ := hu {y 0} isCompact_singleton (by simpa) ε hε
    exact ⟨T,hT y rfl hd⟩
  · intro y a b hab hd hn ht
    exact q.decay_shift (reverse := true) safe hx hab hd hn ht

theorem global (hb : 0 < b) (hi : 0 < I) (hj : 1 ≤ J) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady (rates b I J l) m E R x)
    (tx : envzCons x = ![E,R]) (ht : Region J (b*x 4) I) :
    Chemical.Stable (rates b I J l) m E R x ∧
      Decay (rates b I J l) m E R (loss (l*x 6)) x ∧ (0 < m → loss (l*x 6) < m) := by
  have bound := capture_bound hm hx
  obtain ⟨p⟩ := choose (mul_pos hl (hx.1 6)).le bound.1 (mul_pos hb (hx.1 4)).le hj hi.le ht
  exact of_control hb hi hj hl hm he hr hx tx p

/-- Eliminate capture entirely by overlapping the two sufficient inequalities. -/
theorem independent (hj : 1 ≤ J) (test : (J-2)*(I-1) ≤ 1) (G : ℝ) : Region J G I := by
  by_cases h : I ≤ G
  · exact Or.inr (Or.inr h)
  exact Or.inr (Or.inl (by linarith only [test,
    mul_le_mul_of_nonneg_right (show G-1 ≤ I-1 by linarith) (sub_nonneg.mpr hj)]))

theorem all_capture (hb : 0 < b) (hi : 0 < I) (hj : 1 ≤ J) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y (rates b I J l) < R)
    (test : J ≤ 2 ∨ (J-2)*(I-1) ≤ 1) :
    ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧ envzCons x = ![E,R] ∧
      Chemical.Stable (rates b I J l) m E R x ∧
      Decay (rates b I J l) m E R (loss (l*x 6)) x ∧ (0 < m → loss (l*x 6) < m) := by
  have hp := Equal.pos hb hi (zero_lt_one.trans_le hj) hl
  obtain ⟨x,hx,tx⟩ : ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧
      envzCons x = ![E,R] := by
    rcases hm.eq_or_lt with h|h
    · subst m
      exact closed_exists (witnessOfBody hp (Case0.cert.body (L := 0) ⟨le_rfl,zero_le_one⟩)) he (hy rfl)
    · obtain ⟨x,hx⟩ := Growth.equilibrium_exists hp h he hr
      exact ⟨x,hx,Critical.equilibrium_totals h x hx.2⟩
  exact ⟨x,hx,tx,global hb hi hj hl hm he hr hx tx
    (test.elim (fun h => Or.inl h) (fun h => independent hj h _))⟩

#print axioms all_capture
#print axioms global
end
end GlobalEnvZ.Priced.Delivery

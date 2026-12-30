import AreaCenter
import AreaAll
import NineOrder
import LeanTheory.Design.EnvZConvergence

/-! Direct formulations for the stability manuscript. R denotes total OmpR,
I the transfer dissociation rate and l the removal association constant. -/
namespace GlobalEnvZ.Paper
open Nine Priced LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open Priced.Equal (rates)
noncomputable section
variable {k : Nine.Rates} {b I J l E R m : ℝ} {x : Species}

/-- The rate inequalities give a single gauge for all the indicated arcs. -/
theorem ordered_decay (hp : ∀ i, 0 < k i)
    (hb : 4*K k ≤ k 1) (hd : 5*K k/2 ≤ k 3) (hc : k 2 ≤ K k/2)
    (hf : k 4 ≤ 4*k 10) (ha : k 0 ≤ k 1) (hu : max (k 4) (k 10) ≤ k 6)
    (hj : k 7 ≤ min (k 0) (min (k 10) (K k/2))) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R x) : Estimate k m E R x := by
  let q := (ordered hp hb hd hc hf ha hu hj).cert
  exact ⟨q.ball,q.body,fun _ _ _ hab hd hn ht => Nine.decay q hm hx hab hd hn ht⟩

theorem capture (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady (rates b I J l) m E R x) (tx : envzCons x = ![E,R])
    (slow : J ≤ 1) (hg : 1 ≤ b*x 4) :
    Chemical.Stable (rates b I J l) m E R x ∧ Estimate (rates b I J l) m E R x := by
  have h := Equal.supports hb hi hj hl hm hx slow (.inr hg)
  exact ⟨h.stable hm he hr hx tx,h.decay hx⟩

theorem capture_totals (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R) (slow : J ≤ 1) (test : 1 ≤ b*(R-E-1/l)) :
    ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧ envzCons x = ![E,R] ∧
      Chemical.Stable (rates b I J l) m E R x ∧ Estimate (rates b I J l) m E R x := by
  apply Equal.totals hb hi hj hl hm he hr _ slow (.inr test)
  intro _
  have h : 0 < R-E-1/l := pos_of_mul_pos_right (zero_lt_one.trans_le test) hb.le
  have y : Growth.Y (rates b I J l) = 1/l := by
    norm_num [Growth.Y,envzACRValue,rates]
    field_simp
  linarith

def recovered (k : Nine.Rates) (m E R : ℝ) (x : Species) :=
  Growth.PositiveSteady k m E R x ∧ envzCons x = ![E,R] ∧ Chemical.Stable k m E R x

theorem unique_recovery (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (h : ∃ x, recovered k m E R x) : ∃! x, recovered k m E R x := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x,hx,fun y hy => ?_⟩
  rcases hm.eq_or_lt with e|p
  · subst m
    exact closed_unique k E R hk y x hy.1 hx.1 hy.2.1 hx.2.1
  exact (Growth.unique_equilibrium hk p he hr).unique hy.1 hx.1

theorem slow_unique (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R) (slow : J ≤ 1/50)
    (closed : m = 0 → 1/l < R) : ∃! x, recovered (rates b I J l) m E R x :=
  unique_recovery (Equal.pos hb hi hj hl) hm he hr
    (Area.slow_delivery hb hi hj hl hm he hr slow closed)

theorem center_unique (hk : ∀ i, 0 < k i) (e : Area.EqualSeven k)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R) (closed : m = 0 → k 4/k 8 < R) :
    ∃! x, recovered k m E R x :=
  unique_recovery hk hm he hr (Area.center_global hk e hm he hr closed)

#print axioms ordered_decay
#print axioms capture
#print axioms capture_totals
#print axioms slow_unique
#print axioms center_unique
end
end GlobalEnvZ.Paper

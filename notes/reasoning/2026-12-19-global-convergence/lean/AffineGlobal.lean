import AffineMiddle

namespace GlobalEnvZ.Priced
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
open Nucleotide (sample sample_order)
noncomputable section

variable {k : Nine.Rates} {x : Species} {b I l E R m : ℝ}

theorem Supports.stable (h : Supports k x) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R]) :
    Chemical.Stable k m E R x := by
  obtain ⟨q,safe⟩ := h
  have hs : m = 0 → Growth.Y k < R := by
    rintro rfl
    have hy : x 6 = Growth.Y k := (closed_balances k E R x q.pos hx).1
    have ht := congrFun tx 1
    simp [envzCons] at ht
    linarith only [ht,hy,hx.1 4,hx.1 5,hx.1 7]
  have hat : Critical.Attractor k m E R x := by
    rcases hm.eq_or_lt with hm|hm
    · subst m
      exact closed_oriented q (reverse := true) safe he hx tx
    · apply attractor_shift q (reverse := true) (u := 0) _ hm hx tx
      simpa using safe
  have hu := Critical.uniform q.pos hm he hr hs x hat
  refine ⟨?_,hu,Critical.stable q.pos hm he hr hs x hat hx tx⟩
  intro y hy hd
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨T,_,hT⟩ := hu {y 0} isCompact_singleton (by simpa) ε hε
  exact ⟨T,hT y rfl hd⟩

def Estimate (k : Nine.Rates) (m E R : ℝ) (x : Species) :=
  ∃ S : Set X, Flow.Body S ∧ ∀ (y : ℝ → Species) (a b : ℝ), a ≤ b →
    (∀ t ∈ Icc a b, HasDerivAt y (velocity k m E R (y t)) t) →
    (∀ t ∈ Icc a b, 0 ≤ y t) → (∀ t ∈ Icc a b, envzCons (y t) = envzCons x) →
    Real.exp (m*b) * gauge S (pick (y b-x)) ≤ Real.exp (m*a) * gauge S (pick (y a-x))

theorem Supports.decay (h : Supports k x) (hx : Growth.PositiveSteady k m E R x) :
    Estimate k m E R x := by
  obtain ⟨q,safe⟩ := h
  refine ⟨q.ball,q.body,?_⟩
  intro y a b hab hd hn ht
  simpa using q.decay_shift (reverse := true) (u := 0) (x := x)
    (by simpa using safe) hx hab hd hn ht

/-- All three association and dissociation rates vary independently, at
any positive totals and any growth rate in the positive equilibrium regime. -/
theorem all_speeds (hb : 0 < b) (hi : 0 < I) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y (sample b I l) < R) :
    ∃ x, Growth.PositiveSteady (sample b I l) m E R x ∧ envzCons x = ![E,R] ∧
      Chemical.Stable (sample b I l) m E R x ∧ Estimate (sample b I l) m E R x := by
  obtain ⟨x,hx,tx⟩ := Regulator.exists_steady (sample_order hb hi hl).regulator hm he hr hy
  have h := covers hb hi hl hm hx
  exact ⟨x,hx,tx,h.stable hm he hr hx tx,h.decay hx⟩

#print axioms all_speeds
end
end GlobalEnvZ.Priced

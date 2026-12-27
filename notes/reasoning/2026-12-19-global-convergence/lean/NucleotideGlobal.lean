import NucleotideBase

namespace GlobalEnvZ.Nucleotide
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Filter Set Topology
open Regulator (driven driven_eq)
noncomputable section

variable {k : Nine.Rates} {m E R : ℝ} {x : Species}

def Config.witness (q : Config k) : Witness k :=
  ⟨q.pos,q.shape.toShape,q.shape.ball,q.shape.body,q.drift⟩

theorem Config.safeAt (q : Config k) (hm : 0 ≤ m) (hx : Growth.PositiveSteady k m E R x)
    (hg : q.G = k 5*x 4) (y : Species) (hy : 0 ≤ y) :
    Flow.Safe q.shape.ball (oriented true k x y) := by
  have h := q.base_safe (mul_pos (q.pos 8) (hx.1 6)).le
    (capture q.pos hm hx (by linarith [q.geo.supply,q.pos 10]) q.geo.flux)
  have h₁ := (q.shape.safe 1 (Or.inl rfl)).scale (mul_nonneg (q.pos 5).le (hy 3))
  have h₂ := (q.shape.safe 2 (Or.inr rfl)).scale (mul_nonneg (q.pos 8).le (hy 0))
  have he : (oriented true k x y : X → X) =
      driven k (k 8*x 6) q.G + (k 5*y 3) • (fun w => projection 1 w - w) +
        (k 8*y 0) • (fun w => projection 2 w - w) := by
    funext w
    simp only [Pi.add_apply,Pi.smul_apply,← driven_eq,hg]
    rfl
  rw [he]
  exact Flow.Safe.add q.shape.cv (Flow.Safe.add q.shape.cv h h₁) h₂

structure RatesOK (k : Nine.Rates) : Prop extends regulator : Regulator.Order k where
  width : k 4*Config.width k ≤ k 7

theorem RatesOK.order (h : RatesOK k) :
    Order (k 0) (k 1) (k 2) (k 3) (k 4) (k 6) (k 7) (K k) (k 10) := by
  have hp := h.pos
  have ho : k 10 < K k := by unfold K; linarith [hp 9]
  let U := k 4*K k/k 3
  have q : Success.Order (k 0) (k 1) (k 2) (k 3) (k 4) U (k 7) (K k) (k 10) :=
    ⟨hp 2,hp 4,hp 7,ho,h.fast,h.off,h.slow,h.transfer,h.supply,h.release,
      (le_min_iff.mp h.catalytic).1,(le_min_iff.mp h.catalytic).2,
      by rw [show K k-k 10 = k 9 by unfold K; ring]; exact h.reserve,le_rfl⟩
  exact ⟨q,hp 6,h.half,h.width⟩

abbrev Works (k : Nine.Rates) (G q : ℝ) :=
  Capture (k 2) (k 3) (k 4) (k 6) (k 7) (k 10) G q

def RatesOK.make (h : RatesOK k) {w q : ℝ} (hw : 0 < w) (v : Works k w q) :
    Config k := ⟨h.pos,w,hw,q,h.order,v⟩

variable {Q : ℝ}

theorem rate_order (h : RatesOK k) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (hg : Works k (k 5*x 4) Q) : Chemical.Stable k m E R x := by
  let q := h.make (mul_pos (h.pos 5) (hx.1 4)) hg
  have hs : m = 0 → Growth.Y k < R := by
    rintro rfl
    have hy : x 6 = Growth.Y k := (closed_balances k E R x h.pos hx).1
    have ht := congrFun tx 1
    simp [envzCons] at ht
    linarith only [ht,hy,hx.1 4,hx.1 5,hx.1 7]
  have safe := q.safeAt hm hx rfl
  have hat : Critical.Attractor k m E R x := by
    rcases hm.eq_or_lt with hm|hm
    · subst m
      exact closed_oriented q.witness (reverse := true) safe he hx tx
    · apply attractor_shift q.witness (reverse := true) (u := 0) _ hm hx tx
      simpa [Config.witness] using safe
  have hu := Critical.uniform h.pos hm he hr hs x hat
  refine ⟨?_,hu,Critical.stable h.pos hm he hr hs x hat hx tx⟩
  intro y hy hd
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨T,_,hT⟩ := hu {y 0} isCompact_singleton (by simpa) ε hε
  exact ⟨T,hT y rfl hd⟩

theorem decay (h : RatesOK k) (hm : 0 ≤ m) (hx : Growth.PositiveSteady k m E R x)
    (hg : Works k (k 5*x 4) Q)
    {y : ℝ → Species} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt y (velocity k m E R (y t)) t)
    (hn : ∀ t ∈ Icc a b, 0 ≤ y t) (ht : ∀ t ∈ Icc a b, envzCons (y t) = envzCons x) :
    let q := h.make (mul_pos (h.pos 5) (hx.1 4)) hg
    Real.exp (m*b) * gauge q.shape.ball (pick (y b-x)) ≤
      Real.exp (m*a) * gauge q.shape.ball (pick (y a-x)) := by
  let q := h.make (mul_pos (h.pos 5) (hx.1 4)) hg
  have z := q.witness.decay_shift (reverse := true) (u := 0) (x := x)
    (by simpa [Config.witness] using q.safeAt hm hx rfl) hx hab hd hn ht
  simpa [Config.witness] using z

theorem all_capture (h : RatesOK k) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (hi : f (k 2) (k 3) (k 4) (k 7) ≤ k 6) : Chemical.Stable k m E R x := by
  obtain ⟨_,v⟩ := h.order.all_capture hi (k 5*x 4)
  exact rate_order h hm he hr hx tx v

#print axioms all_capture
#print axioms rate_order
#print axioms decay
end
end GlobalEnvZ.Nucleotide

import ChemicalBase
import NineOrder

/-! Global stability with a body selected at the specified equilibrium. -/
namespace GlobalEnvZ.Chemical
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Filter Set Topology
noncomputable section

variable {k : Nine.Rates} {x : Species} {m E R : ℝ}

def Config.witness (q : Config k) : Witness k :=
  ⟨q.pos,q.shape.toShape,q.shape.ball,q.shape.body,q.drift⟩

theorem Config.safeAt (q : Config k) (hm : 0 ≤ m) (hx : Growth.PositiveSteady k m E R x)
    (hv : q.v = k 5*x 3) : q.witness.SafeAt x := by
  intro y hy
  have ja : k 7 ≤ k 0 := by linarith [q.test.supply,q.pos 10]
  have h := q.base_safe (mul_pos (q.pos 8) (hx.1 6)).le
    (capture q.pos hm hx ja q.test.flux)
  have h₀ := (q.shape.safe q.test.small 0).scale (mul_nonneg (q.pos 5).le (hy 4))
  have h₂ := (q.shape.safe q.test.small 2).scale (mul_nonneg (q.pos 8).le (hy 0))
  have he : (secant k x y : X → X) =
      adjusted k (k 8*x 6) q.v + (k 5*y 4) • (fun w => projection 0 w - w) +
        (k 8*y 0) • (fun w => projection 2 w - w) := by
    funext w
    simp only [Nine.secant,frozen_apply,Pi.add_apply,Pi.smul_apply,← adjusted_eq,hv]
    change Nine.base k (k 8*x 6) w + _ + _ + _ = (Nine.base k (k 8*x 6) w + (k 5*x 3) • (update 1 w-w)) +
      (k 5*y 4) • (update 0 w-w) + (k 8*y 0) • (update 2 w-w)
    abel
  rw [he]
  exact Flow.Safe.add q.shape.cv (Flow.Safe.add q.shape.cv h h₀) h₂

/-- Attraction, uniform convergence on compact sets and Lyapunov stability. -/
def Stable (k : Nine.Rates) (m E R : ℝ) (x : Species) : Prop :=
    (∀ y : ℝ → Species, Sensor.admissible m E R (y 0) →
      (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
      Tendsto y atTop (𝓝 x)) ∧
    (∀ A : Set Species, IsCompact A → (∀ z ∈ A, Sensor.admissible m E R z) →
      ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ y : ℝ → Species, y 0 ∈ A →
      (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
      ∀ t, T ≤ t → dist (y t) x < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ → Species, 0 ≤ y 0 →
      (m = 0 → envzCons (y 0) = ![E,R]) → dist (y 0) x < r →
      (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
      ∀ t, 0 ≤ t → dist (y t) x < ε)

theorem Config.global (q : Config k) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (hv : q.v = k 5*x 3) :
    Stable k m E R x := by
  have hs : m = 0 → Growth.Y k < R := by
    rintro rfl
    have h : x 6 = Growth.Y k := (closed_balances k E R x q.pos hx).1
    have ht := congrFun tx 1
    simp [envzCons] at ht
    linarith only [ht,h,hx.1 4,hx.1 5,hx.1 7]
  have safe := q.safeAt hm hx hv
  have hat : Critical.Attractor k m E R x := by
    rcases hm.eq_or_lt with h|h
    · subst m
      exact closed_attractor q.witness safe he hx tx
    · exact attractor q.witness safe h hx tx
  have hu := Critical.uniform q.pos hm he hr hs x hat
  unfold Stable
  refine ⟨?_,hu,Critical.stable q.pos hm he hr hs x hat hx tx⟩
  intro y hy hd
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨T,_,hT⟩ := hu {y 0} isCompact_singleton (by simpa) ε hε
  exact ⟨T,hT y rfl hd⟩


/-- All comparisons except the one involving the equilibrium concentration. -/
structure Order (k : Nine.Rates) : Prop where
  pos : ∀ i, 0 < k i
  fast : 5*K k ≤ k 1
  off : 5*K k/2 ≤ k 3
  slow : k 2 ≤ K k/2
  transfer : k 4 ≤ k 10
  supply : k 10+k 7 ≤ k 0
  release : k 0 ≤ k 1
  catalytic : k 7 ≤ min (k 10) (K k/4)
  reserve : k 7+Lmax k ≤ k 9

def V (k : Nine.Rates) := floorRate (k 2) (k 3) (k 4) (k 7) (K k) (k 10)

def Order.config (h : Order k) {v : ℝ} (hv : 0 ≤ v) (hf : V k ≤ k 6+v) : Config k := by
  have hp := h.pos
  have ho : k 10 < K k := by unfold K; linarith [hp 9]
  let U := k 4*K k/k 3
  have hu : 0 < U := div_pos (mul_pos (hp 4) (add_pos (hp 9) (hp 10))) (hp 3)
  have q : Success.Order (k 0) (k 1) (k 2) (k 3) (k 4) U (k 7) (K k) (k 10) :=
    ⟨hp 2,hp 4,hp 7,ho,h.fast,h.off,h.slow,h.transfer,h.supply,h.release,
      (le_min_iff.mp h.catalytic).1,(le_min_iff.mp h.catalytic).2,
      by rw [show K k-k 10 = k 9 by unfold K; ring]; exact h.reserve,le_rfl⟩
  exact ⟨hp,_,_,_,_,U,hu,v,hv,rfl,hf,q.test⟩

/-- Physical stability criterion with the equilibrium association term retained. -/
theorem rate_order (h : Order k) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (hf : V k ≤ k 6+k 5*x 3) : Stable k m E R x :=
  (h.config (mul_pos (h.pos 5) (hx.1 3)).le hf).global hm he hr hx tx rfl

theorem decay (h : Order k) (hm : 0 ≤ m) (hx : Growth.PositiveSteady k m E R x)
    (hf : V k ≤ k 6+k 5*x 3)
    {y : ℝ → Species} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt y (velocity k m E R (y t)) t)
    (hn : ∀ t ∈ Icc a b, 0 ≤ y t) (ht : ∀ t ∈ Icc a b, envzCons (y t) = envzCons x) :
    let q := h.config (mul_pos (h.pos 5) (hx.1 3)).le hf
    Real.exp (m*b) * gauge q.shape.ball (pick (y b-x)) ≤
      Real.exp (m*a) * gauge q.shape.ball (pick (y a-x)) := by
  let q := h.config (mul_pos (h.pos 5) (hx.1 3)).le hf
  exact q.witness.decay (q.safeAt hm hx rfl) hx hab hd hn ht

#print axioms Config.global
#print axioms rate_order
#print axioms decay
end
end GlobalEnvZ.Chemical

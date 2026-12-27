import ChemicalNorm

/-! A loss in the decay rate can pay for a deficit in equilibrium association. -/
namespace GlobalEnvZ.Chemical
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Filter Topology Set
noncomputable section
variable {k : Nine.Rates} {x : Species} {m E R : ℝ}

def deficit (k : Nine.Rates) (x : Species) :=
  max (V k - (k 6 + k 5*x 3)) 0

def loss (k : Nine.Rates) (x : Species) := deficit k x * amplification k

def Order.compensated (h : Order k) (hx : Growth.PositiveSteady k m E R x) : Config k :=
  h.config (add_nonneg (mul_pos (h.pos 5) (hx.1 3)).le (le_max_right (V k - (k 6+k 5*x 3)) 0))
    (by linarith only [le_max_left (V k - (k 6+k 5*x 3)) 0])

theorem decay_with_loss (h : Order k) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R x) {y : ℝ → Species} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt y (velocity k m E R (y t)) t)
    (hn : ∀ t ∈ Icc a b, 0 ≤ y t) (ht : ∀ t ∈ Icc a b, envzCons (y t) = envzCons x) :
    let q := h.compensated hx
    Real.exp ((m-loss k x)*b) * gauge q.shape.ball (pick (y b-x)) ≤
      Real.exp ((m-loss k x)*a) * gauge q.shape.ball (pick (y a-x)) := by
  let q := h.compensated hx
  exact q.witness.decay_shift (reverse := false) (u := loss k x)
    (q.shift_safe hm hx (r := deficit k x) (le_max_right _ _) rfl) hx hab hd hn ht

theorem stable_with_loss (h : Order k) (he : 0 < E) (hr : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (hl : loss k x < m) : Stable k m E R x := by
  have hm : 0 < m := lt_of_le_of_lt
    (mul_nonneg (le_max_right _ _) (zero_le_one.trans (amp_ge h.pos))) hl
  let q := h.compensated hx
  have hat := attractor_shift q.witness (reverse := false)
    (q.shift_safe hm.le hx (r := deficit k x) (le_max_right _ _) rfl) hl hx tx
  have hs : m = 0 → Growth.Y k < R := fun ht => (hm.ne' ht).elim
  have hu := Critical.uniform h.pos hm.le he hr hs x hat
  refine ⟨?_,hu,Critical.stable h.pos hm.le he hr hs x hat hx tx⟩
  intro y hy hd
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨T,_,hT⟩ := hu {y 0} isCompact_singleton (by simpa) ε hε
  exact ⟨T,hT y rfl hd⟩

def cutoff (k : Nine.Rates) :=
  max (V k-k 6) 0 * amplification k

theorem beyond_cutoff (h : Order k) (he : 0 < E) (hr : 0 < R)
    (hm : 0 < m) (hc : cutoff k ≤ m) :
    ∃ x, Growth.PositiveSteady k m E R x ∧ envzCons x = ![E,R] ∧ Stable k m E R x := by
  obtain ⟨x,hx⟩ := Growth.equilibrium_exists h.pos hm he hr
  have tx := Critical.equilibrium_totals hm x hx.2
  refine ⟨x,hx,tx,stable_with_loss h he hr hx tx ?_⟩
  unfold loss deficit
  rw [max_mul_of_nonneg _ _ (zero_le_one.trans (amp_ge h.pos)),zero_mul]
  refine max_lt ?_ hm
  apply lt_of_lt_of_le _ hc
  exact mul_lt_mul_of_pos_right (lt_of_lt_of_le (by linarith only [mul_pos (h.pos 5) (hx.1 3)])
    (le_max_left _ _)) (zero_lt_one.trans_le (amp_ge h.pos))

#print axioms stable_with_loss
#print axioms decay_with_loss
#print axioms beyond_cutoff
end
end GlobalEnvZ.Chemical

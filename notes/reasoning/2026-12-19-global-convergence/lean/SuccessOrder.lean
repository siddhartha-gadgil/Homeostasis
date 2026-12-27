import NineOrder
import SuccessBase

/-! # Physical comparisons and the full closed-system dichotomy -/

namespace GlobalEnvZ.Success
open Nine
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Filter Set Topology
noncomputable section


def Config.cert {k : Nine.Rates} (q : Config k) : Nine.Certificate k :=
  ⟨⟨q.pos,q.shape.toShape,q.shape.ball,q.shape.body,q.drift⟩,
    by linarith [q.test.supply,q.pos 10],q.test.flux,q.shape.safe q.test.small,q.base_safe⟩

def ordered {k : Nine.Rates} (hp : ∀ i, 0 < k i)
    (hb : 5*K k ≤ k 1) (hd : 5*K k/2 ≤ k 3) (hc : k 2 ≤ K k/2)
    (hf : k 4 ≤ k 10) (hs : k 10+k 7 ≤ k 0) (ha : k 0 ≤ k 1)
    (hj : k 7 ≤ min (k 10) (K k/4)) (hn : k 7+Lmax k ≤ k 9)
    (hu : k 4*K k/k 3 ≤ k 6) : Config k := by
  have ho : k 10 < K k := by unfold K; linarith [hp 9]
  have h : Order (k 0) (k 1) (k 2) (k 3) (k 4) (k 6) (k 7) (K k) (k 10) :=
    ⟨hp 2,hp 4,hp 7,ho,hb,hd,hc,hf,hs,ha,(le_min_iff.mp hj).1,
      (le_min_iff.mp hj).2,by rw [show K k-k 10 = k 9 by unfold K; ring]; exact hn,hu⟩
  exact ⟨hp,_,_,_,_,h.test⟩

/-- Global stability allowing transfer success arbitrarily close to one. -/
theorem rate_order {k : Nine.Rates} {m E R : ℝ} (hp : ∀ i, 0 < k i)
    (hb : 5*K k ≤ k 1) (hd : 5*K k/2 ≤ k 3) (hc : k 2 ≤ K k/2)
    (hf : k 4 ≤ k 10) (hs : k 10+k 7 ≤ k 0) (ha : k 0 ≤ k 1)
    (hj : k 7 ≤ min (k 10) (K k/4)) (hn : k 7+Lmax k ≤ k 9)
    (hu : k 4*K k/k 3 ≤ k 6)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R) :
    (m = 0 → R ≤ Growth.Y k →
      ∀ y : ℝ → Species, envzCons (y 0) = ![E,R] →
        (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
        (∀ t, 0 ≤ t → 0 ≤ y t) → Tendsto y atTop (𝓝 (Critical.corner E R))) ∧
    ((m = 0 → Growth.Y k < R) →
      ∃ x : Species, Growth.PositiveSteady k m E R x ∧ envzCons x = ![E,R] ∧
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
          ∀ t, 0 ≤ t → dist (y t) x < ε)) :=
  (ordered hp hb hd hc hf hs ha hj hn hu).cert.global hm he hr

#print axioms ordered
#print axioms rate_order
end
end GlobalEnvZ.Success

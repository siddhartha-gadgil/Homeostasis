import NineClosed

/-! # Physical comparisons and the full closed-system dichotomy -/

namespace GlobalEnvZ.Nine
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Filter Set Topology
noncomputable section

/-- For arbitrary growth and protein totals, every admissible trajectory
converges. In a closed system a positive limit requires regulator excess
and an initial state other than the stationary corner. -/
theorem Certificate.global {k : Rates} {m E R : ℝ} (q : Certificate k)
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
          ∀ t, 0 ≤ t → dist (y t) x < ε)) := by
  have hp := q.pos
  constructor
  · rintro rfl hs y ht hv hn
    obtain ⟨_,_,h⟩ := Critical.critical_relaxation hp he hr hs
    exact (h y ht hv hn).1
  intro hs
  rcases hm.eq_or_lt with h|h
  · subst m
    obtain ⟨x,hx,ht,hy,hc',hs'⟩ := closed_global q he (hs rfl)
    refine ⟨x,hx,ht,hy,hc',fun ε hε => ?_⟩
    obtain ⟨r,hp',hg⟩ := hs' ε hε
    exact ⟨r,hp',fun y hn ht' => hg y hn (ht' rfl)⟩
  · obtain ⟨x,hx,ht,hy,hc',hs'⟩ := nine_global q h he hr
    refine ⟨x,hx,ht,fun y hn => hy y hn.1,
      fun A hA hn => hc' A hA (fun z hz => (hn z hz).1),fun ε hε => ?_⟩
    obtain ⟨r,hp',hg⟩ := hs' ε hε
    exact ⟨r,hp',fun y hn _ => hg y hn⟩

theorem rate_order {k : Rates} {m E R : ℝ} (hp : ∀ i, 0 < k i)
    (hb : 4*K k ≤ k 1) (hd : 5*K k/2 ≤ k 3) (hc : k 2 ≤ K k/2)
    (hf : k 4 ≤ 4*k 10) (ha : k 0 ≤ k 1) (hu : max (k 4) (k 10) ≤ k 6)
    (hj : k 7 ≤ min (k 0) (min (k 10) (K k/2)))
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
  (ordered hp hb hd hc hf ha hu hj).cert.global hm he hr

#print axioms rate_order
end
end GlobalEnvZ.Nine

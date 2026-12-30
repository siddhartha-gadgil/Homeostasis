import VariationInterior
import FlatLimit
import NetSlowCoreBoundaryClosed

namespace GlobalEnvZ.BoundaryLimits
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
open LeanTheory.CRN.Design.Critical
noncomputable section
variable {E R m : ℝ} {k : Nine.Rates} {x : Species} {z : ℝ → Species}

theorem growing (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 < m)
    (hn : ∀ t, 0 ≤ t → 0 ≤ z t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t)
    (hx : MapClusterPt x atTop z) : ∀ i, 0 < x i :=
  Variation.positive hk hm he hr (Flat.cluster_core hm hn hd).1.1 x hx

/-- Interior points of a growing core and the sole possible closed boundary state. -/
theorem core_points (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    {S : Set Species} (hs : Core k m E R S) (hx : x ∈ S) :
    (m = 0 ∧ x = corner E R) ∨ ∀ i, 0 < x i := by
  rcases hm.eq_or_lt with e|p
  swap
  · exact Or.inr (Variation.positive hk p he hr hs x hx)
  subst m
  rcases (lower hk x (hs.nonneg x hx)).1.eq_or_lt with w|wx
  · exact Or.inl ⟨rfl,W_zero hk x (hs.nonneg x hx) (hs.totals x hx) w.symm⟩
  right
  have a0 := hs.adp hk he x hx wx
  have n := hs.nonneg x hx
  obtain ⟨y,hy,my,dy⟩ := hs.lift x hx
  have zero (i : Fin 8) (e : x i = 0) : velocity k 0 E R x i = 0 := by
    have peak : IsLocalMin (fun t => y t i) 0 := by
      filter_upwards with t
      change y 0 i ≤ y t i
      rw [hy,e]
      exact hs.nonneg _ (my t) i
    simpa only [hy] using peak.hasDerivAt_eq_zero (hasDerivAt_pi.mp (dy 0) i)
  have force (i : Fin 8) (f : x i = 0 → 0 < velocity k 0 E R x i) : 0 < x i :=
    (n i).lt_of_ne fun e => (f e.symm).ne' (zero i e.symm)
  have b (i j) := mul_nonneg (hk i).le (n j)
  have a1 : 0 < x 1 := by
    apply force; intro e; simp [velocity,envz_field,e]
    linarith only [b 3 2,b 7 5,mul_pos (hk 0) a0]
  have a4 : 0 < x 4 := by
    apply force; intro e
    have r := zero 4 e
    simp [velocity,envz_field,e] at r
    have h5 : x 5 = 0 := by
      apply (mul_eq_zero.mp (show k 6*x 5 = 0 by linarith [b 6 5,b 10 7])).resolve_left (hk 6).ne'
    have h7 : x 7 = 0 := by
      apply (mul_eq_zero.mp (show k 10*x 7 = 0 by linarith [b 6 5,b 10 7])).resolve_left (hk 10).ne'
    have tr : x 4+x 5+x 6+x 7 = R := congrFun (hs.totals x hx) 1
    have hp : 0 < x 6 := by linarith
    have q := zero 7 h7
    simp [velocity,envz_field,h7,-mul_eq_zero] at q
    exfalso
    exact (mul_pos (mul_pos (hk 8) a0) hp).ne' q
  have a2 : 0 < x 2 := by
    apply force; intro e; simp [velocity,envz_field,e]
    exact mul_pos (hk 2) a1
  have a3 : 0 < x 3 := by
    apply force; intro e; simp [velocity,envz_field,e]
    linarith only [mul_pos (hk 4) a2,b 6 5]
  have a5 : 0 < x 5 := by
    apply force; intro e; simp [velocity,envz_field,e]
    exact mul_pos (mul_pos (hk 5) a3) a4
  have a6 : 0 < x 6 := by
    apply force; intro e; simp [velocity,envz_field,e]
    linarith only [b 9 7,mul_pos (hk 7) a5]
  have a7 : 0 < x 7 := by
    apply force; intro e; simp [velocity,envz_field,e]
    exact mul_pos (mul_pos (hk 8) a0) a6
  intro i
  fin_cases i <;> norm_num <;> assumption

theorem closed (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : Growth.Y k < R)
    (h : Orbit k 0 E R z) (live : z 0 ≠ corner E R)
    (hx : MapClusterPt x atTop z) : ∀ i, 0 < x i := by
  have hs := Crossing.Net.SlowCore.Boundary.orbit_core h
  have pos : 0 < W k (z 0) :=
    lt_of_le_of_ne (lower hk _ (h 0 le_rfl).1).1 fun eq =>
      live (W_zero hk _ (h 0 le_rfl).1 (h 0 le_rfl).2.1 eq.symm)
  have wx : 0 < W k x := by
    apply lt_of_lt_of_le (lt_min (sub_pos.mpr hr) pos)
    apply (isClosed_le continuous_const (continuous_W k)).mem_of_mapClusterPt hx
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact persistence hk z (h 0 le_rfl).2.1 (fun s u => (h s u).1)
      (fun s u => (h s u).2.2) t ht
  rcases core_points hk he ((Growth.Y_pos hk).trans hr) le_rfl hs hx with h|h
  · rw [h.2] at wx
    simp [W,corner] at wx
  exact h

#print axioms core_points
#print axioms growing
#print axioms closed
end
end GlobalEnvZ.BoundaryLimits

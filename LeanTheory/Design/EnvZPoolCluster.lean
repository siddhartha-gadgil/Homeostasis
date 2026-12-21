/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZPoolBarrier

/-! # Free regulator displacement on the full cluster set -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

open Set Filter
open scoped Topology

/-- Free-pool control and exclusion of the closed boundary on a compact
set swept out by complete orbits. -/
theorem pool_core_width (k : Fin 11 → ℝ) (m E R ρ : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hρ : x 6 + E ≤ ρ * R) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (S : Set (Fin 8 → ℝ)) (hc : IsCompact S)
    (ht : ∀ u ∈ S, envzCons u = ![E, R]) (hn' : ∀ u ∈ S, ∀ i, 0 ≤ u i)
    (hbar : m = 0 → ∀ u ∈ S, l.W u < R + E)
    (lift : ∀ u ∈ S, ∃ g : C(ℝ, Fin 8 → ℝ), g 0 = u ∧ (∀ t, g t ∈ S) ∧
      ∀ t i, HasDerivAt (fun s => g s i) (Phase.velocity k m E R (g t) i) t)
    (B : ℝ) (s : ℝ) (ux : s ≤ l.L x ∧ l.L x ≤ s + B)
    (us : ∀ u ∈ S, s ≤ l.L u ∧ l.L u ≤ s + B) :
    ∀ z, z ∈ S → (0 < m ∨ 0 < z 0) ∧
      |z 6 - x 6| ≤ B + ρ * E ∧ |z 4 - x 4| ≤ B + E := by
  intro z hz
  have hne : S.Nonempty := ⟨z,hz⟩
  have hp (u) (hu : u ∈ S) : 0 < m ∨ 0 < u 0 := by
    rcases hm.eq_or_lt with hm' | hm'
    · right
      subst m
      have hlt := hbar rfl u hu
      by_contra! ha
      apply hlt.ne
      apply boundary_value k E R x u hk hE hx tx l (ht u hu) (hn' u hu)
        _ (le_antisymm ha (hn' u hu 0))
      obtain ⟨g,hg,hcl,hg'⟩ := lift u hu
      intro i hi
      have hmin : IsLocalMin (fun t => g t i) 0 := by
        apply Eventually.of_forall
        intro s
        dsimp only
        rw [hg,hi]
        exact hn' _ (hcl s) i
      simpa only [hg] using hmin.hasDerivAt_eq_zero (hg' 0 i)
    · exact Or.inl hm'
  refine ⟨hp z hz,?_⟩
  have hW : Continuous l.W := by unfold Potential.W Potential.L; fun_prop
  obtain ⟨a,ha,hmin⟩ := hc.exists_isMinOn hne hW.continuousOn
  obtain ⟨b,hb,hmax⟩ := hc.exists_isMaxOn hne hW.continuousOn
  have hstat (u) (hu : u ∈ S) (hext : IsMinOn l.W S u ∨ IsMaxOn l.W S u) :
      l.W (Phase.velocity k m E R u) = 0 := by
    obtain ⟨g,hg,hcl,hg'⟩ := lift u hu
    have der := l.derivative _ _ 0 (hg' 0)
    rw [hg] at der
    rcases hext with h | h
    · have hh : IsLocalMin (fun t => l.W (g t)) 0 := by
        apply Eventually.of_forall
        intro t
        dsimp only
        rw [hg]
        exact h (hcl t)
      exact hh.hasDerivAt_eq_zero der
    · have hh : IsLocalMax (fun t => l.W (g t)) 0 := by
        apply Eventually.of_forall
        intro t
        dsimp only
        rw [hg]
        exact h (hcl t)
      exact hh.hasDerivAt_eq_zero der
  have lo := sample_control k m E R ρ x a z hk hm hE hx l tx (ht _ ha) (ht _ hz)
    (hn' _ ha) (hn' _ hz) hρ hρ₀ hρ₁ (hp _ ha) (hstat _ ha (.inl hmin))
    B s ux (us _ ha) (us _ hz)
  have hi := sample_control k m E R ρ x b z hk hm hE hx l tx (ht _ hb) (ht _ hz)
    (hn' _ hb) (hn' _ hz) hρ hρ₀ hρ₁ (hp _ hb) (hstat _ hb (.inr hmax))
    B s ux (us _ hb) (us _ hz)
  have er : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
  have ez : z 4 + z 5 + z 6 + z 7 = R := congrFun (ht z hz) 1
  have hl : l.W a ≤ l.W z := hmin hz
  have hh : l.W z ≤ l.W b := hmax hz
  have h₁ := abs_le.mp lo.1
  have h₂ := abs_le.mp lo.2
  have h₃ := abs_le.mp hi.1
  have h₄ := abs_le.mp hi.2
  unfold Potential.W boundPool at *
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [er,ez,hl,hh,h₁.1,h₂.1,h₃.2,h₄.2]

theorem pool_core (k : Fin 11 → ℝ) (m E R ρ : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hρ : x 6 + E ≤ ρ * R) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (S : Set (Fin 8 → ℝ)) (hc : IsCompact S)
    (ht : ∀ u ∈ S, envzCons u = ![E, R]) (hn' : ∀ u ∈ S, ∀ i, 0 ≤ u i)
    (hbar : m = 0 → ∀ u ∈ S, l.W u < R + E)
    (lift : ∀ u ∈ S, ∃ g : C(ℝ, Fin 8 → ℝ), g 0 = u ∧ (∀ t, g t ∈ S) ∧
      ∀ t i, HasDerivAt (fun s => g s i) (Phase.velocity k m E R (g t) i) t) :
    let B := (1 + l.a + l.extra) * E
    ∀ z, z ∈ S → (0 < m ∨ 0 < z 0) ∧
      |z 6 - x 6| ≤ B + ρ * E ∧ |z 4 - x 4| ≤ B + E := by
  intro B
  apply pool_core_width k m E R ρ x hk hm hE hx tx l hρ hρ₀ hρ₁ S hc ht hn' hbar lift B (-E)
  · refine ⟨(l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le) x
      (fun i => (hx.1 i).le) tx).1,?_⟩
    unfold B
    linarith only [(l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le) x
      (fun i => (hx.1 i).le) tx).2.1]
  intro u hu
  refine ⟨(l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le) u (hn' u hu) (ht u hu)).1,?_⟩
  unfold B
  linarith only [(l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le) u
    (hn' u hu) (ht u hu)).2.1]

/-- Bounds for both free regulator pools on the cluster set of any
bounded trajectory with prescribed limiting totals. In the closed system the trajectory
must contain a point other than the fully phosphorylated boundary state. -/
theorem pool_cluster_box (k : Fin 11 → ℝ) (m E R ρ : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hρ : x 6 + E ≤ ρ * R) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (y : ℝ → Fin 8 → ℝ) (hy₀ : m = 0 → ∀ t, 0 < t → envzCons (y t) = ![E, R])
    (M : ℝ) (hbnd : ∀ t, 0 < t → y t ∈ Icc 0 (fun _ => M))
    (htot : ∀ z, MapClusterPt z atTop y → envzCons z = ![E, R])
    (hn : ∀ t, 0 < t → ∀ i, 0 ≤ y t i)
    (hd : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => y s i) (Phase.velocity k m E R (y t) i) t)
    (hs : m = 0 → ∃ t, 0 < t ∧ (y t 6 < R ∨ y t 3 < E)) :
    let B := (1 + l.a + l.extra) * E
    ∀ z, MapClusterPt z atTop y → |z 6 - x 6| ≤ B + ρ * E ∧ |z 4 - x 4| ≤ B + E := by
  intro B z hz
  let K : Set (Fin 8 → ℝ) := Icc 0 (fun _ => M)
  let S := {u | MapClusterPt u atTop y}
  have hK : IsCompact K := isCompact_Icc
  have he : ∀ᶠ t in atTop, y t ∈ K :=
    (eventually_gt_atTop 0).mono hbnd
  have hsub : S ⊆ K := fun _ hu => hK.isClosed.mem_of_mapClusterPt hu he
  have hc : IsCompact S := hK.of_isClosed_subset isClosed_setOfPred_clusterPt hsub
  have hn' (u) (hu : u ∈ S) : ∀ i, 0 ≤ u i := (hsub hu).1
  have ht (u) (hu : u ∈ S) : envzCons u = ![E, R] :=
    htot u hu
  have cv : Continuous (Phase.velocity k m E R) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [Phase.velocity,envz_field,Fin.isValue] <;> fun_prop
  have lift := LimitPaths.through_cluster _ cv y K hK
    hbnd hd
  have hbar (hm' : m = 0) (u) (hu : u ∈ S) : l.W u < R + E := by
    subst m
    have hy := hy₀ rfl
    obtain ⟨t,ht',hst⟩ := hs rfl
    have hinit := l.start (hk 10).le (le_add_of_nonneg_left (hk 9).le)
        _ (hn t ht') (hy t ht') hst
    exact closed_barrier k E R x hk hE hx l tx y hy hn hd t ht' hinit u hu
  apply (pool_core k m E R ρ x hk hm hE hx tx l hρ hρ₀ hρ₁ S hc ht hn' hbar
    (fun u hu => ?_) z hz).2
  obtain ⟨g,hg,hcl,hg',_⟩ := lift u hu
  exact ⟨g,hg,hcl,hg'⟩

/-- Bounds for both free regulator pools on the cluster set of any
trajectory in the prescribed class. In the closed system the trajectory
must contain a point other than the fully phosphorylated boundary state. -/
theorem pool_cluster (k : Fin 11 → ℝ) (m E R ρ : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hρ : x 6 + E ≤ ρ * R) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (y : ℝ → Fin 8 → ℝ) (hy : ∀ t, 0 < t → envzCons (y t) = ![E, R])
    (hn : ∀ t, 0 < t → ∀ i, 0 ≤ y t i)
    (hd : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => y s i) (Phase.velocity k m E R (y t) i) t)
    (hs : m = 0 → ∃ t, 0 < t ∧ (y t 6 < R ∨ y t 3 < E)) :
    let B := (1 + l.a + l.extra) * E
    ∀ z, MapClusterPt z atTop y → |z 6 - x 6| ≤ B + ρ * E ∧ |z 4 - x 4| ≤ B + E := by
  apply pool_cluster_box k m E R ρ x hk hm hE hx tx l hρ hρ₀ hρ₁ y (fun _ => hy) (E + R)
    (fun t ht => Phase.species_bound E R _ (hy t ht) (hn t ht)) _ hn hd hs
  intro z hz
  exact (isClosed_eq envzCons.continuous_of_finiteDimensional continuous_const).mem_of_mapClusterPt
    hz ((eventually_gt_atTop 0).mono hy)

/-- Productive ATP capture relative to ADP binding, in physical rates. -/
def ratio (k : Fin 11 → ℝ) := k 2 * k 4 / (k 1 * (k 3 + k 4))

/-- The dimensionless potential oscillation from the measured-pool argument. -/
def poolWidth (α δ ρ : ℝ) := (1 + α) / 30 + ρ * δ

/-- Displacement of the two free pools under the abundance and phosphorylation
hypotheses. Only the upper bound on the competition ratio is needed here.
The phosphorylation fraction includes the removal complex. -/
theorem measured_pools (k : Fin 11 → ℝ) (m E R f : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hα : ratio k ≤ 6 / 5)
    (y : ℝ → Fin 8 → ℝ) (hy : ∀ t, 0 < t → envzCons (y t) = ![E, R])
    (hn : ∀ t, 0 < t → ∀ i, 0 ≤ y t i)
    (hd : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => y s i) (Phase.velocity k m E R (y t) i) t)
    (hs : m = 0 → ∃ t, 0 < t ∧ (y t 6 < R ∨ y t 3 < E)) :
    let ρ := f + 1 / 30
    let B := poolWidth (ratio k) (m / (k 9 + k 10)) ρ
    ∀ z, MapClusterPt z atTop y →
      |z 6 - x 6| ≤ R * (B + ρ / 30) ∧ |z 4 - x 4| ≤ R * (B + 1 / 30) := by
  intro ρ B
  have hr : 0 < R := by linarith
  have hρ : x 6 + E ≤ ρ * R := by unfold ρ; linarith [hx.1 7]
  have hρ₀ : 0 ≤ ρ := by unfold ρ; linarith
  have hρ₁ : ρ ≤ 1 := by unfold ρ; linarith
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have hy' : competition (freeze k x hk hx.1) * E ≤ x 6 := by
    change ratio k * E ≤ x 6
    linarith [mul_le_mul_of_nonneg_right hα hE.le,mul_le_mul_of_nonneg_right hf₀ hr.le,
      hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
  obtain ⟨l⟩ := equilibrium_potential k m E R x hk hm hx tx hy'
  have hl := (l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le) x
    (fun i => (hx.1 i).le) tx).1
  have hrate : l.rate * E ≤ m * (ρ * R) := by
    rw [potential_rate k m E R x hk hx l tx]
    exact mul_le_mul_of_nonneg_left (by unfold Potential.W; linarith) hm
  have hK := add_pos (hk 9) (hk 10)
  have hα₀ : 0 < ratio k := div_pos (mul_pos (hk 2) (hk 4))
    (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
  have he₁ : l.a ≤ ratio k := (l.bounds (hk 10).le).2.1
  have he₂ : l.extra ≤ l.rate / (k 9 + k 10) := l.extra_le (le_add_of_nonneg_left (hk 9).le)
  have hB : (1 + l.a + l.extra) * E ≤ R * B := by
    unfold B poolWidth
    have hh := div_le_div_of_nonneg_right hrate hK.le
    simp only [div_eq_mul_inv] at *
    linarith only [hh,hR,mul_le_mul_of_nonneg_left hR hα₀.le,
      mul_le_mul_of_nonneg_right he₁ hE.le,mul_le_mul_of_nonneg_right he₂ hE.le]
  intro z hz
  obtain ⟨h₁,h₂⟩ := pool_cluster k m E R ρ x hk hm hE hx tx l hρ hρ₀ hρ₁ y hy hn hd hs z hz
  change (1 + l.a + l.extra) * E ≤ R * B at hB
  constructor
  · linarith only [h₁,hB,mul_le_mul_of_nonneg_left hR hρ₀]
  · linarith only [h₂,hB,hR]

end LeanTheory.CRN.Design.Sensor

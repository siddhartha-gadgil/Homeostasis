/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZTradeoff
public import LeanTheory.Design.EnvZRemovalTest
public import LeanTheory.Design.EnvZExcursion

/-! # Convergence under abundance and competition inequalities -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

open Set Filter Phase
open scoped Topology


private theorem scale_gain (R E d p δ n j ρ B : ℝ)
    (hr : 0 < R) (hE : 30 * E ≤ R) (hd : 0 < d) (hp : 0 < p)
    (hδ : 0 ≤ δ) (hn : 0 ≤ n) (hj : 0 ≤ j) (hρ : 0 ≤ ρ)
    (hsq : d ^ 2 + p ^ 2 ≤ n ^ 2)
    (hg : 0 < d * p - 1.011 * ((1 + δ) * p * (B / 2 + j * (1 / 60 + B + 1 / 30)) +
      d * (3 * (B + 1 / 30) / 2 + 1 / 60) + (1 + δ) * n * (B + ρ / 30))) :
    let a := (1 + δ) / (R * d)
    let b := 1 / (R * p)
    let N := (1 + δ) * n / (R * d * p)
    a ^ 2 + b ^ 2 ≤ N ^ 2 ∧
      1.011 * loopGain a b N j (R * B) E (R * B + ρ * E) (R * B + E) < 1 := by
  intro a b N
  constructor
  · unfold a b N
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg (1 + δ)),
      mul_nonneg (show 0 ≤ (1 + δ) ^ 2 - 1 by nlinarith) (sq_nonneg d)]
  have h : E ≤ R / 30 := by linarith
  refine lt_of_le_of_lt (b := 1.011 * loopGain a b N j (R * B) (R / 30)
    (R * B + ρ * (R / 30)) (R * B + R / 30)) ?_ ?_
  · have ha : 0 ≤ a := by unfold a; positivity
    have hb : 0 ≤ b := by unfold b; positivity
    have hN : 0 ≤ N := by unfold N; positivity
    unfold loopGain
    gcongr
  · unfold loopGain a b N
    field_simp
    linarith only [mul_pos hr hg,hg]

theorem measured_numbers (k : Fin 11 → ℝ) (m E R f : ℝ) (x : Fin 8 → ℝ)
    (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 2 / 15) :
    ∃ ρ a b N B : ℝ, x 6 + E ≤ ρ * R ∧ 0 ≤ ρ ∧ ρ < 1 ∧ 1 / x 6 ≤ a ∧
      1 / x 4 ≤ b ∧ 0 ≤ N ∧ a ^ 2 + b ^ 2 ≤ N ^ 2 ∧
      R * poolWidth (6 / 5 - 9 * δ) δ (f + 1 / 30) ≤ B ∧
      1.011 * loopGain a b N (share ρ (x 7 / E)) B E (B + ρ * E) (B + E) < 1 := by
  let ρ := f + 1 / 30
  let t := x 7 / E
  have hr : 0 < R := by linarith
  have hρ : x 6 + E ≤ ρ * R := by unfold ρ; linarith [hx.1 7]
  have hρ₀ : 0 ≤ ρ := by unfold ρ; linarith
  have hρ₁ : ρ < 1 := by unfold ρ; linarith
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  let B := poolWidth (6 / 5 - 9 * δ) δ ρ
  have ht : 0 ≤ t := div_nonneg (hx.1 7).le hE.le
  have ht' : t ≤ 1 := by
    apply (div_le_iff₀ hE).mpr
    linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
  obtain ⟨n,hn₀,hsq,hg⟩ := tradeoff f t δ hf₀ hf₁ ht ht' hδ hδ'
  have hj : 0 ≤ share ρ t := mul_nonneg hρ₀ (by nlinarith)
  have hd' : 0 < f - t / 30 := by linarith
  have hp : 0 < 1 - ρ := by linarith
  obtain ⟨hN,hgain⟩ := scale_gain R E (f - t / 30) (1 - ρ) δ n (share ρ t) ρ B
    hr hR hd' hp hδ hn₀ hj hρ₀ hsq hg
  refine ⟨ρ,_,_,_,_,hρ,hρ₀,hρ₁,?_,?_,?_,hN,le_rfl,hgain⟩
  · refine le_trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hδ) (hx.1 6).le) ?_
    apply div_le_div_of_nonneg_left (add_nonneg zero_le_one hδ) (mul_pos hr hd')
    have htE : t * E = x 7 := div_mul_cancel₀ _ hE.ne'
    linarith [mul_le_mul_of_nonneg_left hR ht]
  · apply div_le_div_of_nonneg_left zero_le_one (mul_pos hr hp)
    have hu : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
    unfold ρ
    linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  · exact div_nonneg (mul_nonneg (add_nonneg zero_le_one hδ) hn₀)
      (mul_pos (mul_pos hr hd') hp).le

/-- The numerical hypotheses give explicit witnesses for the gain criterion. -/
theorem measured_test (k : Fin 11 → ℝ) (m E R f : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hcomp : ratio k + 9 * (m / (k 9 + k 10)) ≤ 6 / 5 ∨ turnoverTest k R ∨ removalTest k m E R f) :
    ∃ (l : Potential (freeze k x hk hx.1) (k 10)) (ρ a b N B : ℝ),
      x 6 + E ≤ ρ * R ∧ 0 ≤ ρ ∧ ρ < 1 ∧ 1 / x 6 ≤ a ∧
      1 / x 4 ≤ b ∧ 0 ≤ N ∧ a ^ 2 + b ^ 2 ≤ N ^ 2 ∧
      (1 + l.a + l.extra) * E ≤ B ∧
      1.011 * loopGain a b N (share ρ (x 7 / E)) B E (B + ρ * E) (B + E) < 1 := by
  let ρ := f + 1 / 30
  have hr : 0 < R := by linarith
  have hρ : x 6 + E ≤ ρ * R := by unfold ρ; linarith [hx.1 7]
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have ex : ∃ (l : Potential (freeze k x hk hx.1) (k 10)) (δ : ℝ),
      0 ≤ δ ∧ δ ≤ 2 / 15 ∧
      (1 + l.a + l.extra) * E ≤ R * poolWidth (6 / 5 - 9 * δ) δ ρ := by
    rcases hcomp with hcomp|hcomp
    · -- Allow a nonzero interpolation parameter for the growth comparison.
      let δ := m / (k 9 + k 10)
      have hK := add_pos (hk 9) (hk 10)
      have hδ : 0 ≤ δ := div_nonneg hm hK.le
      change ratio k + 9 * δ ≤ 6 / 5 at hcomp
      have hα : ratio k ≤ 6 / 5 := by linarith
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
      have hα₀ : 0 < ratio k := div_pos (mul_pos (hk 2) (hk 4))
        (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
      have h₁ : l.a ≤ ratio k := (l.bounds (hk 10).le).2.1
      have h₂ : l.extra ≤ l.rate / (k 9 + k 10) := l.extra_le (le_add_of_nonneg_left (hk 9).le)
      refine ⟨l,δ,hδ,by linarith,?_⟩
      unfold poolWidth
      have hh : l.rate / (k 9 + k 10) * E ≤ δ * (ρ * R) := by
        unfold δ
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hrate hK.le
      linarith only [mul_le_mul_of_nonneg_right h₁ hE.le,mul_le_mul_of_nonneg_right h₂ hE.le,
        hh,hR,mul_le_mul_of_nonneg_left hR hα₀.le,
        mul_le_mul_of_nonneg_right hcomp hr.le]
    obtain ⟨l,hl⟩ := hcomp.elim (turnover_potential k m E R f x hk hm hE hx tx hR hf hf₀ hf₁)
      (removal_potential k m E R f x hk hm hE hx tx hR hf hf₀)
    refine ⟨l,0,le_rfl,by norm_num,?_⟩
    unfold poolWidth
    linarith only [hR,mul_le_mul_of_nonneg_right hl hE.le]
  obtain ⟨l,δ,hδ,hδ',hB⟩ := ex
  obtain ⟨r,a,b,N,B,hr',h₀,h₁,ha,hb,hn,hN,hb',hs⟩ :=
    measured_numbers k m E R f x hE hx tx hR hf hf₀ hf₁ δ hδ hδ'
  exact ⟨l,r,a,b,N,B,hr',h₀,h₁,ha,hb,hn,hN,hB.trans hb',hs⟩

/-- Global convergence from arbitrary starting totals at positive
dilution under regulator excess, moderate equilibrium phosphorylation
(including bound OmpR-P), and one kinetic test. At zero dilution the fully
phosphorylated stationary boundary solution is excluded and the
initial totals must be the prescribed ones. -/
theorem measured_global (k : Fin 11 → ℝ) (m E R f : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hcomp : ratio k + 9 * (m / (k 9 + k 10)) ≤ 6 / 5 ∨ turnoverTest k R ∨ removalTest k m E R f)
    (y : ℝ → Fin 8 → ℝ) (hy : m = 0 → ∀ t, 0 < t → envzCons (y t) = ![E, R])
    (hn : ∀ t, 0 < t → ∀ i, 0 ≤ y t i)
    (hd : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => y s i) (Phase.velocity k m E R (y t) i) t)
    (hs : m = 0 → ∃ t, 0 < t ∧ (y t 6 < R ∨ y t 3 < E)) :
    Tendsto y atTop (𝓝 x) := by
  obtain ⟨l,ρ,a,b,N,B,hρ,h₀,h₁,ha,hb,hn',hN,hB,hs'⟩ :=
    measured_test k m E R f x hk hm hE hx tx hR hf hf₀ hf₁ hcomp
  exact gain_relaxed k m E R ρ x hk hm hE (by linarith) hx tx l hρ h₀ h₁
    a b N ha hb hn' hN B hB hs' y hy hn hd hs

/-- Global convergence on prescribed totals under regulator excess, moderate
equilibrium phosphorylation (including bound OmpR-P), and a tradeoff
between nucleotide competition and dilution. At zero dilution the fully
phosphorylated stationary boundary solution is excluded. -/
theorem measured_convergence (k : Fin 11 → ℝ) (m E R f : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hcomp : ratio k + 9 * (m / (k 9 + k 10)) ≤ 6 / 5 ∨ turnoverTest k R ∨ removalTest k m E R f)
    (y : ℝ → Fin 8 → ℝ) (hy : ∀ t, 0 < t → envzCons (y t) = ![E, R])
    (hn : ∀ t, 0 < t → ∀ i, 0 ≤ y t i)
    (hd : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => y s i) (Phase.velocity k m E R (y t) i) t)
    (hs : m = 0 → ∃ t, 0 < t ∧ (y t 6 < R ∨ y t 3 < E)) :
    Tendsto y atTop (𝓝 x) := by
  exact measured_global k m E R f x hk hm hE hx tx hR hf hf₀ hf₁ hcomp y
    (fun _ => hy) hn hd hs

/-- With positive dilution the measured inequalities force repeated
approach to the equilibrium from arbitrary initial protein totals.
Every cluster point lies on a complete orbit that converges in forward
time and has the equilibrium in its alpha-limit set. -/
theorem measured_return (k : Fin 11 → ℝ) (m E R f : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (hR : 30 * E ≤ R) (hf : x 6 + x 7 = f * R) (hf₀ : 1 / 5 ≤ f) (hf₁ : f ≤ 3 / 10)
    (hcomp : ratio k + 9 * (m / (k 9 + k 10)) ≤ 6 / 5 ∨ turnoverTest k R ∨ removalTest k m E R f)
    (y : ℝ → Fin 8 → ℝ)
    (hn : ∀ t, 0 < t → ∀ i, 0 ≤ y t i)
    (hd : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => y s i) (Phase.velocity k m E R (y t) i) t) :
    MapClusterPt x atTop y ∧ ∀ z, MapClusterPt z atTop y →
      ∃ g : C(ℝ, Fin 8 → ℝ), g 0 = z ∧ (∀ t, MapClusterPt (g t) atTop y) ∧
        (∀ t i, HasDerivAt (fun s => g s i) (velocity k m E R (g t) i) t) ∧
        Tendsto g atTop (𝓝 x) ∧ MapClusterPt x atBot g := by
  obtain ⟨⟨M,hM⟩,ht⟩ := relaxed_box k m E R hm y hn hd
  let K : Set (Fin 8 → ℝ) := Icc 0 (fun _ => M)
  have hK : IsCompact K := isCompact_Icc
  let S := {z | MapClusterPt z atTop y}
  have hS : IsClosed S := isClosed_setOfPred_clusterPt
  have hm' : ∀ᶠ t in atTop, y t ∈ K := (eventually_gt_atTop 0).mono hM
  have hc : IsCompact S := hK.of_isClosed_subset hS
    (fun _ hz => hK.isClosed.mem_of_mapClusterPt hz hm')
  have cv : Continuous (velocity k m E R) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [velocity,envz_field,Fin.isValue] <;> fun_prop
  have lift := LimitPaths.through_cluster _ cv y K hK hM hd
  have ha (g : ℝ → Fin 8 → ℝ) (hg : ∀ t, g t ∈ S)
      (hg' : ∀ t i, HasDerivAt (fun s => g s i) (velocity k m E R (g t) i) t) :
      Tendsto g atTop (𝓝 x) :=
    measured_convergence k m E R f x hk hm.le hE hx tx hR hf hf₀ hf₁ hcomp g
      (fun t _ => (ht _ (hg t)).1) (fun t _ => (ht _ (hg t)).2)
      (fun t _ => hg' t) (fun e => (hm.ne' e).elim)
  constructor
  · obtain ⟨z,_,hz⟩ := hK.exists_mapClusterPt_of_frequently hm'.frequently
    obtain ⟨g,_,hg,hg',_⟩ := lift z hz
    exact hS.mem_of_tendsto (ha g hg hg') (Eventually.of_forall hg)
  intro z hz
  obtain ⟨g,hz',hg,hg',_⟩ := lift z hz
  exact ⟨g,hz',hg,hg',ha g hg hg',past_return _ cv S hc x ha g hg hg'⟩

end LeanTheory.CRN.Design.Sensor

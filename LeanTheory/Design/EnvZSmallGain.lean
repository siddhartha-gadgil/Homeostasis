/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZWeightedNorm

/-! # Finite sensor energy under a scalar small-gain condition -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

/-- Dimensionful feedback gain. B bounds the oscillation of L and U,V
bound the displacements of free phosphorylated and unphosphorylated regulator. -/
def loopGain (a b N j B E U V : ℝ) : ℝ :=
  a * (B / 2 + j * (E / 2 + V)) + b * ((B + E) / 2 + V + E / 2) + N * U

theorem loop_bound (a b N j B E U V L M G P A T : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : 0 ≤ N) (hj : 0 ≤ j)
    (hl : L ≤ B * T / 2) (hm : M ≤ (B + E) * T / 2) (hg : G ≤ E * T / 2)
    (hp : P ≤ V * T) (hA : A ≤ U * T) :
    a * (L + j * (G + P)) + b * (M + P + G) + N * A ≤ loopGain a b N j B E U V * T := by
  unfold loopGain
  linarith only [mul_le_mul_of_nonneg_left
    (add_le_add hl (mul_le_mul_of_nonneg_left (add_le_add hg hp) hj)) ha,
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add hm hp) hg) hb,
    mul_le_mul_of_nonneg_left hA hn]

/-- Continuous endpoint bound on every sensor deviation integral.
The penalty vanishes when both endpoints coincide with the equilibrium. -/
theorem endpoint_share {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (k : Fin 11 → ℝ) (m E R J₀ : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hj : l.rate * x 3 / x 4 /
      (m + k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0 + l.rate * x 3 / x 4) ≤ J₀)
    (y : C(Y, Fin 8 → ℝ)) (ty : ∀ z, envzCons (y z) = ![E, R])
    (a b N : ℝ) (ha : 1 / x 6 ≤ a) (hb : 1 / x 4 ≤ b)
    (hn : 0 ≤ N) (hN : a ^ 2 + b ^ 2 ≤ N ^ 2)
    (c B U V : ℝ) (hc : 1.011 < c) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hB : Width l x E B)
    (hy : ∀ z, |y z 6 - x 6| ≤ U ∧ |y z 4 - x 4| ≤ V)
    (hs : c * loopGain a b N J₀ B E U V < 1) :
    ∃ Q : C(Y × Y, ℝ), (∀ z, y z = x → Q (z,z) = 0) ∧ ∀ (γ : C(ℝ, Y)) (s t : ℝ), s ≤ t →
      (∀ r ∈ Set.Ioo s t, ∀ i, HasDerivAt (fun u => y (γ u) i)
        (Phase.velocity k m E R (y (γ r)) i) r) →
      ∀ j : Fin 6, energy s t (fun r => y (γ r) (index j) - x (index j)) ≤
        x (index j) * Q (γ s, γ t) := by
  let L : C(Y, ℝ) := ⟨fun z => l.L (y z) - l.L x,by unfold Potential.L; fun_prop⟩
  let M : C(Y, ℝ) := ⟨fun z => l.M (y z) - l.M x,by unfold Potential.M Potential.L; fun_prop⟩
  let A : C(Y, ℝ) := ⟨fun z => errorH x (y z),by unfold errorH; fun_prop⟩
  let P : C(Y, ℝ) := ⟨fun z => errorP x (y z),by unfold errorP; fun_prop⟩
  have h₀ : 0 ≤ a := (div_nonneg zero_le_one (hx.1 6).le).trans ha
  have h₁ : 0 ≤ b := (one_div_pos.mpr (hx.1 4)).le.trans hb
  have h₂ : 0 ≤ J₀ := le_trans (div_nonneg
    (div_nonneg (mul_nonneg l.nonneg (hx.1 3).le) (hx.1 4).le)
    (add_nonneg (add_nonneg hm (mul_nonneg (mul_nonneg (hk 8).le (div_nonneg
      (add_nonneg (hk 10).le l.nonneg) (add_pos (hk 9) (hk 10)).le)) (hx.1 0).le))
      (div_nonneg (mul_nonneg l.nonneg (hx.1 3).le) (hx.1 4).le))) hj
  obtain ⟨D,hD,H⟩ := feedback_share k m E R J₀ x hk hm hx tx l hj y ty a b N
    ha hb hn hN L M A P (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  choose F hF₀ hF using physical_gain k m E R x hk hm hE hx y
    (fun z => (ty z).trans tx.symm) hc
  let J := loopGain a b N J₀ B E U V
  let penalty := fun z : Y × Y => ∑ j, |F j z / x (index j)|
  refine ⟨⟨fun z => (c * D z + penalty z) / (1 - c * J),by unfold penalty; fun_prop⟩,?_,?_⟩
  · intro z hz
    simp [penalty,hD z hz,fun i => hF₀ i z hz]
  intro γ s t hst hd
  let C := penalty (γ s, γ t)
  have hi (j : Fin 6) : F j (γ s, γ t) / x (index j) ≤ C :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |F i (γ s, γ t) / x (index i)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  let ν := Phase.occupation γ s t
  let S := energy s t (fun r => inputH x (y (γ r))) +
    energy s t (fun r => inputP x (y (γ r)))
  let T := c * S + C
  have hT (j : Fin 6) : size ν (deviations x y j) ≤ x (index j) * T := by
    rw [size_path γ s t hst]
    have hle : F j (γ s, γ t) ≤ C * x (index j) := (div_le_iff₀ (hx.1 _)).mp (hi j)
    refine (hF j γ s t hst hd).trans ?_
    unfold T S
    linarith only [hle]
  have ht : 0 ≤ T := nonneg_of_mul_nonneg_right ((show 0 ≤ size ν (deviations x y 0)
    from norm_nonneg _).trans (hT 0)) (hx.1 _)
  obtain ⟨hl,hm',hg⟩ := width_norms ν l (hk 10).le (le_add_of_nonneg_left (hk 9).le)
    x y E R T B tx ty L M (fun _ => rfl) (fun _ => rfl) hT hB ht
  obtain ⟨hA,hP⟩ := product_norms ν x y T U V hx.1 hu hv hy A P
    (fun _ => rfl) (fun _ => rfl) hT
  have hloop : S ≤ J * T + D (γ s, γ t) := (H γ s t hst hd).trans (add_le_add
    (loop_bound a b N _ B E U V _ _ _ _ _ T h₀ h₁ hn h₂
      hl hm' hg hP hA) le_rfl)
  have hfin : T ≤ (c * D (γ s, γ t) + C) / (1 - c * J) := by
    rw [le_div_iff₀ (sub_pos.mpr hs)]
    linarith only [mul_le_mul_of_nonneg_left hloop (show 0 ≤ c by linarith),
      show T = c * S + C from rfl]
  intro j
  have hh := hT j
  rw [size_path γ s t hst] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hfin (hx.1 _).le)


theorem endpoint_gain {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (k : Fin 11 → ℝ) (m E R ρ : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E) (hR : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hρ : x 6 + E ≤ ρ * R) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (y : C(Y, Fin 8 → ℝ)) (ty : ∀ z, envzCons (y z) = ![E, R])
    (a b N : ℝ) (ha : 1 / x 6 ≤ a) (hb : 1 / x 4 ≤ b)
    (hn : 0 ≤ N) (hN : a ^ 2 + b ^ 2 ≤ N ^ 2)
    (c B U V : ℝ) (hc : 1.011 < c) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hB : Width l x E B)
    (hy : ∀ z, |y z 6 - x 6| ≤ U ∧ |y z 4 - x 4| ≤ V)
    (hs : c * loopGain a b N (share ρ (x 7 / E)) B E U V < 1) :
    ∃ Q : C(Y × Y, ℝ), (∀ z, y z = x → Q (z,z) = 0) ∧ ∀ (γ : C(ℝ, Y)) (s t : ℝ), s ≤ t →
      (∀ r ∈ Set.Ioo s t, ∀ i, HasDerivAt (fun u => y (γ u) i)
        (Phase.velocity k m E R (y (γ r)) i) r) →
      ∀ j : Fin 6, energy s t (fun r => y (γ r) (index j) - x (index j)) ≤
        x (index j) * Q (γ s, γ t) := by
  apply endpoint_share k m E R (share ρ (x 7 / E)) x hk hm hE hx tx l _ y ty a b N
    ha hb hn hN c B U V hc hu hv hB hy hs
  exact equilibrium_share k m E R ρ _ x hk hm hE hR hx tx l hρ hρ₀ hρ₁
    (mul_pos (mul_pos (hk 8) (div_pos (add_pos_of_pos_of_nonneg (hk 10) l.nonneg)
      (add_pos (hk 9) (hk 10)))) (hx.1 0))

/-- Uniform bound on every sensor deviation integral. -/
theorem small_gain {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (k : Fin 11 → ℝ) (m E R ρ : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E) (hR : 0 < R)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (hρ : x 6 + E ≤ ρ * R) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (y : C(Y, Fin 8 → ℝ)) (ty : ∀ z, envzCons (y z) = ![E, R])
    (a b N : ℝ) (ha : 1 / x 6 ≤ a) (hb : 1 / x 4 ≤ b)
    (hn : 0 ≤ N) (hN : a ^ 2 + b ^ 2 ≤ N ^ 2)
    (c B U V : ℝ) (hc : 1.011 < c) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hB : Width l x E B)
    (hy : ∀ z, |y z 6 - x 6| ≤ U ∧ |y z 4 - x 4| ≤ V)
    (hs : c * loopGain a b N (share ρ (x 7 / E)) B E U V < 1) :
    ∃ C : ℝ, ∀ (γ : C(ℝ, Y)) (s t : ℝ), s ≤ t →
      (∀ r ∈ Set.Ioo s t, ∀ i, HasDerivAt (fun u => y (γ u) i)
        (Phase.velocity k m E R (y (γ r)) i) r) →
      ∀ j : Fin 6, energy s t (fun r => y (γ r) (index j) - x (index j)) ≤ x (index j) * C := by
  obtain ⟨Q,_,H⟩ := endpoint_gain k m E R ρ x hk hm hE hR hx tx l hρ hρ₀ hρ₁ y ty
    a b N ha hb hn hN c B U V hc hu hv hB hy hs
  refine ⟨‖Q‖,?_⟩
  intro γ s t hst hd j
  apply (H γ s t hst hd j).trans
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Q.norm_coe_le_norm _)) (hx.1 _).le

end LeanTheory.CRN.Design.Sensor

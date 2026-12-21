/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSectorEnergy

/-! # Closing the sensor loop using dissipation on the removal edge -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor.SectorEnergy

open MeasureTheory

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

def gain (x : Fin 8 → ℝ) (B E U q : ℝ) :=
  1 / x 6 * q + 1 / x 4 * (q + E / 2 + U + (B + E))

theorem endpoint (k : Fin 11 → ℝ) (m E R : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E, R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (y : C(Y, Fin 8 → ℝ)) (ty : ∀ z, envzCons (y z) = ![E, R])
    (nn : ∀ z i, 0 ≤ y z i)
    (B U D j q c : ℝ) (hc : 1.011 < c) (hu : 0 ≤ U) (hb : 0 ≤ B)
    (hD : 0 ≤ D) (hq : 0 ≤ q) (hd : E ≤ D * x 0)
    (w δ : ℝ) (hw' : 0 < w) (hδ : 0 ≤ δ)
    (hj : Certificate m (k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0)
      (l.rate * x 3 / x 4) D j w δ)
    (hQ : (D * B / 2) ^ 2 * (1 + 4 * δ) + (j * (3 * (B + E) / 2)) ^ 2 ≤ q ^ 2)
    (hB : Width l x E B)
    (hy : ∀ z, |y z 6 - x 6| ≤ U ∧ |y z 4 - x 4| ≤ B + E)
    (hs : c * gain x B E U q < 1) :
    ∃ Q : C(Y × Y, ℝ), (∀ z, y z = x → Q (z,z) = 0) ∧ ∀ (γ : C(ℝ, Y)) (s t : ℝ), s ≤ t →
      (∀ r ∈ Set.Ioo s t, ∀ i, HasDerivAt (fun a => y (γ a) i)
        (Phase.velocity k m E R (y (γ r)) i) r) →
      ∀ i : Fin 6, energy s t (fun a => y (γ a) (index i) - x (index i)) ≤
        x (index i) * Q (γ s, γ t) := by
  let L : C(Y, ℝ) := ⟨fun z => l.L (y z) - l.L x,by unfold Potential.L; fun_prop⟩
  let M : C(Y, ℝ) := ⟨fun z => l.M (y z) - l.M x,by unfold Potential.M Potential.L; fun_prop⟩
  let A : C(Y, ℝ) := ⟨fun z => errorH x (y z),by unfold errorH; fun_prop⟩
  let P : C(Y, ℝ) := ⟨fun z => errorP x (y z),by unfold errorP; fun_prop⟩
  let W : C(Y, ℝ) := ⟨fun z => l.W (y z) - l.W x,by
    unfold Potential.W Potential.L
    fun_prop⟩
  let I := W + L + A
  let u := k 8 * ((k 10 + l.rate) / (k 9 + k 10)) * x 0
  let v := l.rate * x 3 / x 4
  have h₀ : 0 < u := mul_pos (mul_pos (hk 8) (div_pos
    (add_pos_of_pos_of_nonneg (hk 10) l.nonneg) (add_pos (hk 9) (hk 10)))) (hx.1 0)
  have h₁ : 0 ≤ v := div_nonneg (mul_nonneg l.nonneg (hx.1 3).le) (hx.1 4).le
  have hI (z) : I z = y z 0 / x 0 * (W z + L z) := by
    simp only [I,W,L,A,ContinuousMap.add_apply,ContinuousMap.coe_mk,Potential.W,errorH]
    have := (hx.1 0).ne'
    field_simp
    ring
  let C₀ : C(Y × Y, ℝ) := ⟨fun z => (1 / x 6 + 1 / x 4) * (Real.sqrt (D/w) * |W z.1|),
    by fun_prop⟩
  choose F hF₀ hF using physical_gain k m E R x hk hm hE hx y
    (fun z => (ty z).trans tx.symm) hc
  let J := gain x B E U q
  let penalty := fun z : Y × Y => ∑ i, |F i z / x (index i)|
  refine ⟨⟨fun z => (c * C₀ z + penalty z) / (1 - c * J),by unfold penalty; fun_prop⟩,?_,?_⟩
  · intro z hz
    simp [penalty,C₀,W,hz,fun i => hF₀ i z hz]
  intro γ s t hst hdy
  let C := penalty (γ s, γ t)
  have hi (i : Fin 6) : F i (γ s, γ t) / x (index i) ≤ C :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |F i (γ s, γ t) / x (index i)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  let ν := Phase.occupation γ s t
  let S := energy s t (fun r => inputH x (y (γ r))) +
    energy s t (fun r => inputP x (y (γ r)))
  let T := c * S + C
  have hT (i : Fin 6) : size ν (deviations x y i) ≤ x (index i) * T := by
    rw [size_path γ s t hst]
    have hle : F i (γ s, γ t) ≤ C * x (index i) := (div_le_iff₀ (hx.1 _)).mp (hi i)
    refine (hF i γ s t hst hdy).trans ?_
    unfold T S
    linarith only [hle]
  have ht : 0 ≤ T := nonneg_of_mul_nonneg_right ((show 0 ≤ size ν (deviations x y 0)
    from norm_nonneg _).trans (hT 0)) (hx.1 _)
  obtain ⟨hl,hm',hg⟩ := width_norms ν l (hk 10).le (le_add_of_nonneg_left (hk 9).le)
    x y E R T B tx ty L M (fun _ => rfl) (fun _ => rfl) hT hB ht
  obtain ⟨hA,hP⟩ := product_norms ν x y T U (B+E) hx.1 hu (by positivity) hy A P
    (fun _ => rfl) (fun _ => rfl) hT
  have hwin := window γ s t hst W L (M+P) I m u v D j w δ hw' hD hj (by
    intro z
    refine ⟨_,div_nonneg (nn z 0) (hx.1 0).le,(div_le_iff₀ (hx.1 0)).mpr ?_,hI z⟩
    have he : y z 0 + y z 1 + y z 2 + y z 3 + y z 5 + y z 7 = E := congrFun (ty z) 0
    linarith only [hd,he,nn z 1,nn z 2,nn z 3,nn z 5,nn z 7]) (by
    intro r hr
    have hh := (l.derivative (fun a => y (γ a)) _ r (hdy r hr)).sub_const (l.W x)
    rw [filter_equation k m E R x (y (γ r)) hk hm hx tx (ty _) l] at hh
    have hn : m + u + v ≠ 0 := (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hm h₀) h₁).ne'
    apply hh.congr_deriv
    change -(m+u+v) * (W (γ r) + (u/(m+u+v) * (L (γ r) + A (γ r)) +
      v/(m+u+v) * (M (γ r) + P (γ r)))) = _
    simp only [I,ContinuousMap.add_apply]
    field_simp
    ring)
  have hU := root _ D j _ _ _ w δ B E T q hw' hδ hD ht hq (norm_nonneg _) (norm_nonneg _)
    hl ((triangle ν M P).trans (by linarith only [hm',hP])) hwin hQ
  have hloop : S ≤ J * T + C₀ (γ s, γ t) := by
    let X : C(Y, ℝ) := ⟨fun z => inputH x (y z),by unfold inputH; fun_prop⟩
    let Z : C(Y, ℝ) := ⟨fun z => inputP x (y z),by unfold inputP; fun_prop⟩
    have hX : X = (1 / x 6) • I := by
      ext1 z
      rw [ContinuousMap.smul_apply,smul_eq_mul,hI]
      simp only [X,W,L,inputH,ContinuousMap.coe_mk,Potential.W]
      ring
    have hZ : Z = (1 / x 4) • (I + (M-L) + -A + P) := by
      ext1 z
      have ex : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
      have ey : y z 4 + y z 5 + y z 6 + y z 7 = R := congrFun (ty z) 1
      have hh : W z + M z = x 4 - y z 4 := by
        simp only [W,M,ContinuousMap.coe_mk,Potential.W,Potential.M]
        linarith
      rw [show I + (M-L) + -A + P = W + M + P by unfold I; abel]
      simp only [Z,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.add_apply,hh,P,
        ContinuousMap.coe_mk,inputP,errorP]
      have := (hx.1 3).ne'
      field_simp
      ring
    change energy s t (fun r => X (γ r)) + energy s t (fun r => Z (γ r)) ≤ _
    have h6 := (one_div_pos.mpr (hx.1 6)).le
    have h4 := (one_div_pos.mpr (hx.1 4)).le
    rw [← size_path γ s t hst X,← size_path γ s t hst Z,hX,hZ,size_smul _ _ _ h6,
      size_smul _ _ _ h4]
    have hneg : size ν (-A) = size ν A := by unfold size; rw [map_neg,norm_neg]
    have hV : size ν (I + (M-L) + -A + P) ≤
        (q + E / 2 + U + (B + E)) * T + Real.sqrt (D/w) * |W (γ s)| := by
      linarith only [triangle ν (I+(M-L)+ -A) P,triangle ν (I+(M-L)) (-A),
        triangle ν I (M-L),hU,hg,hneg,hA,hP]
    change _ ≤ gain x B E U q * T + (1 / x 6 + 1 / x 4) * (Real.sqrt (D/w) * |W (γ s)|)
    unfold gain
    linarith only [mul_le_mul_of_nonneg_left hU h6,mul_le_mul_of_nonneg_left hV h4]
  have hfin : T ≤ (c * C₀ (γ s, γ t) + C) / (1 - c * J) := by
    rw [le_div_iff₀ (sub_pos.mpr hs)]
    linarith only [mul_le_mul_of_nonneg_left hloop (show 0 ≤ c by linarith),
      show T = c * S + C from rfl]
  intro i
  have hh := hT i
  rw [size_path γ s t hst] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hfin (hx.1 _).le)

end LeanTheory.CRN.Design.Sensor.SectorEnergy

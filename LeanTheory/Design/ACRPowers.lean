/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.Abundance

/-! # Contact order in a family of mass-action ACR networks

The reactions (n+1)B → A+nB and A+(n+1)B → (n+2)B have unit rates.
The closed output is A = 1. With balanced supply into B at total 1, the
deficit has exponent 1/(n+2). Higher molecularities are mathematical examples.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace LeanTheory.CRN.Design.Growth.Powers
open ReactionNetwork

variable (n : ℕ)

def net : ReactionNetwork (Fin 2) (Fin 4) (Fin 2) where
  complex := ![![0,n+1],![1,n],![1,n+1],![0,n+2]]
  complex_injective := by
    intro i j h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    fin_cases i <;> fin_cases j <;> simp_all
  src := ![0,2]
  tgt := ![1,3]
  src_ne_tgt := by intro i; fin_cases i <;> simp
  complex_used := by
    intro i
    fin_cases i
    · exact ⟨0,by simp⟩
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩
    · exact ⟨1,by simp⟩

theorem field (x : Fin 2 → ℝ) :
    (net n).massActionField (fun _ => 1) x =
      ![(1 - x 0) * x 1 ^ (n + 1), -(1 - x 0) * x 1 ^ (n + 1)] := by
  funext i
  fin_cases i <;>
    simp [massActionField_apply,rate,monomial,reactionVector,complexVec,net,
      Fin.sum_univ_succ,Fin.prod_univ_succ] <;> ring

theorem acr : (net n).HasACRNontrivial (fun _ => 1) 0 := by
  have closed (b : ℝ) (hb : 0 < b) : (net n).IsPosSteadyState (fun _ => 1) ![1,b] := by
    refine ⟨?_,?_⟩
    · intro i; fin_cases i <;> dsimp <;> positivity
    · rw [field]; funext i; fin_cases i <;> simp
  have val (x : Fin 2 → ℝ) (h : (net n).IsPosSteadyState (fun _ => 1) x) : x 0 = 1 := by
    have hz := h.2
    rw [field] at hz
    have he : (1-x 0)*x 1^(n+1) = 0 := congrFun hz 0
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
      (pow_ne_zero _ (h.1 1).ne'))).symm
  refine ⟨⟨⟨_,closed 1 one_pos⟩,fun x y hx hy => (val x hx).trans (val y hy).symm⟩,
    _,_,closed 1 one_pos,closed 2 two_pos,?_⟩
  intro h
  have : (1:ℝ) = 2 := congrFun h 1
  norm_num at this

def hit (m I y : ℝ) :=
  ∃ x : Fin 2 → ℝ, IsPos x ∧ x 0 = y ∧
    ∀ i, (net n).massActionField (fun _ => 1) x i + m*(![0,I] i-x i) = 0

theorem balance {m I y : ℝ} (hm : 0 < m) :
    hit n m I y ↔ 0 < y ∧ y < I ∧ (1 - y) * (I - y) ^ (n + 1) = m * y := by
  constructor
  · rintro ⟨x,hx,rfl,he⟩
    rw [field] at he
    have h0 : (1-x 0)*x 1^(n+1)+m*(0-x 0) = 0 := he 0
    have h1 : -(1-x 0)*x 1^(n+1)+m*(I-x 1) = 0 := he 1
    have h : I-x 0 = x 1 := by apply mul_left_cancel₀ hm.ne'; linarith
    exact ⟨hx 0,sub_pos.mp (h.symm ▸ hx 1),by rw [h]; linarith⟩
  · rintro ⟨hy,hi,h⟩
    refine ⟨![y,I-y],?_,rfl,?_⟩
    · intro i; fin_cases i
      · exact hy
      · exact sub_pos.mpr hi
    · rw [field]
      intro i; fin_cases i <;> simp <;> linarith

theorem threshold_law :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in 𝓝 (0:ℝ), 0 < m → ∃ y, hit n m 1 y ∧
      |y - (1 - m ^ (((n + 2 : ℕ) : ℝ)⁻¹))| ≤ C * (m ^ (((n + 2 : ℕ) : ℝ)⁻¹))^2 := by
  let P := fun p : ℝ × ℝ => 1-p.1*p.2
  have h := power_law (n := n+2) (by omega) zero_lt_one
    (P := P) (Y := 1) (hit := fun m => hit n m 1) (by unfold P; fun_prop) (by simp [P])
  simp only [Real.one_rpow,mul_one] at h
  apply h
  have hp : ContinuousAt P (0,1) := by unfold P; fun_prop
  filter_upwards [hp.eventually (lt_mem_nhds (by norm_num [P] : 0 < P (0,1))),
    (continuousAt_snd (p := ((0:ℝ),(1:ℝ)))).eventually (lt_mem_nhds zero_lt_one)]
    with p hy he ht hq
  rw [balance n (by positivity)]
  change 0 < p.2 at he
  refine ⟨hy,by linarith [mul_pos ht he],?_⟩
  rw [show 1-(1-p.1*p.2) = p.1*p.2 by ring,← pow_succ',mul_pow,hq]


/-- At the threshold the derivative tends to (n+1)/(n+2) as y tends to 1. -/
theorem sensitivity {m y : ℝ} (hm : 0 < m) (hy : hit n m 1 y) :
    ∃ ψ : ℝ → ℝ, ψ 1 = y ∧ (∀ᶠ I in 𝓝 (1:ℝ), hit n m I (ψ I)) ∧
      HasDerivAt ψ (((n:ℝ)+1)*y/(1+((n:ℝ)+1)*y)) 1 := by
  obtain ⟨hp,hl,eq⟩ := (balance n hm).mp hy
  let F := fun p : ℝ × ℝ => (1-p.2)*(p.1-p.2)^(n+1)-m*p.2
  have hc : ContDiffAt ℝ 2 F (1,y) := by unfold F; fun_prop
  have h0 : F (1,y) = 0 := sub_eq_zero.mpr eq
  have hd : HasDerivAt (fun r => F (1,r)) (-((n+2:ℝ)*(1-y)^(n+1)+m)) y := by
    have h := hasDerivAt_id' y
    convert (((h.const_sub 1).mul ((h.const_sub 1).pow (n+1))).sub (h.const_mul m)) using 1
    simp
    ring
  have : 0 < 1-y := sub_pos.mpr hl
  obtain ⟨ψ,hψ,hcψ,hs⟩ := implicit_scalar hc h0 hd (neg_ne_zero.mpr (by positivity))
  have hnear : ∀ᶠ I in 𝓝 (1:ℝ), hit n m I (ψ I) := by
    have hp' : 0 < ψ 1 := hψ.symm ▸ hp
    have hl' : ψ 1 < 1 := hψ.symm ▸ hl
    filter_upwards [hs,hcψ.continuousAt.eventually (lt_mem_nhds hp'),
      hcψ.continuousAt.eventually_lt continuousAt_id hl'] with i h hi hj
    exact (balance n hm).mpr ⟨hi,hj,sub_eq_zero.mp h⟩
  refine ⟨ψ,hψ,hnear,?_⟩
  have hu := (hcψ.differentiableAt (by norm_num)).hasDerivAt
  have hd' := ((hu.const_sub 1).mul (((hasDerivAt_id' (1:ℝ)).sub hu).pow (n+1))).sub
    (hu.const_mul m)
  have hz := hd'.unique ((hasDerivAt_const 1 (0:ℝ)).congr_of_eventuallyEq hs)
  simp only [Pi.pow_apply,Pi.sub_apply,hψ,Nat.add_sub_cancel,Nat.cast_add,
    Nat.cast_one] at hz
  suffices H : deriv ψ 1 = ((n:ℝ)+1)*y/(1+((n:ℝ)+1)*y) by rw [← H]; exact hu
  rw [eq_div_iff (by positivity)]
  apply mul_left_cancel₀ (show (1-y)^(n+1) ≠ 0 by positivity)
  rw [pow_succ] at hz eq ⊢
  linear_combination -y*hz + deriv ψ 1*eq

end LeanTheory.CRN.Design.Growth.Powers

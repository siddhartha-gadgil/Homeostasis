import AffineCapture
import NucleotideExamples

namespace GlobalEnvZ.Priced
open Nine Regulator Set
open Nucleotide (sample)
noncomputable section

def clear : X →L[ℝ] X :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => vec (x 0) (x 1) (x 2) (x 3) (x 4) 0
    map_add' := by intro x y; ext i; fin_cases i <;> simp [vec]
    map_smul' := by intro c x; ext i; fin_cases i <;> simp [vec] }

def core (L G : ℝ) := drivenMap (sample 1 0 1) L G

def op (lo hi j : ℕ) (s : ℝ) : X →L[ℝ] X :=
  match j with
  | 0 => projection 1
  | 1 => clear
  | 2 => projection 2
  | _ => ContinuousLinearMap.id ℝ X + (1/40:ℝ) •
      core ((1-s)/15) ((if j = 3 then (lo:ℝ) else (hi:ℝ))/60)

set_option maxHeartbeats 1000000 in
theorem operator (lo hi j : ℕ) (s : ℝ) (hj : j < 5) (v : Row) :
    op lo hi j s (lift v) =
      (1-s) • ((2400:ℝ)⁻¹ • lift (target lo hi j false v)) +
      s • ((2400:ℝ)⁻¹ • lift (target lo hi j true v)) := by
  have ec (x : X) : clear x = vec (x 0) (x 1) (x 2) (x 3) (x 4) 0 := rfl
  have ep (x : X) (i : Fin 3) : projection i x = update i x := rfl
  interval_cases j <;> ext i <;> fin_cases i <;>
    norm_num [op,core,driven_eq,driven,sample,K,ep,update,ec,vec,lift,target] <;> ring

structure Family (lo hi : ℕ) where
  data : Data
  ok : data.priceOK = true
  pos : 0 < data.n
  axes : ∀ i : Fin 6, ∃ a w, data.axis i a w = true
  complete : data.verified lo hi

namespace Family
variable {lo hi : ℕ} (p : Family lo hi) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
include hs

theorem body : Flow.Body (p.data.ball s) := p.data.full s p.ok hs p.pos p.axes

theorem keep (j : ℕ) (hj : j < 5) :
    ∀ x ∈ p.data.ball s, op lo hi j s x ∈ p.data.ball s :=
  p.data.preserve s p.ok hs (p.body hs) p.complete j hj _ (operator lo hi j s hj)

theorem base_safe {G : ℝ} (h₀ : lo < hi)
    (hg : G ∈ Icc ((lo:ℝ)/60) ((hi:ℝ)/60)) :
    Flow.Safe (p.data.ball s) (core ((1-s)/15) G) := by
  refine ⟨1/40,by norm_num,fun x hx => ?_⟩
  let l := (lo:ℝ)/60
  let u := (hi:ℝ)/60
  have h : l < u := div_lt_div_of_pos_right (by exact_mod_cast h₀) (by norm_num)
  let r := (G-l)/(u-l)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hg.1) (sub_nonneg.mpr h.le)
  have hr' : r ≤ 1 := (div_le_one (sub_pos.mpr h)).mpr (by have : G ≤ u := hg.2; linarith)
  have eq : r*(u-l) = G-l := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
  have h₁ : x+(1/40:ℝ) • core ((1-s)/15) l x ∈ p.data.ball s := p.keep hs 3 (by norm_num) x hx
  have h₂ : x+(1/40:ℝ) • core ((1-s)/15) u x ∈ p.data.ball s := p.keep hs 4 (by norm_num) x hx
  convert (p.body hs).cv h₁ h₂ (sub_nonneg.mpr hr') hr (by ring) using 1
  have step (g : ℝ) : core ((1-s)/15) g x = matrix (sample 1 0 1) ((1-s)/15) x +
      g • (projection 0 x-x) := rfl
  simp only [step]
  rw [show G = l+r*(u-l) by linarith only [eq]]
  module

#print axioms base_safe
end Family
end
end GlobalEnvZ.Priced

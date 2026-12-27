import EqualWeak
import EqualStrong
import AffineOperators

namespace GlobalEnvZ.Priced.Equal
open Nine Set
open Regulator (drivenMap driven driven_eq)
noncomputable section

def rates (b I J l : ℝ) : Rates := ![1,1,1,1,1,b,I,J,l,1,1]
def basic (J L G : ℝ) := drivenMap (rates 1 0 J 1) L G

def step (strong : Bool) (L t : ℝ) :=
  if strong then basic t L 1 else basic 1 L t

def op (strong : Bool) (j : ℕ) (L : ℝ) : X →L[ℝ] X :=
  match j with
  | 0 => projection 1
  | 1 => clear
  | 2 => projection 2
  | 5 => projection 0
  | _ => ContinuousLinearMap.id ℝ X + (1/100:ℝ) • step strong L (if j = 3 then 0 else 1)

set_option maxHeartbeats 1500000 in
theorem operator (strong : Bool) (j : ℕ) (s : ℝ)
    (hj : j < (if strong then 6 else 5)) (v : Row) :
    op strong j s (lift v) =
      (1-s) • ((100:ℝ)⁻¹ • lift (target strong j false v)) +
      s • ((100:ℝ)⁻¹ • lift (target strong j true v)) := by
  have ec (x : X) : clear x = vec (x 0) (x 1) (x 2) (x 3) (x 4) 0 := rfl
  have ep (x : X) (i : Fin 3) : projection i x = update i x := rfl
  cases strong <;> simp at hj <;> interval_cases j <;> ext i <;> fin_cases i <;>
    norm_num [op,step,basic,driven_eq,driven,rates,K,ep,update,ec,vec,lift,target] <;> ring

namespace Family
variable {strong : Bool} (p : Family strong) {L : ℝ} (hL : L ∈ Icc (0:ℝ) 1)
include hL

theorem body : Flow.Body (p.data.ball L) := p.data.full L p.ok hL p.pos p.axes

theorem keep (j : ℕ) (hj : j < (if strong then 6 else 5)) :
    ∀ x ∈ p.data.ball L, op strong j L x ∈ p.data.ball L :=
  p.data.preserve_pair L p.ok hL (p.body hL) (m := 100) (by norm_num)
    (target strong j) (fun i hi => p.complete i hi j hj) _ (operator strong j L hj)

theorem reset (j : ℕ) (hj : j < (if strong then 6 else 5)) :
    Flow.Safe (p.data.ball L) (fun x => op strong j L x-x) := by
  refine ⟨1,one_pos,fun x hx => ?_⟩
  simpa using p.keep hL j hj x hx

theorem safe_step {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Flow.Safe (p.data.ball L) (step strong L t) := by
  refine ⟨1/100,by norm_num,fun x hx => ?_⟩
  have hz : x+(1/100:ℝ) • step strong L 0 x ∈ p.data.ball L :=
    p.keep hL 3 (by split <;> norm_num) x hx
  have hu : x+(1/100:ℝ) • step strong L 1 x ∈ p.data.ball L :=
    p.keep hL 4 (by split <;> norm_num) x hx
  convert (p.body hL).cv hz hu (sub_nonneg.mpr ht.2) ht.1 (by ring) using 1
  have e (J g : ℝ) : basic J L g x = driven (rates 1 0 J 1) L g x := driven_eq _ _ _ _
  cases strong <;> ext i <;> fin_cases i <;>
    simp [step,e,driven,rates,K,vec,-mul_eq_zero] <;> ring!

#print axioms safe_step
end Family
end
end GlobalEnvZ.Priced.Equal

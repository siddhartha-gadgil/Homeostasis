import ResidenceSerialRange
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.GrowingPair
noncomputable section
variable {k : Fin 11 → ℝ} {m E R U V W Z : ℝ} {x z w : State}

def swapRates (k : Fin 11 → ℝ) (m u r : ℝ) : Fin 11 → ℝ :=
  ![k 0,k 1*lag k m/(spanTime k m-r),m/r,m*(u-2*r)/r^2,m/r,
    k 5,k 6,k 7,k 8,k 9,k 10]

def swapPools (k : Fin 11 → ℝ) (m r : ℝ) (x : State) : State :=
  ![x 0,(spanTime k m-r)*(k 4*x 2/m),r*(k 4*x 2/m),x 3,x 4,x 5,x 6,x 7]

theorem swap_rates {u r : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hr : 0 < r) (hu : 2*r < u) (hd : spanTime k m = u+r^2) :
    (∀ i, 0 < swapRates k m u r i) ∧ atpTime (swapRates k m u r) m = u := by
  have h : 0 < spanTime k m-r := by linarith [sq_nonneg r]
  have l : 0 < lag k m := div_pos (mul_pos hm (add_pos (add_pos (hk 3) (hk 4)) hm))
    (mul_pos (hk 2) (hk 4))
  constructor
  · intro i
    fin_cases i <;> norm_num [swapRates] <;> first
      | apply hk
      | exact div_pos (mul_pos (hk 1) l) h
      | exact div_pos hm hr
      | exact div_pos (mul_pos hm (sub_pos.mpr hu)) (sq_pos_of_pos hr)
  norm_num [atpTime,swapRates]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem swap_steady {u r : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hr : 0 < r) (hu : 2*r < u) (hd : spanTime k m = u+r^2)
    (hx : Growth.PositiveSteady k m E R x) :
    Growth.PositiveSteady (swapRates k m u r) m E R (swapPools k m r x) ∧
    panel E R (swapPools k m r x) = panel E R x := by
  have h : 0 < spanTime k m-r := by linarith [sq_nonneg r]
  have v := div_pos (mul_pos (hk 4) (hx.1 2)) hm
  obtain ⟨z,t⟩ := span_identity hk hm hx
  have b : k 1*lag k m/(spanTime k m-r)*((spanTime k m-r)*(k 4*x 2/m)) = k 1*x 1 := by
    rw [z,← mul_assoc,div_mul_cancel₀ _ h.ne',mul_assoc]
  have f : m/r*(r*(k 4*x 2/m)) = k 4*x 2 := by field_simp
  have a : m/r*((spanTime k m-r)*(k 4*x 2/m)) - m*(u-2*r)/r^2*(r*(k 4*x 2/m)) =
      k 4*x 2 + m*(r*(k 4*x 2/m)) := by
    rw [hd]
    field_simp
    ring
  refine ⟨⟨?_,?_⟩,rfl⟩
  · intro i
    fin_cases i <;> norm_num [swapPools] <;> first | apply hx.1 | exact mul_pos h v | exact mul_pos hr v
  intro i
  have e := hx.2 i
  have g := hx.2 2
  norm_num [envz_field] at g
  fin_cases i <;> norm_num [envz_field,swapPools,swapRates,b,f] at e ⊢ <;>
    first | exact e | linarith only [e,g,a,congrArg (fun y => m*y) t]

#print axioms swap_rates
#print axioms swap_steady
end
end GlobalEnvZ.Residence

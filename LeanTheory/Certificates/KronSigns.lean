/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Certificates.Kronecker2D

/-! # A simultaneous sign check for packed integer coefficients

Bias each coefficient by half a digit. The top bits of all digits are set
exactly when no coefficient is negative. The mask uses the same offset
as the Kronecker norm certificates.
-/

@[expose] public section
namespace LeanTheory.Certificates.Kron2

open Finset

private theorem packed_bit {b : ℕ} (hb : 1 ≤ b) (e : ℕ → ℕ) (he : ∀ n, e n < 2 ^ b)
    (k n : ℕ) (hn : n < k) :
    (∑ j ∈ range k, e j * (2 ^ b) ^ j).testBit (b - 1 + b * n) =
      (e n).testBit (b - 1) := by
  let X := 2 ^ b
  let A := ∑ j ∈ range n, e j * X ^ j
  let B := ∑ j ∈ range (k-(n+1)), e (n+1+j) * X ^ j
  have ha : A < X ^ n := sum_digits_lt e he n
  have hx : 0 < X ^ n := by unfold X; positivity
  have hs : ∑ j ∈ range k, e j * X ^ j = A + X ^ n * (e n + X * B) := by
    conv_lhs => rw [show k = n+1+(k-(n+1)) by omega, sum_range_add, sum_range_succ]
    unfold A B
    rw [mul_add, ← add_assoc, mul_comm (X ^ n) (e n), mul_sum, mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => by rw [pow_add, pow_succ]; ring
  rw [Nat.testBit_add, pow_mul, hs, Nat.add_mul_div_left _ _ hx,
    Nat.div_eq_of_lt ha, zero_add]
  have hm := Nat.testBit_mod_two_pow (e n + X * B) b (b-1)
  rw [show 2 ^ b = X by rfl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (he n)] at hm
  simpa [show b-1 < b by omega] using hm.symm

/-- Check the high bit in every biased digit at once. -/
def signMask (b d : ℕ) (x : ℤ) : ℕ :=
  let mask := offs (2 ^ (b - 1)) b d
  (x + (mask : ℤ)).toNat &&& mask


/-- A successful sign test certifies the complete coefficient block.
The exponent bound and the absolute coefficient bound prevent carries. -/
theorem nonneg_of_signMask {b d : ℕ} {x : ℤ} (hb : 1 ≤ b)
    (c : ℕ → ℤ) (hc : ∀ n, (c n).natAbs < 2 ^ (b - 1))
    (hx : x = ∑ j ∈ range (2 ^ d), c j * ((2 : ℤ) ^ b) ^ j)
    (hm : signMask b d x = offs (2 ^ (b - 1)) b d) (n : ℕ) (hn : n < 2 ^ d) :
    0 ≤ c n := by
  set H := 2 ^ (b-1) with hH
  have hX : (2 : ℕ) ^ b = 2 * H := by
    rw [hH, ← pow_succ']; congr 1; omega
  have hHlt : H < 2 ^ b := by
    have hp : 0 < H := by unfold H; positivity
    omega
  let e := fun i => (c i + (H : ℤ)).toNat
  have he (i : ℕ) : (e i : ℤ) = c i + H := by
    have := hc i
    exact Int.toNat_of_nonneg (by omega)
  have hlt (i : ℕ) : e i < 2 ^ b := by
    have := he i
    have := hc i
    omega
  have hs : x + (offs H b d : ℤ) =
      ((∑ j ∈ range (2 ^ d), e j * (2 ^ b) ^ j : ℕ) : ℤ) := by
    rw [hx,offs_spec]
    push_cast
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [he]; ring
  unfold signMask at hm
  dsimp only at hm
  rw [← hH,hs,Int.toNat_natCast,offs_spec] at hm
  have ht := congrArg (fun t : ℕ => t.testBit (b-1+b*n)) hm
  rw [Nat.testBit_and, packed_bit hb e hlt _ _ hn,
    packed_bit hb (fun _ => H) (fun _ => hHlt) _ _ hn] at ht
  have htop : H.testBit (b-1) = true := by simp [hH]
  rw [htop,Bool.and_true] at ht
  by_contra! h
  have hl : e n < 2 ^ (b-1) := by have := he n; omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hl] at ht
  contradiction

/-- Apply the sign mask to every coefficient of a bivariate polynomial. -/
theorem coeff_nonneg_of_signMask {P : P2} {a J W b d : ℕ}
    (hb : 1 ≤ b) (hbox : InBox P a J) (ha : a < W) (hS : W * (J + 1) ≤ 2 ^ d)
    (hl : l1 P < 2 ^ (b - 1)) (hm : signMask b d (kron b W P) = offs (2 ^ (b - 1)) b d)
    (i j : ℕ) : 0 ≤ (P.coeff j).coeff i := by
  by_cases hi : i ≤ a
  · have hiw := hi.trans_lt ha
    rw [← slot_add_mul hiw]
    by_cases hn : i + W * j < 2 ^ d
    · exact nonneg_of_signMask hb (slot P W)
        (fun n => (natAbs_coeff_le_l1 P _ _).trans_lt hl)
        (kron_eq_sum b hbox ha hS) hm _ hn
    rw [slot_eq_zero hbox (by omega) (by omega)]
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hbox.2 j).trans_lt (by omega))]

/-- A block containing both a zero and the largest allowed positive digit. -/
theorem signMask_accept : signMask 8 2 (127 + 3 * 256 ^ 3) = offs 128 8 2 := by rfl

/-- The integer is positive, but the coefficient of the second slot is negative. -/
theorem signMask_reject : signMask 8 2 (127 - 256 + 3 * 256 ^ 3) ≠ offs 128 8 2 := by
  exact Nat.ne_of_beq_eq_false rfl

end LeanTheory.Certificates.Kron2

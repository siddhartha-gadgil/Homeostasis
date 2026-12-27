import NineClosed
namespace GlobalEnvZ.Nine
noncomputable section

variable {k : Rates}

/-- For the kernel argument only W matters. The invariant body can be
supplied separately, so no comparisons between physical rates are needed. -/
def reference (hp : ∀ i, 0 < k i) : Shape where
  α := k 2*k 4/(k 1*(k 3+k 4))
  β := k 10/K k
  θ := k 3/(k 3+k 4)
  g := k 10/K k/4
  s := k 10/K k/4
  b := 1
  l := 1
  low := le_rfl
  high := le_rfl
  d := 1
  dp := one_pos
  ap := div_pos (mul_pos (hp 2) (hp 4)) (mul_pos (hp 1) (add_pos (hp 3) (hp 4)))
  bp := div_pos (hp 10) (add_pos (hp 9) (hp 10))
  tp := div_pos (hp 3) (add_pos (hp 3) (hp 4))
  gp := div_pos (div_pos (hp 10) (add_pos (hp 9) (hp 10))) (by norm_num)
  sp := div_pos (div_pos (hp 10) (add_pos (hp 9) (hp 10))) (by norm_num)
  small := by
    have hk : 0 < K k := add_pos (hp 9) (hp 10)
    have : k 10/K k < 1 := (div_lt_one hk).mpr (by unfold K; linarith [hp 9])
    linarith
  cost := by
    have hw : k 3/(k 3+k 4) ≤ 1 := (div_le_one (add_pos (hp 3) (hp 4))).mpr (by linarith [hp 4])
    have hv : 0 < k 10/K k := div_pos (hp 10) (add_pos (hp 9) (hp 10))
    linarith only [mul_le_mul_of_nonneg_right hw hv.le]

theorem reference_drift (hp : ∀ i, 0 < k i) (L : ℝ) (x : X) :
    (reference hp).W (base k L x) = (reference hp).β*(L-Lmax k)*x 0 := by
  have ht := add_pos (hp 3) (hp 4)
  have hk : 0 < K k := add_pos (hp 9) (hp 10)
  have hb := hp 1
  have ho := hp 10
  have ha : (reference hp).α*k 1 = k 2*(1-(reference hp).θ) := by
    simp only [reference]
    field_simp
    ring
  have hd : (reference hp).θ*(k 3+k 4) = k 3 := div_mul_cancel₀ _ ht.ne'
  have hn : (reference hp).β*K k = k 10 := div_mul_cancel₀ _ hk.ne'
  have hl : (reference hp).β*Lmax k = k 0*(reference hp).α := by
    simp only [reference,Lmax,cap]
    field_simp
  simp [Shape.W,base,vec]
  linear_combination x 1*ha - x 2*hd - x 3*hn + x 0*hl

def witnessOfBody (hp : ∀ i, 0 < k i) {S : Set X} (h : Flow.Body S) : Witness k :=
  ⟨hp,reference hp,S,h,reference_drift hp⟩

#print axioms witnessOfBody
end
end GlobalEnvZ.Nine

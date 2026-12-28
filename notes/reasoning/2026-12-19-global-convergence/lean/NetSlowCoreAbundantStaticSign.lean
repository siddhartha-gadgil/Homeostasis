import NetSlowCoreAbundantStatic
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}


variable {p : ℕ → AbundantPath P} {f : Filter ℕ} {q : Fin 11 → ℝ}

set_option maxHeartbeats 1200000 in
theorem static_sign (pw : 1 ≤ P) (h : q ∈ rateBox P L)
    (st : ∀ i, poolDrive q u 0 i = 0) (bal : balanced u)
    (opp : u 0*u 6 ≤ 0) (link : q 9 = 0 → u 0 = 0 → u 6 = 0)
    (pos : 0 ≤ u 1) : u = 0 := by
  obtain ⟨pa,pb,pc,pd,pf,po'⟩ := box_positive pw h
  have m := (h.1 9).1
  have a := st 0
  have b := st 1
  have c := st 2
  simp [poolDrive,Cut.total] at a b c
  have dt : 0 < q 3+q 4+q 9 := by positivity
  have t : 0 ≤ u 2 := nonneg_of_mul_nonneg_right
    (by linarith only [b,mul_nonneg pc.le pos] : 0 ≤ (q 3+q 4+q 9)*u 2) dt
  obtain ⟨dn,jn,z⟩ := static_donor pw h st t
  have e : u 0+u 1+u 2+donorPool u+u 7 = 0 := by
    unfold donorPool
    linarith only [bal.1]
  have zero : u 1 = 0 := by
    by_contra nz
    have l := pos.lt_of_ne (Ne.symm nz)
    have neg : u 0+u 7 < 0 := by linarith only [e,l,t,dn]
    have p : 0 < u 0 := pos_of_mul_pos_right
      (by linarith only [a,mul_pos pb l,mul_nonpos_of_nonneg_of_nonpos m neg.le] :
        0 < q 0*u 0) pa.le
    have y : u 6 ≤ 0 := le_of_mul_le_mul_left (by simpa using opp) p
    have r : u 7 < 0 := by linarith only [p,neg]
    linarith only [c,jn,mul_neg_of_pos_of_neg po' r,mul_nonpos_of_nonneg_of_nonpos m y,
      mul_nonpos_of_nonneg_of_nonpos m r.le]
  have t0 : u 2 = 0 := (mul_eq_zero.mp (show (q 3+q 4+q 9)*u 2 = 0 by
    rw [zero,mul_zero] at b
    linarith only [b])).resolve_left dt.ne'
  obtain ⟨d0,c0⟩ := z t0
  have l : u 0+u 7 = 0 := by linarith only [e,d0,t0,zero]
  rw [zero,mul_zero,l,mul_zero] at a
  have a0 : u 0 = 0 := (mul_eq_zero.mp (show q 0*u 0 = 0 by linarith only [a])).resolve_left pa.ne'
  have h0 : u 7 = 0 := by linarith only [l,a0]
  have y0 : u 6 = 0 := by
    simp [t0,h0,d0] at c
    rcases eq_or_ne (q 9) 0 with r|r
    · exact link r a0
    grind
  have p0 : u 3 = 0 := by simpa [donorPool,c0] using d0
  have r0 : u 4 = 0 := by linarith only [bal.2,y0,h0,c0]
  funext i
  fin_cases i <;> simp [a0,zero,t0,p0,r0,c0,y0,h0]

#print axioms static_sign
end
end GlobalEnvZ.Crossing.Net.SlowCore

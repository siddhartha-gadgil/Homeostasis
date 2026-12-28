import NetSlowCoreAbundantFiniteSystem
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


namespace FiniteBinding
variable {u : AbundantPath P} {v : Fin 11 → ℝ} {q : Fin 11 → ℝ} {f : Filter ℕ}
variable {p : ℕ → AbundantPath P}

variable {u : Species}
set_option maxHeartbeats 1200000 in
theorem finite_sign {α β δ : ℝ} (ha : 0 ≤ α) (hb : 0 < β) (hl : 0 < δ) (pw : 1 ≤ P) (h : q ∈ rateBox P L)
    (st : ∀ i, poolDrive q u 0 i = 0) (bal : balanced u)
    (link : α*u 0+β*u 6 = δ*u 7)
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
    have r : u 7 < 0 := by linarith only [p,neg]
    have y : u 6 ≤ 0 := by
      by_contra! yp
      linarith only [link,mul_nonneg ha p.le,mul_pos hb yp,mul_neg_of_pos_of_neg hl r]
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
    rw [a0,h0,mul_zero,mul_zero,zero_add] at link
    exact (mul_eq_zero.mp link).resolve_left hb.ne'
  have p0 : u 3 = 0 := by simpa [donorPool,c0] using d0
  have r0 : u 4 = 0 := by linarith only [bal.2,y0,h0,c0]
  funext i
  fin_cases i <;> simp [a0,zero,t0,p0,r0,c0,y0,h0]

theorem binding_zero {α β δ : ℝ} (ha : 0 ≤ α) (hb : 0 < β) (hl : 0 < δ) (pw : 1 ≤ P) (h : q ∈ rateBox P L)
    (st : ∀ i, poolDrive q u 0 i = 0) (bal : balanced u)
    (link : α*u 0+β*u 6 = δ*u 7) : u = 0 := by
  rcases le_total 0 (u 1) with l|l
  · exact finite_sign ha hb hl pw h st bal link l
  have g (i : Fin 5) : poolDrive q (-u) 0 i = -poolDrive q u 0 i := by
    fin_cases i <;> simp [poolDrive,Cut.total,donorPool] <;> ring
  have neg : balanced (-u) := by
    simp only [balanced,Pi.neg_apply]
    constructor <;> linarith only [bal.1,bal.2]
  have h' := finite_sign ha hb hl (u := -u) pw h (fun i => by rw [g,st,neg_zero]) neg
    (by simp only [Pi.neg_apply]; linarith only [link]) (by simpa using l)
  exact neg_eq_zero.mp h'


theorem System.moving (h : System P L q v x) (pw : 1 ≤ P) :
    (∃ i, poolDrive q (x 0) 0 i ≠ 0) ∨ reaction q v (x 0) ≠ 0 := by
  by_contra! st
  obtain ⟨_,_,_,_,_,po⟩ := box_positive pw h.rates
  have ha : 0 ≤ v 6+v 10*x 0 6 := h.physical 0 6 (by decide)
  have hl : 0 < v 9+q 10+q 9 := add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (h.nonneg 9) po) (h.rates.1 9).1
  have eq := binding_zero ha h.adp hl pw h.rates st.1 (h.totals 0) (sub_eq_zero.mp st.2)
  obtain ⟨i,b⟩ := h.box.1
  simp [eq] at b

#print axioms System.moving
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore

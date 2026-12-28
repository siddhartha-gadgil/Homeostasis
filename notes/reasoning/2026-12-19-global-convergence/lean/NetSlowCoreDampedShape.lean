import NetSlowCoreDampedDrift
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


abbrev DampShape := Fin 9 → ℝ

def shapeEnergy (j : DampShape) (w : Species) :=
  (j 0*(w 0+w 7)^2+j 1*(w 0+w 7+w 1)^2+j 2*(mobile w)^2)/2+
    j 5*Cut.total w+j 8*(w 6)^2/2

def shapeLoss (j : DampShape) (w : Species) :=
  (w 0)^2+j 3*(w 1)^2+j 4*(w 2)^2+
    (w 0+j 6)*(Cut.total w+(w 6)^2/2)+j 5*j 7*Cut.total w

def shapeForce (j : DampShape) (w : Species) :=
  j 1*(w 0+w 7+w 1)+j 2*mobile w

def shapeOK (j : DampShape) (l ε : ℝ) (u v : Species) :=
  l ≤ j 2 ∧ l ≤ j 3 ∧ l ≤ j 4 ∧ l ≤ j 5 ∧ l ≤ j 6 ∧
  0 ≤ u 0+j 6 ∧ -ε ≤ Cut.total u ∧ -ε ≤ Cut.total v ∧
  l ≤ max |mobile v| |Cut.total v| ∧ shapeEnergy j v ≤ shapeEnergy j u ∧
  shapeLoss j u ≤ (|shapeForce j u|+j 5)*ε+ε

set_option maxHeartbeats 1000000 in
theorem shape_zero {j : DampShape} (nj : ∀ i, 0 ≤ j i) (pl : 0 < l)
    (h : shapeOK j l 0 u v) : False := by
  unfold shapeOK at h
  simp only [neg_zero,mul_zero,add_zero] at h
  obtain ⟨j2,j3,j4,j5,j6,a,b,c,d,e,f⟩ := h
  have t := mul_nonneg (mul_nonneg (nj 5) (nj 7)) b
  have g := mul_nonneg a (add_nonneg b (by positivity : 0 ≤ (u 6)^2/2))
  have z := mul_nonneg (nj 3) (sq_nonneg (u 1))
  have r := mul_nonneg (nj 4) (sq_nonneg (u 2))
  unfold shapeLoss at f
  have zero {x : ℝ} (h : x^2 ≤ 0) := sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg x))
  have x := zero (x := u 0) (by linarith only [t,g,z,r,f])
  have y := zero (x := u 1) (nonpos_of_mul_nonpos_right
    (by linarith only [t,g,sq_nonneg (u 0),r,f]) (pl.trans_le j3))
  have w := zero (x := u 2) (nonpos_of_mul_nonpos_right
    (by linarith only [t,g,sq_nonneg (u 0),z,f]) (pl.trans_le j4))
  have out : Cut.total u+(u 6)^2/2 ≤ 0 := nonpos_of_mul_nonpos_right
    (by linarith only [t,sq_nonneg (u 0),z,r,f]) (show 0 < u 0+j 6 by linarith only [x,pl,j6])
  have u6 := zero (x := u 6) (by linarith only [out,b])
  have u7 : u 7 = 0 := by unfold Cut.total at out b; rw [u6] at out b; linarith only [out,b]
  have ue : shapeEnergy j u = 0 := by simp [shapeEnergy,mobile,Cut.total,x,y,w,u6,u7]
  rw [ue] at e
  unfold shapeEnergy at e
  have h0 := mul_nonneg (nj 0) (sq_nonneg (v 0+v 7))
  have h1 := mul_nonneg (nj 1) (sq_nonneg (v 0+v 7+v 1))
  have h2 := mul_nonneg (nj 2) (sq_nonneg (mobile v))
  have h5 := mul_nonneg (nj 5) c
  have h8 := mul_nonneg (nj 8) (sq_nonneg (v 6))
  have mv := zero (x := mobile v) (nonpos_of_mul_nonpos_right
    (by linarith only [e,h0,h1,h5,h8]) (pl.trans_le j2))
  have cv : Cut.total v = 0 := le_antisymm (nonpos_of_mul_nonpos_right
    (by linarith only [e,h0,h1,h2,h8]) (pl.trans_le j5)) c
  rw [mv,cv,abs_zero,max_self] at d
  exact pl.not_ge d

#print axioms shape_zero

end
end GlobalEnvZ.Crossing.Net.SlowCore

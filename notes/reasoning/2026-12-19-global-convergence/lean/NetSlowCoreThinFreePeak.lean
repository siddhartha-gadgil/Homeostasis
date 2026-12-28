import NetSlowCoreThinFreeMin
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


theorem absolute_coordinate (hs : Core k m E R S) (hu : u ∈ S) (i : Fin 6) :
    ∃ z ∈ S, six (velocity k m E R z) i = 0 ∧
      ∀ w ∈ S, six w i ≤ six z i := by
  have cont : Continuous (fun w : Species => six w i) := by
    fin_cases i <;> simp [six,mobile] <;> fun_prop
  obtain ⟨z,hz,bd⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩ cont.continuousOn
  refine ⟨z,hz,?_,fun _ hw => bd hw⟩
  obtain ⟨x,hx,mem,dx⟩ := hs.lift z hz
  have loc : IsLocalMax (fun t => six (x t) i) 0 :=
    Eventually.of_forall fun t => by dsimp; rw [hx]; exact bd (mem t)
  have a (l : Fin 8) := hasDerivAt_pi.mp (dx 0) l
  have der (l : Fin 6) : HasDerivAt (fun t => six (x t) l)
      (six (velocity k m E R (x 0)) l) 0 := by
    fin_cases l
    · exact a 7
    · exact (a 0).add (a 7)
    · exact ((a 0).add (a 7)).add (a 1)
    · exact (((a 0).add (a 1)).add (a 2)).add (a 7)
    · exact (a 6).add (a 7)
    · exact a 6
  simpa only [hx] using loc.hasDerivAt_eq_zero (der i)

def freeCost (P : ℝ) := (2*P^4+1)*spanCost P

set_option maxHeartbeats 2200000 in
theorem free_upper (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hs : Core k m E R S) (hu : u ∈ S) (w : ExchangeWindow k P)
    (cap : ∀ z ∈ S, z 6 ≤ 2*Growth.Y k) :
    mobile u ≤ freeCost P*(m+k 7)*E := by
  choose y hy eq bd using absolute_coordinate hs hu
  let q i := six (y i) i
  have top (i j) : six (y i) j ≤ q j := bd j _ (hy i)
  have n (i) := hs.nonneg _ (hy i)
  have c (i) : (y i) 5 ≤ E := by
    have e : (y i) 0+(y i) 1+(y i) 2+(y i) 3+(y i) 5+(y i) 7 = E :=
      congrFun (hs.totals _ (hy i)) 0
    linarith only [e,n i 0,n i 1,n i 2,n i 3,n i 7]
  have a : k 0*(q 1-q 0) ≤ k 1*(q 2-q 1) := by
    have r := eq 1
    have b := mul_le_mul_of_nonneg_left (top 1 0) (hk 0).le
    have d := mul_le_mul_of_nonneg_left (top 1 2) (hk 1).le
    simp [q,six,velocity,envz_field] at r b d ⊢
    linarith only [r,b,d,mul_nonneg hm (n 1 0),mul_nonneg hm (n 1 7)]
  have l : k 2*(q 2-q 1) ≤ k 3*(q 3-q 2)+(m+k 7)*E := by
    have r := eq 2
    have b := mul_le_mul_of_nonneg_left (top 2 1) (hk 2).le
    have d := mul_le_mul_of_nonneg_left (top 2 3) (hk 3).le
    simp [q,six,mobile,velocity,envz_field] at r b d ⊢
    linarith only [r,b,d,mul_nonneg hm (n 2 0),mul_nonneg hm (n 2 7),mul_nonneg hm (n 2 1),
      mul_le_mul_of_nonneg_left (c 2) (hk 7).le]
  have f : k 4*(q 3-q 2) ≤ (m+k 7)*E := by
    have r := eq 3
    have b := mul_le_mul_of_nonneg_left (top 3 2) (hk 4).le
    simp [q,six,mobile,velocity,envz_field] at r b ⊢
    linarith only [r,b,mul_nonneg hm (n 3 0),mul_nonneg hm (n 3 7),mul_nonneg hm (n 3 1),
      mul_nonneg hm (n 3 2),mul_le_mul_of_nonneg_left (c 3) (hk 7).le]
  have pl := mul_pos (add_pos_of_nonneg_of_pos hm (hk 7)) he
  obtain ⟨x,_,z⟩ := cumulative_delay hk w q a l f pl.le
  have r := eq 0
  have b := top 0 1
  have low : k 8*(y 0) 6 ≤ 2*P^4*(k 9+k 10) := by
    linarith only [setpoint_upper hk w,mul_le_mul_of_nonneg_left (cap _ (hy 0)) (hk 8).le]
  have p := zero_lt_one.trans_le w.unit
  have sc : 0 < spanCost P := by unfold spanCost carry; positivity
  have s : (y 0) 0 ≤ spanCost P*((m+k 7)*E) := by
    simp [q,six] at x b
    linarith only [x,b]
  have h : q 0 ≤ 2*P^4*spanCost P*((m+k 7)*E) := by
    apply le_of_mul_le_mul_left _ (add_pos (hk 9) (hk 10))
    simp [q,six,velocity,envz_field] at r ⊢
    linarith only [r,mul_nonneg hm (n 0 7),mul_le_mul_of_nonneg_left s
      (mul_nonneg (hk 8).le (n 0 6)),mul_le_mul_of_nonneg_right low (mul_pos sc pl).le]
  unfold freeCost
  linarith only [h,z,show mobile u ≤ q 3 from bd 3 _ hu]

#print axioms absolute_coordinate
#print axioms free_upper
end
end GlobalEnvZ.Crossing.Net.SlowCore

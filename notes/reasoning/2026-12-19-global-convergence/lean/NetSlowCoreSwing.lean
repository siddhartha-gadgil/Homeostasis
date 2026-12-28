import NetSlowCoreExtrema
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

theorem sensor_swing (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hu : u ∈ S) (hv : v ∈ S) (bound : ∀ x ∈ S, ∀ y ∈ S, mag5 (x-y) ≤ M)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f)
    (hf : (k 9+k 10)*f=1) (hd : k 0*d=1+k 8*H*f)
    (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g)
    (out : ∀ z ∈ S, z 6 ≤ H) (small : ∀ z ∈ S, k 8*z 0 ≤ ε)
    (pj : k 7 ≤ ε) (cost : (b+g+d+f)*((b+g)+(2*(b+g+d)+f))*ε ≤ b*L) :
    size (u-v) ≤ L*M := by
  have cont : Continuous (fun z : Species × Species => width b g d f (z.1-z.2)) := by
    unfold width read
    fun_prop
  obtain ⟨⟨a,p⟩,⟨ha,hp⟩,mx⟩ := (hs.compact.prod hs.compact).exists_isMaxOn
    ⟨(u,v),hu,hv⟩ cont.continuousOn
  have h (i) (hi : i ∈ S) (j) (hj : j ∈ S) : width b g d f (i-j) ≤ width b g d f (a-p) :=
    mx (a := (i,j)) ⟨hi,hj⟩
  obtain ⟨z,hz,mem,dz⟩ := hs.lift a ha
  obtain ⟨r,hr,mr,dr⟩ := hs.lift p hp
  have loc : IsLocalMax (fun t => support b g d f (a-p) (z t-r t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hz,hr,touch]
    exact (le_abs_self _).trans ((below pb pg pd pf _ _).trans (h _ (mem t) _ (mr t)))
  have e := loc.hasDerivAt_eq_zero (support_deriv (a-p) ((dz 0).sub (dr 0)))
  rw [hz,hr] at e
  have row := sensor hk hs ha hp pb pg pd pf hf hd hg hb (out p hp)
  dsimp only [vel] at row
  rw [e,zero_add] at row
  have mm : |Cut.total (a-p)| ≤ M := by
    apply le_trans _ (bound a ha p hp)
    unfold mag5 Cut.total
    apply (abs_add_le _ _).trans
    unfold size
    linarith only [abs_nonneg ((a-p) 0),abs_nonneg ((a-p) 1),abs_nonneg ((a-p) 2)]
  have pe := (hk 7).le.trans pj
  have ne := (abs_nonneg _).trans mm
  have low := ((sandwich pb pg pd pf _).1.trans (h u hu v hv)).trans (sandwich pb pg pd pf _).2
  have pos := (mul_nonneg pb.le (size_pos (a-p))).trans (sandwich pb pg pd pf _).1
  have upper : size (a-p) ≤ ((b+g)+(2*(b+g+d)+f))*ε*M := by
    linarith only [row,mul_nonneg hm pos,
      mul_le_mul_of_nonneg_left (mul_le_mul pj (pair_peak hk hm hs ha hp bound) (abs_nonneg _) pe)
        (add_pos pb pg).le,
      mul_le_mul_of_nonneg_left (mul_le_mul (small a ha) mm (abs_nonneg _) pe)
        (by positivity : 0 ≤ 2*(b+g+d)+f)]
  apply le_of_mul_le_mul_left _ pb
  linarith only [low,mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ b+g+d+f),
    mul_le_mul_of_nonneg_right cost ne]

#print axioms sensor_swing
end
end GlobalEnvZ.Crossing.Net.SlowCore

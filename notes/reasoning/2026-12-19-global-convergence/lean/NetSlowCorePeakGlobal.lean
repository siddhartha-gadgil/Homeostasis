import NetSlowCorePeakMass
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


set_option maxHeartbeats 2200000 in
theorem bounded_growth (hk : ∀ i, 0 < k i) (pb : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Nine.Rates, (∀ i, 0 < j i) → seven j = seven k →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → m ≤ B → (m = 0 → Growth.Y j < R) →
      ∀ v, Growth.PositiveSteady j m E R v → envzCons v = ![E,R] →
      speed j E R < δ → Cut.ClassGlobal j m E R := by
  let L := stockSlope k
  let A := baseRate k B
  have pa : 0 < A := base_pos hk pb
  have pl : 0 < L := slope_pos hk
  let d := min 2 (1/(4*L*A))
  have pd : 0 < d := by unfold d; positivity
  obtain ⟨ε,pe,run⟩ := peak_collapse hk pd (min_le_left _ _) B
  let C := linearCost k B+A*(1+k 9/k 10)
  let M := max 1 (6*C*A/ε)
  have pm : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨σ,ps,low⟩ := bounded_throughput hk pm
  have h1 := hk 1
  have h2 := hk 2
  have h10 := hk 10
  let δ := min σ (min ε (min (1/2/L) (k 1*k 10/(2*(k 1+k 2+B)))))
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro j hj eq E R m he hr hm mb hy v hp tp small
  have hv : v ∈ pool E R := ⟨fun i => (hp.1 i).le,tp⟩
  have h8 := hj 8
  simp only [δ,lt_min_iff] at small
  obtain ⟨s1,s2,s3,s4⟩ := small
  rcases le_or_gt (j 8*inflow j m E v) M with little|big
  · unfold inflow at little
    refine low j hj eq E R m he hr hm hy v hv (funext hp.2) (hp.1 5) ?_ ?_ s1
    · linarith only [little,mul_pos h8 (mul_pos (hj 7) (hp.1 5))]
    linarith only [little,mul_nonneg h8.le (mul_nonneg hm he.le)]
  have e0 : j 0 = k 0 := congrFun eq 0
  have e1 : j 1 = k 1 := congrFun eq 1
  have e2 : j 2 = k 2 := congrFun eq 2
  have e9 : j 9 = k 9 := congrFun eq 9
  have e10 : j 10 = k 10 := congrFun eq 10
  have sl : stockSlope j = L := by rw [← slope_seven hj,eq,slope_seven hk]
  have ba : baseRate j B = A := by unfold A baseRate; rw [e0,e1,e2]
  have limit : stockSlope j*speed j E R ≤ 1/2 := by
    rw [sl]
    exact ((lt_div_iff₀' pl).mp s3).le
  have cap : 2*(j 1+j 2+B)*speed j E R ≤ j 1*j 10 := by
    rw [e1,e2,e10]
    exact ((lt_div_iff₀' (by positivity : 0 < 2*(k 1+k 2+B))).mp s4).le
  obtain ⟨supply,out⟩ := base_supply hj he hm mb hv hp cap
  rw [ba] at supply out
  have cost : linearCost j m+j 8*v 6 ≤ C := by
    unfold C linearCost
    rw [e0,e1,e9,e10]
    rw [e9,e10] at out
    linarith only [mb,out]
  apply Cut.class_global hj he hr hm hy
  intro S hs hw
  apply run j hj eq ⟨hm,mb⟩ s2.le hp tp hs
  · have g : 6*C*A/ε ≤ M := le_max_right _ _
    apply le_of_mul_le_mul_right _ pa
    linarith only [(div_le_iff₀ pe).mp (g.trans big.le),
      mul_le_mul_of_nonneg_left supply (mul_pos pe h8).le,mul_le_mul_of_nonneg_right cost pa.le]
  intro u hu
  have one : 1 ≤ M := le_max_left _ _
  have z := peak_mass hj he hr hm hp tp hs hw (one.trans big.le) limit hu
  rw [sl] at z
  have t : d*(4*L*A) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 4*L*A)).mp (min_le_right _ _)
  linarith only [mul_le_mul_of_nonneg_left z pd.le,
    mul_le_mul_of_nonneg_left supply (by positivity : 0 ≤ 4*L*d),
    mul_le_mul_of_nonneg_right t (hp.1 0).le]

#print axioms bounded_growth

end
end GlobalEnvZ.Crossing.Net.SlowCore

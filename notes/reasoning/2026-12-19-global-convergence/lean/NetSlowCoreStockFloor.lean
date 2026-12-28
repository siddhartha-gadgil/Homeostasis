import NetSlowCoreStockCap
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

theorem stock_trough (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (he : 0 < E) (hr : 0 < R) (sp : speed k E R ≤ s)
    (hv : v ∈ pool E R) (eq : velocity k m E R v = 0)
    (hs : Core k m E R S) (hu : u ∈ S) (cap : ∀ z ∈ S, stock z ≤ M) :
    k 7*v 5-s*M ≤ k 7*u 5 := by
  obtain ⟨z,hz,le,e⟩ := row_min hs hu 5
  have ez : z ∈ pool E R := ⟨hs.nonneg z hz,hs.totals z hz⟩
  have ev : velocity k m E R v 5 = 0 := by rw [eq]; rfl
  have h := flux_gap hk hm he hr hv ez ev e
  have p := hs.nonneg z hz
  have n : 0 ≤ stock z := by unfold stock mobile; linarith only [p 0,p 1,p 2,p 6,p 7]
  linarith only [h,mul_le_mul_of_nonneg_left le (hk 7).le,
    mul_le_mul sp (cap z hz) n ((speed_pos hk he hr).le.trans sp)]

theorem stock_free (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (he : 0 < E) (hr : 0 < R) (sp : speed k E R ≤ s) (pb : 0 < B)
    (hv : v ∈ pool E R) (eq : velocity k m E R v = 0)
    (hs : Core k m E R S) (hu : u ∈ S) (cap : ∀ z ∈ S, stock z ≤ M)
    (top : k 8*M ≤ B) (growth : m ≤ B)
    (supply : 4*B*l ≤ k 8*(k 7*v 5-s*M)) : 2*l ≤ k 8*u 6 := by
  obtain ⟨z,hz,le,e⟩ := row_min hs hu 6
  have p := hs.nonneg z hz
  have sz := cap z hz
  unfold stock mobile at sz
  have a : k 8*z 0+m ≤ 2*B := by
    have f : z 0 ≤ M := by linarith only [sz,p 1,p 2,p 6,p 7]
    linarith only [growth,top,mul_le_mul_of_nonneg_left f (hk 8).le]
  have f := stock_trough hk hm he hr sp hv eq hs hz cap
  simp [velocity,envz_field] at e
  have g : k 7*v 5-s*M ≤ 2*B*z 6 := by
    linarith only [e,mul_nonneg (hk 9).le (p 7),mul_le_mul_of_nonneg_right a (p 6),
      f]
  apply le_trans _ (mul_le_mul_of_nonneg_left le (hk 8).le)
  apply le_of_mul_le_mul_left _ pb
  linarith only [supply,mul_le_mul_of_nonneg_left g (hk 8).le]

theorem stock_shift (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (he : 0 < E) (hr : 0 < R) (sp : speed k E R ≤ s)
    (hv : v ∈ pool E R) (eq : velocity k m E R v = 0)
    (hs : Core k m E R S) (hu : u ∈ S) (cap : ∀ z ∈ S, stock z ≤ M)
    (free : ∀ z ∈ S, 2*l ≤ k 8*z 6) (ref : l ≤ k 8*v 6)
    (small : k 8*(s*M) ≤ k 10*l) : l ≤ k 8*shifted v (u-v) := by
  obtain ⟨z,hz,mn⟩ := hs.compact.exists_isMinOn ⟨u,hu⟩
    (show Continuous Cut.total by unfold Cut.total; fun_prop).continuousOn
  obtain ⟨x,hx,mem,dx⟩ := hs.lift z hz
  have loc : IsLocalMin (fun t => Cut.total (x t)) 0 :=
    Eventually.of_forall fun t => by dsimp; rw [hx]; exact mn (mem t)
  have a (i : Fin 8) := hasDerivAt_pi.mp (dx 0) i
  have e := loc.hasDerivAt_eq_zero ((a 6).add (a 7))
  rw [hx] at e
  have ev : velocity k m E R v 6+velocity k m E R v 7 = 0 := by rw [eq]; simp
  simp [velocity,envz_field] at e ev
  have f := stock_trough hk hm he hr sp hv eq hs hz cap
  have b : (k 10+m)*shifted v (z-v) =
      k 10*z 6+m*v 6+k 7*(z 5-v 5) := by
    simp [shifted,Cut.total]
    linarith only [e,ev]
  have c : shifted v (z-v) ≤ shifted v (u-v) := by
    have t : Cut.total z ≤ Cut.total u := mn hu
    simp [shifted,Cut.total] at t ⊢
    linarith only [t]
  apply le_trans _ (mul_le_mul_of_nonneg_left c (hk 8).le)
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg (hk 10) hm)
  linarith only [congrArg (fun q => k 8*q) b,small,
    mul_le_mul_of_nonneg_left (free z hz) (hk 10).le,mul_le_mul_of_nonneg_left ref hm,
    mul_le_mul_of_nonneg_left f (hk 8).le]

#print axioms stock_free
#print axioms stock_shift

end
end GlobalEnvZ.Crossing.Net.SlowCore

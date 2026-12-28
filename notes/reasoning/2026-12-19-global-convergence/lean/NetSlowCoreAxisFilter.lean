import NetSlowCoreAxisScale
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


def axisSignal (i : Fin 8) (s g : ℝ) (x : Species) := s*x i-g*Cut.total x

theorem signal_peak (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (hu : u ∈ S) (i : Fin 8) (s g : ℝ) :
    ∃ z ∈ S, |axisSignal i s g (u-v)| ≤ |axisSignal i s g (z-v)| ∧
      axisSignal i s g (vel k m E R z v) = 0 := by
  have cont : Continuous (fun z : Species => |axisSignal i s g (z-v)|) := by
    unfold axisSignal Cut.total; fun_prop
  obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩ cont.continuousOn
  refine ⟨z,hz,mx hu,?_⟩
  obtain ⟨x,hx,mem,dx⟩ := hs.lift z hz
  let c := sg (axisSignal i s g (z-v))
  have nz : c ≠ 0 := by unfold c sg; split <;> norm_num
  have loc : IsLocalMax (fun t => c*axisSignal i s g (x t-v)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hx,show c*axisSignal i s g (z-v) = _ from AllCapture.hit _]
    exact (AllCapture.under _ _).trans (mx (mem t))
  have h := (dx 0).sub_const v
  have e := loc.hasDerivAt_eq_zero ((((hasDerivAt_pi.mp h i).const_mul s).sub
    ((Cut.total_deriv h).const_mul g)).const_mul c)
  rw [hx] at e
  rw [vel,show velocity k m E R v = 0 from funext hp.2,sub_zero]
  exact (mul_eq_zero.mp e).resolve_left nz

def Tracks (k : Nine.Rates) (m E R : ℝ) (S : Set Species) (v : Species)
    (i : Fin 8) (s g l ε : ℝ) :=
  ∀ z ∈ S, |s*vel k m E R z v i+l*axisSignal i s g (z-v)| ≤ l*ε

variable {i : Fin 8}

theorem filter_bound (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (hu : u ∈ S) (pl : 0 < l) (pg : 0 ≤ g)
    (tr : Tracks k m E R S v i s g l ε) (bd : ∀ z ∈ S, |Cut.total (z-v)| ≤ M) :
    |s*(u-v) i| ≤ g*M+ε := by
  obtain ⟨z,hz,mx,e⟩ := signal_peak hs hp hu i s 0
  simp only [axisSignal,zero_mul,sub_zero] at mx e
  have a := tr z hz
  rw [e,zero_add,abs_mul,abs_of_pos pl] at a
  have b := le_of_mul_le_mul_left a pl
  unfold axisSignal at b
  apply mx.trans
  rw [← sub_add_cancel (s*(z-v) i) (g*Cut.total (z-v))]
  apply (abs_add_le _ _).trans
  rw [abs_mul g,abs_of_nonneg pg]
  linarith only [b,mul_le_mul_of_nonneg_left (bd z hz) pg]

theorem filter_lag (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (hu : u ∈ S) (pl : 0 < l) (pg : 0 ≤ g) (rate : 4*g ≤ l)
    (tr : Tracks k m E R S v i s g l ε)
    (bd : ∀ z ∈ S, |Cut.total (vel k m E R z v)| ≤ D) :
    |axisSignal i s g (u-v)| ≤ D/4+ε := by
  obtain ⟨z,hz,mx,e⟩ := signal_peak hs hp hu i s g
  have a := tr z hz
  have b := abs_le.mp (bd z hz)
  have n := (abs_nonneg _).trans (bd z hz)
  unfold axisSignal at e
  apply mx.trans
  apply le_of_mul_le_mul_left _ pl
  rw [← abs_of_pos pl,← abs_mul,abs_of_pos pl]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp a,e,mul_le_mul_of_nonneg_left b.1 pg,
    mul_le_mul_of_nonneg_left b.2 pg,mul_le_mul_of_nonneg_right rate n]

#print axioms filter_bound
#print axioms filter_lag
end
end GlobalEnvZ.Crossing.Net.SlowCore

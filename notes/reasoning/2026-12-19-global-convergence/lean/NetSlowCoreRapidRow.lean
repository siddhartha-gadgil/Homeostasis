import NetSlowCorePeakGlobal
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


theorem row_abs (hs : Core k m E R S) (eq : velocity k m E R v = 0)
    (hu : u ∈ S) (i j : Fin 8) :
    ∃ z ∈ S, |(u-v) i+(u-v) j| ≤ |(z-v) i+(z-v) j| ∧
      vel k m E R z v i+vel k m E R z v j = 0 := by
  obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun z : Species => |(z-v) i+(z-v) j|) by fun_prop).continuousOn
  obtain ⟨x,hx,mem,dx⟩ := hs.lift z hz
  let c := sg ((z-v) i+(z-v) j)
  have nz : c ≠ 0 := by unfold c sg; split <;> norm_num
  have loc : IsLocalMax (fun t => c*((x t-v) i+(x t-v) j)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hx,show c*((z-v) i+(z-v) j) = _ from AllCapture.hit _]
    exact (AllCapture.under _ _).trans (mx (mem t))
  have a (l : Fin 8) := hasDerivAt_pi.mp ((dx 0).sub_const v) l
  have f := loc.hasDerivAt_eq_zero (((a i).add (a j)).const_mul c)
  rw [hx] at f
  exact ⟨z,hz,mx hu,by simpa only [vel,eq,sub_zero] using (mul_eq_zero.mp f).resolve_left nz⟩

theorem row_single (hs : Core k m E R S) (eq : velocity k m E R v = 0)
    (hu : u ∈ S) (i : Fin 8) :
    ∃ z ∈ S, |(u-v) i| ≤ |(z-v) i| ∧ vel k m E R z v i = 0 := by
  obtain ⟨z,hz,l,e⟩ := row_abs hs eq hu i i
  rw [← two_mul,← two_mul,abs_mul,abs_mul (2:ℝ)] at l
  exact ⟨z,hz,le_of_mul_le_mul_left l (by norm_num),by linarith only [e]⟩

theorem bound_complex (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (hu : u ∈ S) (bx : ∀ z ∈ S, |(z-v) 0+(z-v) 7| ≤ H)
    (by' : ∀ z ∈ S, |(z-v) 6+(z-v) 7| ≤ H) : |(u-v) 7| ≤ H := by
  obtain ⟨z,hz,mx,e⟩ := row_single hs (funext hp.2) hu 7
  have p := mul_nonneg (hk 8).le (hs.nonneg z hz 0)
  have q := (mul_pos (hk 8) (hp.1 6)).le
  have n := (abs_nonneg _).trans (bx z hz)
  have g : (k 9+k 10+m+k 8*z 0+k 8*v 6)*(z-v) 7 =
      k 8*z 0*((z-v) 6+(z-v) 7)+k 8*v 6*((z-v) 0+(z-v) 7) := by
    simp [vel,velocity,envz_field] at e
    simp only [Pi.sub_apply]
    linarith only [e]
  have l := add_pos_of_pos_of_nonneg (add_pos (hk 9) (hk 10)) hm
  have a := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg l p) q
  apply mx.trans
  apply le_of_mul_le_mul_left _ a
  rw [← abs_of_pos a,← abs_mul,g,abs_of_pos a]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (k 8*v 6),abs_of_nonneg p,abs_of_nonneg q]
  linarith only [mul_le_mul_of_nonneg_left (bx z hz) q,mul_le_mul_of_nonneg_left (by' z hz) p,
    mul_nonneg l.le n]

#print axioms bound_complex

end
end GlobalEnvZ.Crossing.Net.SlowCore

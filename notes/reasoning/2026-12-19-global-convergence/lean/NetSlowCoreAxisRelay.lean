import NetSlowCoreAxisGlobal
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



def relay (k : Nine.Rates) (z : Species) (i : Fin 3) :=
  let t := Cut.total z - mobile z
  let b := t + k 4/(k 3+k 4)*z 2
  ![t,b,b-k 2*k 4/(k 3+k 4)/k 1*(z 0+z 7)] i

set_option maxHeartbeats 2000000 in
theorem relay_rows (hk : ∀ i, 0 < k i) (m E R : ℝ) (u v : Species) :
    let z := u-v
    let q := relay k z
    let d := relay k (vel k m E R u v)
    let l := k 2*k 4/(k 3+k 4)
    d 0+m*q 0 = (k 3+k 4)*(q 1-q 0)-k 10*z 7 ∧
    d 1+m*q 1 = k 1*(q 2-q 1)+k 2*k 3/(k 3+k 4)*(q 0-q 1)+
      l*(Cut.total z-q 1)-k 10*z 7 ∧
    d 2+m*q 2 = k 0*(q 1-q 2)-(k 10+k 0*l/k 1)*z 7 := by
  have b := hk 1
  have s := add_pos (hk 3) (hk 4)
  simp [relay,Cut.total,mobile,vel,velocity,envz_field]
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

#print axioms relay_rows

theorem relay_coordinate (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (hu : u ∈ S) (i : Fin 3) :
    ∃ z ∈ S, relay k (vel k m E R z v) i = 0 ∧
      ∀ w ∈ S, |relay k (w-v) i| ≤ |relay k (z-v) i| := by
  have cont : Continuous (fun w : Species => |relay k (w-v) i|) := by
    fin_cases i <;> simp [relay,Cut.total,mobile] <;> fun_prop
  obtain ⟨z,hz,bd⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩ cont.continuousOn
  refine ⟨z,hz,?_,fun _ hw => bd hw⟩
  obtain ⟨x,hx,mem,dx⟩ := hs.lift z hz
  let c := sg (relay k (z-v) i)
  have nz : c ≠ 0 := by unfold c sg; split <;> norm_num
  have loc : IsLocalMax (fun t => c*relay k (x t-v) i) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hx,show c*relay k (z-v) i = _ from AllCapture.hit _]
    exact (AllCapture.under _ _).trans (bd (mem t))
  have a (l : Fin 8) := hasDerivAt_pi.mp ((dx 0).sub_const v) l
  have d := ((a 6).add (a 7)).sub ((((a 0).add (a 1)).add (a 2)).add (a 7))
  have b := d.add ((a 2).const_mul (k 4/(k 3+k 4)))
  have der : HasDerivAt (fun t => relay k (x t-v) i)
      (relay k (velocity k m E R (x 0)) i) 0 := by
    fin_cases i
    · exact d
    · exact b
    · exact b.sub (((a 0).add (a 7)).const_mul (k 2*k 4/(k 3+k 4)/k 1))
  have e := loc.hasDerivAt_eq_zero (der.const_mul c)
  rw [hx] at e
  rw [vel,show velocity k m E R v = 0 from funext hp.2,sub_zero]
  exact (mul_eq_zero.mp e).resolve_left nz

#print axioms relay_coordinate

end
end GlobalEnvZ.Crossing.Net.SlowCore

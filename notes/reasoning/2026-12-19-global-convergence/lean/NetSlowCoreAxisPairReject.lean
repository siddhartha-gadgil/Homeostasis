import NetSlowCoreAxisPairDrop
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


open Critical.Copy
variable {ν δ : ℝ}

theorem PairFrame.reject (fr : PairFrame k p ν B M S) (h : PairTest k m E p ν B d S)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S) (hu : u ∈ S) (hv : v ∈ S)
    (i : Fin 3) (hit : sensorRows ν (1/B) (u-v) i = normScale k M p (u-v)) : False := by
  obtain ⟨x,hx,mx,dx⟩ := hs.lift u hu
  obtain ⟨y,hy,my,dy⟩ := hs.lift v hv
  let z := fun t => x t-y t
  have dz := (dx 0).sub (dy 0)
  have dr := scale_path (k := k) fr.pos p dz
  have loc : IsLocalMax (fun t => sensorRows ν (1/B) (z t) i-normScale k M p (z t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only [z]
    rw [hx,hy,hit,sub_self,sub_nonpos]
    exact (le_abs_self _).trans ((fr.bound _ (mx t) _ (my t)).sensor i)
  have eq := loc.hasDerivAt_eq_zero ((sensor_path ν (1/B) dz i).sub dr)
  simp only [Pi.sub_apply,hx,hy] at eq
  have a := (abs_le.mp (fr.rate h hk hm hs hu hv)).1
  unfold pairRate at a
  linarith only [eq,a,fr.drop h hk hm hs hu hv i hit,mul_pos h.pd (fr.bound u hu v hv).pos]

#print axioms PairFrame.reject
end
end GlobalEnvZ.Crossing.Net.SlowCore

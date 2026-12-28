import NetSlowCoreDampedWitness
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



def GapAt (l B ε : ℝ) :=
  ∀ j ∈ Icc (0 : DampShape) (fun _ => B),
    ∀ u ∈ Icc (-1:Species) 1, ∀ v ∈ Icc (-1:Species) 1, ¬ shapeOK j l ε u v

set_option maxHeartbeats 2500000 in
theorem damped_exclude (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (hu : u ∈ S) (att : mag5 (u-v) = M) (bd : ∀ z ∈ S, mag5 (z-v) ≤ M)
    (pm : 0 < M) (pl : 0 < l) (pp : 0 < P) (ratio : k 2 ≤ P*k 3)
    (small : 7*(1+2*P)*l < 1) (pe : 0 < ε) (gap : GapAt l B ε)
    (pd : 0 < d) (sd : d ≤ 1) (dc : (2+C)*d ≤ ε)
    (big : 3*(k 9+k 10) ≤ d^2*k 8*v 0)
    (cost : ε+k 9+k 8*v 6 ≤ C*(k 9+k 10))
    (large : 4*(speed k E R+k 9+k 8*v 6) ≤ ε*(k 8*v 0))
    (slow : speed k E R ≤ ε) (sl : speed k E R ≤ k 10*ε/2)
    (clip : p = min 2 (v 0/M)) (hr : r*(k 9+k 10) = d)
    (sp : s*k 10 = p)
    (box : dampShape k m s p r ∈ Icc (0 : DampShape) (fun _ => B))
    (low : ∀ i : Fin 9, 2 ≤ i → i ≤ 6 → l ≤ dampShape k m s p r i) : False := by
  obtain ⟨w,hw,largeW⟩ := pool_witness hk hm hs hp hu att pm pl pp ratio small
  obtain ⟨z,hz,mx,eq⟩ := damped_peak (funext hp.2) hs hw (s*M) r
  have floor (a) (ha : a ∈ S) := clip_pool hk hm hs hp tp pm pe sl bd
    (fun _ hb => damped_floor hk hm hs hp tp pm pe bd large hb) ha
  have fl := (c_peak hk hm hs hp tp bd hz).trans (mul_le_mul_of_nonneg_right slow pm.le)
  have drift := damped_drift hk hm hp (hs.nonneg z hz) pm pd sd big (bd z hz) fl cost
    clip hr (show 0 ≤ s from box.1 5) sp eq
  apply gap _ box _ (point_mem pm (bd z hz)) _ (point_mem pm (bd w hw))
  refine ⟨low 2 (by decide) (by decide),low 3 (by decide) (by decide),
    low 4 (by decide) (by decide),low 5 (by decide) (by decide),low 6 (by decide) (by decide),
    ?_,floor z hz,floor w hw,largeW,?_,shape_estimate hk drift dc r⟩
  · have a : v 0+M*point5 M (z-v) 0 = z 0 := by
      change v 0+M*((z-v) 0/M) = z 0
      rw [mul_div_cancel₀ _ pm.ne',Pi.sub_apply]
      ring
    have mem := point_mem pm (bd z hz)
    exact (clipped_sensor pm (hp.1 0) (show -1 ≤ point5 M (z-v) 0 from mem.1 0)
      (show point5 M (z-v) 0 ≤ 1 from mem.2 0) ((hs.nonneg z hz 0).trans a.ge) clip).1
  · have pw : 0 < weight3 k := mul_pos (mul_pos (hk 0) (hk 2)) (hk 4)
    apply le_of_mul_le_mul_left _ pw
    rw [(shape_scale hk m s p r _).1,(shape_scale hk m s p r _).1]
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos pm)
    rw [damp_energy_point pm,damp_energy_point pm]
    exact mx

#print axioms damped_exclude

end
end GlobalEnvZ.Crossing.Net.SlowCore

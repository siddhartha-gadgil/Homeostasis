import NetSlowCoreAxisBarrierPoint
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



set_option maxHeartbeats 1800000 in
theorem sensor_barrier {α : Type*} [TopologicalSpace α] {S : Set α}
    {D d : α → ℝ} {f g : α → Fin 3 → ℝ}
    (pa : 0 < a) (ha : a ≤ 1/4) (pt : 0 < t)
    (hs : IsCompact S) (cd : ContinuousOn D S) (cf : ∀ i, ContinuousOn (fun z => f z i) S)
    (path : ∀ z ∈ S, ∃ y : ℝ → α, y 0 = z ∧ (∀ u, y u ∈ S) ∧
      HasDerivAt (fun u => D (y u)) (d z) 0 ∧
      ∀ i, HasDerivAt (fun u => f (y u) i) (g z i) 0)
    (n : ∀ z ∈ S, 0 ≤ D z) (cap : ∀ z ∈ S, ∀ i, f z i ≤ B)
    (slope : ∀ z ∈ S, -C*(D z+t) ≤ d z)
    (drift : ∀ z ∈ S, D z ≤ t*Real.exp (B/a) → ∀ i, 1/4 < f z i →
      (∀ j, f z j ≤ f z i) → g z i < -(a*C))
    (x : α) (hx : x ∈ S) (sm : D x ≤ t) (j : Fin 3) : f x j ≤ 1/2 := by
  let F := fun i z => sensorScore a t (D z) (f z i)
  have pos z hz := add_pos_of_nonneg_of_pos (n z hz) pt
  have cont (i) : ContinuousOn (F i) S :=
    (cf i).sub (continuousOn_const.mul (((cd.add continuousOn_const).div_const t).log
      (fun z hz => (div_pos (pos z hz) pt).ne')))
  choose w hw mx using (fun i => hs.exists_isMaxOn ⟨x,hx⟩ (cont i))
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i => F i (w i))
  let z := w i
  have hz : z ∈ S := hw i
  have top (k) (u) (hu : u ∈ S) : F k u ≤ F i z := (mx k hu).trans (hi k)
  by_contra! big
  obtain ⟨b,h⟩ := sensor_location pa pt (n z hz) (cap z hz i)
    ((sensor_start pa ha pt (n x hx) sm big).trans_le (top j x hx))
  have neg := drift z hz h i b (fun k => by have r := top k z hz; unfold F sensorScore at r; linarith only [r])
  obtain ⟨y,hy,mem,dy,fy⟩ := path z hz
  have loc : IsLocalMax (fun u => F i (y u)) 0 := by
    apply Eventually.of_forall
    intro u
    dsimp only
    rw [hy]
    exact top i _ (mem u)
  have hh := ((dy.add_const t).div_const t).log
    (by simpa only [hy] using (div_pos (pos z hz) pt).ne')
  have eq := loc.hasDerivAt_eq_zero ((fy i).sub (hh.const_mul a))
  simp only [hy,div_div_div_cancel_right₀ pt.ne'] at eq
  have low := (le_div_iff₀ (pos z hz)).mpr (slope z hz)
  linarith only [eq,neg,mul_le_mul_of_nonneg_left low pa.le]

#print axioms sensor_barrier
end
end GlobalEnvZ.Crossing.Net.SlowCore

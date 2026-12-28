import NetSlowCoreAbundantNormalized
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


variable {p : ℕ → AbundantPath P} {f : Filter ℕ} {q : Fin 11 → ℝ}

theorem residual_zero (pw : 1 ≤ P) (big : ∀ n : ℕ, (n:ℝ)*(p n).sensor ≤ (p n).regulator)
    (hf : f ≤ atTop) (t : ℝ) :
    Tendsto (fun z : ℕ × ℝ => (p z.1).residual z.2) (f ×ˢ 𝓝 t) (𝓝 0) := by
  obtain ⟨_,_,run⟩ := abundant_reduction pw
  apply Metric.tendsto_nhds.mpr
  intro ε pe
  obtain ⟨A,_,test⟩ := run (ε/2) (by positivity)
  obtain ⟨n,hn⟩ := exists_nat_ge A
  have l : Tendsto (fun z : ℕ × ℝ => z.1) (f ×ˢ 𝓝 t) atTop :=
    tendsto_fst.mono_right hf
  filter_upwards [l.eventually (eventually_ge_atTop n)] with z hz
  let u := p z.1
  have a : A*u.sensor ≤ u.regulator :=
    (mul_le_mul_of_nonneg_right (hn.trans (Nat.cast_le.mpr hz)) u.he.le).trans (big z.1)
  have r := test u.positive u.exchange u.drift.2.2.2.2.2.2.2 u.he u.hr u.hm u.threshold a u.failure
  have b := (r.2.2.2.2 _ u.invariant u.admissible _ (u.mem z.2)).2.2
    u.ref u.included u.scale (u.bound _ (u.mem z.2) 3) (u.bound _ (u.mem z.2) 4)
  change dist (u.residual z.2) 0 < ε
  rw [Real.dist_eq,sub_zero,AbundantPath.residual,abs_div,abs_of_pos u.pos,div_lt_iff₀ u.pos]
  exact b.trans_lt (mul_lt_mul_of_pos_right (half_lt_self pe) u.pos)

def poolEquations (q : Fin 11 → ℝ) (x : ℝ → Species) : Prop :=
  ∀ t i, HasDerivAt (fun s => poolRead q (x s) i) (poolDrive q (x t) 0 i) t

set_option maxHeartbeats 450000 in
theorem pool_limit [f.NeBot] (pw : 1 ≤ P)
    (big : ∀ n : ℕ, (n:ℝ)*(p n).sensor ≤ (p n).regulator) (hf : f ≤ atTop)
    (hx : x ∈ pathBox P) (tx : ∀ s i, Tendsto (fun n => (p n).deviation s i) f (𝓝 (x s i)))
    (tr : Tendsto (fun n => (p n).params) f (𝓝 q)) : poolEquations q x := by
  intro t i
  apply pass_derivative (f := f) (a := fun s => poolRead q (x s) i)
    (b := fun s => poolDrive q (x s) 0 i)
    (U := fun n s => poolRead (p n).params ((p n).deviation s) i)
    (V := fun n s => poolDrive (p n).params ((p n).deviation s) ((p n).residual s) i)
    (fun n s => (p n).row s i)
  · intro s
    have r : Tendsto (fun n => (p n).deviation s) f (𝓝 (x s)) := tendsto_pi_nhds.mpr (tx s)
    exact ((pool_read_cont i).tendsto (q,x s)).comp (tr.prodMk_nhds r)
  · have j := box_joint (X := fun n => (p n).deviation) (fun n => (p n).box) tx t
    have c : Tendsto (fun z : ℕ × ℝ => (p z.1).params) (f ×ˢ 𝓝 t) (𝓝 q) :=
      tr.comp tendsto_fst
    have g := ((pool_drive_cont i).tendsto (q,x t,0)).comp
      (c.prodMk_nhds (j.prodMk_nhds (residual_zero pw big hf t)))
    simp only [Function.comp_def] at g
    exact g
  exact ((pool_drive_cont i).comp (f := fun s => (q,x s,(0:ℝ)))
    (continuous_const.prodMk ((box_continuous hx).prodMk continuous_const))).continuousAt

#print axioms residual_zero
#print axioms pool_limit
end
end GlobalEnvZ.Crossing.Net.SlowCore

import NetSlowCoreBoundaryClosure
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor
variable {z : ℝ → Species}

structure Failure (k : Nine.Rates) (m E R : ℝ) (p : Species) (z : ℝ → Species) : Prop where
  par : legal (k,m,E,R)
  super : m = 0 → Growth.Y k < R
  pos : Growth.PositiveSteady k m E R p
  total : envzCons p = ![E,R]
  start : Sensor.admissible m E R (z 0)
  deriv : ∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t
  miss : ¬Tendsto z atTop (𝓝 p)

theorem Failure.run (h : Failure k m E R p z) : Flat.Run k m E R z := by
  obtain ⟨hk,hm,he,hr⟩ := h.par
  obtain ⟨w,_,_,nw,uniq⟩ := initial_value k m E R hk hm he hr _ h.start.1
  exact ⟨fun t ht => by rw [uniq z rfl h.deriv ht]; exact nw _ ht,h.deriv⟩

theorem Failure.unsafe (h : Failure k m E R p z) : ¬safe (k,m,E,R) := by
  intro a
  obtain ⟨v,hv,tv,lim,_⟩ := a h.par h.super
  have eq : p = v := by
    obtain ⟨hk,hm,he,hr⟩ := h.par
    rcases (show 0 ≤ m from hm).eq_or_lt with e|e
    · subst m
      exact closed_unique k E R hk p v h.pos hv h.total tv
    exact (Growth.unique_equilibrium hk e he hr).unique h.pos hv
  exact h.miss (eq.symm ▸ lim z h.start h.deriv)

theorem Failure.closed (h : Failure k 0 E R p z) :
    Orbit k 0 E R z ∧ z 0 ≠ corner E R := by
  obtain ⟨a,b⟩ := h.start.2 rfl
  constructor
  · intro t ht
    refine ⟨h.run.nn _ ht,?_,h.deriv _ ht⟩
    funext i
    rw [finite_totals k 0 E R _ t ht (fun s hs => h.deriv s hs.1) i,a]
    simp
  intro e
  rw [e] at b
  simp [corner] at b

theorem Failure.limit_core (h : Failure k m E R p z) :
    let T := {x | MapClusterPt x atTop z}
    Critical.Core k m E R T ∧ p ∉ T ∧ (m = 0 → ∀ y ∈ T, 0 < Critical.W k y) := by
  obtain ⟨hk,hm,he,hr⟩ := h.par
  rcases (show 0 ≤ m from hm).eq_or_lt with e|e
  · subst m
    obtain ⟨o,st⟩ := h.closed
    refine ⟨orbit_core o,?_,fun _ y hy => ?_⟩
    · intro l
      obtain ⟨d,pd,cap⟩ := capture_closed hk h.total h.pos
      obtain ⟨u,hu,nu⟩ := (((show MapClusterPt p atTop z from l).frequently
        (Metric.ball_mem_nhds p pd)).and_eventually (eventually_ge_atTop 0)).exists
      exact h.miss (Flat.unshift (cap _ (o.shift nu) (by rw [zero_add]; exact hu)))
    exact lt_of_lt_of_le (lt_min (sub_pos.mpr (h.super rfl)) (add_pos he hr))
      (closed_stock hk he (h.super rfl) o st y hy)
  refine ⟨(Flat.cluster_core e h.run.nn h.deriv).1.1,?_,fun a => (e.ne' a).elim⟩
  intro l
  obtain ⟨d,pd,cap⟩ := Flat.capture hk e h.pos
  obtain ⟨u,hu,nu⟩ := (((show MapClusterPt p atTop z from l).frequently
    (Metric.ball_mem_nhds p pd)).and_eventually (eventually_ge_atTop 0)).exists
  exact h.miss (Flat.unshift (cap _ (h.run.shift nu) (by rw [zero_add]; exact hu)))

#print axioms Failure.unsafe
#print axioms Failure.limit_core
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

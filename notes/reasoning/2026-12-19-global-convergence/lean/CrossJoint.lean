import CrossSides
namespace GlobalEnvZ.Crossing
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Flat Sensor
variable {z : ℝ → Species} {K : Set Species}


def signal (k : Nine.Rates) (p : Species) (s : ℝ) (x : Species) :=
  min (s*(x 7-p 7)) (s*(flux k x-flux k p))

theorem cont : Continuous (signal k p s) := by unfold signal flux; fun_prop

theorem joint (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (hp : Growth.PositiveSteady k m E R p) (h : Support k m E R S) (hs : s ≠ 0)
    (out : p ∉ S) : ∃ x ∈ S, 0 < signal k p s x := by
  have test : Test (fun x => x 7) := ⟨continuous_apply _,fun _ _ d => hasDerivAt_pi.mp d _⟩
  obtain ⟨x,hx,mx,d⟩ := peak h test s p
  have a : 0 < s*(x 7-p 7) := by
    by_contra! bad
    apply out
    apply one_side hk hm he hp h (neg_ne_zero.mpr hs)
    intro y hy
    have l : s*(y 7-p 7) ≤ s*(x 7-p 7) := mx y hy
    rw [neg_mul]
    exact neg_nonneg.mpr (l.trans bad)
  have e : velocity k m E R p 7 = 0 := hp.2 7
  have b : s*(flux k x-flux k p) = (k 9+k 10+m)*(s*(x 7-p 7)) := by
    change s * velocity k m E R x 7 = 0 at d
    simp [velocity,envz_field,flux,-mul_eq_zero] at d e ⊢
    linarith only [d,congrArg (fun a => s*a) e]
  exact ⟨x,hx,lt_min a (b.symm ▸ mul_pos (add_pos (add_pos (hk 9) (hk 10)) hm) a)⟩

theorem hit (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (hp : Growth.PositiveSteady k m E R p) (hs : s ≠ 0) (r : Run k m E R z)
    (bad : ¬ Tendsto z atTop (𝓝 p)) :
    ∃ t ≥ (0:ℝ), 0 < signal k p s (z t) := by
  obtain ⟨⟨c,ne⟩,_⟩ := cluster_core hm r.nn r.d
  have out : ¬MapClusterPt p atTop z := by
    intro l
    obtain ⟨b,hb,cap⟩ := capture hk hm hp
    obtain ⟨ψ,lim,unb⟩ := l.exists_seq_tendsto
    obtain ⟨i,h1,h2⟩ := ((lim.eventually (Metric.ball_mem_nhds p hb)).and
      (unb.eventually (eventually_ge_atTop 0))).exists
    apply bad
    exact unshift (cap _ (r.shift h2) (by simpa using h1))
  obtain ⟨x,hx,px⟩ := joint hk hm he hp (of_core c ne) hs out
  obtain ⟨ψ,lim,unb⟩ := (show MapClusterPt x atTop z from hx).exists_seq_tendsto
  obtain ⟨i,h1,h2⟩ := (((cont.continuousAt.tendsto.comp lim).eventually (lt_mem_nhds px)).and
    (unb.eventually (eventually_ge_atTop 0))).exists
  exact ⟨ψ i,h2,h1⟩

#print axioms joint
#print axioms hit
end
end GlobalEnvZ.Crossing

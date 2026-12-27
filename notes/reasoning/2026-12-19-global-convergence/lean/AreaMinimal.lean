import AreaCutoff
import Mathlib.Analysis.ODE.ExistUnique
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species} {p : Species}

def invariant (k : Nine.Rates) (m E R : ℝ) (S : Set Species) :=
  Critical.Core k m E R S ∧ S.Nonempty

theorem minimal_core (h : invariant k m E R S) :
    ∃ T ⊆ S, Minimal (invariant k m E R) T := by
  apply zorn_superset_nonempty {T | invariant k m E R T} _ S h
  intro c sub chain ne
  have all (U) (hu : U ∈ c) : invariant k m E R U := sub hu
  have kc (U) (hu : U ∈ c) := (all U hu).1.compact
  have cl (U) (hu : U ∈ c) := (kc U hu).isClosed
  have : Nonempty c := ne.to_subtype
  have n := IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
    (show IsChain (· ⊇ ·) c from chain.symm).directedOn (fun U hu => (all U hu).2) kc cl
  obtain ⟨U,hu⟩ := ne
  have base := (all U hu).1
  have su := sInter_subset_of_mem hu
  refine ⟨⋂₀ c,⟨⟨base.compact.of_isClosed_subset (isClosed_sInter cl) su,
    fun x hx => base.totals x (su hx),fun x hx => base.nonneg x (su hx),?_⟩,n⟩,
    fun _ h => sInter_subset_of_mem h⟩
  intro x hx
  obtain ⟨y,hy,my,dy⟩ := base.lift x (su hx)
  refine ⟨y,hy,?_,dy⟩
  intro t
  apply mem_sInter.mpr
  intro V hv
  obtain ⟨z,hz,mz,dz⟩ := (all V hv).1.lift x (mem_sInter.mp hx V hv)
  have f := Sensor.smooth_velocity k m E R
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (f := velocity k m E R) (base.compact.union (kc V hv)) (fun a _ => by
      obtain ⟨L,W,hW,hl⟩ := (f.contDiffAt (x := a)).exists_lipschitzOnWith
      exact ⟨L,W,mem_nhdsWithin_of_mem_nhds hW,hl⟩)
  have eq : y = z := ODE_solution_unique_univ (v := fun _ => velocity k m E R)
    (s := fun _ => U ∪ V) (fun _ => hL) (fun t => ⟨dy t,Or.inl (my t)⟩)
    (fun t => ⟨dz t,Or.inr (mz t)⟩) (hy.trans hz.symm)
  rw [eq]
  exact mz t

open Sensor

theorem boundary_core (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (bad : ¬Robust.good (k,m,E,R)) :
    ∃ T, Minimal (invariant k m E R) T ∧ T ⊆ closure (basin k m E R p) ∧ p ∉ T := by
  have no : ¬Returns k m E R p :=
    fun ret => bad ⟨p,hp,stable_of_returns hk hm he hr hp ret⟩
  unfold Returns at no
  push Not at no
  obtain ⟨U,hu,⟨x,hx,cl⟩,out⟩ := no
  obtain ⟨z,hz,mz,dz⟩ := hu.lift x hx
  have o : Orbit k m E R z := fun t _ => ⟨hu.nonneg _ (mz t),hu.totals _ (mz t),dz t⟩
  rw [← hz] at cl
  obtain ⟨V,hv,ne,lim⟩ := o.omega cl
  obtain ⟨T,sub,min⟩ := minimal_core (S := V) ⟨hv,ne.mono inter_subset_left⟩
  refine ⟨T,min,fun y hy => isClosed_closure.mem_of_mapClusterPt (lim y (sub hy))
    ((eventually_ge_atTop 0).mono fun t ht => o.preserve cl t ht),?_⟩
  intro h
  exact out (hu.compact.isClosed.mem_of_mapClusterPt (lim p (sub h)) (Eventually.of_forall mz))

theorem recurrent (h : Minimal (invariant k m E R) S)
    (sub : S ⊆ closure (basin k m E R p)) {z : ℝ → Species}
    (mem : ∀ t, z t ∈ S) (d : ∀ t, HasDerivAt z (velocity k m E R (z t)) t) :
    ∀ x ∈ S, MapClusterPt x atTop z := by
  have c := h.1.1
  have o : Orbit k m E R z := fun t _ => ⟨c.nonneg _ (mem t),c.totals _ (mem t),d t⟩
  obtain ⟨V,hv,ne,lim⟩ := o.omega (sub (mem 0))
  have vs : V ⊆ S := fun y hy => c.compact.isClosed.mem_of_mapClusterPt
    (lim y hy) (Eventually.of_forall mem)
  exact fun x hx => lim x (h.2 (show invariant k m E R V from
    ⟨hv,ne.mono inter_subset_left⟩) vs hx)

#print axioms boundary_core
#print axioms recurrent

theorem obstruction (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p)
    (bad : ¬Robust.good (k,m,E,R)) :
    ∃ T, Minimal (invariant k m E R) T ∧ (∀ x ∈ T, velocity k m E R x ≠ 0) ∧
      T ⊆ closure (basin k m E R p) ∧ Disjoint T (basin k m E R p) := by
  obtain ⟨T,min,sub,out⟩ := boundary_core hk hm he hr hp bad
  have c := min.1.1
  refine ⟨T,min,?_,sub,Set.disjoint_left.mpr ?_⟩
  · intro x hx zero
    have hp' := Critical.interior hk he hr hm.le x (c.totals x hx) (c.nonneg x hx)
      (fun e => (hm.ne' e).elim) zero
    exact out ((Growth.unique_equilibrium hk hm he hr).unique hp' hp ▸ hx)
  rintro x hx ⟨z,hz,lim,d⟩
  obtain ⟨y,hy,my,dy⟩ := c.lift x hx
  obtain ⟨w,_,_,_,uniq⟩ := initial_value k m E R hk hm.le he hr x (c.nonneg x hx)
  have same := (uniq y hy (fun t _ => dy t)).trans (uniq z hz (fun t ht => (d t ht).2.2)).symm
  apply out
  apply c.compact.isClosed.mem_of_tendsto lim
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [← same ht]
  exact my t

theorem last_obstruction (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R)
    {b : ℝ} (hb : R ≤ b) (bad : ¬series (k,m,R)) :
    ∃ M r E p T, m ≤ M ∧ 0 < r ∧ r ≤ b ∧ 0 < E ∧
      Growth.PositiveSteady k M E r p ∧ Minimal (invariant k M E r) T ∧
      (∀ x ∈ T, velocity k M E r x ≠ 0) ∧ T ⊆ closure (basin k M E r p) ∧
      Disjoint T (basin k M E r p) ∧
      ∀ n > M, ∀ z : ℝ, 0 < z → z ≤ b → series (k,n,z) := by
  obtain ⟨M,r,E,hM,hz,hb',he,fail,above⟩ := last_failure hk hm hr hb bad
  obtain ⟨p,hp⟩ := Growth.equilibrium_exists hk (hm.trans_le hM) he hz
  obtain ⟨T,hT,no,sub,dis⟩ := obstruction hk (hm.trans_le hM) he hz hp fail
  exact ⟨M,r,E,p,T,hM,hz,hb',he,hp,hT,no,sub,dis,above⟩

#print axioms last_obstruction
end
end GlobalEnvZ.Area

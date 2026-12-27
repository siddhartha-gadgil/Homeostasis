import DoseShape
import AreaAll
import FaceDose
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
open Priced.Equal (rates)
noncomputable section

variable {b I J l m E R : ℝ} {S : Set Species}


open Priced.Face (Reaches)

/-- Stability for all protein totals at fixed kinetics and growth. -/
def Across (k : Nine.Rates) (m : ℝ) :=
  ∀ E R x, Growth.PositiveSteady k m E R x → Chemical.Stable k m E R x

variable {k : Nine.Rates}

theorem Across.reaches (h : Across k m) (E R y : ℝ) :
    Reaches k m E R y ↔ Growth.Achieves k m E R y :=
  ⟨fun ⟨x,hx,hy,_⟩ => ⟨x,hx,hy⟩,fun ⟨x,hx,hy⟩ => ⟨x,hx,hy,h _ _ x hx⟩⟩

/-- One optimal EnvZ amount and two globally attracting doses for
every lower positive target at a given OmpR supply. -/
theorem Across.optimum (h : Across k m) (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R) :
    ∃ y E, 0 < y ∧ 0 < E ∧ Reaches k m E R y ∧
      (∀ z F, Reaches k m F R z → z ≤ y) ∧
      (∀ F, Reaches k m F R y → F = E) ∧
      ∀ z, 0 < z → z < y →
        ∃ L U : ℝ, 0 < L ∧ L < U ∧ ∀ F, Reaches k m F R z ↔ F = L ∨ F = U := by
  simp_rw [h.reaches]
  exact Growth.optimum hk hm hr

theorem Across.threshold (h : Across k m) (hk : ∀ i, 0 < k i) (hm : 0 < m)
    {y : ℝ} (hy : 0 < y) (hd : 0 < Growth.D k m y) :
    (∀ E R, Reaches k m E R y → Growth.minimum k m y ≤ R) ∧
    (∀ E, Reaches k m E (Growth.minimum k m y) y ↔
      E = Growth.enzyme k m y (Growth.best k m y)) := by
  simp_rw [h.reaches]
  exact Growth.threshold hk hm hy hd

theorem across_of_cover {n : ℝ} (hn : 1 ≤ n) (cover : Priced.Face.Cover n)
    (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l) (hm : 0 < m)
    (test : J ≤ 3/100 ∨ 1/n ≤ J+I ∨ 1/54 ≤ m) :
    Across (rates b I J l) m := by
  intro E R x hx
  have hk := rate_pos hb hi hj hl
  have tx := Critical.equilibrium_totals hm x hx.2
  have t0 := congrFun tx 0
  have t1 := congrFun tx 1
  simp [envzCons] at t0 t1
  have he : 0 < E := by
    linarith only [t0,hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5,hx.1 7]
  have hr : 0 < R := by linarith only [t1,hx.1 4,hx.1 5,hx.1 6,hx.1 7]
  have un {y} (hy : Growth.PositiveSteady (rates b I J l) m E R y) :=
    (Growth.unique_equilibrium hk hm he hr).unique hx hy
  rcases le_total J (1/50) with slow|fast
  · obtain ⟨y,hy,hs⟩ := (all_growth hb hi hj hl hm he hr slow).exists
    rwa [un hy]
  rcases test with small|exit|growth
  · obtain ⟨y,hy,_,hs,_⟩ := Priced.Face.slow_exit hb hi hj hl hm.le he hr
      (fun h => (hm.ne' h).elim) small (by linarith)
    rwa [un hy]
  · obtain ⟨y,hy,_,hs⟩ := Priced.Face.one_rate hn cover hb hi hj hl hm.le he hr
      (fun h => (hm.ne' h).elim) (le_max_of_le_left exit)
    rwa [un hy]
  obtain ⟨y,hy,_,hs⟩ := Priced.Face.growth_global hb hi hj hl growth he hr (by linarith)
  rwa [un hy]

theorem across (hb : 0 < b) (hi : 0 < I) (hj : 0 < J) (hl : 0 < l) (hm : 0 < m)
    (test : J ≤ 3/100 ∨ 1/4 ≤ J+I ∨ 1/54 ≤ m) : Across (rates b I J l) m :=
  across_of_cover (by norm_num) Priced.Face.quarter hb hi hj hl hm test

#print axioms Across.optimum
#print axioms across
/-- The observable is the actual long-time limit from every nonnegative
initial condition, even with initial totals different from the supplies. -/
theorem Across.titration (h : Across k m) (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R) :
    ∃ (f : ℝ → ℝ) (M : ℝ), 0 < M ∧ StrictMonoOn f (Ioc 0 M) ∧ StrictAntiOn f (Ici M) ∧
      (∀ E, 0 < E → ∀ z : ℝ → Species, 0 ≤ z 0 →
        (∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t) →
        Tendsto (fun t => z t 6) atTop (𝓝 (f E))) ∧
      ∀ L U, 0 < L → L < U → f L = f U →
        Growth.ca k m (f L) * (L-Growth.base k m (f L)) * (U-Growth.base k m (f L)) =
          Growth.cb k m (f L) * (Growth.weight k m (f L))^2 := by
  classical
  have ex (E : ℝ) : ∃ p, 0 < E → Growth.PositiveSteady k m E R p := by
    by_cases he : 0 < E
    · obtain ⟨x,hx⟩ := Growth.equilibrium_exists hk hm he hr
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun a => (he a).elim⟩
  choose p hp using ex
  let f := fun E => p E 6
  have ha (E) (he : 0 < E) : Growth.Achieves k m E R (f E) := ⟨p E,hp E he,rfl⟩
  obtain ⟨M,hM,up,dn⟩ := Growth.dose_shape hk hm hr f ha
  refine ⟨f,M,hM,up,dn,?_,?_⟩
  · intro E he z h0 hd
    have lim := (h _ _ _ (hp E he)).1 z ⟨h0,fun e => (hm.ne' e).elim⟩ hd
    exact tendsto_pi_nhds.mp lim 6
  intro L U hl lt eq
  apply Growth.dose_product hk hm lt (ha L hl)
  rw [eq]
  exact ha U (hl.trans lt)

#print axioms Across.titration

end
end GlobalEnvZ.Area

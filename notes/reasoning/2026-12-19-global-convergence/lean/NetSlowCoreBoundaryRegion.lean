import NetSlowCoreBoundaryDiameter
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor

theorem near_low (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hy : R < Growth.Y k) :
    ∀ᶠ q in 𝓝 ((k,0,E,R) : Robust.Params), 0 ≤ q.2.1 →
      ∀ S, Robust.core q S → S.Subsingleton := by
  obtain ⟨g⟩ := Critical.gauge hk he hr hy
  have n (i) : 0 ≤ corner E R i := by fin_cases i <;> simp [corner,he.le,hr.le]
  obtain ⟨U,hu,ev⟩ := moving_damping hk g (corner E R) n le_rfl
    (show E/2 ≤ E by linarith) (by simp [Critical.W,corner])
  have near := (continuous_fst.continuousAt (x := ((k,0,E,R) : Robust.Params))).eventually ev
  filter_upwards [near,corner_trap hk he hr hy.le hu] with q neg tr hm S h
  exact single hk g hm h (fun x hx y hy' => neg x (tr S h hx) y (tr S h hy'))

def legal (q : Robust.Params) :=
  (∀ i, 0 < q.1 i) ∧ 0 ≤ q.2.1 ∧ 0 < q.2.2.1 ∧ 0 < q.2.2.2

def safe (q : Robust.Params) :=
  legal q → (q.2.1 = 0 → Growth.Y q.1 < q.2.2.2) →
    Cut.ClassGlobal q.1 q.2.1 q.2.2.1 q.2.2.2

theorem moving_global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hy : R ≤ Growth.Y k) :
    ∀ᶠ q in 𝓝 ((k,0,E,R) : Robust.Params), safe q := by
  rcases hy.eq_or_lt with e|lt
  · subst R
    filter_upwards [near_threshold hk he] with q i h s
    exact Cut.class_global h.1 h.2.2.1 h.2.2.2 h.2.1 s (i h.1 h.2.1 h.2.2.1)
  filter_upwards [near_low hk he hr lt] with q i h s
  exact Cut.class_global h.1 h.2.2.1 h.2.2.2 h.2.1 s (fun S u _ => i h.2.1 S u)

#print axioms near_low
#print axioms moving_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

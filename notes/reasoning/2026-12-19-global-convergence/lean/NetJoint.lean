import NetTriangle
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
local notation "Obs" => C(pool E R,ℝ)

theorem joint_on (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (a : Prices k p) (b : Weights)
    (covers : ∀ (μ : Measure (pool E R)), IsProbabilityMeasure μ → Stationary k m μ →
      ∀ x ∈ μ.support, Vertex a m b (x.val 4) (x.val 6)) :
    Robust.good (k,m,E,R) := by
  by_contra bad
  obtain ⟨δ,pd,μ,pr,st,eq⟩ := (failure hk hm he hr).mp bad
  have station : Stationary k m μ := st
  let P := dev E R p phos
  let f := energy k m E R p phos + a.c • energy k m E R p (pick 5) +
    a.h • energy k m E R p (pick 7) + m • (P*P) +
    b.x • energy k m E R p stock + b.y • energy k m E R p mid + b.u • energy k m E R p total
  have h : avg μ f ≤ avg μ 0 := by
    let := isCompact_iff_compactSpace.mp (pool_compact E R)
    change (∫ x, f x ∂μ) ≤ ∫ x, (0 : Obs) x ∂μ
    apply integral_mono_ae (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_zero _ _ _)
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    let z := x.val-p
    let v := velocity k m E R x.val
    have row : Chain k m 0 z v := by simpa using shift k m E R 1 0 x.val p hp
    have q := covers μ pr station x hx (X z) (Y z) (U z) (z 5) (z 7)
    change V z*V v+a.c*(z 5*v 5)+a.h*(z 7*v 7)+m*(V z*V z)+
      b.x*(X z*X v)+b.y*(Y z*Y v)+b.u*(U z*U v) ≤ 0
    have key : V z*V v+a.c*(z 5*v 5)+a.h*(z 7*v 7) +
        (m*(V z*V z)+a.first m*(z 5*z 5)+a.last m*(z 7*z 7)) =
        a.c*k 5*(x.val 4*z 5*(-U z-z 5))+a.h*k 8*(x.val 6*z 7*(X z-z 7)) :=
      chemical hm hp a x.property
    rw [row.first,row.middle,row.last]
    unfold loss at q
    linarith only [key,q]
  unfold f at h
  simp only [map_zero,map_add,map_smul,smul_eq_mul,energy_zero station,
    zero_add,mul_zero,add_zero] at h
  apply pd.not_ge
  rw [← eq]
  exact still station hp (nonpos_of_mul_nonpos_right h hm)

theorem joint (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (a : Prices k p) (b : Weights)
    (empty : Vertex a m b 0 0) (left : Vertex a m b R 0) (right : Vertex a m b 0 R) :
    Robust.good (k,m,E,R) := by
  apply joint_on hk hm he hr hp a b
  intro μ _ _ x _
  have nn : ∀ i, 0 ≤ x.val i := x.property.1
  have rx : x.val 4+x.val 5+x.val 6+x.val 7 = R := congrFun x.property.2 1
  exact triangle a b hr empty left right (nn 4) (nn 6) (by linarith only [rx,nn 5,nn 7])

#print axioms joint_on
#print axioms joint
end
end GlobalEnvZ.Crossing.Net

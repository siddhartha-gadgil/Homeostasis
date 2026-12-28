import NetSlowCoreBoundaryHit
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

variable {K : Set Point}

def valid (q : Frame) (x : Species) :=
  (0 ≤ x ∧ envzCons x = ![q.2.2.1,q.2.2.2.1]) ∧
  (∀ i, 0 < q.1 i) ∧ 0 ≤ q.2.1 ∧ 0 < q.2.2.1 ∧
  Growth.PositiveSteady q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 ∧
  envzCons q.2.2.2.2 = ![q.2.2.1,q.2.2.2.1] ∧
  (q.2.1 = 0 → 0 < Critical.W q.1 x) ∧ q.2.2.2.2 ≠ x

theorem uniform_joint (hc : IsCompact K) (hv : ∀ q x, (q,x) ∈ K → valid q x)
    (hs : s ≠ 0) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > (0:ℝ),
      ∀ f ∈ paths K, ∃ t ∈ T, ε < Crossing.signal (f t).1.1 (f t).1.2.2.2.2 s (f t).2 := by
  let G := fun a : Point => Crossing.signal a.1.1 a.1.2.2.2.2 s a.2
  have cg : Continuous G := by unfold G Crossing.signal Crossing.flux; fun_prop
  apply samples hc G cg
  apply hit_core hc G cg (fun q x h => (hv q x h).1)
  rintro ⟨k,m,E,R,p⟩ S h inc
  obtain ⟨x,hx⟩ := h.2
  obtain ⟨_,hk,hm,he,hp,tp,_⟩ := hv _ _ (inc x hx)
  exact core_joint hk hm he hp tp h.1 h.2
    (fun z y hy => (hv _ _ (inc y hy)).2.2.2.2.2.2.1 z)
    (fun hy => (hv _ _ (inc p hy)).2.2.2.2.2.2.2 rfl) hs

theorem uniform_output (hc : IsCompact K) (hv : ∀ q x, (q,x) ∈ K → valid q x)
    (zero : ∀ a ∈ K, a.1.2.1 = 0) (hs : s ≠ 0) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > (0:ℝ),
      ∀ f ∈ paths K, ∃ t ∈ T, ε < s*((f t).2 6-(f t).1.2.2.2.2 6) := by
  let G := fun a : Point => s*(a.2 6-a.1.2.2.2.2 6)
  have cg : Continuous G := by unfold G; fun_prop
  apply samples hc G cg
  apply hit_core hc G cg (fun q x h => (hv q x h).1)
  rintro ⟨k,m,E,R,p⟩ S h inc
  obtain ⟨x,hx⟩ := h.2
  have z : m = 0 := zero _ (inc x hx)
  subst m
  obtain ⟨_,hk,_,he,hp,tp,_⟩ := hv _ _ (inc x hx)
  have eq := Critical.drift (m := 0) (E := E) (R := R) hk p
  rw [show velocity k 0 E R p = 0 from funext hp.2,zero_mul,add_zero] at eq
  have py : p 6 = Growth.Y k := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_left (mul_pos (Critical.coeff hk).2.2.2 (hp.1 0)).ne'
    rw [← eq]
    simp [Critical.W]
  obtain ⟨y,hy,ey⟩ := core_output hk he hp tp h.1 h.2
    (fun y hy => (hv _ _ (inc y hy)).2.2.2.2.2.2.1 rfl)
    (fun hy => (hv _ _ (inc p hy)).2.2.2.2.2.2.2 rfl) hs
  exact ⟨y,hy,show 0 < s*(y 6-p 6) by rw [py]; exact ey⟩

#print axioms uniform_joint
#print axioms uniform_output
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

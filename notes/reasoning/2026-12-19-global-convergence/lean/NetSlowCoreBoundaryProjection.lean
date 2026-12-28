import NetSlowCoreBoundaryObstruction
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor
variable {D : Set Robust.Params}

theorem above (hk : ∀ i, 0 < k i) (hp : Growth.PositiveSteady k m E R p)
    (tp : envzCons p = ![E,R]) (e : m = 0) : Growth.Y k < R := by
  subst m
  have eq := Critical.drift (m := 0) (E := E) (R := R) hk p
  rw [show velocity k 0 E R p = 0 from funext hp.2,zero_mul,add_zero] at eq
  have py : p 6 = Growth.Y k := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp _).resolve_left (mul_pos (Critical.coeff hk).2.2.2 (hp.1 0)).ne'
    rw [← eq]
    simp [Critical.W]
  have t : p 4 + p 5 + p 6 + p 7 = R := congrFun tp 1
  linarith only [t,py,hp.1 4,hp.1 5,hp.1 7]

theorem live_bad (hc : IsCompact D) (hv : ∀ q ∈ D, legal q)
    (hx : ((k,m,E,R,p),x) ∈ live (bundle D)) : (k,m,E,R) ∈ D ∧ ¬safe (k,m,E,R) := by
  have h := live_sub hx
  have hd : (k,m,E,R) ∈ D := by
    obtain ⟨r,hr,eq⟩ := h
    have a : params (assemble r) ∈ D := (record_limit hc hv r hr).1
    rw [eq] at a
    exact a
  have v := bundle_valid hc hv
  obtain ⟨st,hk,hm,he,hp,tp,w,_⟩ := v _ _ h
  have c := live_core (k := k) (m := m) (E := E) (R := R) (p := p)
    (bundle_compact hc) (fun y hy => (v _ _ hy).1)
  obtain ⟨z,e,mem,d⟩ := c.lift x hx
  refine ⟨hd,failure_iff.mpr ⟨p,z,hv _ hd,above hk hp tp,hp,tp,?_,fun t _ => d t,?_⟩⟩
  · rw [e]
    exact allowed st w
  intro lim
  have a := c.compact.isClosed.mem_of_tendsto lim (Eventually.of_forall mem)
  exact (v _ _ (live_sub a)).2.2.2.2.2.2.2 rfl

theorem projection (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) :
    params '' live (bundle D) = D ∩ {q | ¬safe q} := by
  ext q
  constructor
  · rintro ⟨⟨⟨k,m,E,R,p⟩,x⟩,hx,rfl⟩
    exact live_bad hc hv hx
  rcases q with ⟨k,m,E,R⟩
  rintro ⟨hd,bad⟩
  obtain ⟨p,x,hx⟩ := realize hd bad
  exact ⟨((k,m,E,R,p),x),hx,rfl⟩

theorem compact_failures (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) :
    IsCompact (D ∩ {q | ¬safe q}) := by
  rw [← projection hc hv]
  exact (live_compact (bundle_compact hc)).image params_cont

#print axioms live_bad
#print axioms projection
#print axioms compact_failures
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

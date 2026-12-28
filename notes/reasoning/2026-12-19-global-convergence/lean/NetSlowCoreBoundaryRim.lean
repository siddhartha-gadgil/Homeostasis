import NetSlowCoreBoundaryTotalVariance
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}

def domain (k : Nine.Rates) (m E R : ℝ) :=
  {x ∈ pool E R | m = 0 → 0 < Critical.W k x}

theorem connected (k : Nine.Rates) (m E R : ℝ) : IsPreconnected (domain k m E R) := by
  suffices Convex ℝ (domain k m E R) from this.isPreconnected
  rintro x ⟨⟨nx,tx⟩,wx⟩ y ⟨⟨ny,ty⟩,wy⟩ a b ha hb eq
  refine ⟨⟨add_nonneg (smul_nonneg ha nx) (smul_nonneg hb ny),
    by rw [map_add,map_smul,map_smul,tx,ty,← add_smul,eq,one_smul]⟩,?_⟩
  intro e
  rw [show Critical.W k (a • x+b • y) = a*Critical.W k x+b*Critical.W k y by
    simp only [Critical.W,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring]
  rcases ha.eq_or_lt with h|h
  · rw [← h,zero_add] at eq
    simpa [← h,eq] using wy e
  exact add_pos_of_pos_of_nonneg (mul_pos h (wx e)) (mul_nonneg hb (wy e).le)

theorem avoids (h : Critical.Core k m E R S) (out : p ∉ S) :
    Disjoint S (basin k m E R p) := by
  apply Set.disjoint_left.mpr
  rintro x hx ⟨f,hf,lim,d⟩
  obtain ⟨y,hy,mem,dy⟩ := h.lift _ hx
  have o : Orbit k m E R y := fun t _ => ⟨h.nonneg _ (mem t),h.totals _ (mem t),dy t⟩
  apply out
  apply h.compact.isClosed.mem_of_tendsto lim
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have eq : f t = y t := by
    by_contra ne
    obtain ⟨δ,pos,follow⟩ := o.follow ht (dist_pos.mpr ne)
    exact (lt_irrefl _) (follow f d (by simpa only [hf,hy,dist_self] using pos))
  exact eq.symm ▸ mem t

theorem point (h : Failure k m E R p z) :
    ∃ x ∈ domain k m E R, x ∈ closure (basin k m E R p) ∧
      x ∈ closure (domain k m E R \ basin k m E R p) := by
  obtain ⟨hk,hm,he,hr⟩ := h.par
  have ref : p ∈ domain k m E R := by
    have n : 0 ≤ p := fun i => (h.pos.1 i).le
    refine ⟨⟨n,h.total⟩,fun _ => lt_of_le_of_ne (Critical.lower hk p n).1 ?_⟩
    intro w
    have t := h.pos.1 0
    rw [W_zero hk _ n h.total w.symm] at t
    simp [corner] at t
  have hp : p ∈ basin k m E R p := by
    refine ⟨fun _ => p,rfl,tendsto_const_nhds,fun t _ => ⟨ref.1.1,ref.1.2,?_⟩⟩
    rw [show velocity k m E R p = 0 from funext h.pos.2]
    exact hasDerivAt_const _ _
  obtain ⟨M,b⟩ := common_box k m E R hm {z 0} isCompact_singleton
  have ev : ∀ᶠ t in atTop, z t ∈ Icc (0:Species) (fun _ => E+M+(R+M)) :=
    (eventually_ge_atTop 0).mono fun t ht => (b _ rfl h.run.nn h.deriv _ ht).1
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently ev.frequently
  obtain ⟨c,out,w⟩ := h.limit_core
  have d : x ∈ domain k m E R := ⟨⟨c.nonneg _ hx,c.totals _ hx⟩,fun e => w e _ hx⟩
  let B := basin k m E R p
  let A := domain k m E R
  have cv : A ⊆ closure B ∪ closure (A \ B) := by
    intro y hy
    by_cases h : y ∈ B
    · exact .inl (subset_closure h)
    exact .inr (subset_closure ⟨hy,h⟩)
  obtain ⟨v,hv,i,j⟩ := isPreconnected_closed_iff.mp (connected k m E R) _ _
    isClosed_closure isClosed_closure cv ⟨p,ref,subset_closure hp⟩
      ⟨x,d,subset_closure ⟨d,Set.disjoint_left.mp (avoids c out) hx⟩⟩
  exact ⟨v,hv,i,j⟩

end Rim
#print axioms Rim.point
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

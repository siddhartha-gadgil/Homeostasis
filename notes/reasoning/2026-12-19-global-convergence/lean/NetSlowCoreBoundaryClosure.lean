import NetSlowCoreBoundaryPass
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor
variable {D : Set Robust.Params}

theorem record_limit (hc : IsCompact D) (hv : ∀ q ∈ D, legal q)
    (r : Record) (hr : r ∈ closure (records D)) :
    r.1.1 ∈ D ∧ valid (assemble r).1 r.2 := by
  rcases r with ⟨⟨⟨k,m,E,R⟩,p⟩,x⟩
  let q : Robust.Params := (k,m,E,R)
  let l := 𝓝[records D] ((q,p),x)
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hr
  have t : Tendsto id l (𝓝 ((q,p),x)) := nhdsWithin_le_nhds
  have tu : Tendsto (fun i : Record => i.1.1) l (𝓝 q) := t.fst_nhds.fst_nhds
  have tp : Tendsto (fun i : Record => i.1.2) l (𝓝 p) := t.fst_nhds.snd_nhds
  have tx : Tendsto (fun i : Record => i.2) l (𝓝 x) := t.snd_nhds
  have ev : ∀ᶠ i in l, i ∈ records D := self_mem_nhdsWithin
  have hq := hc.isClosed.mem_of_tendsto tu (ev.mono fun _ h => h.1)
  have h := hv q hq
  have out : q ∉ interior {u | safe u} := by
    intro a
    obtain ⟨i,hi,b⟩ := (ev.and (tu.eventually (mem_interior_iff_mem_nhds.mp a))).exists
    exact hi.2.bad b
  obtain ⟨st,wx⟩ := pool_limit h out tu tx (ev.mono fun _ hi => hi.2.state)
    (ev.mono fun _ hi => hi.2.xw)
  obtain ⟨ref,wp⟩ := pool_limit h out tu tp (ev.mono fun _ hi => hi.2.ref)
    (ev.mono fun _ hi => hi.2.pw)
  have eq : Robust.field q p = 0 :=
    tendsto_nhds_unique_of_eventuallyEq
      ((Robust.field_cont.continuousAt (x := (q,p))).tendsto.comp t.fst_nhds)
      tendsto_const_nhds (ev.mono fun _ hi => hi.2.eq)
  have hp := Critical.interior h.1 h.2.2.1 h.2.2.2 h.2.1 p ref.2 ref.1 wp eq
  refine ⟨hq,st,h.1,h.2.1,h.2.2.1,hp,ref.2,wx,?_⟩
  obtain ⟨δ,pd,near⟩ := uniform_gap h.1 h.2.1 hp
  have low : δ ≤ dist x p := by
    apply ge_of_tendsto (tx.dist tp)
    filter_upwards [ev,t.fst_nhds.eventually near] with i hi b
    obtain ⟨S,c,o,y⟩ := hi.2.core
    exact b hi.2.ref.2 hi.2.eq S c o _ y
  exact (dist_pos.mp (pd.trans_le low)).symm

def bundle (D : Set Robust.Params) := assemble '' closure (records D)

theorem bundle_compact (hc : IsCompact D) : IsCompact (bundle D) :=
  (records_compact hc).image assemble_cont

theorem bundle_valid (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) :
    ∀ q x, (q,x) ∈ bundle D → valid q x := by
  rintro q x ⟨r,hr,e⟩
  have a := (record_limit hc hv r hr).2
  change valid (assemble r).1 (assemble r).2 at a
  rw [e] at a
  exact a

#print axioms record_limit
#print axioms bundle_valid
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

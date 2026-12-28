import NetSlowCoreBoundaryBaseline
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Transfer
open Sensor

def supplies (k : Nine.Rates) (m E R c : ℝ) (U : Species → ℝ) : Prop :=
  Continuous U ∧ ∀ (z : ℝ → Species) (t : ℝ),
    HasDerivAt z (velocity k m E R (z t)) t →
    z t 5 = c → velocity k m E R (z t) 5 = 0 →
    ∃ u, HasDerivAt (fun i => U (z i)) u t ∧ k 10*z t 0*velocity k m E R (z t) 4 ≤ u

theorem test (supply : ∀ (k : Nine.Rates) (m E R c : ℝ), (∀ i, 0 < k i) → 0 ≤ m →
    ∃ U, supplies k m E R c U) : varies (fun x => x 5) := by
  rintro ⟨k,m,E,R,p⟩ S h validS c
  obtain ⟨T,sub,mi⟩ := minimal_core (S := S) h
  obtain ⟨x,hx⟩ := mi.1.2
  obtain ⟨_,hk,hm,he,hp,tp,_⟩ := validS x (sub hx)
  have out : p ∉ T := fun a => (validS p (sub a)).2.2.2.2.2.2.2 rfl
  have hw : m = 0 → ∀ w ∈ T, 0 < Critical.W k w :=
    fun e w i => (validS w (sub i)).2.2.2.2.2.2.1 e
  by_contra! bad
  have flat : ∀ x ∈ T, x 5 = c := fun x hx => bad x (sub hx)
  have u := support_of_core mi.1.1 mi.1.2
  have dc := Flat.fixed_deriv u (fun x => x 5)
    (fun _ _ d => hasDerivAt_pi.mp d 5) (fun a ha b hb => (flat a ha).trans (flat b hb).symm)
  have fall := falling hk hm he hp tp mi hw out flat
  obtain ⟨pc,pos⟩ := positive hk hm u flat fall
  obtain ⟨U,cu,du⟩ := supply k m E R c hk hm
  let G := fun x => k 8*U x - k 10*V k m c x
  have cg (x) (hx : x ∈ T) : ContinuousAt G x := by
    have cy : ContinuousAt (fun w : Species => Real.log (w 6)) x :=
      (continuous_apply 6).continuousAt.log (pos x hx).1.ne'
    have cb : Continuous (baseline k m c) := by unfold baseline; fun_prop
    have cl : ContinuousAt (fun w => Real.log (baseline k m c w)) x :=
      cb.continuousAt.log (pos x hx).2.ne'
    exact (continuousAt_const.mul cu.continuousAt).sub (continuousAt_const.mul
      ((continuousAt_const.mul (((continuous_apply 6).continuousAt.sub cb.continuousAt).add
        (cb.continuousAt.mul (cl.sub cy)))).sub (continuousAt_const.mul
          ((continuousAt_const.mul cl).add (continuousAt_const.mul (continuous_apply 4).continuousAt)))))
  have gain (z : ℝ → Species) (mem : ∀ t, z t ∈ T)
      (d : ∀ t, HasDerivAt z (velocity k m E R (z t)) t) (t : ℝ) :
      ∃ v, HasDerivAt (fun i => G (z i)) v t ∧
        k 10*(k 9*(velocity k m E R (z t) 4)^2/((k 10+m)*z t 6)) ≤ v := by
    have i := mem t
    obtain ⟨a,da,la⟩ := du z t (d t) (flat _ i) (dc _ i)
    obtain ⟨b,db,lb⟩ := V_deriv hk hm (d t) (flat _ i) (dc _ i) (total u i)
      pc.le (pos _ i).1 (pos _ i).2
    refine ⟨_,(da.const_mul (k 8)).sub (db.const_mul (k 10)),?_⟩
    linarith only [mul_le_mul_of_nonneg_left la (hk 8).le,mul_le_mul_of_nonneg_left lb (hk 10).le]
  have eq := constant_of_gain mi G cg (by
    intro z mem d t
    obtain ⟨v,dv,l⟩ := gain z mem d t
    exact ⟨v,dv,le_trans (mul_nonneg (hk 10).le (div_nonneg
      (mul_nonneg (hk 9).le (sq_nonneg _))
      (mul_nonneg (add_nonneg (hk 10).le hm) (pos _ (mem t)).1.le))) l⟩)
  obtain ⟨w,hw,f⟩ := fall
  obtain ⟨z,e,mem,d⟩ := mi.1.1.lift w hw
  obtain ⟨v,dv,l⟩ := gain z mem d 0
  have zero : v = 0 := dv.unique (by
    rw [show (fun i => G (z i)) = fun _ => G w from funext fun i => eq _ (mem i) w hw]
    exact hasDerivAt_const _ _)
  rw [zero,e] at l
  exact (not_lt.mpr l) (mul_pos (hk 10) (div_pos (mul_pos (hk 9) (sq_pos_of_ne_zero f.ne))
    (mul_pos (add_pos_of_pos_of_nonneg (hk 10) hm) (pos _ hw).1)))

end Transfer
#print axioms Transfer.test
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

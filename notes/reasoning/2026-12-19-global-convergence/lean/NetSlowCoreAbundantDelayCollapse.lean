import NetSlowCoreAbundantDelayEnergy
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}


namespace Delay
variable {G C F R m B O A l τ k p h w H n b c U V : ℝ}
variable {X Y : Fin 6 → ℝ}
variable {φ : ℝ → ℝ}

theorem jet_closed {X Y : Species → Fin 6 → ℝ} (cx : Continuous X) (cy : Continuous Y) :
    IsClosed {z | Jet m R B k p h w H n b c (X z) (Y z)} := by
  have e (z) : Jet m R B k p h w H n b c (X z) (Y z) ↔
      Y z 0 = X z 1 ∧ Y z 1 = X z 2 ∧ X z 3 = p*X z 0+h*X z 1+k*X z 2 ∧
      Y z 3 = X z 4 ∧ X z 4 = p*X z 1+h*X z 2+k*Y z 2 ∧
      X z 5 = X z 4+c*X z 3+R*(w*X z 0+k*X z 1) ∧
      Y z 5 = Y z 4+n*X z 4+H*X z 3-R*X z 0-m*X z 5 :=
    ⟨fun j => ⟨j.j,j.v,j.t,j.t₁,j.t₂,j.u,j.u₁⟩,by rintro ⟨a,b,c,d,e,f,g⟩; exact ⟨a,b,c,d,e,f,g⟩⟩
  simp only [e,ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_eq
  all_goals fun_prop

set_option maxHeartbeats 3400000 in
theorem collapse {X Y : Species → Fin 6 → ℝ} (cx : Continuous X) (cy : Continuous Y)
    (good : Coeff R m B O k p h w H n b c) (pa : 0 < A) (hφ : φ ∈ splitFamily)
    (hx : x ∈ pathBox P)
    (jet : ∀ s, Jet m R B k p h w H n b c (X (x s)) (Y (x s)))
    (dx : ∀ s i, HasDerivAt (fun t => X (x t) i) (Y (x s) i) s)
    (da : ∀ s, A*R*φ (splitCoord (x s)) = mt n H (X (x s)) (Y (x s))-
      R*X (x s) 0+B*(X (x s) 4+b*X (x s) 3))
    (dd : ∀ s, ∃ d, HasDerivAt (fun t => splitCoord (x t)) d s ∧
      -R*d = mt n H (X (x s)) (Y (x s))+O*X (x s) 5+
        R*(O*φ (splitCoord (x s))+m*splitCoord (x s))) (t : ℝ) :
    φ (splitCoord (x t)) = 0 ∧ X (x t) = 0 := by
  let V := fun z => energy A R B O k p h w H n b c φ (splitCoord z) (X z)
  let D := fun z => loss A m R B O k p h w H n b c φ (splitCoord z) (X z) (Y z)
  have cp : Continuous (Instant.primitive φ) :=
    continuous_iff_continuousAt.mpr fun r => (Instant.prim_diff hφ r).continuousAt
  have cf := Instant.phi_cont hφ
  have cv : Continuous V := by unfold V energy form splitCoord; fun_prop
  have cd : Continuous D := by unfold D loss dissipation splitCoord; fun_prop
  have diff (s) : HasDerivAt (fun t => V (x t)) (-D (x s)) s := by
    obtain ⟨d,hd,e⟩ := dd s
    exact energy_row (ξ := fun t => X (x t)) (δ := fun t => splitCoord (x t))
      hφ (jet s) (dx s) (da s) hd e
  have kp : IsCompact (univ.pi (fun _ : Fin 8 => Icc (-1:ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have cl := jet_closed (m := m) (R := R) (B := B) (k := k) (p := p) (h := h)
    (w := w) (H := H) (n := n) (b := b) (c := c) cx cy
  have z := both_ends (x := x) (kp.inter_right cl)
    (fun s => ⟨fun i _ => abs_le.mp (hx.2 i s s).1,jet s⟩) cv cd diff
    (fun u hu => (Jet.energy_zero hu.2 good pa hφ (splitCoord u)).1)
    (fun u hu e => ((Jet.energy_zero hu.2 good pa hφ (splitCoord u)).2 e).2.2) t
  obtain ⟨a,b,_⟩ := ((jet t).energy_zero good pa hφ (splitCoord (x t))).2 z
  exact ⟨a,b⟩

#print axioms jet_closed
#print axioms collapse
end Delay
end
end GlobalEnvZ.Crossing.Net.SlowCore

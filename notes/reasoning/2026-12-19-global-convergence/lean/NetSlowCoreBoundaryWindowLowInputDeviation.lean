import NetSlowCoreBoundaryWindowLowInputOffset
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

variable {ε U : ℝ}

variable {σ : ℝ}

theorem offset_error (d : Assumptions k m E R η S v) (q : Basic σ M H S v)
    (small : 100*k 2 ≤ η*k 0) (slow : 100*k 2 ≤ η*k 10) (sm : σ ≤ η/100)
    (hu : u ∈ S) : |u 2-v 2| ≤ η*M := by
  obtain ⟨a,n,ap,np,id,link,le⟩ := coefficients d
  have al : 100*a ≤ η := by apply le_of_mul_le_mul_right _ (d.hk 0); linarith only [small,le]
  have nl : 100*n ≤ η := by apply le_of_mul_le_mul_right _ (d.hk 10); linarith only [slow,link,le]
  obtain ⟨z,hz,eq,lim⟩ := at_extreme d.core hu (F:=offset a n)
    (by unfold offset; fun_prop) (fun _ _ h => offset_deriv h a n) v
  have ev : offset a n (velocity k m E R v) = 0 := by
    unfold offset
    have zero (i) : velocity k m E R v i = 0 := d.ref.hp.2 i
    simp only [zero,sub_zero,mul_zero,add_zero]
  have tz : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (d.core.totals _ hz) 0
  have tv : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun d.ref.tv 0
  have p := mul_pos d.ep q.pos
  have all (x) (hx : x ∈ S) (i) (b : ℝ) (bp : 0 < b) (bl : 100*b ≤ η) :
      |b*(x i-v i)| ≤ η*M/100 := by
    rw [abs_mul,abs_of_pos bp]
    linarith only [mul_le_mul_of_nonneg_left (q.all x hx i) bp.le,
      mul_le_mul_of_nonneg_right bl q.pos.le]
  have bound (x) (hx : x ∈ S) :
      |offset a n x-offset a n v-(x 2-v 2)| ≤ η*M/20 := by
    unfold offset
    rw [abs_le]
    constructor <;> linarith only [p,abs_le.mp (all x hx 0 a ap al),abs_le.mp (all x hx 7 a ap al),
      abs_le.mp (all x hx 3 n np nl),abs_le.mp (all x hx 4 n np nl)]
  have t : |z 2-v 2| ≤ η*M/50 := by
    rw [abs_le]
    constructor
    · rw [neg_le,neg_sub]
      apply offset_order d ap np id link tv tz (ev.trans eq.symm) (by positivity)
      · linarith only [abs_le.mp (q.p z hz),abs_le.mp (q.c z hz),mul_le_mul_of_nonneg_right sm q.pos.le]
      linarith only [abs_le.mp (all z hz 3 n np nl),abs_le.mp (all z hz 4 n np nl)]
    apply offset_order d ap np id link tz tv (eq.trans ev.symm) (by positivity)
    · linarith only [abs_le.mp (q.p z hz),abs_le.mp (q.c z hz),mul_le_mul_of_nonneg_right sm q.pos.le]
    linarith only [abs_le.mp (all z hz 3 n np nl),abs_le.mp (all z hz 4 n np nl)]
  have j : |offset a n z-offset a n v| ≤ η*M/10 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp t,abs_le.mp (bound z hz),p]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (lim.trans j),abs_le.mp (bound u hu),p]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.offset_error
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary

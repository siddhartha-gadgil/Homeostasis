import NetSlowCoreAbundantDelayForm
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

def dissipation (m R B O k p h w H n b c : ℝ) (X Y : Fin 6 → ℝ) :=
  (c₀ H B b O c*p^2-R*H*p+O*B*R*b*p*w)*(X 0)^2+
  (c₀ H B b O c*(h^2-2*p*k)+c₁ H n B b O*p^2+
    R*(p+n*h+H*k)+O*B*R*phaseGain b h k w p)*(X 1)^2+
  (c₀ H B b O c*k^2+c₁ H n B b O*(h^2-2*p*k)-R*k-O*B*R*k^2)*(X 2)^2+
  c₁ H n B b O*k^2*(Y 2)^2+(Y 4)^2+O*m*(X 5)^2

set_option maxHeartbeats 7000000 in
theorem supply (i j l r s : ℝ) :
    let T := p*i+h*j+k*l
    let V := p*j+h*l+k*r
    let M := s+n*V+H*T
    let U := V+c*T+R*(w*i+k*j)
    let Z := M-R*i+B*(V+b*T)
    let X : Fin 6 → ℝ := ![i,j,l,T,V,U]
    let Y : Fin 6 → ℝ := ![j,l,r,V,s,M-R*i-m*U]
    Z*(M+O*U) = changeForm R B O k p h w H n b c X Y + dissipation m R B O k p h w H n b c X Y := by
  simp [changeForm,dissipation,c₀,c₁,phaseGain]
  ring

#print axioms supply
end Delay
end
end GlobalEnvZ.Crossing.Net.SlowCore

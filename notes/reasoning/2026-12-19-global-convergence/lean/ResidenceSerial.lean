import ResidencePanelGlobal
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.GrowingPair
noncomputable section
variable {k : Fin 11 → ℝ} {m E R U V W Z : ℝ} {x z w : State}

def travel (u : ℝ) := u+u^2/4

def panelTime (a b c : Panel) :=
  (a.data.E-predictedADP a b c-a.data.h-predictedDonor a b c-a.data.c) /
  (a.data.P+exitRate a.data b.data*a.data.h+predictedDonor a b c+a.data.c)

def transferTime (a b : Panel) :=
  a.data.c/(a.data.P+exitRate a.data b.data*a.data.h)

end
end GlobalEnvZ.Residence

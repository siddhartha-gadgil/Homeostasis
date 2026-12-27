import NineBase

namespace GlobalEnvZ.Priced.Equal
open Nine

/-- Seven unit rates, leaving transfer association, dissociation, delivery and removal binding free. -/
noncomputable def rates (b I J l : ℝ) : Rates := ![1,1,1,1,1,b,I,J,l,1,1]

end GlobalEnvZ.Priced.Equal

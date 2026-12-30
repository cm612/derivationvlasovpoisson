module
public import RieszChaos.ProofsB.Mid.MidResidualBudget
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos
set_option backward.isDefEq.respectTransparency false
/-- Every term in the raw residual scale is nonnegative.
In particular U is bounded by the full budget. -/
theorem mid_residual_scale_positive (sc : MidScales) (N : ℕ)
    (hr : 0<sc.r N) (hh : 0<sc.h N) (hc : 0<sc.c N) (hB : 0<sc.B N)
    (hL : 0<sc.L N) (he : 0<sc.e N) (hν : 0<sc.nu N) :
    0 ≤ midRawResidualScale sc N ∧ midU sc N ≤ midRawResidualScale sc N := by
  have hU : 0 ≤ midU sc N := by
    simp only [midU,midG,midC2,midM2,midM1,midD]
    positivity
  have h1 : 0 ≤ mid1First sc N := by unfold mid1First midD; positivity
  have h2 : 0 ≤ mid1Second sc N := by unfold mid1Second midG; positivity
  have h3 : midU sc N ≤ mid2First sc N := by
    unfold mid2First
    have hG : 0 ≤ (sc.L N/sc.h N)*midG sc N*sc.B N^(1+sc.d) := by unfold midG; positivity
    have hA : 0 ≤ (N:ℝ)*sc.e N^(1+sc.d)*midM1 sc N*(midC2 sc N/Real.sqrt (N:ℝ)+midX sc N) := by
      simp only [midM1,midD,midC2,midX]
      positivity
    linarith
  have h4 : 0 ≤ mid2Second sc N := by
    simp only [mid2Second,midKappa,midM1,midM2,midD,midG,midC1,midC2,midX]
    positivity
  have h5 : 0 ≤ mid3 sc N := by simp only [mid3,midC1,midC2,midM2,midG,midD]; positivity
  have h6 : 0 ≤ sc.h N^(-(1:ℝ)/2)*sc.r N^sc.d := by positivity
  have h7 : 0 ≤ sc.r N^sc.d := by positivity
  have h8 : 0 ≤ Real.sqrt (sc.h N)*sc.r N^sc.d := by positivity
  have h9 : 0 ≤ midD sc N*sc.B N^sc.d := by unfold midD; positivity
  have h10 : 0 ≤ sc.r N^sc.d*sc.L N^2*sc.B N^sc.d := by positivity
  have h11 : 0 ≤ midC1 sc N*midM1 sc N := by simp only [midC1,midM1,midD]; positivity
  unfold midRawResidualScale
  constructor <;> linarith
end RieszChaos.ProofsB

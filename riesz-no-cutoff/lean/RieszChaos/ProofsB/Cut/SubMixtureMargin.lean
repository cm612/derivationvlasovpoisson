module

public import RieszChaos.ProofsB.Cut.SubShellRates

@[expose] public section
namespace RieszChaos.ProofsB

open Set

/-- Exact uniform exponent margin for the first residual scale. -/
theorem cut_sub_mixture_margin {z : ℝ} (hz : z ∈ Icc ((17:ℝ)/100) (5612/10000)) :
    (15623:ℝ)/140300000 ≤ ((73:ℝ)/1000-midSubXi/2)*z ∧
      ((73:ℝ)/1000-midSubXi/2)*z ≤ (919:ℝ)/2500000 := by
  obtain ⟨hlo,hhi⟩ := hz
  unfold midSubXi
  constructor <;> linarith

theorem cut_sub_mixture_margin_endpoints :
    ((73:ℝ)/1000-midSubXi/2)*(17/100) = 15623/140300000 ∧
      ((73:ℝ)/1000-midSubXi/2)*(5612/10000) = 919/2500000 ∧
      (1:ℝ)/10000 < 15623/140300000 := by
  norm_num [midSubXi]

/-- Choosing the total power loss at half the retained margin leaves a
strict uniform gain even at the crossover shell. -/
theorem cut_sub_mixture_eta_le {δ : ℝ} (hδ : δ ≤ 1/20000) :
    δ/2 ≤ (1:ℝ)/100 ∧ δ + δ/2 < 15623/140300000 := by
  constructor <;> linarith

end RieszChaos.ProofsB

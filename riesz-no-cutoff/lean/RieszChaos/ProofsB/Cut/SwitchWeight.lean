module

public import RieszChaos.ProofsB.Cut.SwitchScale
public import RieszChaos.ProofsB.Cut.SwitchWeighted

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

/-- Force-weighted switch mean on the relative-velocity cutoff. The
velocity exponent in the cutoff can be taken arbitrarily small. -/
theorem cut_switch_weighted_mean {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : StrongProfile α T f) (hα1 : 1 ≤ α) (hα2 : α ≤ 2)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc (0 : ℝ) T, ∀ i : Phase,
      (∫⁻ j in {j : Phase | ‖i.2 - j.2‖ ≤ 2 * (N : ℝ) ^ min η (1 / 20)},
        ENNReal.ofReal (‖fderiv ℝ (fun v : Pos => switchC χ row N (i.1,v) j) i.2‖ *
          ‖rieszKernel α (i.1 - j.1)‖) ∂vlasovMeasure f s) ≤
        ENNReal.ofReal (C * (1 + ‖i.2‖) * signB row N * (N : ℝ) ^ η) := by
  obtain ⟨C, hC, hbound⟩ := cut_switch_weighted_conditional hf hα1 hα2 hχ row hrow
  obtain ⟨D, hD, hscale⟩ := cut_switch_scale row hrow hη
  refine ⟨C * D, by positivity, ?_⟩
  filter_upwards [hscale] with N ⟨hN, hNscale⟩ s hs i
  refine (hbound N hN s hs i (2 * (N : ℝ) ^ min η (1 / 20)) (D * (N : ℝ) ^ η)
    (by positivity) hNscale).trans_eq ?_
  congr 1
  ring

end RieszChaos.ProofsB

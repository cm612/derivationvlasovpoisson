module

public import RieszChaos.ProofsB.ZeroSub.Zsp4Op

/-! # zsp_4, step HS: kernel L² bound of the regularised pulled-back kernel (TARGET 1)

For `R ∈ (0,1]` the squared `L²(μ0 × μ0)` norm of the regularised pulled-back kernel
`regularisedPulledBackKernel α χ R F Φ t` is at most `(C/R)²`, with `C` independent of
`R` and `t` (the density and score-moment constants are the hypotheses). -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- Real pointwise bound: `|⟪ψ, K - E⟫|² ≤ |ψ|² (2|K|² + 2|E|²)`. -/
theorem zsp4_inner_sq (ψ K E : Pos) :
    ‖inner ℝ ψ (K - E)‖ ^ 2 ≤ ‖ψ‖ ^ 2 * (2 * ‖K‖ ^ 2 + 2 * ‖E‖ ^ 2) := by
  have h1 : ‖inner ℝ ψ (K - E)‖ ≤ ‖ψ‖ * ‖K - E‖ := norm_inner_le_norm ψ (K - E)
  have h2 : ‖K - E‖ ≤ ‖K‖ + ‖E‖ := norm_sub_le K E
  have h3 : ‖K - E‖ ^ 2 ≤ 2 * ‖K‖ ^ 2 + 2 * ‖E‖ ^ 2 := by
    have hk := norm_nonneg (K - E)
    nlinarith [sq_nonneg (‖K‖ - ‖E‖), norm_nonneg K, norm_nonneg E]
  calc ‖inner ℝ ψ (K - E)‖ ^ 2 ≤ (‖ψ‖ * ‖K - E‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ‖ψ‖ ^ 2 * ‖K - E‖ ^ 2 := by ring
    _ ≤ ‖ψ‖ ^ 2 * (2 * ‖K‖ ^ 2 + 2 * ‖E‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

/-- `ofReal (‖e‖²) = ‖e‖ₑ²`. -/
theorem zsp4_ofReal_norm_sq (e : Pos) : ENNReal.ofReal (‖e‖ ^ 2) = ‖e‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Marginal bound: integrating `G(position w) F(w)` over the phase space is controlled by the
spatial density bound. -/
theorem zsp4_marg {F : ℝ → Phase → ℝ} {t : ℝ} {Cρ : ℝ≥0∞} (hFm : Measurable (F t))
    (hρ : ∀ y : Pos, ∫⁻ v, ENNReal.ofReal (F t (y, v)) ∂(volume : Measure Pos) ≤
      Cρ * ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))))
    {G : Pos → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ w : Phase, G (position w) * ENNReal.ofReal (F t w) ∂(volume : Measure Phase)
      ≤ Cρ * ∫⁻ y : Pos, G y * ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ)))
        ∂(volume : Measure Pos) := by
  have hFv : Measurable fun w : Phase => ENNReal.ofReal (F t w) :=
    ENNReal.measurable_ofReal.comp hFm
  have hmeas : Measurable fun w : Phase => G (position w) * ENNReal.ofReal (F t w) :=
    (hG.comp measurable_fst).mul hFv
  rw [Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable]
  have hin : ∀ y : Pos, ∫⁻ v : Pos, G (position (y, v)) * ENNReal.ofReal (F t (y, v))
      ∂(volume : Measure Pos) = G y * ∫⁻ v, ENNReal.ofReal (F t (y, v)) ∂(volume : Measure Pos) := by
    intro y
    rw [← lintegral_const_mul]
    · rfl
    · exact ENNReal.measurable_ofReal.comp (hFm.comp measurable_prodMk_left)
  simp_rw [hin]
  calc ∫⁻ y : Pos, G y * ∫⁻ v, ENNReal.ofReal (F t (y, v)) ∂(volume : Measure Pos)
      ≤ ∫⁻ y : Pos, Cρ * (G y * ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ)))) ∂(volume : Measure Pos) :=
        lintegral_mono fun y => by
          calc G y * ∫⁻ v, ENNReal.ofReal (F t (y, v)) ∂(volume : Measure Pos)
              ≤ G y * (Cρ * ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ)))) :=
                mul_le_mul_of_nonneg_left (hρ y) zero_le
            _ = Cρ * (G y * ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ)))) := by ring
    _ = Cρ * ∫⁻ y : Pos, G y * ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ)))
        ∂(volume : Measure Pos) := by
        rw [lintegral_const_mul]
        exact hG.mul (ENNReal.measurable_ofReal.comp
          ((measurable_const.add measurable_norm).pow_const _))

/-- Mass bound for the score weight: `∫ |ψ|² F ≤ CΨ · ∫ A`. -/
theorem zsp4_mass {F : ℝ → Phase → ℝ} {t : ℝ} {CΨ : ℝ≥0∞} (hFm : Measurable (F t))
    (hψm : Measurable (velocityScore F t))
    (hΨ : ∀ x : Pos, ∫⁻ v, ENNReal.ofReal (‖velocityScore F t (x, v)‖ ^ 2 * F t (x, v))
      ∂(volume : Measure Pos) ≤ CΨ * ENNReal.ofReal ((1 + ‖x‖) ^ (-(4 : ℝ)))) :
    ∫⁻ z : Phase, ENNReal.ofReal (‖velocityScore F t z‖ ^ 2) * ENNReal.ofReal (F t z)
      ∂(volume : Measure Phase) ≤ CΨ * zsp4Ib := by
  have hmeas : Measurable fun z : Phase =>
      ENNReal.ofReal (‖velocityScore F t z‖ ^ 2) * ENNReal.ofReal (F t z) :=
    (ENNReal.measurable_ofReal.comp ((hψm.norm).pow_const 2)).mul
      (ENNReal.measurable_ofReal.comp hFm)
  rw [Measure.volume_eq_prod, lintegral_prod _ hmeas.aemeasurable]
  calc ∫⁻ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (‖velocityScore F t (x, v)‖ ^ 2) *
          ENNReal.ofReal (F t (x, v)) ∂(volume : Measure Pos) ∂(volume : Measure Pos)
      = ∫⁻ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (‖velocityScore F t (x, v)‖ ^ 2 *
          F t (x, v)) ∂(volume : Measure Pos) ∂(volume : Measure Pos) := by
        refine lintegral_congr fun x => lintegral_congr fun v => ?_
        rw [ENNReal.ofReal_mul (sq_nonneg _)]
    _ ≤ ∫⁻ x : Pos, CΨ * ENNReal.ofReal ((1 + ‖x‖) ^ (-(4 : ℝ))) ∂(volume : Measure Pos) :=
        lintegral_mono hΨ
    _ = CΨ * zsp4Ib := by
        rw [lintegral_const_mul]
        exact ENNReal.measurable_ofReal.comp ((measurable_const.add measurable_norm).pow_const _)

end RieszChaos.ProofsB

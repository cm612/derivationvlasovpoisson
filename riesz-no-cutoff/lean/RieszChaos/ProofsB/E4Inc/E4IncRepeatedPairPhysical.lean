module

public import RieszChaos.ProofsB.E4Inc.E4IncRepeatedPair
public import RieszChaos.ProofsB.E4Inc.E4IncForceRowL2
public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalTriple

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- **Physical repeated-pair estimate with the overall mean removed.**  For
the physical increment kernel `Q = P_{s,t'} - P_{s,t}` and the centred
regularised force kernel at cutoff `a ∈ (0,1]`, the repeated-pair sum
minus its overall-mean projection has squared `L²` norm at most
`C (N⁻² a⁻⁴ + N⁻¹ a⁻¹) Rg`; the `N⁻¹ a⁻²`-scale main term is the
repeated-pair cost `C a⁻² ‖∇Q‖₂`, while the projection terms carry the
`N⁻¹ a⁻¹` Cauchy–Schwarz cost. -/
theorem physIncrement_forceRepeatedPair_centred_sub_mean_sq_le
    {N : ℕ} (hN : 2 ≤ N) (D : ExactCoulombSetup σ T0 χ f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T s t t' : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc s T)
    (ht' : t' ∈ Set.Icc t T)
    {Mg Rg : ℝ} (hMg0 : 0 ≤ Mg) (hRg0 : 0 ≤ Rg)
    (hQg_bd : ∀ z z', ‖beG (physIncrementKernel D N s t t') z z'‖ ≤ Mg)
    (hg_int : Integrable (fun p : Phase × Phase =>
        ‖beG (physIncrementKernel D N s t t') p.1 p.2‖ ^ 2)
        ((vlasovMeasure f s).prod (vlasovMeasure f s)))
    (hg_le : ∫ p : Phase × Phase,
        ‖beG (physIncrementKernel D N s t t') p.1 p.2‖ ^ 2
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤ Rg) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
      ∫ W : Fin N → Phase,
          (forceRepeatedPairSum (beG (physIncrementKernel D N s t t'))
              (fun x y : Phase => regularisedForceKernel 2 χ a f s x y) N W -
            (((N : ℝ) - 1) / (N : ℝ)) *
              pairOverallMean (vlasovMeasure f s)
                (fun x y : Phase =>
                  inner ℝ (beG (physIncrementKernel D N s t t') x y)
                    (regularisedForceKernel 2 χ a f s x y))) ^ 2
          ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s) ≤
        C * ((N : ℝ)⁻¹ ^ 2 * a ^ (-4 : ℝ) + (N : ℝ)⁻¹ * a ^ (-1 : ℝ)) * Rg := by
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, le_trans hs.2 hT⟩
  have ht0 : t ∈ softTimeInterval T0 := ⟨le_trans hs.1 ht.1, le_trans ht.2 hT⟩
  have ht'0 : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, le_trans ht'.2 hT⟩
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) := by
    have hmap := (D.frame.pushes_measure s hs0).map_eq
    rw [← hmap]
    infer_instance
  obtain ⟨Crow, hCrow0, hrow⟩ :=
    regularisedForceKernel_row_sq_le D.base.limiting D.base.hT0 D.base.cutoff
  obtain ⟨Ccol, hCcol0, hcol⟩ :=
    regularisedForceKernel_col_sq_le D.base.limiting D.base.hT0 D.base.cutoff
  let C0 : ℝ := max Crow Ccol
  have hC00 : 0 ≤ C0 := le_trans hCrow0 (le_max_left _ _)
  refine ⟨1280 + 32 * C0, by positivity, fun a ha ha1 => ?_⟩
  let Qf : Phase → Phase → ℝ := physIncrementKernel D N s t t'
  have hgm : Measurable (fun p : Phase × Phase => beG Qf p.1 p.2) := by
    have h := beG_physIncrementKernel_measurable (N := N) D hs0 ht0 ht'0
    change Measurable (fun p : Phase × Phase =>
      beG (physIncrementKernel D N s t t') p.1 p.2)
    exact h
  have hLm : Measurable (fun p : Phase × Phase =>
      regularisedForceKernel 2 χ a f s p.1 p.2) := by
    have h := regularisedForceKernel_measurable D hs0 ha
    change Measurable (fun p : Phase × Phase =>
      regularisedForceKernel 2 χ a f s p.1 p.2)
    exact h
  have hLb : ∀ x y : Phase,
      ‖regularisedForceKernel 2 χ a f s x y‖ ≤ 2 * a ^ (-2 : ℝ) :=
    fun x y => regularisedForceKernel_norm_le D hs0 ha x y
  have hLb0 : 0 ≤ 2 * a ^ (-2 : ℝ) := by positivity
  have hrow_a : ∀ x : Phase, ∫ y : Phase,
      ‖regularisedForceKernel 2 χ a f s x y‖ ^ 2 ∂(vlasovMeasure f s) ≤
        C0 * a ^ (-1 : ℝ) := by
    intro x
    exact (hrow a ha ha1 s hs0 x).trans
      (mul_le_mul_of_nonneg_right (le_max_left Crow Ccol)
        (Real.rpow_nonneg ha.le _))
  have hcol_a : ∀ z : Phase, ∫ x : Phase,
      ‖regularisedForceKernel 2 χ a f s x z‖ ^ 2 ∂(vlasovMeasure f s) ≤
        C0 * a ^ (-1 : ℝ) := by
    intro z
    exact (hcol a ha ha1 s hs0 z).trans
      (mul_le_mul_of_nonneg_right (le_max_right Crow Ccol)
        (Real.rpow_nonneg ha.le _))
  have hmain := forceRepeatedPairSum_sub_mean_sq_le hN (μ := vlasovMeasure f s)
    (beG Qf) (fun x y : Phase => regularisedForceKernel 2 χ a f s x y)
    hgm hLm hMg0 hLb0 (mul_nonneg hC00 (Real.rpow_nonneg ha.le _))
    (mul_nonneg hC00 (Real.rpow_nonneg ha.le _)) hRg0
    hQg_bd hLb hg_int hg_le hrow_a hcol_a
  refine hmain.trans ?_
  have h4 : (a ^ (-2 : ℝ)) ^ 2 = a ^ (-4 : ℝ) := by
    rw [sq, ← Real.rpow_add ha]
    norm_num
  have hML2 : (2 * a ^ (-2 : ℝ)) ^ 2 = 4 * a ^ (-4 : ℝ) := by
    rw [mul_pow, h4]
    norm_num
  have hX0 : 0 ≤ (N : ℝ)⁻¹ ^ 2 * a ^ (-4 : ℝ) * Rg := by positivity
  have hY0 : 0 ≤ (N : ℝ)⁻¹ * a ^ (-1 : ℝ) * Rg := by
    have h1 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
    have h2 : 0 ≤ a ^ (-1 : ℝ) := Real.rpow_nonneg ha.le _
    positivity
  calc 4 * ((N : ℝ)⁻¹ ^ 2 * (80 * (2 * a ^ (-2 : ℝ)) ^ 2 * Rg) +
        (N : ℝ)⁻¹ * (4 * (C0 * a ^ (-1 : ℝ)) * Rg) +
        (N : ℝ)⁻¹ * (4 * (C0 * a ^ (-1 : ℝ)) * Rg))
      = 1280 * ((N : ℝ)⁻¹ ^ 2 * a ^ (-4 : ℝ) * Rg) +
          32 * C0 * ((N : ℝ)⁻¹ * a ^ (-1 : ℝ) * Rg) := by
        rw [hML2]
        ring
    _ ≤ (1280 + 32 * C0) *
          ((N : ℝ)⁻¹ ^ 2 * a ^ (-4 : ℝ) + (N : ℝ)⁻¹ * a ^ (-1 : ℝ)) * Rg := by
        nlinarith [hX0, hY0]

end RieszChaos.ProofsB.E4Inc

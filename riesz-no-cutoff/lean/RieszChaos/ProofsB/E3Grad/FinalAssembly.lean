module

public import RieszChaos.ProofsB.E3.Defs
public import RieszChaos.ProofsB.E3Grad.PkernelBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-! ### Conditional assembly of the final `eq_softgrad_grad` target

The only analytic input is the canonical difference gradient estimate of
m1, written out verbatim as an explicit hypothesis `hgrad`. No replacement
predicate is introduced. -/

/-- Conditional form of the final target `eq_softgrad_grad` (TeX 3146(ii)):
if the canonical difference kernel obeys the gradient estimate
`‖∇Q‖₂ ≤ C d⁻¹ min(√Δ, Δ d⁻¹ᐟ²)`, then the exact final statement holds for
`qKernel`. -/
theorem eq_softgrad_grad_of_gradL2_canonP_diff_le
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hgrad : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0)
            (fun z z' => m6CanonP hb hΦ N s t' z z' -
              m6CanonP hb hΦ N s t z z') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0) (qKernel hb hΦ N s t t') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by
  obtain ⟨C, hC0, hC⟩ := hgrad
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC] with N hN s hs t ht t' ht'
  have hfun : qKernel hb hΦ N s t t' =
      fun z z' => m6CanonP hb hΦ N s t' z z' - m6CanonP hb hΦ N s t z z' := rfl
  rw [hfun]
  exact hN s hs t ht t' ht'

/-- The same conditional statement with the hypothesis written for `qKernel`
(definitionally the canonical difference). -/
theorem eq_softgrad_grad_of_qKernel_le
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hgrad : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0) (qKernel hb hΦ N s t t') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0) (qKernel hb hΦ N s t t') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N)) :=
  hgrad

/-- The same conditional statement from a `∀ N, 2 ≤ N → …` estimate (the
shape produced by the `Pglob` chain). -/
theorem eq_softgrad_grad_of_gradL2_canonP_diff_forall_ge
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hgrad : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0)
            (fun z z' => m6CanonP hb hΦ N s t' z z' -
              m6CanonP hb hΦ N s t z z') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0) (qKernel hb hΦ N s t t') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by
  obtain ⟨C, hC0, hC⟩ := hgrad
  refine eq_softgrad_grad_of_gradL2_canonP_diff_le hb hΦ hTpos hT ⟨C, hC0, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  exact hC N hN

/-! ### The physical `Pkernel` form -/

/-- Conditional form of the final target `eq_softgrad_grad_Pkernel`
(TeX 3146(ii) in the operator-record `Pkernel` representation). The bridge
equality `qKernelD = qKernel` on the soft time box transfers the estimate. -/
theorem eq_softgrad_grad_Pkernel_of_gradL2_canonP_diff_le
    (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hgrad : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0)
            (fun z z' => m6CanonP D.base D.frame N s t' z z' -
              m6CanonP D.base D.frame N s t z z') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by
  obtain ⟨C, hC0, hC⟩ :=
    eq_softgrad_grad_of_gradL2_canonP_diff_le D.base D.frame hTpos hT hgrad
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC, Filter.eventually_ge_atTop 1] with N hN hN1
  intro s hs t ht t' ht'
  have hsS : s ∈ softTimeInterval T0 :=
    ⟨hs.1, le_trans (ht.1.trans ht'.1) (le_trans ht'.2 hT)⟩
  have htS : t ∈ softTimeInterval T0 :=
    ⟨le_trans hs.1 ht.1, le_trans (ht'.1.trans ht'.2) hT⟩
  have ht'S : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, le_trans ht'.2 hT⟩
  rw [gradL2_qKernelD_eq_qKernel D hN1 hsS htS ht'S]
  exact hN s hs t ht t' ht'

/-- Physical `Pkernel` form from an exact `qKernel` estimate. -/
theorem eq_softgrad_grad_Pkernel_of_qKernel_le
    (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hgrad : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0) (qKernel D.base D.frame N s t t') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N)) :=
  eq_softgrad_grad_Pkernel_of_gradL2_canonP_diff_le D hTpos hT hgrad

/-- Physical `Pkernel` form from a `∀ N, 2 ≤ N → …` estimate. -/
theorem eq_softgrad_grad_Pkernel_of_gradL2_canonP_diff_forall_ge
    (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hgrad : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0)
            (fun z z' => m6CanonP D.base D.frame N s t' z z' -
              m6CanonP D.base D.frame N s t z z') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by
  obtain ⟨C, hC0, hC⟩ := hgrad
  refine eq_softgrad_grad_Pkernel_of_gradL2_canonP_diff_le D hTpos hT ⟨C, hC0, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  exact hC N hN

/-- Physical `Pkernel` form of the conditional target with the hypothesis
written directly as the explicit difference of `D.ops.Pkernel`. -/
theorem eq_softgrad_grad_Pkernel_of_Pkernel_diff_le
    (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hgrad : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0)
            (fun z z' => D.ops.Pkernel N s t' z z' -
              D.ops.Pkernel N s t z z') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by
  obtain ⟨C, hC0, hC⟩ := hgrad
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC] with N hN s hs t ht t' ht'
  have hfun : qKernelD D N s t t' =
      fun z z' => D.ops.Pkernel N s t' z z' - D.ops.Pkernel N s t z z' := rfl
  rw [hfun]
  exact hN s hs t ht t' ht'

/-- Physical `Pkernel` form from a `∀ N, 2 ≤ N → …` estimate on the explicit
difference of `D.ops.Pkernel`. -/
theorem eq_softgrad_grad_Pkernel_of_Pkernel_diff_forall_ge
    (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hgrad : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0)
            (fun z z' => D.ops.Pkernel N s t' z z' -
              D.ops.Pkernel N s t z z') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by
  obtain ⟨C, hC0, hC⟩ := hgrad
  refine eq_softgrad_grad_Pkernel_of_Pkernel_diff_le D hTpos hT ⟨C, hC0, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  exact hC N hN

/-! ### Log-relaxed form of the final bound -/

/-- If the exact no-log gradient estimate holds, then so does the
`√(1 + log(1/d))`-relaxed form of the final `eq_softgrad_grad` bound. -/
theorem eq_softgrad_grad_log_of_gradL2_canonP_diff_le
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hgrad : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0)
            (fun z z' => m6CanonP hb hΦ N s t' z z' -
              m6CanonP hb hΦ N s t z z') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0) (qKernel hb hΦ N s t t') ≤
          C * Real.sqrt (1 + Real.log (1 / softCutoffScale σ N)) /
              softCutoffScale σ N *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by
  obtain ⟨C, hC0, hC⟩ :=
    eq_softgrad_grad_of_gradL2_canonP_diff_le hb hΦ hTpos hT hgrad
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC, Filter.eventually_ge_atTop 2] with N hN hN2
  intro s hs t ht t' ht'
  have hσ0 : 0 < σ := hb.hσ0
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  have hd1 : softCutoffScale σ N < 1 := softCutoffScale_lt_one hσ0 (by omega)
  have hlog0 : 0 ≤ Real.log (1 / softCutoffScale σ N) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hd0]
    linarith
  have hsq1 : (1 : ℝ) ≤ Real.sqrt (1 + Real.log (1 / softCutoffScale σ N)) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  have hmin0 : 0 ≤ min (Real.sqrt (t' - t))
      ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by
    refine le_min (Real.sqrt_nonneg _) ?_
    have hsub : 0 ≤ t' - t := sub_nonneg.mpr ht'.1
    positivity
  have h1 := hN s hs t ht t' ht'
  have hfac : (0 : ℝ) ≤ C * (1 / softCutoffScale σ N) := by positivity
  have hm : min (Real.sqrt (t' - t))
        ((t' - t) / Real.sqrt (softCutoffScale σ N)) ≤
      Real.sqrt (1 + Real.log (1 / softCutoffScale σ N)) *
        min (Real.sqrt (t' - t))
          ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by
    calc min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt (softCutoffScale σ N))
        = 1 * min (Real.sqrt (t' - t))
            ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by ring
      _ ≤ Real.sqrt (1 + Real.log (1 / softCutoffScale σ N)) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N)) :=
          mul_le_mul_of_nonneg_right hsq1 hmin0
  have hfac_le :
      C * (1 / softCutoffScale σ N) *
          min (Real.sqrt (t' - t))
            ((t' - t) / Real.sqrt (softCutoffScale σ N)) ≤
        C * Real.sqrt (1 + Real.log (1 / softCutoffScale σ N)) /
            softCutoffScale σ N *
          min (Real.sqrt (t' - t))
            ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by
    calc C * (1 / softCutoffScale σ N) *
          min (Real.sqrt (t' - t))
            ((t' - t) / Real.sqrt (softCutoffScale σ N))
        ≤ C * (1 / softCutoffScale σ N) *
            (Real.sqrt (1 + Real.log (1 / softCutoffScale σ N)) *
              min (Real.sqrt (t' - t))
                ((t' - t) / Real.sqrt (softCutoffScale σ N))) :=
          mul_le_mul_of_nonneg_left hm hfac
      _ = C * Real.sqrt (1 + Real.log (1 / softCutoffScale σ N)) /
            softCutoffScale σ N *
          min (Real.sqrt (t' - t))
            ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by ring
  exact h1.trans hfac_le

/-- Conditional `√(1 + log(1/d))`-relaxed form of `eq_softgrad_grad`, taking
the relaxed estimate as hypothesis. -/
theorem eq_softgrad_grad_log_of_gradL2_canonP_diff_log_le
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hgrad : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0)
            (fun z z' => m6CanonP hb hΦ N s t' z z' -
              m6CanonP hb hΦ N s t z z') ≤
          C * Real.sqrt (1 + Real.log (1 / softCutoffScale σ N)) /
              softCutoffScale σ N *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0) (qKernel hb hΦ N s t t') ≤
          C * Real.sqrt (1 + Real.log (1 / softCutoffScale σ N)) /
              softCutoffScale σ N *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by
  obtain ⟨C, hC0, hC⟩ := hgrad
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC] with N hN s hs t ht t' ht'
  have hfun : qKernel hb hΦ N s t t' =
      fun z z' => m6CanonP hb hΦ N s t' z z' - m6CanonP hb hΦ N s t z z' := rfl
  rw [hfun]
  exact hN s hs t ht t' ht'

/-- Physical `Pkernel` form of the `√(1 + log(1/d))`-relaxed statement. -/
theorem eq_softgrad_grad_Pkernel_log_of_gradL2_canonP_diff_log_le
    (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hgrad : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0)
            (fun z z' => m6CanonP D.base D.frame N s t' z z' -
              m6CanonP D.base D.frame N s t z z') ≤
          C * Real.sqrt (1 + Real.log (1 / softCutoffScale σ N)) /
              softCutoffScale σ N *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0) (qKernelD D N s t t') ≤
          C * Real.sqrt (1 + Real.log (1 / softCutoffScale σ N)) /
              softCutoffScale σ N *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by
  obtain ⟨C, hC0, hC⟩ :=
    eq_softgrad_grad_log_of_gradL2_canonP_diff_log_le D.base D.frame hTpos hT hgrad
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC, Filter.eventually_ge_atTop 1] with N hN hN1
  intro s hs t ht t' ht'
  have hsS : s ∈ softTimeInterval T0 :=
    ⟨hs.1, le_trans (ht.1.trans ht'.1) (le_trans ht'.2 hT)⟩
  have htS : t ∈ softTimeInterval T0 :=
    ⟨le_trans hs.1 ht.1, le_trans (ht'.1.trans ht'.2) hT⟩
  have ht'S : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, le_trans ht'.2 hT⟩
  rw [gradL2_qKernelD_eq_qKernel D hN1 hsS htS ht'S]
  exact hN s hs t ht t' ht'

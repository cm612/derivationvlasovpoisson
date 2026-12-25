module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Iterated derivatives of a parameter interval integral

If `F : X → ℝ → E` is `C^j` in `x` for every `r ∈ [0,u]`, the iterated
derivatives in `r` are continuous in `r` on `[0,u]`, and the `i`-th
`x`-derivative is bounded by an integrable function `B i r` for all
`i ≤ j`, then the `j`-th derivative of `x ↦ ∫_0^u F x r dr` at `x₀` is the
integral of the `j`-th `x`-derivatives, and is bounded by `∫_0^u B j r dr`.
The proof applies `hasFTaylorSeriesUpToOn_integral_of_le_bound` on the set
integral over `Ioc 0 u`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff

namespace RieszChaos

/-- The `j`-th derivative of a parameter interval integral is the integral of
the `j`-th derivatives. -/
theorem iteratedFDeriv_intervalIntegral_eq_integral
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → ℝ → E} {u : ℝ} (hu0 : 0 ≤ u)
    {x₀ : X} {j : ℕ}
    (hcont : ∀ r ∈ Set.Icc (0 : ℝ) u, ContDiff ℝ (j : WithTop ℕ∞) (fun x => F x r))
    (hmeas : ∀ i, i ≤ j → ∀ x : X,
      ContinuousOn (fun r : ℝ => iteratedFDeriv ℝ i (fun x' => F x' r) x)
        (Set.Icc (0 : ℝ) u))
    {B : ℕ → ℝ → ℝ}
    (hB : ∀ i, i ≤ j → ∀ r ∈ Set.Icc (0 : ℝ) u, ∀ x : X,
      ‖iteratedFDeriv ℝ i (fun x' => F x' r) x‖ ≤ B i r)
    (hBint : ∀ i, i ≤ j → IntegrableOn (B i) (Set.Ioc (0 : ℝ) u)) :
    iteratedFDeriv ℝ j (fun x => ∫ r in (0 : ℝ)..u, F x r) x₀ =
      ∫ r in Set.Ioc (0 : ℝ) u, iteratedFDeriv ℝ j (fun x' => F x' r) x₀ := by
  have hrew : (fun x : X => ∫ r in (0 : ℝ)..u, F x r) =
      (fun x : X => ∫ r in Set.Ioc (0 : ℝ) u, F x r) := by
    funext x
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
    rw [Set.uIoc_of_le hu0]
    simp [hu0]
  rw [hrew]
  let p : X → ℝ → FormalMultilinearSeries ℝ X E :=
    fun x r i => iteratedFDeriv ℝ i (fun x' => F x' r) x
  have hmem : ∀ r ∈ Set.Ioc (0 : ℝ) u, r ∈ Set.Icc (0 : ℝ) u := by
    intro r hr; exact ⟨le_of_lt hr.1, hr.2⟩
  have hF : HasFTaylorSeriesUpToOn (j : WithTop ℕ∞)
      (fun x : X => ∫ r in Set.Ioc (0 : ℝ) u, F x r)
      (fun x i => ∫ r in Set.Ioc (0 : ℝ) u, p x r i) Set.univ := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound
      (μ := volume.restrict (Set.Ioc (0 : ℝ) u)) (s := Set.univ)
      (bound := B) isOpen_univ ?_ ?_ ?_ ?_
    · intro x _ i hi
      have hij : i ≤ j := by exact_mod_cast hi
      have hcontOn : ContinuousOn (fun r : ℝ => p x r i) (Set.Ioc (0 : ℝ) u) :=
        (hmeas i hij x).mono (fun r hr => hmem r hr)
      exact hcontOn.aestronglyMeasurable measurableSet_Ioc
    · refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
      intro r hr x _ i hi
      have hij : i ≤ j := by exact_mod_cast hi
      exact hB i hij r (hmem r hr) x
    · intro i hi
      have hij : i ≤ j := by exact_mod_cast hi
      simpa [IntegrableOn] using hBint i hij
    · refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
      intro r hr
      have hcd := hcont r (hmem r hr)
      have hfts := (hcd.ftaylorSeries).hasFTaylorSeriesUpToOn Set.univ
      unfold ftaylorSeries at hfts
      simpa [p] using hfts
  have hcoef := hF.eq_iteratedFDerivWithin_of_uniqueDiffOn
    (le_rfl : (j : WithTop ℕ∞) ≤ (j : WithTop ℕ∞)) uniqueDiffOn_univ (mem_univ x₀)
  calc iteratedFDeriv ℝ j
        (fun x : X => ∫ r in Set.Ioc (0 : ℝ) u, F x r) x₀
      = iteratedFDerivWithin ℝ j
          (fun x : X => ∫ r in Set.Ioc (0 : ℝ) u, F x r) Set.univ x₀ := by
        rw [iteratedFDerivWithin_univ]
    _ = (fun x i => ∫ r in Set.Ioc (0 : ℝ) u, p x r i) x₀ j := hcoef.symm
    _ = ∫ r in Set.Ioc (0 : ℝ) u, iteratedFDeriv ℝ j (fun x' => F x' r) x₀ := rfl

/-- Iterated derivative bound for a parameter interval integral. -/
theorem norm_iteratedFDeriv_intervalIntegral_le
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → ℝ → E} {u : ℝ} (hu0 : 0 ≤ u)
    {x₀ : X} {j : ℕ}
    (hcont : ∀ r ∈ Set.Icc (0 : ℝ) u, ContDiff ℝ (j : WithTop ℕ∞) (fun x => F x r))
    (hmeas : ∀ i, i ≤ j → ∀ x : X,
      ContinuousOn (fun r : ℝ => iteratedFDeriv ℝ i (fun x' => F x' r) x)
        (Set.Icc (0 : ℝ) u))
    {B : ℕ → ℝ → ℝ}
    (hB : ∀ i, i ≤ j → ∀ r ∈ Set.Icc (0 : ℝ) u, ∀ x : X,
      ‖iteratedFDeriv ℝ i (fun x' => F x' r) x‖ ≤ B i r)
    (hBint : ∀ i, i ≤ j → IntegrableOn (B i) (Set.Ioc (0 : ℝ) u)) :
    ‖iteratedFDeriv ℝ j (fun x => ∫ r in (0 : ℝ)..u, F x r) x₀‖ ≤
      ∫ r in Set.Ioc (0 : ℝ) u, B j r := by
  rw [iteratedFDeriv_intervalIntegral_eq_integral hu0 hcont hmeas hB hBint]
  refine norm_integral_le_of_norm_le (hBint j le_rfl) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
  intro r hr
  refine hB j le_rfl r ⟨le_of_lt hr.1, hr.2⟩ x₀

end RieszChaos

namespace RieszChaos

/-- Smoothness of a parameter interval integral from the same uniform
derivative bounds. -/
theorem contDiff_intervalIntegral
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : X → ℝ → E} {u : ℝ} (hu0 : 0 ≤ u)
    {j : ℕ}
    (hcont : ∀ r ∈ Set.Icc (0 : ℝ) u, ContDiff ℝ (j : WithTop ℕ∞) (fun x => F x r))
    (hmeas : ∀ i, i ≤ j → ∀ x : X,
      ContinuousOn (fun r : ℝ => iteratedFDeriv ℝ i (fun x' => F x' r) x)
        (Set.Icc (0 : ℝ) u))
    {B : ℕ → ℝ → ℝ}
    (hB : ∀ i, i ≤ j → ∀ r ∈ Set.Icc (0 : ℝ) u, ∀ x : X,
      ‖iteratedFDeriv ℝ i (fun x' => F x' r) x‖ ≤ B i r)
    (hBint : ∀ i, i ≤ j → IntegrableOn (B i) (Set.Ioc (0 : ℝ) u)) :
    ContDiff ℝ (j : WithTop ℕ∞) (fun x => ∫ r in (0 : ℝ)..u, F x r) := by
  have hrew : (fun x : X => ∫ r in (0 : ℝ)..u, F x r) =
      (fun x : X => ∫ r in Set.Ioc (0 : ℝ) u, F x r) := by
    funext x
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
    rw [Set.uIoc_of_le hu0]
    simp [hu0]
  rw [hrew]
  let p : X → ℝ → FormalMultilinearSeries ℝ X E :=
    fun x r i => iteratedFDeriv ℝ i (fun x' => F x' r) x
  have hmem : ∀ r ∈ Set.Ioc (0 : ℝ) u, r ∈ Set.Icc (0 : ℝ) u := by
    intro r hr; exact ⟨le_of_lt hr.1, hr.2⟩
  have hF : HasFTaylorSeriesUpToOn (j : WithTop ℕ∞)
      (fun x : X => ∫ r in Set.Ioc (0 : ℝ) u, F x r)
      (fun x i => ∫ r in Set.Ioc (0 : ℝ) u, p x r i) Set.univ := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound
      (μ := volume.restrict (Set.Ioc (0 : ℝ) u)) (s := Set.univ)
      (bound := B) isOpen_univ ?_ ?_ ?_ ?_
    · intro x _ i hi
      have hij : i ≤ j := by exact_mod_cast hi
      have hcontOn : ContinuousOn (fun r : ℝ => p x r i) (Set.Ioc (0 : ℝ) u) :=
        (hmeas i hij x).mono (fun r hr => hmem r hr)
      exact hcontOn.aestronglyMeasurable measurableSet_Ioc
    · refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
      intro r hr x _ i hi
      have hij : i ≤ j := by exact_mod_cast hi
      exact hB i hij r (hmem r hr) x
    · intro i hi
      have hij : i ≤ j := by exact_mod_cast hi
      simpa [IntegrableOn] using hBint i hij
    · refine ae_restrict_of_forall_mem measurableSet_Ioc ?_
      intro r hr
      have hcd := hcont r (hmem r hr)
      have hfts := (hcd.ftaylorSeries).hasFTaylorSeriesUpToOn Set.univ
      unfold ftaylorSeries at hfts
      simpa [p] using hfts
  have hcongr : HasFTaylorSeriesUpToOn (j : WithTop ℕ∞)
      (fun x : X => ∫ r in Set.Ioc (0 : ℝ) u, F x r)
      (ftaylorSeries ℝ (fun x : X => ∫ r in Set.Ioc (0 : ℝ) u, F x r)) Set.univ := by
    refine hF.congr_series ?_
    intro m hm x hx
    have hcoef := hF.eq_iteratedFDerivWithin_of_uniqueDiffOn hm uniqueDiffOn_univ hx
    simpa [ftaylorSeries, iteratedFDerivWithin_univ] using hcoef
  have hglobal : HasFTaylorSeriesUpTo (j : WithTop ℕ∞)
      (fun x : X => ∫ r in Set.Ioc (0 : ℝ) u, F x r)
      (ftaylorSeries ℝ (fun x : X => ∫ r in Set.Ioc (0 : ℝ) u, F x r)) :=
    hasFTaylorSeriesUpToOn_univ_iff.mp hcongr
  exact contDiff_iff_ftaylorSeries.mpr hglobal

end RieszChaos

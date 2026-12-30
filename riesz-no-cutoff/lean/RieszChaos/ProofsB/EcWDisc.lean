module

public import RieszChaos.ProofsB.ECDiscardedQuadratic
public import RieszChaos.ProofsB.M3DiscardedFiniteness
public import RieszChaos.ProofsB.EcWReg

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- A product integral with a bounded left factor and a column-`L¹` right factor. -/
lemma ecw_abs_integral_mul_le {μ : Measure Phase} [IsFiniteMeasure μ] {g h : Phase → ℝ}
    {CP CQ : ℝ} (hCP0 : 0 ≤ CP) (hg : ∀ w, |g w| ≤ CP)
    (hh : Integrable (fun w => |h w|) μ) (hhC : ∫ w, |h w| ∂μ ≤ CQ) :
    |∫ w, g w * h w ∂μ| ≤ CP * CQ := by
  have h1 : ∀ w, ‖g w * h w‖ ≤ CP * |h w| := fun w => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hg w) (abs_nonneg _)
  have h2 := norm_integral_le_of_norm_le (hh.const_mul CP) (ae_of_all _ h1)
  rw [Real.norm_eq_abs, integral_const_mul] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left hhC hCP0)

/-- Unfolding of the discarded quadratic kernel as two Phase-integrals against `f_s dz`. -/
lemma ecw_discKernel_eq {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t : ℝ) (z z' : Phase) :
    exactCoulombBackwardDiscardedQuadraticKernel D N s t z z' =
      (∫ w, D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w) *
          exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z' ∂(vlasovMeasure f s)) +
      ∫ w, exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z *
          D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z') ∂(vlasovMeasure f s) := rfl

set_option maxHeartbeats 800000 in
/-- **Uniform bound of the discarded quadratic kernel** for fixed `N ≥ 1` and terminal time
`t`: `|K^disc_{s,t}(z,z')| ≤ C` for all `s` in the soft interval and all phase points. -/
lemma ecw_discKernel_bound {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    ∃ C : ℝ, ∀ s ∈ softTimeInterval T0, ∀ z z' : Phase,
      |exactCoulombBackwardDiscardedQuadraticKernel D N s t z z'| ≤ C := by
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  obtain ⟨Bψ, hBψ0, hψb⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_exists_spatialDensity_bound hf
  have hNpos : 0 < N := by omega
  refine ⟨2 * ((CP / softCutoffScale σ N) *
    (2 * (Bψ * (Cρ * tailBallR (exactTruncationScale N))))), ?_⟩
  intro s hs z z'
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := soft_isProbabilityMeasure hf hT0 D.frame hs
  have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ := fun x => hρb s hs x
  have hψs : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ := fun z => hψb s hs z
  have hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1 :=
    soft_spatialDensity_integral_eq_one hf hT0 D.frame hs
  have hcol := fun v : Phase => exactCoulomb_Qdisc_col_integrable_and_bound D hN hs hCρ0 hρs
    hBψ0 hψs hρint v
  have hC' : 0 ≤ CP / softCutoffScale σ N := div_nonneg hCP0 (softCutoffScale_pos hNpos).le
  have hPb : ∀ w w' : Phase,
      |D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s w')| ≤ CP / softCutoffScale σ N :=
    fun w w' => hCP N hN s hs t ht _ _
  have hA := ecw_abs_integral_mul_le (μ := vlasovMeasure f s)
    (g := fun w => D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w))
    (h := fun w => exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z') hC'
    (fun w => hPb z w) (hcol z').1.abs (hcol z').2
  have e : (∫ w, exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z *
      D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z') ∂(vlasovMeasure f s)) =
      ∫ w, D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z') *
        exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z ∂(vlasovMeasure f s) :=
    integral_congr_ae (ae_of_all _ fun w => mul_comm _ _)
  have hB := ecw_abs_integral_mul_le (μ := vlasovMeasure f s)
    (g := fun w => D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z'))
    (h := fun w => exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z) hC'
    (fun w => hPb w z') (hcol z).1.abs (hcol z).2
  rw [ecw_discKernel_eq]
  calc _ ≤ |∫ w, D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w) *
          exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z' ∂(vlasovMeasure f s)| +
        |∫ w, exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z *
          D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z') ∂(vlasovMeasure f s)| := abs_add_le _ _
    _ ≤ (CP / softCutoffScale σ N) * (2 * (Bψ * (Cρ * tailBallR (exactTruncationScale N)))) +
        (CP / softCutoffScale σ N) * (2 * (Bψ * (Cρ * tailBallR (exactTruncationScale N)))) :=
          add_le_add hA (by rw [e]; exact hB)
    _ = _ := by ring

end RieszChaos.ProofsB

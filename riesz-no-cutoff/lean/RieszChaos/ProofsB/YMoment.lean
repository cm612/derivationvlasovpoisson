module

public import RieszChaos.ProofsB.GaussianCLTInstantiation
public import RieszChaos.ProofsB.GaussianEmpiricalLaws
public import RieszChaos.ProofsB.GaussianEmpiricalMoments
public import RieszChaos.ProofsB.GaussianCLTMoments
public import RieszChaos.ProofsB.ProductMoment

/-!
# Second moment of the empirical `Y` vector

The deterministic `Y = X_{N,0}(U_τ^*φ)` vector has squared-norm integral
controlled by `gaussPLYPolyConst * m^18` under the initial product law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos.PathLossMixture

noncomputable section

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- Squared-norm integral of the `Y` vector under the initial product law. -/
lemma gaussPLVectorY_norm_sq_integral_le_succ
    (D : LinearisedPropagatorData 2 T f) (hT : 0 < T)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {Φ : ℝ → ℝ → Phase → Phase} (hback : GaussianBackwardTestAdjoint Φ D)
    {l : ℕ} {τ : ℝ} (hτ : τ ∈ profileTimeInterval T)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)))
    {C3 C6 m : ℝ} (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6) (hm1 : 1 ≤ m)
    (hCb : ∀ a : Fin l, IsCbBound 3 (φ a) (C3 * m ^ 6))
    (hl : (l : ℝ) ≤ C6 * m ^ 6)
    (n : ℕ) :
    Integrable (fun Z0 : Config (n + 1) =>
        ‖WithLp.toLp 2 (gaussPLVectorY D τ φ hφ Z0)‖ ^ 2)
        (initialProductLaw (f 0) (n + 1)) ∧
      (∫ Z0 : Config (n + 1),
        ‖WithLp.toLp 2 (gaussPLVectorY D τ φ hφ Z0)‖ ^ 2
        ∂(initialProductLaw (f 0) (n + 1))) ≤
      gaussPLYPolyConst (Classical.choose hback) C3 C6 * m ^ 18 := by
  classical
  let μY : Measure (Euc l) := gaussPLYLaw D (τ := τ) φ hφ
  have hμYprob : IsProbabilityMeasure μY := by
    dsimp [μY, gaussPLYLaw]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_yVec D (τ := τ) φ hφ).aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure μY := hμYprob
  have hY := gaussPLYLaw_poly_moments_of_backwardAdjoint D hback φ hφ
    hC3 hC6 hm1 hCb hl hτ
  rcases hY with ⟨h2int, _, _, h2le, _, _⟩
  have hmean : ∫ z : Euc l, z ∂μY = 0 := by
    simpa [μY] using gaussPLYLaw_mean_zero D hT hτ φ hφ
  let s : ℝ := (Real.sqrt (((n + 1 : ℕ) : ℝ)))⁻¹
  have hs : s ^ 2 * ((n + 1 : ℕ) : ℝ) = 1 := by
    dsimp [s]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
    field_simp [show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity]
  have hsec := second_moment_sumNorm_v3 (μ := μY) h2int hmean s hs
  let Yvec : Config (n + 1) → Euc l :=
    fun Z0 => WithLp.toLp 2 (gaussPLVectorY D τ φ hφ Z0)
  have hYmeas : Measurable Yvec := by
    dsimp [Yvec]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin l => ℝ)).measurable.comp
      (measurable_gaussPLVectorY_gauss D (τ := τ) n φ hφ)
  have hsun_meas : Measurable (sumNorm_v3 (l := l) n s) := measurable_sumNorm s
  have hlaw := gaussPLVectorY_law_succ (D := D) (τ := τ) n φ hφ
  -- turn the law identity into an integral identity
  have hmap_eq : Measure.map Yvec (initialProductLaw (f 0) (n + 1)) =
      Measure.map (sumNorm_v3 (l := l) n s)
        (Measure.pi (fun _ : Fin (n + 1) => μY)) := by
    simpa [Yvec, s, μY, gaussPLYLaw] using hlaw
  have hcont_norm2 : AEStronglyMeasurable (fun z : Euc l => ‖z‖ ^ 2)
      (Measure.map Yvec (initialProductLaw (f 0) (n + 1))) :=
    (continuous_norm.pow 2).aestronglyMeasurable
  have hcont_norm2' : AEStronglyMeasurable (fun z : Euc l => ‖z‖ ^ 2)
      (Measure.map (sumNorm_v3 (l := l) n s)
        (Measure.pi (fun _ : Fin (n + 1) => μY))) :=
    (continuous_norm.pow 2).aestronglyMeasurable
  have hIntMapSum : Integrable (fun z : Euc l => ‖z‖ ^ 2)
      (Measure.map (sumNorm_v3 (l := l) n s)
        (Measure.pi (fun _ : Fin (n + 1) => μY))) :=
    (integrable_map_measure hcont_norm2' hsun_meas.aemeasurable).mpr hsec.1
  have hIntY : Integrable (fun Z0 : Config (n + 1) =>
      ‖WithLp.toLp 2 (gaussPLVectorY D τ φ hφ Z0)‖ ^ 2)
      (initialProductLaw (f 0) (n + 1)) := by
    have hmap := hIntMapSum
    rw [← hmap_eq] at hmap
    exact (integrable_map_measure hcont_norm2 hYmeas.aemeasurable).mp hmap
  refine ⟨hIntY, ?_⟩
  calc
    (∫ Z0 : Config (n + 1),
        ‖WithLp.toLp 2 (gaussPLVectorY D τ φ hφ Z0)‖ ^ 2
        ∂(initialProductLaw (f 0) (n + 1)))
        = ∫ y : Euc l, ‖y‖ ^ 2
            ∂(Measure.map Yvec (initialProductLaw (f 0) (n + 1))) := by
            rw [integral_map hYmeas.aemeasurable hcont_norm2]
    _ = ∫ y : Euc l, ‖y‖ ^ 2
            ∂(Measure.map (sumNorm_v3 (l := l) n s)
              (Measure.pi (fun _ : Fin (n + 1) => μY))) := by rw [hmap_eq]
    _ = ∫ x : Fin (n + 1) → Euc l, ‖sumNorm_v3 n s x‖ ^ 2
            ∂(Measure.pi (fun _ : Fin (n + 1) => μY)) := by
            rw [integral_map hsun_meas.aemeasurable hcont_norm2']
    _ = ∫ z : Euc l, ‖z‖ ^ 2 ∂μY := hsec.2
    _ ≤ gaussPLYPolyConst (Classical.choose hback) C3 C6 * m ^ 18 := h2le

end

end RieszChaos.PathLossMixture

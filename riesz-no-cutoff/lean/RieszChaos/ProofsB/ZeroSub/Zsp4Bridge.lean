module

public import RieszChaos.ProofsB.KernelNorm
public import RieszChaos.ProofsB.Lead.KrnHS
public import RieszChaos.Proofs.KernelHS

/-! # zsp_4 bridge lemmas (B5 and the Hilbert-Schmidt bound from a kernel estimate) -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X]

/-- B5: the difference of two integral representations is the integral representation of
the difference, when the products with an `L²` function are integrable. -/
theorem zsp4_rep_sub {μ : Measure X} [SFinite μ] {K₁ K₂ : X → X → ℝ}
    {T₁ T₂ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (h₁ : RepresentsIntegralOperator K₁ T₁) (h₂ : RepresentsIntegralOperator K₂ T₂)
    (hint : ∀ f : Lp ℝ 2 μ, ∀ᵐ x ∂μ,
      Integrable (fun y => K₁ x y * (f : X → ℝ) y) μ ∧
        Integrable (fun y => K₂ x y * (f : X → ℝ) y) μ) :
    RepresentsIntegralOperator (fun x y => K₁ x y - K₂ x y) (T₁ - T₂) := by
  intro f
  filter_upwards [h₁ f, h₂ f, hint f, Lp.coeFn_sub (T₁ f) (T₂ f)] with x e1 e2 hi hs
  show ((T₁ f - T₂ f : Lp ℝ 2 μ) : X → ℝ) x = ∫ y, (K₁ x y - K₂ x y) * (f : X → ℝ) y ∂μ
  rw [hs, Pi.sub_apply, e1, e2, ← integral_sub hi.1 hi.2]
  congr 1
  funext y
  ring

/-- The Hilbert-Schmidt bridge: an integral representation with a kernel whose squared
modulus has a uniform lintegral bound `B²` has Hilbert-Schmidt norm at most `B`. -/
theorem zsp4_hs_of_bound {μ : Measure X} [SFinite μ] [MeasurableSpace.CountablyGenerated X]
    {K : X → X → ℝ} {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T)
    (hKm : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∫⁻ p, ‖K p.1 p.2‖ₑ ^ 2 ∂(μ.prod μ) ≤ ENNReal.ofReal (B ^ 2)) :
    ∃ h : IsHilbertSchmidt T, hsNorm T h ≤ B := by
  have hmem : MemLp (Function.uncurry K) 2 (μ.prod μ) := by
    refine (memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hKm).2 ?_
    have hlt : ∫⁻ p, ‖K p.1 p.2‖ₑ ^ 2 ∂(μ.prod μ) < ⊤ :=
      lt_of_le_of_lt hbd ENNReal.ofReal_lt_top
    simpa [ENNReal.toReal_ofNat, Function.uncurry] using hlt
  have hK : IsHilbertSchmidtKernel μ K := hmem
  have hHS := isHilbertSchmidt_of_representsIntegralOperator_proof hK hT
  refine ⟨hHS, ?_⟩
  have hle := hsNorm_le_kernelHSNorm_of_representsIntegralOperator hK hT hHS
  refine le_trans hle ?_
  unfold kernelHSNorm kernelHSNormSq
  have hnn : (0 : X × X → ℝ) ≤ᵐ[μ.prod μ] fun p => (K p.1 p.2) ^ 2 :=
    Eventually.of_forall fun p => by simp only [Pi.zero_apply]; exact sq_nonneg _
  have hm : AEStronglyMeasurable (fun p : X × X => (K p.1 p.2) ^ 2) (μ.prod μ) :=
    hKm.pow 2
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm]
  have e : ∀ p : X × X, ENNReal.ofReal ((K p.1 p.2) ^ 2) = ‖K p.1 p.2‖ₑ ^ 2 := fun p => by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp only [e]
  refine Real.sqrt_le_iff.2 ⟨hB, ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbd

end RieszChaos.ProofsB

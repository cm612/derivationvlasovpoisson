module

public import RieszChaos.ProofsB.S11.Fields.SoftRegular
public import RieszChaos.ProofsB.S3.GoodRowUniform
public import Mathlib.MeasureTheory.Integral.Marginal

/-!
# m2: fibre integration with an extra weight

A variant of `S11.Adapters.integrable_and_integral_le_of_fiber_bound`
working for a `BaseProfile` (not requiring `StrongProfile`) and allowing the
fibre bound to carry an extra independent nonnegative weight `h`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11.M2

open RieszChaos
open RieszChaos.ProofsB.S11

lemma isProbabilityMeasure_oneParticleMeasure_of_base
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {flow : IndependentVlasovFlow α T f} (hframe : IsVlasovFrame α T f flow.Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    IsProbabilityMeasure (oneParticleMeasure (f s)) := by
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  simpa [vlasovMeasure, oneParticleMeasure]
    using hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof

/-- Conditional-to-product-law estimate with an extra independent weight `h`:
if `F (update W i z) = κ W z * g W`, `g` and `h` are independent of mark
`i`, and the fibre integral of `κ W` is at most `B * h W`, then
`∫ F ≤ B * ∫ h * g`. -/
theorem fiber_bound_mul
    {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ} {i : Fin N}
    (hμ : IsProbabilityMeasure (oneParticleMeasure (f s)))
    {g F : Config N → ℝ} {κ : Config N → Phase → ℝ} {h : Config N → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B)
    (hg_meas : Measurable g)
    (hg_ind : ∀ (W : Config N) (z : Phase), g (Function.update W i z) = g W)
    (hg_nn : ∀ Z : Config N, 0 ≤ g Z)
    (hh_meas : Measurable h)
    (hh_ind : ∀ (W : Config N) (z : Phase), h (Function.update W i z) = h W)
    (hh_nn : ∀ Z : Config N, 0 ≤ h Z)
    (hhg_int : Integrable (fun Z : Config N => h Z * g Z) (productLaw f s N))
    (hF_meas : Measurable F)
    (hF_nn : ∀ Z : Config N, 0 ≤ F Z)
    (hF_eq : ∀ (W : Config N) (z : Phase),
      F (Function.update W i z) = κ W z * g W)
    (hκ_nn : ∀ (W : Config N) (z : Phase), 0 ≤ κ W z)
    (hκ_int : ∀ W : Config N, Integrable (κ W) (oneParticleMeasure (f s)))
    (hκ_bound : ∀ W : Config N,
      (∫ z : Phase, κ W z ∂(oneParticleMeasure (f s))) ≤ B * h W) :
    Integrable F (productLaw f s N) ∧
      (∫ Z : Config N, F Z ∂(productLaw f s N)) ≤
        B * ∫ Z : Config N, h Z * g Z ∂(productLaw f s N) := by
  classical
  let μ : Measure Phase := oneParticleMeasure (f s)
  let μN : Measure (Config N) := productLaw f s N
  haveI : IsProbabilityMeasure μ := hμ
  have hμN_eq : μN = Measure.pi (fun _ : Fin N => μ) := rfl
  let FF : Config N → ℝ≥0∞ := fun Z => ENNReal.ofReal (F Z)
  let GG : Config N → ℝ≥0∞ := fun Z =>
    ENNReal.ofReal B * ENNReal.ofReal (h Z * g Z)
  have hFF_meas : Measurable FF := hF_meas.ennreal_ofReal
  have hGG_meas : Measurable GG :=
    measurable_const.mul (hh_meas.mul hg_meas).ennreal_ofReal
  have hlm_le : (∫⋯∫⁻_{i}, FF ∂(fun _ : Fin N => μ)) ≤
      (∫⋯∫⁻_{i}, GG ∂(fun _ : Fin N => μ)) := by
    intro x
    rw [lmarginal_singleton, lmarginal_singleton]
    have hGG_eval : (∫⁻ z : Phase, GG (Function.update x i z) ∂μ) =
        ENNReal.ofReal B * ENNReal.ofReal (h x * g x) := by
      calc (∫⁻ z : Phase, GG (Function.update x i z) ∂μ)
          = ∫⁻ _z : Phase,
              (ENNReal.ofReal B * ENNReal.ofReal (h x * g x)) ∂μ := by
            apply lintegral_congr
            intro z
            dsimp only [GG]
            rw [hh_ind x z, hg_ind x z]
        _ = ENNReal.ofReal B * ENNReal.ofReal (h x * g x) := by
            rw [lintegral_const, measure_univ, mul_one]
    have hκ_le : (∫⁻ z : Phase, ENNReal.ofReal (κ x z) ∂μ) ≤
        ENNReal.ofReal (B * h x) := by
      change (∫⁻ z : Phase, ENNReal.ofReal (κ x z) ∂(oneParticleMeasure (f s))) ≤
        ENNReal.ofReal (B * h x)
      rw [← ofReal_integral_eq_lintegral_ofReal (hκ_int x)
        (Eventually.of_forall (hκ_nn x))]
      exact ENNReal.ofReal_le_ofReal (hκ_bound x)
    calc (∫⁻ z : Phase, FF (Function.update x i z) ∂μ)
        = ∫⁻ z : Phase, ENNReal.ofReal (κ x z * g x) ∂μ := by
          apply lintegral_congr
          intro z
          dsimp only [FF]
          rw [hF_eq x z]
      _ = ∫⁻ z : Phase, ENNReal.ofReal (g x) * ENNReal.ofReal (κ x z) ∂μ := by
          apply lintegral_congr
          intro z
          rw [mul_comm (κ x z) (g x), ENNReal.ofReal_mul (hg_nn x), mul_comm]
      _ = ENNReal.ofReal (g x) * ∫⁻ z : Phase, ENNReal.ofReal (κ x z) ∂μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (g x) * ENNReal.ofReal (B * h x) :=
          mul_le_mul' le_rfl hκ_le
      _ = ENNReal.ofReal B * ENNReal.ofReal (h x * g x) := by
          rw [← ENNReal.ofReal_mul (hg_nn x)]
          rw [show g x * (B * h x) = B * (h x * g x) by ring]
          rw [ENNReal.ofReal_mul hB0]
      _ = (∫⁻ z : Phase, GG (Function.update x i z) ∂μ) := hGG_eval.symm
  have hlin : (∫⁻ Z : Config N, FF Z ∂μN) ≤
      ∫⁻ Z : Config N, GG Z ∂μN := by
    rw [hμN_eq]
    exact lintegral_le_of_lmarginal_le (μ := fun _ : Fin N => μ)
      ({i} : Finset (Fin N)) hFF_meas hGG_meas hlm_le
  have hhg_nonneg_int : 0 ≤ ∫ Z : Config N, h Z * g Z ∂μN :=
    integral_nonneg fun Z => mul_nonneg (hh_nn Z) (hg_nn Z)
  have hGG_int : (∫⁻ Z : Config N, GG Z ∂μN) =
      ENNReal.ofReal B * ENNReal.ofReal (∫ Z : Config N, h Z * g Z ∂μN) := by
    dsimp only [GG]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [ofReal_integral_eq_lintegral_ofReal hhg_int
      (Eventually.of_forall fun Z => mul_nonneg (hh_nn Z) (hg_nn Z))]
  have hle_enn : (∫⁻ Z : Config N, ENNReal.ofReal (F Z) ∂μN) ≤
      ENNReal.ofReal B * ENNReal.ofReal (∫ Z : Config N, h Z * g Z ∂μN) := by
    simpa only [FF, GG, hGG_int] using hlin
  have hF_ae_nn : 0 ≤ᵐ[μN] F := Eventually.of_forall hF_nn
  have hF_fin : HasFiniteIntegral F μN := by
    rw [hasFiniteIntegral_iff_ofReal hF_ae_nn]
    exact lt_of_le_of_lt hle_enn (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hF_int : Integrable F μN := ⟨hF_meas.aestronglyMeasurable, hF_fin⟩
  refine ⟨hF_int, ?_⟩
  have hof : ENNReal.ofReal (∫ Z : Config N, F Z ∂μN) =
      ∫⁻ Z : Config N, ENNReal.ofReal (F Z) ∂μN :=
    ofReal_integral_eq_lintegral_ofReal hF_int hF_ae_nn
  have hreal : ENNReal.ofReal (∫ Z : Config N, F Z ∂μN) ≤
      ENNReal.ofReal (B * ∫ Z : Config N, h Z * g Z ∂μN) := by
    rw [hof]
    calc (∫⁻ Z : Config N, ENNReal.ofReal (F Z) ∂μN)
        ≤ ENNReal.ofReal B * ENNReal.ofReal (∫ Z : Config N, h Z * g Z ∂μN) := hle_enn
      _ = ENNReal.ofReal (B * ∫ Z : Config N, h Z * g Z ∂μN) := by
          rw [← ENNReal.ofReal_mul hB0]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB0 hhg_nonneg_int)).mp hreal

end RieszChaos.ProofsB.S11.M2

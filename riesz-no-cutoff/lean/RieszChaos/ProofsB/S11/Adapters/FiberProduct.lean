module

public import RieszChaos.ProofsB.S11.Adapters.Bridge

/-!
# From a conditional fibre bound to a product-law bound

This module turns a pointwise-in-the-environment bound on the fibre
`z ↦ κ W z` (with respect to `oneParticleMeasure (f s)`) into the
corresponding product-law bound for any measurable nonnegative function `g`
independent of the fibre mark `j`.  The proof is Tonelli/Fubini for
`Measure.pi` via `MeasureTheory.lmarginal`, together with the integrability
and nonnegativity of `g` and of the fibre kernel.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11.Adapters

open RieszChaos
open RieszChaos.ProofsB.S7
open RieszChaos.ProofsB.S11

/-- Under `StrongProfile`, the one-particle measure at a time `s ∈ [0,T]`
is a probability measure (mass conservation `pr_mass_one`). -/
lemma isProbabilityMeasure_oneParticleMeasure_of_strongProfile
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    IsProbabilityMeasure (oneParticleMeasure (f s)) := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hf.hT]⟩
  have hc2 : C2Profile α T f := hf.toBaseProfile.toC2
  have hmass : (∫ z : Phase, f s z) = 1 := RieszChaos.Proofs.pr_mass_one hc2 s hsprof
  have hint : Integrable (f s) (volume : Measure Phase) := hc2.classical.integrable s hsprof
  have hnn : ∀ z : Phase, 0 ≤ f s z := fun z => (hc2.positive s hsprof z).le
  exact isProbabilityMeasure_oneParticleMeasure hint hnn hmass

/-- Conditional-to-product-law estimate: if `F` equals `κ W z * g W` on every
fibre `Function.update W j z`, `κ W` is nonnegative integrable with integral
at most `B` on every fibre, and `g` is measurable, nonnegative, integrable and
independent of mark `j`, then `F` is integrable under `productLaw f s N` and
its integral is at most `B * ∫ g`. -/
theorem integrable_and_integral_le_of_fiber_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    {N : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {j : Fin N}
    {g F : Config N → ℝ} {κ : Config N → Phase → ℝ}
    {B : ℝ} (hB0 : 0 ≤ B)
    (hg_meas : Measurable g)
    (hg_ind : ∀ (W : Config N) (z : Phase), g (Function.update W j z) = g W)
    (hg_nn : ∀ Z : Config N, 0 ≤ g Z)
    (hg_int : Integrable g (productLaw f s N))
    (hF_meas : Measurable F)
    (hF_nn : ∀ Z : Config N, 0 ≤ F Z)
    (hF_eq : ∀ (W : Config N) (z : Phase),
      F (Function.update W j z) = κ W z * g W)
    (hκ_nn : ∀ (W : Config N) (z : Phase), 0 ≤ κ W z)
    (hκ_int : ∀ W : Config N, Integrable (κ W) (oneParticleMeasure (f s)))
    (hκ_bound : ∀ W : Config N,
      (∫ z : Phase, κ W z ∂(oneParticleMeasure (f s))) ≤ B) :
    Integrable F (productLaw f s N) ∧
      (∫ Z : Config N, F Z ∂(productLaw f s N)) ≤
        B * ∫ Z : Config N, g Z ∂(productLaw f s N) := by
  classical
  let μ : Measure Phase := oneParticleMeasure (f s)
  let μN : Measure (Config N) := productLaw f s N
  have hμprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_oneParticleMeasure_of_strongProfile hf hs
  have hμN_eq : μN = Measure.pi (fun _ : Fin N => μ) := rfl
  let FF : Config N → ℝ≥0∞ := fun Z => ENNReal.ofReal (F Z)
  let GG : Config N → ℝ≥0∞ := fun Z => ENNReal.ofReal B * ENNReal.ofReal (g Z)
  have hFF_meas : Measurable FF := hF_meas.ennreal_ofReal
  have hGG_meas : Measurable GG := measurable_const.mul hg_meas.ennreal_ofReal
  -- Pointwise comparison of the `{j}`-marginals.
  have hlm_le : (∫⋯∫⁻_{j}, FF ∂(fun _ : Fin N => μ)) ≤
      (∫⋯∫⁻_{j}, GG ∂(fun _ : Fin N => μ)) := by
    intro x
    rw [lmarginal_singleton, lmarginal_singleton]
    have hGG_eval : (∫⁻ z : Phase, GG (Function.update x j z) ∂μ) =
        ENNReal.ofReal B * ENNReal.ofReal (g x) := by
      calc (∫⁻ z : Phase, GG (Function.update x j z) ∂μ)
          = ∫⁻ _z : Phase,
              (ENNReal.ofReal B * ENNReal.ofReal (g x)) ∂μ := by
            apply lintegral_congr
            intro z
            dsimp only [GG]
            rw [hg_ind x z]
        _ = ENNReal.ofReal B * ENNReal.ofReal (g x) := by
            rw [lintegral_const, measure_univ, mul_one]
    calc (∫⁻ z : Phase, FF (Function.update x j z) ∂μ)
        = ∫⁻ z : Phase, ENNReal.ofReal (F (Function.update x j z)) ∂μ := rfl
      _ = ∫⁻ z : Phase, ENNReal.ofReal (κ x z * g x) ∂μ := by
            apply lintegral_congr
            intro z
            rw [hF_eq x z]
      _ = ∫⁻ z : Phase,
            ENNReal.ofReal (g x) * ENNReal.ofReal (κ x z) ∂μ := by
            apply lintegral_congr
            intro z
            rw [mul_comm (κ x z) (g x), ENNReal.ofReal_mul (hg_nn x)]
      _ = ENNReal.ofReal (g x) *
            ∫⁻ z : Phase, ENNReal.ofReal (κ x z) ∂μ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (g x) *
            ENNReal.ofReal (∫ z : Phase, κ x z ∂μ) := by
            rw [ofReal_integral_eq_lintegral_ofReal (hκ_int x)
              (Eventually.of_forall (hκ_nn x))]
      _ ≤ ENNReal.ofReal (g x) * ENNReal.ofReal B := by
            gcongr
            exact hκ_bound x
      _ = ENNReal.ofReal B * ENNReal.ofReal (g x) := by rw [mul_comm]
      _ = (∫⁻ z : Phase, GG (Function.update x j z) ∂μ) := hGG_eval.symm
  have hlin : (∫⁻ Z : Config N, FF Z ∂μN) ≤
      ∫⁻ Z : Config N, GG Z ∂μN := by
    rw [hμN_eq]
    exact lintegral_le_of_lmarginal_le (μ := fun _ : Fin N => μ)
      ({j} : Finset (Fin N)) hFF_meas hGG_meas hlm_le
  have hGG_int : (∫⁻ Z : Config N, GG Z ∂μN) =
      ENNReal.ofReal B * ENNReal.ofReal (∫ Z : Config N, g Z ∂μN) := by
    dsimp only [GG]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nn)]
  have hle_enn : (∫⁻ Z : Config N, ENNReal.ofReal (F Z) ∂μN) ≤
      ENNReal.ofReal B * ENNReal.ofReal (∫ Z : Config N, g Z ∂μN) := by
    simpa only [FF, GG, hGG_int] using hlin
  have hF_ae_nn : 0 ≤ᵐ[μN] F := Eventually.of_forall hF_nn
  have hF_fin : HasFiniteIntegral F μN := by
    rw [hasFiniteIntegral_iff_ofReal hF_ae_nn]
    exact lt_of_le_of_lt hle_enn (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hF_int : Integrable F μN := ⟨hF_meas.aestronglyMeasurable, hF_fin⟩
  refine ⟨hF_int, ?_⟩
  have hg_nonneg_int : 0 ≤ ∫ Z : Config N, g Z ∂μN :=
    integral_nonneg hg_nn
  have hof : ENNReal.ofReal (∫ Z : Config N, F Z ∂μN) =
      ∫⁻ Z : Config N, ENNReal.ofReal (F Z) ∂μN :=
    ofReal_integral_eq_lintegral_ofReal hF_int hF_ae_nn
  have hreal : ENNReal.ofReal (∫ Z : Config N, F Z ∂μN) ≤
      ENNReal.ofReal (B * ∫ Z : Config N, g Z ∂μN) := by
    rw [hof]
    calc (∫⁻ Z : Config N, ENNReal.ofReal (F Z) ∂μN)
        ≤ ENNReal.ofReal B * ENNReal.ofReal (∫ Z : Config N, g Z ∂μN) := hle_enn
      _ = ENNReal.ofReal (B * ∫ Z : Config N, g Z ∂μN) := by
            rw [← ENNReal.ofReal_mul hB0]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB0 hg_nonneg_int)).mp hreal

end RieszChaos.ProofsB.S11.Adapters

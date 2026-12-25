module

public import ChaosF.Final.Proofs.FbtA
public import ChaosF.Final.Proofs.ThbC

/-! # Thermal main bound, part B: velocity moments under the initial product law (`fbt_` prefix).

With `S(Z) = ∑_i |v_i|` we show `∫ (1 + S)² dP_N ≤ (2 + 2 M₂) N²` for `P_N = productLaw f 0 N`, where `M₂` is the second
moment of one mark, bounded uniformly by the exponential moment of `thc_expmom_bound`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos
open ChaosF ChaosF.BarrierProofs

/-- The total speed of a configuration. -/
noncomputable def fbtS {N : ℕ} (Z : Config N) : ℝ := ∑ i, ‖(Z i).2‖

lemma fbtS_nonneg {N : ℕ} (Z : Config N) : 0 ≤ fbtS Z :=
  Finset.sum_nonneg fun i _ => norm_nonneg _

lemma fbtS_measurable (N : ℕ) : Measurable (fbtS (N := N)) := by
  unfold fbtS
  exact Finset.measurable_sum _ fun i _ => (measurable_norm.comp (measurable_snd.comp (measurable_pi_apply i)))

/-- `v² ≤ (8/c²) e^{(c/2)|v|}`. -/
lemma fbt_sq_le_exp {c : ℝ} (hc : 0 < c) (v : Pos) :
    ‖v‖ ^ 2 ≤ (8 / c ^ 2) * Real.exp ((c / 2) * ‖v‖) := by
  have hy0 : 0 ≤ (c / 2) * ‖v‖ := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hy0
  have hv : ‖v‖ ^ 2 = (4 / c ^ 2) * ((c / 2) * ‖v‖) ^ 2 := by
    field_simp
    ring
  rw [hv]
  have h4 : 0 ≤ 4 / c ^ 2 := by positivity
  have hsq : ((c / 2) * ‖v‖) ^ 2 ≤ 2 * Real.exp ((c / 2) * ‖v‖) := by nlinarith [sq_nonneg ((c / 2) * ‖v‖)]
  calc (4 / c ^ 2) * ((c / 2) * ‖v‖) ^ 2 ≤ (4 / c ^ 2) * (2 * Real.exp ((c / 2) * ‖v‖)) :=
        mul_le_mul_of_nonneg_left hsq h4
    _ = (8 / c ^ 2) * Real.exp ((c / 2) * ‖v‖) := by ring

/-- The second moment of one mark is integrable (exponential moment). -/
lemma fbt_sq_integrable {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (hc : 0 < c) :
    Integrable (fun z : Phase => ‖z.2‖ ^ 2) (markLaw f t) := by
  refine Integrable.mono' ((thc_expmom_int hf ht hc).const_mul (8 / c ^ 2)) ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · refine ae_of_all _ fun z => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact fbt_sq_le_exp hc z.2

/-- The second moment of one mark is bounded by `(8/c²) K₀`, uniformly in `t`, `f`. -/
lemma fbt_sq_moment_le {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (hc : 0 < c) :
    ∫ z, ‖z.2‖ ^ 2 ∂(markLaw f t) ≤ (8 / c ^ 2) * thc_K0 C c := by
  calc ∫ z, ‖z.2‖ ^ 2 ∂(markLaw f t)
      ≤ ∫ z, (8 / c ^ 2) * Real.exp ((c / 2) * ‖z.2‖) ∂(markLaw f t) :=
        integral_mono_of_nonneg (ae_of_all _ fun z => by positivity)
          ((thc_expmom_int hf ht hc).const_mul _) (ae_of_all _ fun z => fbt_sq_le_exp hc z.2)
    _ = (8 / c ^ 2) * ∫ z, Real.exp ((c / 2) * ‖z.2‖) ∂(markLaw f t) := integral_const_mul _ _
    _ ≤ (8 / c ^ 2) * thc_K0 C c := mul_le_mul_of_nonneg_left (thc_expmom_bound hf ht hc) (by positivity)

/-- Marginals of the product law: `∫ g(Z_i) dP = ∫ g d(markLaw)`, and integrability transfers. -/
lemma fbt_marg_map {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (i : Fin N) :
    (Measure.pi (fun _ : Fin N => μ)).map (fun Z : Config N => Z i) = μ := by
  have hmp := measurePreserving_eval (fun _ : Fin N => μ) i
  exact hmp.map_eq

lemma fbt_marg_integral {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (i : Fin N) (g : Phase → ℝ)
    (hg : AEStronglyMeasurable g μ) :
    ∫ Z : Config N, g (Z i) ∂(Measure.pi (fun _ : Fin N => μ)) = ∫ z, g z ∂μ := by
  have hm : Measurable (fun Z : Config N => Z i) := measurable_pi_apply i
  have h := integral_map (μ := Measure.pi (fun _ : Fin N => μ)) (φ := fun Z : Config N => Z i) (f := g)
    hm.aemeasurable (by rw [fbt_marg_map μ i]; exact hg)
  rw [fbt_marg_map μ i] at h
  exact h.symm

lemma fbt_marg_integrable {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (i : Fin N) (g : Phase → ℝ)
    (hg : Integrable g μ) :
    Integrable (fun Z : Config N => g (Z i)) (Measure.pi (fun _ : Fin N => μ)) := by
  have hm : Measurable (fun Z : Config N => Z i) := measurable_pi_apply i
  have hg' : Integrable g (Measure.map (fun Z : Config N => Z i) (Measure.pi (fun _ : Fin N => μ))) := by
    rw [fbt_marg_map μ i]; exact hg
  exact (integrable_map_measure hg'.aestronglyMeasurable hm.aemeasurable).1 hg'

/-- The product law of a thermal datum, one mark at time `0` is a probability measure. -/
lemma fbt_prod_eq {N : ℕ} (f : ℝ → Phase → ℝ) :
    productLaw f 0 N = Measure.pi (fun _ : Fin N => markLaw f 0) := rfl

/-- **Second moment of the speed**: `∫ (1 + S)² dP_N ≤ (2 + 2 M₂) N²` with `M₂ = (8/c²) K₀`. -/
theorem fbt_sq_speed_bound {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {N : ℕ}
    (hN : 1 ≤ N) (hc : 0 < c) :
    ∫ Z, (1 + fbtS Z) ^ 2 ∂(productLaw f 0 N) ≤ (2 + 2 * ((8 / c ^ 2) * thc_K0 C c)) * (N : ℝ) ^ 2 := by
  have ht0 : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.T_pos, hf.pad_pos]⟩
  haveI : IsProbabilityMeasure (markLaw f 0) := thb_markLaw_prob hf.toDensData ht0
  haveI : IsProbabilityMeasure (productLaw f 0 N) := by
    rw [fbt_prod_eq]; infer_instance
  set M2 := (8 / c ^ 2) * thc_K0 C c with hM2
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hM0 : 0 ≤ M2 := by
    have : 0 ≤ thc_K0 C c := by
      unfold thc_K0
      have := hf.C_pos
      positivity
    positivity
  -- the majorant
  set G : Config N → ℝ := fun Z => 2 + 2 * (N : ℝ) * ∑ i, ‖(Z i).2‖ ^ 2 with hG
  have hpt : ∀ Z : Config N, (1 + fbtS Z) ^ 2 ≤ G Z := by
    intro Z
    have hS := fbtS_nonneg Z
    have hCS : (fbtS Z) ^ 2 ≤ (N : ℝ) * ∑ i, ‖(Z i).2‖ ^ 2 := by
      unfold fbtS
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := fun i => ‖(Z i).2‖)
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    simp only [hG]
    nlinarith [sq_nonneg (fbtS Z - 1), mul_le_mul_of_nonneg_left hCS (by norm_num : (0 : ℝ) ≤ 2)]
  have hint : ∀ i : Fin N, Integrable (fun Z : Config N => ‖(Z i).2‖ ^ 2) (productLaw f 0 N) := by
    intro i
    rw [fbt_prod_eq]
    exact fbt_marg_integrable (markLaw f 0) i (fun z => ‖z.2‖ ^ 2) (fbt_sq_integrable hf ht0 hc)
  have hsumInt : Integrable (fun Z : Config N => ∑ i, ‖(Z i).2‖ ^ 2) (productLaw f 0 N) :=
    integrable_finsetSum _ fun i _ => hint i
  have hGint : Integrable G (productLaw f 0 N) := by
    rw [hG]
    exact (integrable_const _).add (hsumInt.const_mul (2 * (N : ℝ)))
  have hmarg : ∀ i : Fin N, ∫ Z, ‖(Z i).2‖ ^ 2 ∂(productLaw f 0 N) ≤ M2 := by
    intro i
    rw [fbt_prod_eq, fbt_marg_integral (markLaw f 0) i (fun z => ‖z.2‖ ^ 2)
      (fbt_sq_integrable hf ht0 hc).aestronglyMeasurable]
    exact fbt_sq_moment_le hf ht0 hc
  have hsum : ∑ i : Fin N, ∫ Z, ‖(Z i).2‖ ^ 2 ∂(productLaw f 0 N) ≤ (N : ℝ) * M2 := by
    have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => hmarg i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have hval : ∫ Z, G Z ∂(productLaw f 0 N) = 2 + 2 * (N : ℝ) * ∑ i, ∫ Z, ‖(Z i).2‖ ^ 2 ∂(productLaw f 0 N) := by
    rw [hG]
    simp only
    rw [integral_add (integrable_const _) (hsumInt.const_mul _), integral_const_mul,
      integral_finsetSum _ (fun i _ => hint i)]
    simp only [integral_const, probReal_univ, one_smul]
  have hGval : ∫ Z, G Z ∂(productLaw f 0 N) ≤ (2 + 2 * M2) * (N : ℝ) ^ 2 := by
    rw [hval]
    have h1 : 2 * (N : ℝ) * ∑ i, ∫ Z, ‖(Z i).2‖ ^ 2 ∂(productLaw f 0 N) ≤ 2 * (N : ℝ) * ((N : ℝ) * M2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have h2 : (2 : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by nlinarith
    have h3 : 0 ≤ M2 * (N : ℝ) ^ 2 := by positivity
    nlinarith
  calc ∫ Z, (1 + fbtS Z) ^ 2 ∂(productLaw f 0 N) ≤ ∫ Z, G Z ∂(productLaw f 0 N) :=
        integral_mono_of_nonneg (ae_of_all _ fun Z => by positivity) hGint (ae_of_all _ hpt)
    _ ≤ (2 + 2 * M2) * (N : ℝ) ^ 2 := hGval

/-- Integrability of `(1 + S)²` under the initial product law. -/
theorem fbt_sq_speed_integrable {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {N : ℕ}
    (hc : 0 < c) :
    Integrable (fun Z : Config N => (1 + fbtS Z) ^ 2) (productLaw f 0 N) := by
  have ht0 : (0 : ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.T_pos, hf.pad_pos]⟩
  haveI : IsProbabilityMeasure (markLaw f 0) := thb_markLaw_prob hf.toDensData ht0
  haveI : IsProbabilityMeasure (productLaw f 0 N) := by
    rw [fbt_prod_eq]; infer_instance
  have hint : ∀ i : Fin N, Integrable (fun Z : Config N => ‖(Z i).2‖ ^ 2) (productLaw f 0 N) := by
    intro i
    rw [fbt_prod_eq]
    exact fbt_marg_integrable (markLaw f 0) i (fun z => ‖z.2‖ ^ 2) (fbt_sq_integrable hf ht0 hc)
  have hsumInt : Integrable (fun Z : Config N => ∑ i, ‖(Z i).2‖ ^ 2) (productLaw f 0 N) :=
    integrable_finsetSum _ fun i _ => hint i
  have hGint : Integrable (fun Z : Config N => 2 + 2 * (N : ℝ) * ∑ i, ‖(Z i).2‖ ^ 2) (productLaw f 0 N) :=
    (integrable_const _).add (hsumInt.const_mul (2 * (N : ℝ)))
  have hpt : ∀ Z : Config N, (1 + fbtS Z) ^ 2 ≤ 2 + 2 * (N : ℝ) * ∑ i, ‖(Z i).2‖ ^ 2 := by
    intro Z
    have hS := fbtS_nonneg Z
    have hCS : (fbtS Z) ^ 2 ≤ (N : ℝ) * ∑ i, ‖(Z i).2‖ ^ 2 := by
      unfold fbtS
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := fun i => ‖(Z i).2‖)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact this
    have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith [sq_nonneg (fbtS Z - 1), mul_le_mul_of_nonneg_left hCS (by norm_num : (0 : ℝ) ≤ 2)]
  have hmeas : Measurable (fun Z : Config N => (1 + fbtS Z) ^ 2) :=
    (measurable_const.add (fbtS_measurable N)).pow_const 2
  refine Integrable.mono' hGint hmeas.aestronglyMeasurable (ae_of_all _ fun Z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact hpt Z

end ChaosF.Proofs

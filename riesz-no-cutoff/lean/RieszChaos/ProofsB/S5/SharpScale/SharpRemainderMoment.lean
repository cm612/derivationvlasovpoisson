module

public import RieszChaos.ProofsB.S5.Additive.AdditiveScaleLedger
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Moments of the sharp additive S5 remainders

This file proves the uniform one-particle and product-law moment bounds
needed for the sharp additive remainders
`C2 * signH row N * (1 + |v_k|)` and `C2 * (1 + signH row N * |v_k|)`.

The one-particle `L²` moment of `1 + |v|` is obtained from the arbitrary
order decay in `C2Profile.rapid_decay_two` (weight `10`, leaving
`<z>^{-8}`, integrable in phase dimension six).  The product-law `L²`
moment of `∑_k (1 + |v_k|)` follows from `sq_sum_le_card_mul_sum_sq`.
All constants are profile-only and uniform in `s` and `N`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB.S5Additive

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## One-particle second moment -/

private lemma exists_density_decay_weight10
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f) :
    ∃ CF : ℝ, 0 ≤ CF ∧ ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      f s z ≤ CF * japaneseBracket z ^ (-(10 : ℝ)) := by
  have hC2 : C2Profile α T f := hbase.toC2
  obtain ⟨CF, hCF0, hCF⟩ := hC2.rapid_decay_two 0 (by norm_num) 10
  refine ⟨CF, hCF0, fun s hs z => ?_⟩
  have hjb_pos : 0 < japaneseBracket z :=
    lt_of_lt_of_le (by positivity) (RieszChaos.Proofs.pr_jb_ge z)
  have hfpos : 0 < f s z := hbase.positive s hs z
  have hdec := hCF s hs z
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg hfpos.le] at hdec
  have hpow : 0 < japaneseBracket z ^ 10 := pow_pos hjb_pos 10
  have hneg : japaneseBracket z ^ (-(10 : ℝ)) = (japaneseBracket z ^ 10)⁻¹ :=
    RieszChaos.Proofs.pr_rpow_neg_nat hjb_pos 10
  calc f s z ≤ CF / japaneseBracket z ^ 10 := (le_div_iff₀ hpow).2 (by
    simpa [mul_comm] using hdec)
    _ = CF * (japaneseBracket z ^ 10)⁻¹ := by rw [div_eq_mul_inv]
    _ = CF * japaneseBracket z ^ (-(10 : ℝ)) := by rw [hneg]

private lemma oneParticle_velocity_sq_pointwise_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {CF : ℝ} (hCF0 : 0 ≤ CF)
    (hCF : ∀ z : Phase, f s z ≤ CF * japaneseBracket z ^ (-(10 : ℝ)))
    (z : Phase) :
    (1 + ‖velocity z‖) ^ 2 * f s z ≤
      4 * CF * japaneseBracket z ^ (-(8 : ℝ)) := by
  have hjb_pos : 0 < japaneseBracket z :=
    lt_of_lt_of_le (by positivity) (RieszChaos.Proofs.pr_jb_ge z)
  have hfpos : 0 < f s z := hbase.positive s hs z
  have hvel_le : 1 + ‖velocity z‖ ≤ 2 * japaneseBracket z := by
    have hvn : ‖velocity z‖ ≤ ‖z‖ := norm_snd_le z
    have hjb := RieszChaos.Proofs.pr_jb_ge z
    linarith
  have hvel_nn : 0 ≤ 1 + ‖velocity z‖ := by positivity
  have hsq_le : (1 + ‖velocity z‖) ^ 2 ≤ 4 * japaneseBracket z ^ 2 := by
    have h1 := pow_le_pow_left₀ hvel_nn hvel_le 2
    nlinarith [sq_nonneg (japaneseBracket z)]
  calc (1 + ‖velocity z‖) ^ 2 * f s z
      ≤ (4 * japaneseBracket z ^ 2) * (CF * japaneseBracket z ^ (-(10 : ℝ))) :=
        mul_le_mul hsq_le (hCF z) hfpos.le (by positivity)
    _ = 4 * CF * (japaneseBracket z ^ 2 * japaneseBracket z ^ (-(10 : ℝ))) := by ring
    _ = 4 * CF * japaneseBracket z ^ (-(8 : ℝ)) := by
        congr 1
        rw [← Real.rpow_natCast (japaneseBracket z) 2]
        rw [← Real.rpow_add hjb_pos]
        norm_num

private lemma oneParticle_velocity_sq_integrable_volume
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ∃ CF : ℝ, 0 ≤ CF ∧
      Integrable (fun z : Phase => (1 + ‖velocity z‖) ^ 2 * f s z)
        (volume : Measure Phase) ∧
      ∀ z : Phase, (1 + ‖velocity z‖) ^ 2 * f s z ≤
        4 * CF * japaneseBracket z ^ (-(8 : ℝ)) := by
  obtain ⟨CF, hCF0, hCF⟩ := exists_density_decay_weight10 hbase
  have hC2 : C2Profile α T f := hbase.toC2
  have hvel : Continuous (fun z : Phase => velocity z) := continuous_snd
  have hmeas : Measurable (fun z : Phase =>
      (1 + ‖velocity z‖) ^ 2 * f s z) :=
    ((continuous_const.add hvel.norm).pow 2).measurable.mul
      ((hC2.contDiff_two s hs).continuous.measurable)
  have hbound := oneParticle_velocity_sq_pointwise_le hbase hs hCF0 (hCF s hs)
  have hprod_nn : ∀ z : Phase, 0 ≤ (1 + ‖velocity z‖) ^ 2 * f s z :=
    fun z => mul_nonneg (sq_nonneg _) (hbase.positive s hs z).le
  have hdom : Integrable (fun z : Phase => 4 * CF * japaneseBracket z ^ (-(8 : ℝ)))
      (volume : Measure Phase) :=
    (RieszChaos.Proofs.pr_jb_rpow_integrable (r := 8) (by norm_num)).const_mul (4 * CF)
  have hint : Integrable (fun z : Phase =>
      (1 + ‖velocity z‖) ^ 2 * f s z) (volume : Measure Phase) := by
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hprod_nn z)]
    exact hbound z
  exact ⟨CF, hCF0, hint, hbound⟩

/-- Integrability of `(1 + |v|)^2` under a Vlasov slice of a `BaseProfile`. -/
lemma oneParticle_one_add_velocity_sq_integrable
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Integrable (fun z : Phase => (1 + ‖velocity z‖) ^ 2) (vlasovMeasure f s) := by
  have hC2 : C2Profile α T f := hbase.toC2
  rw [densityPackage_vlasov_integrable_iff hC2 hs]
  obtain ⟨CF, hCF0, hint, hbound⟩ := oneParticle_velocity_sq_integrable_volume hbase hs
  refine hint.congr ?_
  refine Filter.Eventually.of_forall fun z => ?_
  simp only [smul_eq_mul]
  ring

/-- Uniform one-particle `L²` moment bound for `1 + |v|`. -/
theorem exists_oneParticle_one_add_velocity_sq_integral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f) :
    ∃ M2 : ℝ, 0 ≤ M2 ∧ ∀ s ∈ profileTimeInterval T,
      (∫ z : Phase, (1 + ‖velocity z‖) ^ 2 ∂(vlasovMeasure f s)) ≤ M2 := by
  have hC2 : C2Profile α T f := hbase.toC2
  obtain ⟨CF, hCF0, hCF⟩ := exists_density_decay_weight10 hbase
  let J8 : ℝ := ∫ z : Phase, japaneseBracket z ^ (-(8 : ℝ))
  have hJ80 : 0 ≤ J8 := by
    refine integral_nonneg fun z => Real.rpow_nonneg
      (lt_of_lt_of_le (by positivity) (RieszChaos.Proofs.pr_jb_ge z)).le _
  refine ⟨4 * CF * J8, by positivity, fun s hs => ?_⟩
  have hInt : (∫ z : Phase, (1 + ‖velocity z‖) ^ 2 ∂(vlasovMeasure f s)) =
      ∫ z : Phase, (1 + ‖velocity z‖) ^ 2 * f s z := by
    rw [densityPackage_vlasov_integral hC2 hs (fun z : Phase => (1 + ‖velocity z‖) ^ 2)]
    apply integral_congr_ae
    filter_upwards with z
    simp only [smul_eq_mul]
    ring
  rw [hInt]
  have hvel : Continuous (fun z : Phase => velocity z) := continuous_snd
  have hmeas : Measurable (fun z : Phase =>
      (1 + ‖velocity z‖) ^ 2 * f s z) :=
    ((continuous_const.add hvel.norm).pow 2).measurable.mul
      ((hC2.contDiff_two s hs).continuous.measurable)
  have hbound := oneParticle_velocity_sq_pointwise_le hbase hs hCF0 (hCF s hs)
  have hprod_nn : ∀ z : Phase, 0 ≤ (1 + ‖velocity z‖) ^ 2 * f s z :=
    fun z => mul_nonneg (sq_nonneg _) (hbase.positive s hs z).le
  have hdom : Integrable (fun z : Phase => 4 * CF * japaneseBracket z ^ (-(8 : ℝ)))
      (volume : Measure Phase) :=
    (RieszChaos.Proofs.pr_jb_rpow_integrable (r := 8) (by norm_num)).const_mul (4 * CF)
  have hprod_int : Integrable (fun z : Phase =>
      (1 + ‖velocity z‖) ^ 2 * f s z) (volume : Measure Phase) := by
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hprod_nn z)]
    exact hbound z
  calc ∫ z : Phase, (1 + ‖velocity z‖) ^ 2 * f s z
      ≤ ∫ z : Phase, 4 * CF * japaneseBracket z ^ (-(8 : ℝ)) :=
        integral_mono hprod_int hdom hbound
    _ = 4 * CF * J8 := by rw [integral_const_mul]

/-! ## Product-law second moment and sharp first moments -/

/-- Measurability of `∑_p (1 + |v_p|)` on configurations. -/
lemma measurable_productLaw_sum_one_add_velocity
    {N : ℕ} :
    Measurable (fun Z : Config N => ∑ p : Fin N, (1 + ‖velocity (Z p)‖)) := by
  refine Finset.measurable_sum Finset.univ fun p _ => ?_
  exact measurable_const.add (continuous_snd.measurable.comp (measurable_pi_apply p)).norm

/-- Product-law `L²` integrability of `∑_p (1 + |v_p|)`. -/
lemma integrable_productLaw_sum_one_add_velocity_sq
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (N : ℕ) :
    Integrable (fun Z : Config N =>
      (∑ p : Fin N, (1 + ‖velocity (Z p)‖)) ^ 2) (productLaw f s N) := by
  have hμprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hs
  haveI := hμprob
  have hprodprob : IsProbabilityMeasure (productLaw f s N) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => vlasovMeasure f s))
    infer_instance
  haveI := hprodprob
  have hsq_int : ∀ p : Fin N,
      Integrable (fun Z : Config N => (1 + ‖velocity (Z p)‖) ^ 2) (productLaw f s N) := by
    intro p
    have h1 := oneParticle_one_add_velocity_sq_integrable hbase hs
    change Integrable (fun Z : Fin N → Phase =>
      (fun z : Phase => (1 + ‖velocity z‖) ^ 2) (Z p))
      (Measure.pi (fun _ : Fin N => vlasovMeasure f s))
    exact integrable_comp_eval (μ := fun _ : Fin N => vlasovMeasure f s)
      (f := fun z : Phase => (1 + ‖velocity z‖) ^ 2) h1
  have hsum_int : Integrable (fun Z : Config N =>
      ∑ p : Fin N, (1 + ‖velocity (Z p)‖) ^ 2) (productLaw f s N) :=
    integrable_finsetSum Finset.univ (fun p _ => hsq_int p)
  have hdom_int : Integrable (fun Z : Config N =>
      (N : ℝ) * ∑ p : Fin N, (1 + ‖velocity (Z p)‖) ^ 2) (productLaw f s N) :=
    hsum_int.const_mul (N : ℝ)
  have hmeas : Measurable (fun Z : Config N =>
      (∑ p : Fin N, (1 + ‖velocity (Z p)‖)) ^ 2) :=
    measurable_productLaw_sum_one_add_velocity.pow_const 2
  have hnn : ∀ Z : Config N, 0 ≤
      (∑ p : Fin N, (1 + ‖velocity (Z p)‖)) ^ 2 := fun Z => sq_nonneg _
  refine hdom_int.mono' hmeas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun Z => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hnn Z)]
  have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun p : Fin N => 1 + ‖velocity (Z p)‖)
  simpa [Finset.card_univ, Fintype.card_fin] using hsq

/-- Uniform product-law `L²` moment bound:
`∫ (∑_p (1+|v_p|))² dμ_N ≤ M2 N²`. -/
theorem exists_productLaw_sum_one_add_velocity_sq_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f) :
    ∃ M2 : ℝ, 0 ≤ M2 ∧ ∀ s ∈ profileTimeInterval T, ∀ N : ℕ,
      (∫ Z : Config N, (∑ p : Fin N, (1 + ‖velocity (Z p)‖)) ^ 2
        ∂(productLaw f s N)) ≤ M2 * (N : ℝ) ^ 2 := by
  obtain ⟨M2, hM20, hM2⟩ := exists_oneParticle_one_add_velocity_sq_integral_le hbase
  refine ⟨M2, hM20, fun s hs N => ?_⟩
  have hμprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hs
  haveI := hμprob
  have hprodprob : IsProbabilityMeasure (productLaw f s N) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => vlasovMeasure f s))
    infer_instance
  haveI := hprodprob
  have hsq_int : ∀ p : Fin N,
      Integrable (fun Z : Config N => (1 + ‖velocity (Z p)‖) ^ 2) (productLaw f s N) := by
    intro p
    have h1 := oneParticle_one_add_velocity_sq_integrable hbase hs
    change Integrable (fun Z : Fin N → Phase =>
      (fun z : Phase => (1 + ‖velocity z‖) ^ 2) (Z p))
      (Measure.pi (fun _ : Fin N => vlasovMeasure f s))
    exact integrable_comp_eval (μ := fun _ : Fin N => vlasovMeasure f s)
      (f := fun z : Phase => (1 + ‖velocity z‖) ^ 2) h1
  have hsum_int : Integrable (fun Z : Config N =>
      ∑ p : Fin N, (1 + ‖velocity (Z p)‖) ^ 2) (productLaw f s N) :=
    integrable_finsetSum Finset.univ (fun p _ => hsq_int p)
  have hS2_int : Integrable (fun Z : Config N =>
      (∑ p : Fin N, (1 + ‖velocity (Z p)‖)) ^ 2) (productLaw f s N) :=
    integrable_productLaw_sum_one_add_velocity_sq hbase hs N
  have hdom_int : Integrable (fun Z : Config N =>
      (N : ℝ) * ∑ p : Fin N, (1 + ‖velocity (Z p)‖) ^ 2) (productLaw f s N) :=
    hsum_int.const_mul (N : ℝ)
  have hpoint : ∀ Z : Config N,
      (∑ p : Fin N, (1 + ‖velocity (Z p)‖)) ^ 2 ≤
        (N : ℝ) * ∑ p : Fin N, (1 + ‖velocity (Z p)‖) ^ 2 := by
    intro Z
    have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun p : Fin N => 1 + ‖velocity (Z p)‖)
    simpa [Finset.card_univ, Fintype.card_fin] using hsq
  have hmono := integral_mono hS2_int hdom_int hpoint
  have hsum_int_eq : (∫ Z : Config N,
        ∑ p : Fin N, (1 + ‖velocity (Z p)‖) ^ 2 ∂(productLaw f s N)) =
      ∑ p : Fin N, ∫ Z : Config N,
        (1 + ‖velocity (Z p)‖) ^ 2 ∂(productLaw f s N) := by
    rw [MeasureTheory.integral_finsetSum _ (fun p _ => hsq_int p)]
  have hcomp : ∀ p : Fin N,
      (∫ Z : Config N, (1 + ‖velocity (Z p)‖) ^ 2 ∂(productLaw f s N)) =
        ∫ z : Phase, (1 + ‖velocity z‖) ^ 2 ∂(vlasovMeasure f s) := by
    intro p
    exact integral_comp_eval (μ := fun _ : Fin N => vlasovMeasure f s) (i := p)
      (f := fun z : Phase => (1 + ‖velocity z‖) ^ 2)
      (oneParticle_one_add_velocity_sq_integrable hbase hs).aestronglyMeasurable
  calc (∫ Z : Config N, (∑ p : Fin N, (1 + ‖velocity (Z p)‖)) ^ 2
        ∂(productLaw f s N))
      ≤ ∫ Z : Config N, (N : ℝ) * ∑ p : Fin N, (1 + ‖velocity (Z p)‖) ^ 2
          ∂(productLaw f s N) := hmono
    _ = (N : ℝ) * ∫ Z : Config N,
          ∑ p : Fin N, (1 + ‖velocity (Z p)‖) ^ 2 ∂(productLaw f s N) := by
        rw [integral_const_mul]
    _ = (N : ℝ) * ∑ p : Fin N, ∫ Z : Config N,
          (1 + ‖velocity (Z p)‖) ^ 2 ∂(productLaw f s N) := by rw [hsum_int_eq]
    _ = (N : ℝ) * ∑ p : Fin N, ∫ z : Phase,
          (1 + ‖velocity z‖) ^ 2 ∂(vlasovMeasure f s) := by
        congr 1
        refine Finset.sum_congr rfl fun p _ => hcomp p
    _ ≤ (N : ℝ) * ∑ p : Fin N, M2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
        exact Finset.sum_le_sum fun p _ => hM2 s hs
    _ = M2 * (N : ℝ) ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Exact first moment of the general sharp remainder family
`∑_p (1 + signH * |v_p|)`: the velocity term carries `signH`, and the
bound is `(1 + signH * M) N`. -/
theorem productLaw_sum_one_add_signH_velocity_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    (row : ScalesRow) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T, ∀ N : ℕ,
      (∫ Z : Config N,
        ∑ p : Fin N, (1 + signH row N * ‖velocity (Z p)‖)
        ∂(productLaw f s N)) ≤
          (1 + signH row N * M) * (N : ℝ) := by
  obtain ⟨M, hM0, hM⟩ := exists_oneParticle_one_add_velocity_integral_le hbase
  refine ⟨M, hM0, fun s hs N => ?_⟩
  have hC2 : C2Profile α T f := hbase.toC2
  have hμprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hs
  haveI := hμprob
  have hprodprob : IsProbabilityMeasure (productLaw f s N) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N => vlasovMeasure f s))
    infer_instance
  haveI := hprodprob
  have hvel_cont : Continuous (fun z : Phase => ‖velocity z‖) := continuous_snd.norm
  have hvel_prod_int : Integrable (fun z : Phase => ‖velocity z‖ * f s z)
      (volume : Measure Phase) :=
    RieszChaos.Proofs.pr_int_coeff_value hC2 hs hvel_cont (K := 2) (by norm_num)
      (fun z => by
        have hvn : ‖velocity z‖ ≤ ‖z‖ := norm_snd_le z
        have hjb := RieszChaos.Proofs.pr_jb_ge z
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        calc ‖velocity z‖ ≤ ‖z‖ := hvn
          _ ≤ 2 * japaneseBracket z := by linarith)
  have hvel_vlasov_int : Integrable (fun z : Phase => ‖velocity z‖) (vlasovMeasure f s) := by
    rw [densityPackage_vlasov_integrable_iff hC2 hs]
    refine hvel_prod_int.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [smul_eq_mul]
    ring
  have hvel_prod_int' : ∀ p : Fin N,
      Integrable (fun Z : Config N => ‖velocity (Z p)‖) (productLaw f s N) := by
    intro p
    change Integrable (fun Z : Fin N → Phase => (fun z : Phase => ‖velocity z‖) (Z p))
      (Measure.pi (fun _ : Fin N => vlasovMeasure f s))
    exact integrable_comp_eval (μ := fun _ : Fin N => vlasovMeasure f s)
      (f := fun z : Phase => ‖velocity z‖) hvel_vlasov_int
  have hterm_int : ∀ p : Fin N,
      Integrable (fun Z : Config N => 1 + signH row N * ‖velocity (Z p)‖)
        (productLaw f s N) := by
    intro p
    exact (integrable_const (1 : ℝ)).add ((hvel_prod_int' p).const_mul (signH row N))
  have hsum_int : Integrable (fun Z : Config N =>
      ∑ p : Fin N, (1 + signH row N * ‖velocity (Z p)‖)) (productLaw f s N) :=
    integrable_finsetSum Finset.univ (fun p _ => hterm_int p)
  have hsum_eq : (∫ Z : Config N,
        ∑ p : Fin N, (1 + signH row N * ‖velocity (Z p)‖)
        ∂(productLaw f s N)) =
      ∑ p : Fin N, ∫ Z : Config N,
        (1 + signH row N * ‖velocity (Z p)‖) ∂(productLaw f s N) := by
    rw [MeasureTheory.integral_finsetSum _ (fun p _ => hterm_int p)]
  have hterm_eval : ∀ p : Fin N,
      (∫ Z : Config N, (1 + signH row N * ‖velocity (Z p)‖)
        ∂(productLaw f s N)) =
        1 + signH row N * ∫ z : Phase, ‖velocity z‖ ∂(vlasovMeasure f s) := by
    intro p
    have h1 : (∫ Z : Config N, (1 + signH row N * ‖velocity (Z p)‖)
        ∂(productLaw f s N)) =
        (∫ Z : Config N, (1 : ℝ) ∂(productLaw f s N)) +
          ∫ Z : Config N, signH row N * ‖velocity (Z p)‖ ∂(productLaw f s N) := by
      rw [← integral_add (integrable_const (1 : ℝ)) ((hvel_prod_int' p).const_mul _)]
    rw [h1]
    have hconst : (∫ Z : Config N, (1 : ℝ) ∂(productLaw f s N)) = 1 := by simp
    have hscale : (∫ Z : Config N, signH row N * ‖velocity (Z p)‖
        ∂(productLaw f s N)) =
        signH row N * ∫ Z : Config N, ‖velocity (Z p)‖ ∂(productLaw f s N) := by
      rw [integral_const_mul]
    have hcomp : (∫ Z : Config N, ‖velocity (Z p)‖ ∂(productLaw f s N)) =
        ∫ z : Phase, ‖velocity z‖ ∂(vlasovMeasure f s) :=
      integral_comp_eval (μ := fun _ : Fin N => vlasovMeasure f s) (i := p)
        (f := fun z : Phase => ‖velocity z‖) hvel_vlasov_int.aestronglyMeasurable
    rw [hconst, hscale, hcomp]
  have hMbound : (∫ z : Phase, ‖velocity z‖ ∂(vlasovMeasure f s)) ≤ M := by
    have h1plus_int : Integrable (fun z : Phase => 1 + ‖velocity z‖) (vlasovMeasure f s) :=
      (integrable_const (1 : ℝ)).add hvel_vlasov_int
    have hint_eq : (∫ z : Phase, (1 + ‖velocity z‖) ∂(vlasovMeasure f s)) =
        1 + ∫ z : Phase, ‖velocity z‖ ∂(vlasovMeasure f s) := by
      rw [integral_add (integrable_const (1 : ℝ)) hvel_vlasov_int]
      simp
    have hM' := hM s hs
    rw [hint_eq] at hM'
    linarith
  rw [hsum_eq]
  calc ∑ p : Fin N, ∫ Z : Config N,
        (1 + signH row N * ‖velocity (Z p)‖) ∂(productLaw f s N)
      = ∑ p : Fin N, (1 + signH row N * ∫ z : Phase, ‖velocity z‖
          ∂(vlasovMeasure f s)) := by
        refine Finset.sum_congr rfl fun p _ => hterm_eval p
    _ = (N : ℝ) * (1 + signH row N * ∫ z : Phase, ‖velocity z‖
          ∂(vlasovMeasure f s)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ (N : ℝ) * (1 + signH row N * M) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
        have hHnn : 0 ≤ signH row N := by
          unfold signH lengthScale
          exact Real.rpow_nonneg (Nat.cast_nonneg N) _
        have := mul_le_mul_of_nonneg_left hMbound hHnn
        linarith
    _ = (1 + signH row N * M) * (N : ℝ) := by ring

/-- Exact first moment of the `s > 0` sharp remainder family
`∑_p C2 * signH * (1 + |v_p|)`: the entire remainder carries `signH`. -/
theorem productLaw_timeSharp_remainder_integral_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    (row : ScalesRow) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T, ∀ N : ℕ, ∀ C2 : ℝ,
      0 ≤ C2 →
      (∫ Z : Config N,
        ∑ p : Fin N, C2 * signH row N * (1 + ‖velocity (Z p)‖)
        ∂(productLaw f s N)) ≤
          C2 * signH row N * M * (N : ℝ) := by
  obtain ⟨M, hM0, hM⟩ := exists_productLaw_sum_one_add_velocity_le hbase
  refine ⟨M, hM0, fun s hs N C2 hC2 => ?_⟩
  have hEq : (fun Z : Config N =>
        ∑ p : Fin N, C2 * signH row N * (1 + ‖velocity (Z p)‖)) =
      fun Z => (C2 * signH row N) * ∑ p : Fin N, (1 + ‖velocity (Z p)‖) := by
    funext Z
    rw [Finset.mul_sum]
  rw [hEq]
  have h1 : (∫ Z : Config N,
      (C2 * signH row N) * ∑ p : Fin N, (1 + ‖velocity (Z p)‖)
      ∂(productLaw f s N)) =
      (C2 * signH row N) * ∫ Z : Config N,
        ∑ p : Fin N, (1 + ‖velocity (Z p)‖) ∂(productLaw f s N) := by
    rw [integral_const_mul]
  have hHnn : 0 ≤ signH row N := by
    unfold signH lengthScale
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hfac_nn : 0 ≤ C2 * signH row N := mul_nonneg hC2 hHnn
  rw [h1]
  calc (C2 * signH row N) * ∫ Z : Config N,
        ∑ p : Fin N, (1 + ‖velocity (Z p)‖) ∂(productLaw f s N)
      ≤ (C2 * signH row N) * (M * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (hM s hs N) hfac_nn
    _ = C2 * signH row N * M * (N : ℝ) := by ring

end RieszChaos.ProofsB.S5Additive

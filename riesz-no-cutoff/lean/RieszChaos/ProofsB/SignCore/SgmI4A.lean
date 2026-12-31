module

public import RieszChaos.ProofsB.SignCore.SgmInputs
public import RieszChaos.ProofsB.Cut.PathInputs
public import RieszChaos.ProofsB.Cut.MixTail
public import RieszChaos.ProofsB.Cut.TrpMixture
public import RieszChaos.ProofsB.Cut.TrpSection

/-! # Bounded blocks, part A of `sgm_bad_of_good`

Generic estimates for `sgm_bad`: a block value is bounded by the uniform amplitude of
the raw symbol (the multiplier of a triple is at most one), a product of `r` blocks is
bounded by the `r`-th power, and the integral over any set of a bounded function is at
most the bound times the probability of the set. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- The good-event hypothesis of `SgmI4Skel`, copied under the same name. -/
def sgm_good_const (D : CutTrial) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ A : ℝ, 0 < A → ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
    (productLaw (D.F N) s N).real
      {Z : Config N | ¬ PredictionGoodRow c D.α D.T D.g D.χ D.row D.flow s N Z} ≤ (N : ℝ) ^ (-A)

lemma sgmi_switchS_le_one (row : ScalesRow) (N : ℕ) (z w : Phase) : switchS row N z w ≤ 1 := by
  unfold switchS
  split_ifs <;> norm_num

lemma sgmi_multiplier_le_one (row : ScalesRow) {N : ℕ} (b : SignBlock N)
    (hmul : ∀ z w, |b.multiplier z w| ≤ if b.isTriple then switchS row N z w else 1)
    (z w : Phase) : |b.multiplier z w| ≤ 1 := by
  refine (hmul z w).trans ?_
  split_ifs
  · exact sgmi_switchS_le_one _ _ _ _
  · exact le_rfl

lemma sgmi_block_bound (D : CutTrial) (n : ℕ) {N : ℕ} (b : SignBlock N) (s u : ℝ)
    (C : ℝ) (hC : ∀ (i j : Fin N) (Z : Config N), |cut_raw D n N s i j u Z| ≤ C)
    (hmul : ∀ z w, |b.multiplier z w| ≤ 1) (Z : Config N) :
    |cut_block_value D n b s u Z| ≤ C := by
  cases b with
  | pair i j hij => exact hC i j Z
  | triple i j k hij hik hjk Θ =>
      have h1 : |Θ (Z i) (Z k)| ≤ 1 := hmul (Z i) (Z k)
      simp only [cut_block_value, abs_mul]
      calc |Θ (Z i) (Z k)| * |cut_raw D n N s i j u Z|
          ≤ 1 * C := mul_le_mul h1 (hC i j Z) (abs_nonneg _) zero_le_one
        _ = C := one_mul C

lemma sgmi_prod_bound {r : ℕ} (f : Fin r → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ e, |f e| ≤ C) : |∏ e, f e| ≤ C ^ r := by
  rw [Finset.abs_prod]
  calc ∏ e, |f e| ≤ ∏ _e : Fin r, C := by
        gcongr with e
        exact h e
    _ = C ^ r := by simp

lemma sgmi_block_meas (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (b : SignBlock N)
    (hb : b.valid) (s u : ℝ) : Measurable (fun Z : Config N => cut_block_value D n b s u Z) := by
  have hraw : ∀ i j : Fin N, Measurable (fun Z : Config N => cut_raw D n N s i j u Z) := by
    intro i j
    let xu : Config N → Config N × ℝ := fun Z => (Z, u)
    have hxu : Measurable xu := measurable_id.prodMk measurable_const
    have hma := (cut_triple_symbol_continuous D N hN).measurable
    change Measurable ((fun p : Config N × ℝ => cut_raw D n N s i j p.2 p.1) ∘ xu)
    exact (cut_triple_raw_measurable D n N s hN hma i j).comp hxu
  cases b with
  | pair i j hij => exact hraw i j
  | triple i j k hij hik hjk Θ =>
      have hpair : Measurable (fun Z : Config N => (Z i, Z k)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply k)
      have hΘ : Measurable (fun Z : Config N => Θ (Z i) (Z k)) := hb.comp hpair
      exact hΘ.mul (hraw i j)

lemma sgmi_prod_meas (D : CutTrial) (n : ℕ) {N r : ℕ} (hN : 1 ≤ N)
    (blocks : Fin r → SignBlock N) (hvalid : ∀ e, (blocks e).valid) (s : ℝ) (u : Fin r → ℝ) :
    Measurable (fun Z : Config N => ∏ e, cut_block_value D n (blocks e) s (u e) Z) :=
  Finset.measurable_prod _ fun e _ => sgmi_block_meas D n hN (blocks e) (hvalid e) s (u e)

/-- The integral of a function bounded by `B` over any set is at most `B` times the
probability of the set. -/
lemma sgmi_setIntegral_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (B : ℝ) (hX : ∀ x, |X x| ≤ B) (S : Set Ω) :
    ∫ x in S, |X x| ∂μ ≤ B * μ.real S := by
  have hnn : 0 ≤ ∫ x in S, |X x| ∂μ := integral_nonneg fun x => abs_nonneg _
  have h := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := S) (f := fun x => |X x|)
    (C := B) (measure_lt_top μ S) (fun x _ => by simpa [Real.norm_eq_abs] using hX x)
  rw [Real.norm_of_nonneg hnn] at h
  exact h

/-- Integrability of a function bounded on a probability space with measurable square. -/
lemma sgmi_integrable_of_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X) (B : ℝ) (hB : ∀ x, |X x| ≤ B) :
    Integrable X μ :=
  Integrable.of_bound hX.aestronglyMeasurable B (Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hB x)

/-- The set of bad marks is contained in the union of the failure of the one-row event
and the event that some mark is at least the square root of the bound. -/
lemma sgmi_bad_subset (D : CutTrial) {N : ℕ} (s δ₀ : ℝ) (hN : 2 ≤ (N : ℝ))
    (hgrow : 2 ≤ (N : ℝ) ^ (δ₀ / 2)) (hδ : 0 < δ₀) :
    (sgmGood D N s δ₀)ᶜ ⊆
      {Z : Config N | ¬ PredictionGoodRow (1 / 2) D.α D.T D.g D.χ D.row D.flow s N Z} ∪
        {Z : Config N | ∃ i : Fin N, (N : ℝ) ^ (δ₀ / 2) ≤ japaneseBracket (Z i)} := by
  intro Z hZ
  by_cases hg : PredictionGoodRow (1 / 2) D.α D.T D.g D.χ D.row D.flow s N Z
  · right
    show ∃ i : Fin N, (N : ℝ) ^ (δ₀ / 2) ≤ japaneseBracket (Z i)
    by_contra hr
    simp only [not_exists, not_le] at hr
    apply hZ
    have hsq : (N : ℝ) ^ δ₀ = (N : ℝ) ^ (δ₀ / 2) * (N : ℝ) ^ (δ₀ / 2) := by
      rw [← Real.rpow_add (by linarith)]
      congr 1
      ring
    have hx : (N : ℝ) ^ (δ₀ / 2) ≤ (N : ℝ) ^ δ₀ / 2 := by
      rw [hsq]
      nlinarith
    exact ⟨hg, fun i => (hr i).trans_le hx⟩
  · left
    exact hg

end RieszChaos.ProofsB

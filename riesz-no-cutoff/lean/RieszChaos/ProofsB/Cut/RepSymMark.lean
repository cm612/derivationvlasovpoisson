module

public import RieszChaos.Proofs.Mass
public import RieszChaos.Proofs.Centring
public import RieszChaos.ProofsB.S3.GoodMeasure

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter RieszChaos.Proofs
open scoped ENNReal

theorem cut_repeat_sym_decay_mul {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ k * ‖f t z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := h.schwartz.bound 0 (k + 8)
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hb1 : 1 ≤ japaneseBracket z := pr_jb_one_le z
  have hb : 0 < japaneseBracket z := lt_of_lt_of_le zero_lt_one hb1
  have hk := hC t ht z
  rw [norm_iteratedFDeriv_zero] at hk
  rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num, pr_rpow_neg_nat hb 8,
    ← div_eq_mul_inv, le_div_iff₀ (pow_pos hb 8)]
  calc
    japaneseBracket z ^ k * ‖f t z‖ * japaneseBracket z ^ 8
        = (japaneseBracket z ^ k * japaneseBracket z ^ 8) * ‖f t z‖ := by ring
    _ = japaneseBracket z ^ (k + 8) * ‖f t z‖ := by rw [← pow_add]
    _ ≤ C := hk


theorem cut_repeat_sym_mark_moment {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T,
      (∫ z : Phase, (japaneseBracket z) ^ k ∂(vlasovMeasure f t)) ≤ C := by
  obtain ⟨Cd, hCd0, hCd⟩ := cut_repeat_sym_decay_mul h k
  have hI8 : Integrable (fun z : Phase => japaneseBracket z ^ (-(8 : ℝ))) :=
    pr_jb_rpow_integrable (r := 8) (by norm_num)
  let J : ℝ := ∫ z : Phase, japaneseBracket z ^ (-(8 : ℝ))
  have hJ0 : 0 ≤ J := by
    refine integral_nonneg fun z => ?_
    exact Real.rpow_nonneg (lt_of_lt_of_le zero_lt_one (pr_jb_one_le z)).le _
  refine ⟨Cd * J, mul_nonneg hCd0 hJ0, fun t ht => ?_⟩
  have hcont : Continuous fun z : Phase => (japaneseBracket z) ^ k := by
    have hc : Continuous fun z : Phase => japaneseBracket z := by
      unfold japaneseBracket phaseNormSq; fun_prop
    exact hc.pow k
  have hfcont : Continuous (f t) := (h.schwartz.contDiff t ht).continuous
  have hbound_int : Integrable (fun z : Phase => Cd * japaneseBracket z ^ (-(8 : ℝ))) :=
    hI8.const_mul Cd
  have hfg_int : Integrable (fun z : Phase => f t z * (japaneseBracket z) ^ k) := by
    refine hbound_int.mono' ((hfcont.measurable.mul hcont.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    have hfnn : 0 ≤ f t z := (h.positive t ht z).le
    have hgnn : 0 ≤ (japaneseBracket z) ^ k := pow_nonneg (by
      have := pr_jb_one_le z; linarith) k
    rw [Real.norm_of_nonneg (mul_nonneg hfnn hgnn)]
    have hd := hCd t ht z
    have hfnorm : ‖f t z‖ = f t z := Real.norm_of_nonneg hfnn
    rw [hfnorm] at hd
    calc f t z * japaneseBracket z ^ k
        = japaneseBracket z ^ k * f t z := by ring
      _ ≤ Cd * japaneseBracket z ^ (-(8 : ℝ)) := hd
  have h_eq : (∫ z : Phase, (japaneseBracket z) ^ k ∂(vlasovMeasure f t)) =
      ∫ z : Phase, f t z * (japaneseBracket z) ^ k := by
    simpa [smul_eq_mul] using
      (pr_vlasov_integral h.toC2 ht (fun z : Phase => (japaneseBracket z) ^ k))
  rw [h_eq]
  calc
    (∫ z : Phase, f t z * japaneseBracket z ^ k)
        ≤ ∫ z : Phase, Cd * japaneseBracket z ^ (-(8 : ℝ)) := by
          refine integral_mono hfg_int hbound_int fun z => ?_
          have hfnn : 0 ≤ f t z := (h.positive t ht z).le
          have hgnn : 0 ≤ (japaneseBracket z) ^ k := pow_nonneg (by
            have := pr_jb_one_le z; linarith) k
          have hd := hCd t ht z
          have hfnorm : ‖f t z‖ = f t z := Real.norm_of_nonneg hfnn
          rw [hfnorm] at hd
          calc f t z * japaneseBracket z ^ k
              = japaneseBracket z ^ k * f t z := by ring
            _ ≤ Cd * japaneseBracket z ^ (-(8 : ℝ)) := hd
    _ = Cd * J := by rw [integral_const_mul]

/-- Integrability of every polynomial in the Japanese bracket under the
one-particle law. -/
theorem cut_repeat_sym_mark_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (k : ℕ) :
    Integrable (fun z : Phase => (japaneseBracket z) ^ k) (vlasovMeasure f t) := by
  obtain ⟨Cd, hCd0, hCd⟩ := cut_repeat_sym_decay_mul h k
  have hcont : Continuous fun z : Phase => (japaneseBracket z) ^ k := by
    have hc : Continuous fun z : Phase => japaneseBracket z := by
      unfold japaneseBracket phaseNormSq; fun_prop
    exact hc.pow k
  have hfg_int : Integrable (fun z : Phase => f t z * (japaneseBracket z) ^ k) := by
    refine ((pr_jb_rpow_integrable (r := 8) (by norm_num)).const_mul Cd).mono'
      (((h.schwartz.contDiff t ht).continuous.measurable.mul hcont.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    have hfnn : 0 ≤ f t z := (h.positive t ht z).le
    have hgnn : 0 ≤ (japaneseBracket z) ^ k := pow_nonneg (by
      have := pr_jb_one_le z; linarith) k
    rw [Real.norm_of_nonneg (mul_nonneg hfnn hgnn)]
    have hd := hCd t ht z
    have hfnorm : ‖f t z‖ = f t z := Real.norm_of_nonneg hfnn
    rw [hfnorm] at hd
    calc f t z * japaneseBracket z ^ k
        = japaneseBracket z ^ k * f t z := by ring
      _ ≤ Cd * japaneseBracket z ^ (-(8 : ℝ)) := hd
  exact (pr_vlasov_integrable h.toC2 ht (fun z : Phase => (japaneseBracket z) ^ k)).mpr (by
    simpa [smul_eq_mul] using hfg_int)


theorem cut_repeat_sym_moment_eval {T : ℝ} {f : ℝ → Phase → ℝ}
    {t : ℝ} [IsProbabilityMeasure (vlasovMeasure f t)]
    (N : ℕ) (i : Fin N) (k : ℕ) :
    (∫ Z : Config N, (japaneseBracket (Z i)) ^ k ∂(productLaw f t N)) =
      ∫ z : Phase, (japaneseBracket z) ^ k ∂(vlasovMeasure f t) := by
  have hcont : Continuous fun z : Phase => (japaneseBracket z) ^ k := by
    have hc : Continuous fun z : Phase => japaneseBracket z := by
      unfold japaneseBracket phaseNormSq; fun_prop
    exact hc.pow k
  change (∫ Z : Config N, (japaneseBracket (Z i)) ^ k
      ∂(Measure.pi (fun _ : Fin N => vlasovMeasure f t))) = _
  exact integral_comp_eval (μ := fun _ : Fin N => vlasovMeasure f t)
    (i := i) (f := fun z : Phase => (japaneseBracket z) ^ k)
    hcont.aestronglyMeasurable

/-- Integrability of one-coordinate polynomial observables under the product
law. -/
theorem cut_repeat_sym_integrable_eval {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : BaseProfile α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    [IsProbabilityMeasure (vlasovMeasure f t)]
    (N : ℕ) (i : Fin N) (k : ℕ) :
    Integrable (fun Z : Config N => (japaneseBracket (Z i)) ^ k) (productLaw f t N) := by
  have hcont : Continuous fun z : Phase => (japaneseBracket z) ^ k := by
    have hc : Continuous fun z : Phase => japaneseBracket z := by
      unfold japaneseBracket phaseNormSq; fun_prop
    exact hc.pow k
  change Integrable (fun Z : Config N => (japaneseBracket (Z i)) ^ k)
    (Measure.pi (fun _ : Fin N => vlasovMeasure f t))
  exact integrable_comp_eval (μ := fun _ : Fin N => vlasovMeasure f t)
    (f := fun z : Phase => (japaneseBracket z) ^ k)
    (cut_repeat_sym_mark_integrable h ht k)

end RieszChaos.ProofsB

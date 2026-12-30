module

public import RieszChaos.ProofsB.Zero.ZovDefs
public import RieszChaos.ProofsB.Zero.ZmoTail

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

theorem zov_withDensity_integral {F : Phase → ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    (g : Phase → ℝ) :
    ∫ z, g z ∂(oneParticleMeasure F) = ∫ z, F z * g z := by
  unfold oneParticleMeasure
  have hm : AEMeasurable (fun z => ENNReal.ofReal (F z)) (volume : Measure Phase) :=
    (ENNReal.measurable_ofReal.comp hFm).aemeasurable
  have key := integral_withDensity_eq_integral_toReal_smul₀ hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g
  rw [key]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (hF0 z), smul_eq_mul]

theorem zov_withDensity_integrable {F : Phase → ℝ} (hFm : Measurable F) (hF0 : ∀ z, 0 ≤ F z)
    {g : Phase → ℝ} (hg : Integrable (fun z => F z * g z)) :
    Integrable g (oneParticleMeasure F) := by
  unfold oneParticleMeasure
  have hm : AEMeasurable (fun z => ENNReal.ofReal (F z)) (volume : Measure Phase) :=
    (ENNReal.measurable_ofReal.comp hFm).aemeasurable
  rw [integrable_withDensity_iff_integrable_smul₀' hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine hg.congr (Eventually.of_forall fun z => ?_)
  simp only [ENNReal.toReal_ofReal (hF0 z), smul_eq_mul]

theorem zov_marginal_integral {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ} (i : Fin N)
    {g : Phase → ℝ} (hg : AEStronglyMeasurable g μ) :
    ∫ Z : Config N, g (Z i) ∂(productMeasure μ N) = ∫ z, g z ∂μ := by
  unfold productMeasure
  exact integral_comp_eval (μ := fun _ : Fin N => μ) (i := i) hg

theorem zov_marginal_integrable {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ} (i : Fin N)
    {g : Phase → ℝ} (hg : Integrable g μ) :
    Integrable (fun Z : Config N => g (Z i)) (productMeasure μ N) := by
  unfold productMeasure
  exact integrable_comp_eval (μ := fun _ : Fin N => μ) (i := i) hg

/-- The self term of the chain is integrable under the product law, uniformly in `N ≥ 1`
and in the time `r` of the observation interval. The one-particle score moment replaces
the pointwise supremum used by `varSup_overlap_self`. -/
theorem zov_self_L1 {T : ℝ} {F : ℕ → ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    (h : ZovFamily T F E) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, 1 ≤ N → ∀ r ∈ profileTimeInterval T,
      Measurable (fun Z : Config N => zovSelf E (F N) r Z) ∧
      Integrable (fun Z : Config N => zovSelf E (F N) r Z) (productLaw (F N) r N) ∧
      ∫ Z : Config N, |zovSelf E (F N) r Z| ∂(productLaw (F N) r N) ≤ B := by
  obtain ⟨A, hA0, hA⟩ := h.decay
  obtain ⟨Cs, hCs0, hCs⟩ := h.score (1 / 8) (by norm_num) (by norm_num)
  obtain ⟨C0, hC0, hC⟩ := h.field
  have hMb0 : 0 ≤ Cs * (max A 1 * RieszChaos.Zmo.zmoI14) :=
    mul_nonneg hCs0 (mul_nonneg (le_max_of_le_right zero_le_one)
      RieszChaos.Zmo.zmoI14_nonneg)
  refine ⟨2 * C0 * (Cs * (max A 1 * RieszChaos.Zmo.zmoI14)),
    mul_nonneg (mul_nonneg two_pos.le hC0) hMb0, ?_⟩
  intro N hN r hr
  have hrT : r ∈ profileTimeInterval T := hr
  have hlev := h.level N hN
  have hFm : Measurable (F N r) := (zov_cont_slice hlev hrT).measurable
  have hF0 : ∀ z, 0 ≤ F N r z := fun z => (zov_pos hlev hrT z).le
  have hFpos : ∀ z, 0 < F N r z := fun z => zov_pos hlev hrT z
  -- one-particle score moment
  have hψm : Measurable (fun z : Phase => velocityScore (F N) r z) := h.score_meas N hN r hrT
  have hmom := (RieszChaos.Zmo.zmo_score_moment (E := Pos) (F := F N r)
    (ψ := fun z : Phase => velocityScore (F N) r z) (A := A) (C := Cs) (lam := 1 / 8) (p := 1)
    hFm hFpos hA0 (fun z => hA N hN r hrT z) hψm hCs0 (by norm_num) (by norm_num)
    (by norm_num) (fun z => hCs N hN r hrT z))
  have hM : ∫ z, ‖velocityScore (F N) r z‖ ∂(oneParticleMeasure (F N r))
      ≤ Cs * (max A 1 * RieszChaos.Zmo.zmoI14) := by
    rw [zov_withDensity_integral hFm hF0]
    have h1 := hmom.2
    simp only [Real.rpow_one] at h1
    simpa only [Real.rpow_one, one_mul] using h1
  have : IsProbabilityMeasure (oneParticleMeasure (F N r)) := zov_isProb_oneParticle hlev hrT
  have hMv0 : 0 ≤ ∫ z, ‖velocityScore (F N) r z‖ ∂(oneParticleMeasure (F N r)) :=
    integral_nonneg fun z => norm_nonneg _
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set Nm2 : ℝ := (N : ℝ) ^ (-2 : ℝ) with hNm2def
  have hNm2_nn : 0 ≤ Nm2 := Real.rpow_nonneg hNpos.le _
  have hNm2N : (N : ℝ) * Nm2 ≤ 1 := by
    rw [hNm2def, Real.rpow_neg hNpos.le, Real.rpow_two, ← div_eq_mul_inv,
      div_le_one (by positivity)]
    nlinarith
  -- the self term as a sum of one-particle functions
  let a : Phase → ℝ := fun z =>
    inner ℝ (velocityScore (F N) r z) (rieszField 2 (F N) r (position z))
  let b : Phase → ℝ := fun z =>
    inner ℝ (velocityScore (F N) r z) (E r (position z) - rieszField 2 (F N) r (position z))
  let g : Phase → ℝ := fun z => ‖velocityScore (F N) r z‖
  have hsel : ∀ Z : Config N, zovSelf E (F N) r Z = (N : ℝ)⁻¹ * ∑ i, a (Z i) + ∑ i, b (Z i) :=
    fun Z => rfl
  have hRm : Measurable (fun z : Phase => rieszField 2 (F N) r (position z)) :=
    (h.field_meas N hN r hrT).comp measurable_fst
  have hEm : Measurable (fun z : Phase => E r (position z)) :=
    (h.E_meas r hrT).comp measurable_fst
  have ham : Measurable a := hψm.inner hRm
  have hbm : Measurable b := hψm.inner (hEm.sub hRm)
  have hgm : Measurable g := hψm.norm
  have hgaesm : AEStronglyMeasurable g (oneParticleMeasure (F N r)) := hgm.aestronglyMeasurable
  have hg_int : Integrable g (oneParticleMeasure (F N r)) := by
    apply zov_withDensity_integrable hFm hF0
    have h1 := hmom.1
    simp only [Real.rpow_one] at h1
    exact h1
  have hmeasS : Measurable (fun Z : Config N => zovSelf E (F N) r Z) := by
    simp only [hsel]
    exact (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      ham.comp (measurable_pi_apply i))).add
      (Finset.measurable_sum _ fun i _ => hbm.comp (measurable_pi_apply i))
  -- pointwise bound by a sum of one-particle functions
  let P := productLaw (F N) r N
  have hPdef : P = productMeasure (oneParticleMeasure (F N r)) N := rfl
  let G1 : Config N → ℝ := fun Z => (N : ℝ)⁻¹ * ∑ i, C0 * g (Z i)
  let G2 : Config N → ℝ := fun Z => ∑ i, (C0 * Nm2) * g (Z i)
  have hA1 : ∀ z : Phase, |a z| ≤ C0 * g z := by
    intro z
    calc |a z| ≤ ‖velocityScore (F N) r z‖ * ‖rieszField 2 (F N) r (position z)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖velocityScore (F N) r z‖ * C0 :=
          mul_le_mul_of_nonneg_left (hC N hN r hrT _).1 (norm_nonneg _)
      _ = C0 * g z := by simp only [g]; ring
  have hB1 : ∀ z : Phase, |b z| ≤ (C0 * Nm2) * g z := by
    intro z
    calc |b z| ≤ ‖velocityScore (F N) r z‖ *
          ‖E r (position z) - rieszField 2 (F N) r (position z)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖velocityScore (F N) r z‖ * (C0 * Nm2) :=
          mul_le_mul_of_nonneg_left (hC N hN r hrT _).2 (norm_nonneg _)
      _ = (C0 * Nm2) * g z := by simp only [g]; ring
  have hgood : ∀ Z : Config N, |zovSelf E (F N) r Z| ≤ G1 Z + G2 Z := by
    intro Z
    rw [hsel]
    have hA : |(N : ℝ)⁻¹ * ∑ i, a (Z i)| ≤ G1 Z := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hNpos.le)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hA1 (Z i))
    have hB : |∑ i, b (Z i)| ≤ G2 Z :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hB1 (Z i))
    exact (abs_add_le _ _).trans (add_le_add hA hB)
  -- integrability of the dominating function under the product law
  have hG1_int : Integrable G1 P := by
    rw [hPdef]
    exact ((integrable_finsetSum _ fun i _ =>
      (zov_marginal_integrable i hg_int).const_mul C0)).const_mul _
  have hG2_int : Integrable G2 P := by
    rw [hPdef]
    exact integrable_finsetSum _ fun i _ => (zov_marginal_integrable i hg_int).const_mul _
  have hI1 : ∫ Z, G1 Z ∂P = C0 * ∫ z, g z ∂(oneParticleMeasure (F N r)) := by
    rw [hPdef]
    simp only [G1]
    rw [integral_const_mul, integral_finsetSum _ fun i _ =>
      (zov_marginal_integrable i hg_int).const_mul C0]
    simp only [integral_const_mul, zov_marginal_integral _ hgaesm, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hI2 : ∫ Z, G2 Z ∂P = (N : ℝ) * ((C0 * Nm2) * ∫ z, g z ∂(oneParticleMeasure (F N r))) := by
    rw [hPdef]
    simp only [G2]
    rw [integral_finsetSum _ fun i _ => (zov_marginal_integrable i hg_int).const_mul _]
    simp only [integral_const_mul, zov_marginal_integral _ hgaesm, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSint : Integrable (fun Z : Config N => |zovSelf E (F N) r Z|) P :=
    Integrable.mono' (hG1_int.add hG2_int)
      ((continuous_abs.measurable.comp hmeasS).aestronglyMeasurable)
      (Eventually.of_forall fun Z => by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact (hgood Z).trans (le_of_eq rfl))
  have hSint' : Integrable (fun Z : Config N => zovSelf E (F N) r Z) P :=
    Integrable.mono' (hG1_int.add hG2_int) hmeasS.aestronglyMeasurable
      (Eventually.of_forall fun Z => by
        rw [Real.norm_eq_abs]
        exact hgood Z)
  refine ⟨hmeasS, hSint', ?_⟩
  calc ∫ Z : Config N, |zovSelf E (F N) r Z| ∂P
      ≤ ∫ Z, G1 Z + G2 Z ∂P := integral_mono hSint (hG1_int.add hG2_int) hgood
    _ = C0 * ∫ z, g z ∂(oneParticleMeasure (F N r)) + (N : ℝ) * ((C0 * Nm2) *
          ∫ z, g z ∂(oneParticleMeasure (F N r))) := by
        rw [integral_add hG1_int hG2_int, hI1, hI2]
    _ ≤ 2 * C0 * (Cs * (max A 1 * RieszChaos.Zmo.zmoI14)) := by
        have hM := hM
        set Mv := ∫ z, g z ∂(oneParticleMeasure (F N r)) with hMvdef
        have hMvb : Mv ≤ Cs * (max A 1 * RieszChaos.Zmo.zmoI14) := hM
        have hC0Mv : C0 * Mv ≤ C0 * (Cs * (max A 1 * RieszChaos.Zmo.zmoI14)) :=
          mul_le_mul_of_nonneg_left hMvb hC0
        have hkey : (N : ℝ) * ((C0 * Nm2) * Mv) ≤ C0 * Mv := by
          have h0 : (N : ℝ) * ((C0 * Nm2) * Mv) = (C0 * Mv) * ((N : ℝ) * Nm2) := by ring
          rw [h0]
          exact mul_le_of_le_one_right (mul_nonneg hC0 hMv0) hNm2N
        nlinarith

end RieszChaos.ProofsB

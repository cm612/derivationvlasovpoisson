module

public import ChaosF.Final.Proofs.SmcXRep

/-! # Part F, flux correction (F8, helper A): the velocity functional `psi_t`, the derivative of `phi(t, Z_i(t))`
along the Newton flow, the marginals as push-forwards of the product law, and the uniform flux bound. -/

@[expose] public section

namespace ChaosF.Proofs.SmcX

open MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal ContDiff

/-- The injection `w ↦ (0,(0,w))` of velocity directions into `ℝ × Phase`. -/
noncomputable def smx_e_inj : Pos →L[ℝ] (ℝ × Phase) :=
  (ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)

lemma smx_e_inj_apply (w : Pos) : smx_e_inj w = (0, (0, w)) := rfl

/-- The vector `psi_t(z)` with `<psi_t(z), w> = Dphi(t,z)(0,(0,w))`. -/
noncomputable def smx_e_psi (φ : ℝ × Phase → ℝ) (t : ℝ) (z : Phase) : Pos :=
  (InnerProductSpace.toDual ℝ Pos).symm ((fderiv ℝ φ (t, z)).comp smx_e_inj)

lemma smx_e_psi_inner (φ : ℝ × Phase → ℝ) (t : ℝ) (z : Phase) (w : Pos) :
    inner ℝ (smx_e_psi φ t z) w = fderiv ℝ φ (t, z) (0, (0, w)) := by
  unfold smx_e_psi
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

lemma smx_e_psi_cont {φ : ℝ × Phase → ℝ} (hφ : ContDiff ℝ ∞ φ) (t : ℝ) : Continuous (smx_e_psi φ t) := by
  have hd : Continuous (fun z : Phase => fderiv ℝ φ (t, z)) :=
    (hφ.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp (hd.clm_comp continuous_const)

lemma smx_e_psi_bdd {φ : ℝ × Phase → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ B : ℝ, ∀ t z, ‖smx_e_psi φ t z‖ ≤ B := by
  obtain ⟨Cb, hCb⟩ := (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hs.fderiv (𝕜 := ℝ))
  refine ⟨Cb * ‖smx_e_inj‖, fun t z => ?_⟩
  unfold smx_e_psi
  rw [LinearIsometryEquiv.norm_map]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (hCb (t, z)) (norm_nonneg _)

/-- The derivative of `s ↦ phi(s, Z_i(s))` along the Newton flow, at a good configuration. -/
lemma smx_e_hasDeriv {K : Pos → Pos} {N : ℕ} {φ : ℝ × Phase → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Z : Config N} (hZ : Z ∈ General.goodInitial K) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (s, General.flow K s Z i))
      (fderiv ℝ φ (t, General.flow K t Z i)
        (1, ((General.flow K t Z i).2, CoulombCutoff.particleForce K (General.flow K t Z) i))) t := by
  have hfl : ∀ s, General.flow K s Z = Classical.choose hZ s := by
    intro s; unfold General.flow; rw [dif_pos hZ]
  have hspec := Classical.choose_spec hZ
  have hd : HasDerivAt (Classical.choose hZ) (CoulombCutoff.particleField K (Classical.choose hZ t)) t := hspec.2.2 t
  have hi : HasDerivAt (fun s => Classical.choose hZ s i) (CoulombCutoff.particleField K (Classical.choose hZ t) i) t :=
    hasDerivAt_pi.1 hd i
  have hc : HasDerivAt (fun s : ℝ => (s, Classical.choose hZ s i))
      (1, CoulombCutoff.particleField K (Classical.choose hZ t) i) t :=
    (hasDerivAt_id t).prodMk hi
  have hφd : HasFDerivAt φ (fderiv ℝ φ (t, Classical.choose hZ t i)) (t, Classical.choose hZ t i) :=
    ((hφ.differentiable (by simp)) _).hasFDerivAt
  have key := hφd.comp_hasDerivAt t hc
  simp only [hfl]
  exact key

/-- The first marginal is the push-forward of the product law under the flow, evaluated at particle `0`. -/
lemma smx_e_first_eq (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (hm : Measurable (General.flow (N := N) K t)) (hN0 : 0 < N) :
    General.firstMarginal (N := N) K f t hN0 =
      (productLaw f 0 N).map (fun Z : Config N => General.flow K t Z ⟨0, hN0⟩) := by
  unfold General.firstMarginal General.particleLaw
  rw [Measure.map_map (measurable_pi_apply _) hm]
  rfl

lemma smx_e_pair_eq (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (hm : Measurable (General.flow (N := N) K t)) (hN1 : 1 < N) :
    General.pairMarginal (N := N) K f t hN1 =
      (productLaw f 0 N).map (fun Z : Config N => (General.flow K t Z ⟨0, by omega⟩,
        General.flow K t Z ⟨1, hN1⟩)) := by
  unfold General.pairMarginal General.particleLaw
  rw [Measure.map_map ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) hm]
  rfl

/-- Almost every initial configuration is good (the density of `productLaw` is absolutely continuous). -/
lemma smx_e_good_ae (β : ℝ) {K : Pos → Pos} {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ Z ∂(productLaw f 0 N), Z ∈ General.goodInitial K := by
  have hr : 0 < coreRadius β N := by
    unfold coreRadius; exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have hnull : volume (General.goodInitial (N := N) (K))ᶜ = 0 :=
    (ChaosF.BarrierProofs.bf_flow_general _ (hK.flow) N hN).2.1
  have h0 : fin_Dens f 0 := fin_dens_chaos hf.toBaseData (smx_h0 hf)
  have hlaw : productLaw f 0 N =
      (volume : Measure (Config N)).withDensity (fun Z => ∏ i, ENNReal.ofReal (f 0 (Z i))) :=
    CoulombCutoff.initialLaw_eq_withDensity h0.meas
  have hac : productLaw f 0 N ≪ volume := by
    rw [hlaw]; exact withDensity_absolutelyContinuous _ _
  exact hac.ae_le (ae_iff.mpr hnull)

/-- The uniform bound of the flux field: a density bounded by `M` a.e. gives `|fluxField(x)| <= 3 M vol(B_1) + 1`. -/
lemma smx_e_field_unif (μ : Measure Phase) [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M)
    (hac : μ.map Prod.fst ≪ volume)
    (hρ : ∀ᵐ y ∂(volume : Measure Pos), (μ.map Prod.fst).rnDeriv volume y ≤ ENNReal.ofReal M) (x : Pos) :
    ‖∫ z : Phase, CoulombCutoff.coulombKernel 1 (x - z.1) ∂μ‖ ≤ M * (3 * volume.real (Metric.ball (0 : Pos) 1) * 1) + 1 := by
  have hw0 : ∀ y : Pos, 0 ≤ min ((μ.map Prod.fst).rnDeriv volume y).toReal M :=
    fun y => le_min ENNReal.toReal_nonneg hM
  have hwM : ∀ y : Pos, min ((μ.map Prod.fst).rnDeriv volume y).toReal M ≤ M :=
    fun y => min_le_right _ _
  have hwi : Integrable (fun y : Pos => min ((μ.map Prod.fst).rnDeriv volume y).toReal M) volume := by
    refine Integrable.mono' (Measure.integrable_toReal_rnDeriv (μ := μ.map Prod.fst) (ν := volume)) ?_
      (ae_of_all _ fun y => ?_)
    · exact (((Measure.measurable_rnDeriv _ _).ennreal_toReal).min measurable_const).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hw0 y)]
      exact min_le_left _ _
  have hint1 : ∫ y : Pos, min ((μ.map Prod.fst).rnDeriv volume y).toReal M ≤ 1 := by
    calc ∫ y : Pos, min ((μ.map Prod.fst).rnDeriv volume y).toReal M
        ≤ ∫ y : Pos, ((μ.map Prod.fst).rnDeriv volume y).toReal :=
          integral_mono hwi Measure.integrable_toReal_rnDeriv (fun y => min_le_left _ _)
      _ = (μ.map Prod.fst).real univ := Measure.integral_toReal_rnDeriv hac
      _ = 1 := by simp [Measure.real]
  have hKm : Measurable (fun y : Pos => CoulombCutoff.coulombKernel 1 (x - y)) :=
    smx_r_K_meas.comp (measurable_const.sub measurable_id)
  have e1 : ∫ z : Phase, CoulombCutoff.coulombKernel 1 (x - z.1) ∂μ =
      ∫ y : Pos, CoulombCutoff.coulombKernel 1 (x - y) ∂(μ.map Prod.fst) :=
    (integral_map measurable_fst.aemeasurable hKm.aestronglyMeasurable).symm
  have e2 : ∫ y : Pos, ((μ.map Prod.fst).rnDeriv volume y).toReal • ‖CoulombCutoff.coulombKernel 1 (x - y)‖
      = ∫ y : Pos, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ ∂(μ.map Prod.fst) :=
    integral_rnDeriv_smul hac
  have h1 : ‖∫ z : Phase, CoulombCutoff.coulombKernel 1 (x - z.1) ∂μ‖ ≤
      ∫ y : Pos, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ *
        min ((μ.map Prod.fst).rnDeriv volume y).toReal M := by
    rw [e1]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [← e2]
    apply integral_congr_ae
    filter_upwards [hρ] with y hy
    show ((μ.map Prod.fst).rnDeriv volume y).toReal • _ = _
    rw [smul_eq_mul, min_eq_left (ENNReal.toReal_le_of_le_ofReal hM hy), mul_comm]
  have hs := flx_kernel_split 1 M one_pos (fun y : Pos => min ((μ.map Prod.fst).rnDeriv volume y).toReal M)
    hw0 hwM hwi x
  refine h1.trans (hs.trans ?_)
  norm_num <;> linarith [hint1]

end ChaosF.Proofs.SmcX

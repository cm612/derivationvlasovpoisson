module

public import ChaosF.Final.Proofs.FluxRep

/-! # Part F, flux correction (F8, helper A): the velocity functional `psi_t`, the derivative of `phi(t, Z_i(t))`
along the Newton flow, the marginals as push-forwards of the product law, and the uniform flux bound. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal ContDiff

/-- The injection `w ↦ (0,(0,w))` of velocity directions into `ℝ × Phase`. -/
noncomputable def fe_inj : Pos →L[ℝ] (ℝ × Phase) :=
  (ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)

lemma fe_inj_apply (w : Pos) : fe_inj w = (0, (0, w)) := rfl

/-- The vector `psi_t(z)` with `<psi_t(z), w> = Dphi(t,z)(0,(0,w))`. -/
noncomputable def fe_psi (φ : ℝ × Phase → ℝ) (t : ℝ) (z : Phase) : Pos :=
  (InnerProductSpace.toDual ℝ Pos).symm ((fderiv ℝ φ (t, z)).comp fe_inj)

lemma fe_psi_inner (φ : ℝ × Phase → ℝ) (t : ℝ) (z : Phase) (w : Pos) :
    inner ℝ (fe_psi φ t z) w = fderiv ℝ φ (t, z) (0, (0, w)) := by
  unfold fe_psi
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

lemma fe_psi_cont {φ : ℝ × Phase → ℝ} (hφ : ContDiff ℝ ∞ φ) (t : ℝ) : Continuous (fe_psi φ t) := by
  have hd : Continuous (fun z : Phase => fderiv ℝ φ (t, z)) :=
    (hφ.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp (hd.clm_comp continuous_const)

lemma fe_psi_bdd {φ : ℝ × Phase → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ B : ℝ, ∀ t z, ‖fe_psi φ t z‖ ≤ B := by
  obtain ⟨Cb, hCb⟩ := (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hs.fderiv (𝕜 := ℝ))
  refine ⟨Cb * ‖fe_inj‖, fun t z => ?_⟩
  unfold fe_psi
  rw [LinearIsometryEquiv.norm_map]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (hCb (t, z)) (norm_nonneg _)

/-- The derivative of `s ↦ phi(s, Z_i(s))` along the Newton flow, at a good configuration. -/
lemma fe_hasDeriv {ζ : ℝ → ℝ} {β : ℝ} {N : ℕ} {φ : ℝ × Phase → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Z : Config N} (hZ : Z ∈ goodInitial ζ β) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (s, particleFlow ζ β s Z i))
      (fderiv ℝ φ (t, particleFlow ζ β t Z i)
        (1, ((particleFlow ζ β t Z i).2, newtonForce ζ β (particleFlow ζ β t Z) i))) t := by
  have hfl : ∀ s, particleFlow ζ β s Z = Classical.choose hZ s := by
    intro s; unfold particleFlow; rw [dif_pos hZ]
  have hspec := Classical.choose_spec hZ
  have hd : HasDerivAt (Classical.choose hZ) (newtonField ζ β (Classical.choose hZ t)) t := hspec.2.2 t
  have hi : HasDerivAt (fun s => Classical.choose hZ s i) (newtonField ζ β (Classical.choose hZ t) i) t :=
    hasDerivAt_pi.1 hd i
  have hc : HasDerivAt (fun s : ℝ => (s, Classical.choose hZ s i))
      (1, newtonField ζ β (Classical.choose hZ t) i) t :=
    (hasDerivAt_id t).prodMk hi
  have hφd : HasFDerivAt φ (fderiv ℝ φ (t, Classical.choose hZ t i)) (t, Classical.choose hZ t i) :=
    ((hφ.differentiable (by simp)) _).hasFDerivAt
  have key := hφd.comp_hasDerivAt t hc
  simp only [hfl]
  exact key

/-- The first marginal is the push-forward of the product law under the flow, evaluated at particle `0`. -/
lemma fe_first_eq (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (hm : Measurable (particleFlow (N := N) ζ β t)) (hN0 : 0 < N) :
    firstMarginal (N := N) ζ β f t hN0 =
      (productLaw f 0 N).map (fun Z : Config N => particleFlow ζ β t Z ⟨0, hN0⟩) := by
  unfold firstMarginal particleLaw
  rw [Measure.map_map (measurable_pi_apply _) hm]
  rfl

lemma fe_pair_eq (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (hm : Measurable (particleFlow (N := N) ζ β t)) (hN1 : 1 < N) :
    pairMarginal (N := N) ζ β f t hN1 =
      (productLaw f 0 N).map (fun Z : Config N => (particleFlow ζ β t Z ⟨0, by omega⟩,
        particleFlow ζ β t Z ⟨1, hN1⟩)) := by
  unfold pairMarginal particleLaw
  rw [Measure.map_map ((measurable_pi_apply _).prodMk (measurable_pi_apply _)) hm]
  rfl

/-- Almost every initial configuration is good (the density of `productLaw` is absolutely continuous). -/
lemma fe_good_ae_base (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ Z ∂(productLaw f 0 N), Z ∈ goodInitial ζ β := by
  have hr : 0 < coreRadius β N := by
    unfold coreRadius; exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have hnull : volume (General.goodInitial (N := N) (coreForce ζ (coreRadius β N)))ᶜ = 0 :=
    (ChaosF.BarrierProofs.bf_flow_general _ (tag_flowKernel ζ hζ hr) N hN).2.1
  have h0 : fin_Dens f 0 := fin_dens_chaos hf (flx_h0 hf)
  have hlaw : productLaw f 0 N =
      (volume : Measure (Config N)).withDensity (fun Z => ∏ i, ENNReal.ofReal (f 0 (Z i))) :=
    CoulombCutoff.initialLaw_eq_withDensity h0.meas
  have hac : productLaw f 0 N ≪ volume := by
    rw [hlaw]; exact withDensity_absolutelyContinuous _ _
  exact hac.ae_le (ae_iff.mpr hnull)

/-- The uniform bound of the flux field: a density bounded by `M` a.e. gives `|fluxField(x)| <= 3 M vol(B_1) + 1`. -/
lemma fe_field_unif (μ : Measure Phase) [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M)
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
    flr_K_meas.comp (measurable_const.sub measurable_id)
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

/-- Corollary of `fe_good_ae_base` for `ChaosData` (used by modules outside the flux chain). -/
lemma fe_good_ae (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ Z ∂(productLaw f 0 N), Z ∈ goodInitial ζ β :=
  fe_good_ae_base (ζ := ζ) (hζ := hζ) (β := β) (T := T) (pad := pad) (C₀ := C₀) (c₀ := c₀) (f := f) (hf := hf.toBaseData) (N := N) (hN := hN)

end ChaosF.Proofs

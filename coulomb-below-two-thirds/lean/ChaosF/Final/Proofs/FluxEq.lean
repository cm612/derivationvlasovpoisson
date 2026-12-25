module

public import ChaosF.Final.Proofs.FluxEqB
public import ChaosF.Final.Proofs.FluxDefs

/-! # Part F, flux correction (F8): the equation in `D'` (`flx_F8_proof`).

For a smooth compactly supported test `phi`, the derivative of `phi(t, Z_1(t))` along the Newton flow is
`Dphi(1,(V_1, F_1))`; its expectation vanishes after integration over `(0,T)` (fundamental theorem, Fubini). The
pointwise identity `E[Dphi(t,Z_1(t))(1,(V_1,F_1))] = int Dphi(1,(z.2,0)) dg + int Dphi(0,(0,fluxField)) dg +
int Dphi(0,(0,J_t)) dz` comes from the representation `flx_Rep` and the exchangeability of the particles.
The hypothesis `hF6` (second clause: spatial density bounded uniformly in `t`) gives a uniform bound of `fluxField`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal ContDiff

/-- `Psi(t,z,F) = Dphi(t,z)(1,(z.2,F))`. -/
noncomputable def fe_Psi (φ : ℝ × Phase → ℝ) (q : ℝ × Phase × Pos) : ℝ :=
  fderiv ℝ φ (q.1, q.2.1) (1, (q.2.1.2, q.2.2))

/-- `Xi(t,z,H) = Dphi(t,z)(0,(0,H))`. -/
noncomputable def fe_Xi (φ : ℝ × Phase → ℝ) (q : ℝ × Phase × Pos) : ℝ :=
  fderiv ℝ φ (q.1, q.2.1) (0, (0, q.2.2))

lemma fe_Psi_cont {φ : ℝ × Phase → ℝ} (hφ : ContDiff ℝ ∞ φ) : Continuous (fe_Psi φ) := by
  have h1 : Continuous fun q : ℝ × Phase × Pos => fderiv ℝ φ (q.1, q.2.1) :=
    (hφ.continuous_fderiv (by simp)).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h2 : Continuous fun q : ℝ × Phase × Pos => ((1 : ℝ), (q.2.1.2, q.2.2)) := by fun_prop
  exact h1.clm_apply h2

lemma fe_Xi_cont {φ : ℝ × Phase → ℝ} (hφ : ContDiff ℝ ∞ φ) : Continuous (fe_Xi φ) := by
  have h1 : Continuous fun q : ℝ × Phase × Pos => fderiv ℝ φ (q.1, q.2.1) :=
    (hφ.continuous_fderiv (by simp)).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h2 : Continuous fun q : ℝ × Phase × Pos => ((0 : ℝ), ((0 : Pos), q.2.2)) := by fun_prop
  exact h1.clm_apply h2

/-- Support facts of the test function: the derivative is bounded, and vanishes off a velocity ball `R`
and outside `tsupport`. -/
lemma fe_supp_facts {φ : ℝ × Phase → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∃ Cφ R : ℝ, 0 ≤ Cφ ∧ 0 ≤ R ∧ (∀ p w, ‖fderiv ℝ φ p w‖ ≤ Cφ * ‖w‖) ∧
      (∀ (t : ℝ) (z : Phase), R < ‖z.2‖ → ∀ w, fderiv ℝ φ (t, z) w = 0) ∧
      (∀ p, p ∉ tsupport φ → fderiv ℝ φ p = 0) := by
  obtain ⟨Cb, hCb⟩ := (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hs.fderiv (𝕜 := ℝ))
  obtain ⟨R0, hR0⟩ := hs.isCompact.isBounded.subset_closedBall (0 : ℝ × Phase)
  have hnz : ∀ p, p ∉ tsupport φ → fderiv ℝ φ p = 0 := by
    intro p hp
    by_contra hne
    exact hp (support_fderiv_subset (𝕜 := ℝ) (show p ∈ Function.support (fderiv ℝ φ) from hne))
  refine ⟨max Cb 0, max R0 0, le_max_right _ _, le_max_right _ _, fun p w => ?_, fun t z hz w => ?_, hnz⟩
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul_of_nonneg_right ((hCb p).trans (le_max_left _ _)) (norm_nonneg _)
  · have h0 : fderiv ℝ φ (t, z) = 0 := by
      apply hnz
      intro hmem
      have h1 := hR0 hmem
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      have h2 : ‖z.2‖ ≤ ‖((t, z) : ℝ × Phase)‖ := (norm_snd_le z).trans (norm_snd_le (t, z))
      have h4 : ‖z.2‖ ≤ max R0 0 := h2.trans (h1.trans (le_max_left _ _))
      exact (not_lt.mpr h4) hz
    rw [h0]; rfl

lemma fe_Psi_bound {φ : ℝ × Phase → ℝ} {Cφ R : ℝ} (hC0 : 0 ≤ Cφ) (hR0 : 0 ≤ R)
    (hCφ : ∀ p w, ‖fderiv ℝ φ p w‖ ≤ Cφ * ‖w‖)
    (hR : ∀ (t : ℝ) (z : Phase), R < ‖z.2‖ → ∀ w, fderiv ℝ φ (t, z) w = 0) (q : ℝ × Phase × Pos) :
    ‖fe_Psi φ q‖ ≤ Cφ * (1 + R + ‖q.2.2‖) := by
  unfold fe_Psi
  by_cases h : ‖q.2.1.2‖ ≤ R
  · refine (hCφ _ _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    have hv := norm_nonneg q.2.2
    have hv' := norm_nonneg q.2.1.2
    rw [Prod.norm_def, Prod.norm_def, norm_one]
    refine max_le ?_ (max_le ?_ ?_) <;> linarith
  · rw [hR _ _ (not_le.mp h)]
    simp only [norm_zero]
    exact mul_nonneg hC0 (by linarith [norm_nonneg q.2.2])

lemma fe_Xi_bound {φ : ℝ × Phase → ℝ} {Cφ : ℝ} (hC0 : 0 ≤ Cφ)
    (hCφ : ∀ p w, ‖fderiv ℝ φ p w‖ ≤ Cφ * ‖w‖) (q : ℝ × Phase × Pos) :
    ‖fe_Xi φ q‖ ≤ Cφ * ‖q.2.2‖ := by
  unfold fe_Xi
  refine (hCφ _ _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  simp [Prod.norm_def]

lemma fe_Psi_split (φ : ℝ × Phase → ℝ) (q : ℝ × Phase × Pos) :
    fe_Psi φ q = fe_Psi φ (q.1, q.2.1, 0) + inner ℝ (fe_psi φ q.1 q.2.1) q.2.2 := by
  show fderiv ℝ φ (q.1, q.2.1) (1, (q.2.1.2, q.2.2)) =
    fderiv ℝ φ (q.1, q.2.1) (1, (q.2.1.2, 0)) + inner ℝ (fe_psi φ q.1 q.2.1) q.2.2
  rw [fe_psi_inner, ← map_add]
  congr 1
  ext <;> simp

lemma fe_gflow (ζ : ℝ → ℝ) (β : ℝ) (hζ : Cutoff ζ) {N : ℕ} (hN1 : 1 ≤ N) (hN0 : 0 < N) :
    Measurable (fun p : ℝ × Config N => particleFlow ζ β p.1 p.2 ⟨0, hN0⟩) :=
  (measurable_pi_apply _).comp (tag_flow_meas ζ hζ β hN1)

lemma fe_force_meas (ζ : ℝ → ℝ) (β : ℝ) (hζ : Cutoff ζ) {N : ℕ} (hN0 : 0 < N) :
    Measurable (fun Y : Config N => newtonForce ζ β Y ⟨0, hN0⟩) := by
  have hε : 0 < coreRadius β N := flx_hr β hN0
  unfold newtonForce CoulombCutoff.particleForce
  have hsum : Measurable (fun Y : Config N => ∑ j ∈ Finset.univ.erase (⟨0, hN0⟩ : Fin N),
      coreForce ζ (coreRadius β N) ((Y ⟨0, hN0⟩).1 - (Y j).1)) :=
    Finset.measurable_sum _ (fun j _ => (flr_cf_meas hζ hε).comp ((measurable_fst.comp
      (measurable_pi_apply _)).sub (measurable_fst.comp (measurable_pi_apply _))))
  exact hsum.const_smul ((N : ℝ)⁻¹)

lemma fe_force_bound (ζ : ℝ → ℝ) (β : ℝ) (hζ : Cutoff ζ) {N : ℕ} (hN0 : 0 < N) (Y : Config N) :
    ‖newtonForce ζ β Y ⟨0, hN0⟩‖ ≤ 8 / coreRadius β N ^ 2 := by
  have hε : 0 < coreRadius β N := flx_hr β hN0
  have hc0 : 0 ≤ 8 / coreRadius β N ^ 2 := by positivity
  unfold newtonForce CoulombCutoff.particleForce
  rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
  have hS : ‖∑ j ∈ Finset.univ.erase (⟨0, hN0⟩ : Fin N),
      coreForce ζ (coreRadius β N) ((Y ⟨0, hN0⟩).1 - (Y j).1)‖ ≤ (N : ℝ) * (8 / coreRadius β N ^ 2) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => flr_cf_bound hζ hε _)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.erase (⟨0, hN0⟩ : Fin N)).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_erase_le).trans (by simp)
    exact mul_le_mul_of_nonneg_right hcard hc0
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  calc (N : ℝ)⁻¹ * _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (8 / coreRadius β N ^ 2)) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = 8 / coreRadius β N ^ 2 := by field_simp

/-- The flux field at time `t` as a jointly measurable function of `(t,x)`. -/
noncomputable def fe_H (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) {N : ℕ} (hN0 : 0 < N) (t : ℝ) (x : Pos) : Pos :=
  ∫ Z : Config N, CoulombCutoff.coulombKernel 1 (x - (particleFlow ζ β t Z ⟨0, hN0⟩).1) ∂(productLaw f 0 N)

lemma fe_H_sm (ζ : ℝ → ℝ) (β : ℝ) (hζ : Cutoff ζ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN1 : 1 ≤ N) (hN0 : 0 < N) :
    StronglyMeasurable (fun p : ℝ × Pos => fe_H ζ β f hN0 p.1 p.2) := by
  haveI := tag_productLaw_probB hf N
  have hgz : Measurable (fun q : (ℝ × Pos) × Config N => (particleFlow ζ β q.1.1 q.2 ⟨0, hN0⟩).1) :=
    (measurable_fst.comp (fe_gflow ζ β hζ hN1 hN0)).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hm : Measurable (fun q : (ℝ × Pos) × Config N =>
      CoulombCutoff.coulombKernel 1 (q.1.2 - (particleFlow ζ β q.1.1 q.2 ⟨0, hN0⟩).1)) :=
    flr_K_meas.comp ((measurable_snd.comp measurable_fst).sub hgz)
  exact hm.stronglyMeasurable.integral_prod_right'

lemma fe_fluxField_eq_base (ζ : ℝ → ℝ) (β : ℝ) (hζ : Cutoff ζ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN1 : 1 ≤ N) (hN0 : 0 < N) (t : ℝ) (x : Pos) :
    fluxField (N := N) ζ β f t hN0 x = fe_H ζ β f hN0 t x := by
  unfold fluxField fe_H
  have hm0 : Measurable (fun Z : Config N => particleFlow ζ β t Z ⟨0, hN0⟩) :=
    (measurable_pi_apply _).comp (fe_flow_meas ζ hζ β hN1 t)
  rw [fe_first_eq ζ β f t hN1 (fe_flow_meas ζ hζ β hN1 t) hN0,
    integral_map (f := fun z' : Phase => CoulombCutoff.coulombKernel 1 (x - z'.1)) hm0.aemeasurable
      (flr_K_meas.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable]

lemma fe_int_first_base (ζ : ℝ → ℝ) (β : ℝ) (hζ : Cutoff ζ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN1 : 1 ≤ N) (hN0 : 0 < N) (t : ℝ) (g : Phase → ℝ)
    (hg : Measurable g) :
    ∫ z, g z ∂(firstMarginal (N := N) ζ β f t hN0) =
      ∫ Z : Config N, g (particleFlow ζ β t Z ⟨0, hN0⟩) ∂(productLaw f 0 N) := by
  have hm0 : Measurable (fun Z : Config N => particleFlow ζ β t Z ⟨0, hN0⟩) :=
    (measurable_pi_apply _).comp (fe_flow_meas ζ hζ β hN1 t)
  rw [fe_first_eq ζ β f t hN1 (fe_flow_meas ζ hζ β hN1 t) hN0,
    integral_map hm0.aemeasurable hg.aestronglyMeasurable]

lemma fe_intOn {F : ℝ → ℝ} {T C : ℝ} (hF : StronglyMeasurable F) (hC : ∀ t ∈ Ioo 0 T, ‖F t‖ ≤ C) :
    IntegrableOn F (Ioo 0 T) :=
  (integrable_const C).mono' hF.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hC t ht)

/-- The pointwise identity at a fixed time: `E[Dphi(t,Z_1)(1,(V_1,F_1))] = A_t + B_t + int Dphi(0,(0,J_t))`. -/
lemma fe_pt (ζ : ℝ → ℝ) (β : ℝ) (hζ : Cutoff ζ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) (φ : ℝ × Phase → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (J : ℝ → Phase → Pos) (t : ℝ) (ht : t ∈ Icc 0 T)
    (hJt : flx_Rep ζ β f N hN t (J t)) :
    ∫ Z : Config N, fe_Psi φ (t, particleFlow ζ β t Z ⟨0, by omega⟩,
        newtonForce ζ β (particleFlow ζ β t Z) ⟨0, by omega⟩) ∂(productLaw f 0 N) =
      (∫ z, fe_Psi φ (t, z, 0) ∂(firstMarginal (N := N) ζ β f t (by omega))) +
      (∫ z, fe_Xi φ (t, z, fluxField (N := N) ζ β f t (by omega) z.1) ∂(firstMarginal (N := N) ζ β f t (by omega))) +
      ∫ z, fe_Xi φ (t, z, J t z) ∂(volume : Measure Phase) := by
  have hN0 : 0 < N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN2 : 1 < N := by omega
  haveI := tag_productLaw_probB hf N
  haveI := flx_prob_base ζ hζ β hf hN1 ht
  haveI : IsFiniteMeasure (firstMarginal (N := N) ζ β f t hN0) := by unfold firstMarginal; infer_instance
  obtain ⟨Cφ, R, hC0, hR0, hCφ, hRz, hnz⟩ := fe_supp_facts hφ hs
  obtain ⟨Bψ, hψB⟩ := fe_psi_bdd hφ hs
  have hz0 : Measurable (fun Z : Config N => particleFlow ζ β t Z ⟨0, hN0⟩) :=
    (measurable_pi_apply _).comp (fe_flow_meas ζ hζ β hN1 t)
  have hF0 : Measurable (fun Z : Config N => newtonForce ζ β (particleFlow ζ β t Z) ⟨0, hN0⟩) :=
    (fe_force_meas ζ β hζ hN0).comp (fe_flow_meas ζ hζ β hN1 t)
  have hA : Measurable (fun Z : Config N => fe_Psi φ (t, particleFlow ζ β t Z ⟨0, hN0⟩, 0)) :=
    (fe_Psi_cont hφ).measurable.comp (measurable_const.prodMk (hz0.prodMk measurable_const))
  have hIn : Measurable (fun Z : Config N => inner ℝ (fe_psi φ t (particleFlow ζ β t Z ⟨0, hN0⟩))
      (newtonForce ζ β (particleFlow ζ β t Z) ⟨0, hN0⟩)) :=
    ((fe_psi_cont hφ t).measurable.comp hz0).inner hF0
  have hAb : ∀ Z : Config N, ‖fe_Psi φ (t, particleFlow ζ β t Z ⟨0, hN0⟩, 0)‖ ≤ Cφ * (1 + R) := by
    intro Z
    have := fe_Psi_bound hC0 hR0 hCφ hRz (t, particleFlow ζ β t Z ⟨0, hN0⟩, 0)
    simpa using this
  have hInb : ∀ Z : Config N, ‖inner ℝ (fe_psi φ t (particleFlow ζ β t Z ⟨0, hN0⟩))
      (newtonForce ζ β (particleFlow ζ β t Z) ⟨0, hN0⟩)‖ ≤ Bψ * (8 / coreRadius β N ^ 2) := fun Z =>
    (norm_inner_le_norm _ _).trans (mul_le_mul (hψB t _) (fe_force_bound ζ β hζ hN0 _)
      (norm_nonneg _) ((norm_nonneg _).trans (hψB t 0)))
  have hint1 : Integrable (fun Z : Config N => fe_Psi φ (t, particleFlow ζ β t Z ⟨0, hN0⟩, 0))
      (productLaw f 0 N) := fe_int_bdd hA _ hAb
  have hint2 : Integrable (fun Z : Config N => inner ℝ (fe_psi φ t (particleFlow ζ β t Z ⟨0, hN0⟩))
      (newtonForce ζ β (particleFlow ζ β t Z) ⟨0, hN0⟩)) (productLaw f 0 N) :=
    fe_int_bdd hIn _ hInb
  have hsplit : ∀ Z : Config N, fe_Psi φ (t, particleFlow ζ β t Z ⟨0, hN0⟩,
      newtonForce ζ β (particleFlow ζ β t Z) ⟨0, hN0⟩) =
      fe_Psi φ (t, particleFlow ζ β t Z ⟨0, hN0⟩, 0) + inner ℝ (fe_psi φ t (particleFlow ζ β t Z ⟨0, hN0⟩))
        (newtonForce ζ β (particleFlow ζ β t Z) ⟨0, hN0⟩) :=
    fun Z => fe_Psi_split φ _
  have hT1 : ∫ z, fe_Psi φ (t, z, 0) ∂(firstMarginal (N := N) ζ β f t hN0) =
      ∫ Z : Config N, fe_Psi φ (t, particleFlow ζ β t Z ⟨0, hN0⟩, 0) ∂(productLaw f 0 N) :=
    fe_int_first_base ζ β hζ hf hN1 hN0 t _ ((fe_Psi_cont hφ).measurable.comp
      (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
  have hT2 := fe_force_pair ζ hζ β hf hN2 t (fe_psi φ t) (fe_psi_cont hφ t).measurable Bψ (hψB t)
  obtain ⟨_, _, hrep⟩ := hJt
  have hR := hrep (fe_psi φ t) (fe_psi_cont hφ t).measurable ⟨Bψ, hψB t⟩
  have hX : ∫ z, fe_Xi φ (t, z, J t z) ∂(volume : Measure Phase) =
      ∫ z, inner ℝ (fe_psi φ t z) (J t z) ∂(volume : Measure Phase) :=
    integral_congr_ae (ae_of_all _ fun z => (fe_psi_inner φ t z (J t z)).symm)
  have hX2 : ∫ z, fe_Xi φ (t, z, fluxField (N := N) ζ β f t hN0 z.1) ∂(firstMarginal (N := N) ζ β f t hN0) =
      ∫ z, inner ℝ (fe_psi φ t z) (fluxField (N := N) ζ β f t hN0 z.1) ∂(firstMarginal (N := N) ζ β f t hN0) :=
    integral_congr_ae (ae_of_all _ fun z => (fe_psi_inner φ t z _).symm)
  rw [integral_congr_ae (ae_of_all _ hsplit), integral_add hint1 hint2, hT1, hT2, hX, hX2]
  linarith [hR]

lemma fe_Psi_split2 (φ : ℝ × Phase → ℝ) (t : ℝ) (z : Phase) (F : Pos) :
    fe_Psi φ (t, z, F) = fe_Psi φ (t, z, 0) + fe_Xi φ (t, z, F) := by
  unfold fe_Psi fe_Xi
  rw [← map_add]
  congr 1
  ext <;> simp

/-- The time-integrand of the Newton identity along a good trajectory integrates to zero over `(0,T)`. -/
lemma fe_time_zero (ζ : ℝ → ℝ) (β : ℝ) (hζ : Cutoff ζ) {T : ℝ} {φ : ℝ × Phase → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ioo 0 T ×ˢ (univ : Set Phase)) (hT : 0 < T) {N : ℕ} (hN0 : 0 < N)
    (Z : Config N) (hZ : Z ∈ goodInitial ζ β) :
    ∫ t in Ioo 0 T, fe_Psi φ (t, particleFlow ζ β t Z ⟨0, hN0⟩,
      newtonForce ζ β (particleFlow ζ β t Z) ⟨0, hN0⟩) = 0 := by
  have hN1 : 1 ≤ N := hN0
  obtain ⟨Cφ, R, hC0, hR0, hCφ, hRz, hnz⟩ := fe_supp_facts hφ hs
  set g : ℝ → ℝ := fun t => fe_Psi φ (t, particleFlow ζ β t Z ⟨0, hN0⟩,
      newtonForce ζ β (particleFlow ζ β t Z) ⟨0, hN0⟩) with hg
  have hd : ∀ t, HasDerivAt (fun s => φ (s, particleFlow ζ β s Z ⟨0, hN0⟩)) (g t) t :=
    fun t => fe_hasDeriv hφ hZ ⟨0, hN0⟩ t
  have hgb : ∀ t, ‖g t‖ ≤ Cφ * (1 + R + 8 / coreRadius β N ^ 2) := by
    intro t
    refine (fe_Psi_bound hC0 hR0 hCφ hRz _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    linarith [fe_force_bound ζ β hζ hN0 (particleFlow ζ β t Z)]
  have hgm : Measurable g := by
    have hz : Measurable (fun t : ℝ => particleFlow ζ β t Z ⟨0, hN0⟩) :=
      (measurable_pi_apply _).comp ((tag_flow_meas ζ hζ β hN1).comp (measurable_id.prodMk measurable_const))
    have hF : Measurable (fun t : ℝ => newtonForce ζ β (particleFlow ζ β t Z) ⟨0, hN0⟩) :=
      (fe_force_meas ζ β hζ hN0).comp ((tag_flow_meas ζ hζ β hN1).comp (measurable_id.prodMk measurable_const))
    exact (fe_Psi_cont hφ).measurable.comp (measurable_id.prodMk (hz.prodMk hF))
  have hII : IntervalIntegrable g volume (-1) (T + 1) :=
    (intervalIntegrable_const (c := Cφ * (1 + R + 8 / coreRadius β N ^ 2))).mono_fun' hgm.aestronglyMeasurable
      (ae_of_all _ fun t => hgb t)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hII
  have h1 : φ (T + 1, particleFlow ζ β (T + 1) Z ⟨0, hN0⟩) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have : T + 1 < T := (hsub h).1.2
    linarith
  have h0 : φ (-1, particleFlow ζ β (-1) Z ⟨0, hN0⟩) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have : (0 : ℝ) < -1 := (hsub h).1.1
    linarith
  have hint0 : ∫ t in (-1 : ℝ)..(T + 1), g t = 0 := by
    rw [hFTC]
    simp only [h1, h0, sub_zero]
  have hsub2 : Ioo 0 T ⊆ Ioc (-1) (T + 1) := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hdiff : ∀ x ∈ Ioc (-1 : ℝ) (T + 1) \ Ioo 0 T, g x = 0 := by
    intro x hx
    have hnot : x ∉ Ioo 0 T := hx.2
    have hpt : (x, particleFlow ζ β x Z ⟨0, hN0⟩) ∉ tsupport φ := fun h => hnot (hsub h).1
    show fe_Psi φ (x, particleFlow ζ β x Z ⟨0, hN0⟩, newtonForce ζ β (particleFlow ζ β x Z) ⟨0, hN0⟩) = 0
    unfold fe_Psi
    rw [hnz _ hpt]
    rfl
  have hset : ∫ t in Ioc (-1 : ℝ) (T + 1), g t = ∫ t in Ioo 0 T, g t :=
    setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc hsub2 hdiff
  rw [intervalIntegral.integral_of_le (by linarith : (-1 : ℝ) ≤ T + 1)] at hint0
  rw [← hset]
  exact hint0

/-- Time-dependent pieces of the identity (all integrals over the product law or the first marginal). -/
noncomputable def fe_GG (ζ : ℝ → ℝ) (β : ℝ) (φ : ℝ × Phase → ℝ) (f : ℝ → Phase → ℝ) {N : ℕ} (hN0 : 0 < N)
    (t : ℝ) : ℝ :=
  ∫ Z : Config N, fe_Psi φ (t, particleFlow ζ β t Z ⟨0, hN0⟩, newtonForce ζ β (particleFlow ζ β t Z) ⟨0, hN0⟩)
    ∂(productLaw f 0 N)

noncomputable def fe_AA (ζ : ℝ → ℝ) (β : ℝ) (φ : ℝ × Phase → ℝ) (f : ℝ → Phase → ℝ) {N : ℕ} (hN0 : 0 < N)
    (t : ℝ) : ℝ :=
  ∫ z, fe_Psi φ (t, z, 0) ∂(firstMarginal (N := N) ζ β f t hN0)

noncomputable def fe_BB (ζ : ℝ → ℝ) (β : ℝ) (φ : ℝ × Phase → ℝ) (f : ℝ → Phase → ℝ) {N : ℕ} (hN0 : 0 < N)
    (t : ℝ) : ℝ :=
  ∫ z, fe_Xi φ (t, z, fluxField (N := N) ζ β f t hN0 z.1) ∂(firstMarginal (N := N) ζ β f t hN0)

noncomputable def fe_II (φ : ℝ × Phase → ℝ) (J : ℝ → Phase → Pos) (t : ℝ) : ℝ :=
  ∫ z, fe_Xi φ (t, z, J t z) ∂(volume : Measure Phase)

lemma fe_norm_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (g : α → ℝ) (C : ℝ)
    (h : ∀ x, ‖g x‖ ≤ C) : ‖∫ x, g x ∂μ‖ ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := C) (ae_of_all _ h)
  simpa using this

lemma fe_flux_meas_base (ζ : ℝ → ℝ) (β : ℝ) (hζ : Cutoff ζ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN1 : 1 ≤ N) (hN0 : 0 < N) (t : ℝ) :
    Measurable (fun x : Pos => fluxField (N := N) ζ β f t hN0 x) := by
  have hH : Measurable (fun p : ℝ × Pos => fe_H ζ β f hN0 p.1 p.2) := by
    exact (fe_H_sm ζ β hζ hf hN1 hN0).measurable
  have hc : Measurable (fun x : Pos => ((t, x) : ℝ × Pos)) := by
    exact measurable_const.prodMk measurable_id
  have key : (fun x : Pos => fluxField (N := N) ζ β f t hN0 x) = fun x => fe_H ζ β f hN0 t x := by
    funext x
    exact fe_fluxField_eq_base ζ β hζ hf hN1 hN0 t x
  rw [key]
  have hcomp : Measurable (fun x : Pos => fe_H ζ β f hN0 (t, x).1 (t, x).2) := hH.comp hc
  exact hcomp

lemma fe_AA_eq (ζ : ℝ → ℝ) (β : ℝ) (hζ : Cutoff ζ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN1 : 1 ≤ N) (hN0 : 0 < N) (φ : ℝ × Phase → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    fe_AA ζ β φ f hN0 t = ∫ Z : Config N, fe_Psi φ (t, particleFlow ζ β t Z ⟨0, hN0⟩, 0) ∂(productLaw f 0 N) :=
  fe_int_first_base ζ β hζ hf hN1 hN0 t _ ((fe_Psi_cont hφ).measurable.comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_const)))

lemma fe_BB_eq (ζ : ℝ → ℝ) (β : ℝ) (hζ : Cutoff ζ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C₀ c₀ f) {N : ℕ} (hN1 : 1 ≤ N) (hN0 : 0 < N) (φ : ℝ × Phase → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    fe_BB ζ β φ f hN0 t = ∫ Z : Config N, fe_Xi φ (t, particleFlow ζ β t Z ⟨0, hN0⟩,
      fe_H ζ β f hN0 t (particleFlow ζ β t Z ⟨0, hN0⟩).1) ∂(productLaw f 0 N) := by
  have hgm : Measurable (fun z : Phase => fe_Xi φ (t, z, fluxField (N := N) ζ β f t hN0 z.1)) :=
    (fe_Xi_cont hφ).measurable.comp (measurable_const.prodMk
      (measurable_id.prodMk ((fe_flux_meas_base ζ β hζ hf hN1 hN0 t).comp measurable_fst)))
  unfold fe_BB
  rw [fe_int_first_base ζ β hζ hf hN1 hN0 t _ hgm]
  congr 1
  funext Z
  rw [fe_fluxField_eq_base ζ β hζ hf hN1 hN0]

lemma fe_Psi_bd_F {φ : ℝ × Phase → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) {N : ℕ} (hN0 : 0 < N)
    (ζ : ℝ → ℝ) (β : ℝ) (hζ : Cutoff ζ) (t : ℝ) (Z : Config N) (Cφ R Cf : ℝ) (hC0 : 0 ≤ Cφ) (hR0 : 0 ≤ R)
    (hCf0 : 0 ≤ Cf) (hCφ : ∀ p w, ‖fderiv ℝ φ p w‖ ≤ Cφ * ‖w‖)
    (hRz : ∀ (t : ℝ) (z : Phase), R < ‖z.2‖ → ∀ (w : ℝ × Phase), fderiv ℝ φ (t, z) w = 0) :
    ‖fe_Psi φ (t, particleFlow ζ β t Z ⟨0, hN0⟩, newtonForce ζ β (particleFlow ζ β t Z) ⟨0, hN0⟩)‖ ≤
      Cφ * (1 + R + 8 / coreRadius β N ^ 2 + Cf) := by
  refine (fe_Psi_bound hC0 hR0 hCφ hRz _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  linarith [fe_force_bound ζ β hζ hN0 (particleFlow ζ β t Z)]

set_option maxHeartbeats 700000 in
/-- `F8`: the equation in `D'` for the flux `J`, from the representation `flx_Rep` at each time. -/
theorem flx_F8_proofG (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f)
    (hF6 : flx_F6StmtG ζ β T Cls)
    (f : ℝ → Phase → ℝ) (hfC : Cls f) (N : ℕ) (hN : 2 ≤ N) (J : ℝ → Phase → Pos)
    (hJ : ∀ t ∈ Icc 0 T, flx_Rep ζ β f N hN t (J t)) :
    flx_Eq ζ β T f N hN J := by
  have hf := hCls f hfC
  intro φ hφ hs hsub
  have hT : 0 < T := hf.T_pos
  have hN0 : 0 < N := by omega
  have hN1 : 1 ≤ N := by omega
  obtain ⟨Cφ, R, hC0, hR0, hCφ, hRz, hnz⟩ := fe_supp_facts hφ hs
  obtain ⟨C, hC, hbd⟩ := hF6
  have hMρ : 0 ≤ C * (1 + (N : ℝ) ^ (1 / 2 : ℝ) * likelihoodScale N) :=
    mul_nonneg hC.le (add_nonneg zero_le_one (mul_nonneg (by positivity) (by unfold likelihoodScale; positivity)))
  obtain ⟨Cf, hCf0, hCf⟩ : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ t ∈ Icc 0 T, ∀ x : Pos,
      ‖fluxField (N := N) ζ β f t hN0 x‖ ≤ Cf := by
    refine ⟨C * (1 + (N : ℝ) ^ (1 / 2 : ℝ) * likelihoodScale N) * (3 * volume.real (Metric.ball (0 : Pos) 1) * 1) + 1,
      add_nonneg (mul_nonneg hMρ (mul_nonneg (mul_nonneg (by norm_num) measureReal_nonneg) zero_le_one)) zero_le_one,
      fun t ht x => ?_⟩
    haveI := flx_prob_base ζ hζ β hf hN1 ht
    haveI : IsProbabilityMeasure (firstMarginal (N := N) ζ β f t hN0) := by
      unfold firstMarginal
      exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply _).aemeasurable).mpr inferInstance
    exact fe_field_unif (firstMarginal (N := N) ζ β f t hN0) hMρ (flx_M_ac ζ hζ β hf hN0 t)
      (hbd f hfC N hN t ht).2 x
  have hvol : 0 ≤ volume.real (Metric.ball (0 : Pos) 1) := measureReal_nonneg
  have hc8 : 0 ≤ 8 / coreRadius β N ^ 2 := by positivity
  haveI := tag_productLaw_probB hf N
  set Bm : ℝ := Cφ * (1 + R + 8 / coreRadius β N ^ 2 + Cf) with hBm
  have hBmpos : 0 ≤ Bm := mul_nonneg hC0 (by
    have : 0 ≤ 8 / coreRadius β N ^ 2 := by positivity
    linarith)
  have hGb : ∀ t (Z : Config N), ‖fe_Psi φ (t, particleFlow ζ β t Z ⟨0, hN0⟩,
      newtonForce ζ β (particleFlow ζ β t Z) ⟨0, hN0⟩)‖ ≤ Bm :=
    fun t Z => fe_Psi_bd_F hφ hs hN0 ζ β hζ t Z Cφ R Cf hC0 hR0 hCf0 hCφ hRz
  have hAb : ∀ t (z : Phase), ‖fe_Psi φ (t, z, 0)‖ ≤ Bm := by
    intro t z
    refine (fe_Psi_bound hC0 hR0 hCφ hRz _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    simp only [norm_zero, add_zero]
    have : 0 ≤ 8 / coreRadius β N ^ 2 := by positivity
    linarith
  have hBb : ∀ t ∈ Icc 0 T, ∀ z : Phase, ‖fe_Xi φ (t, z, fluxField (N := N) ζ β f t hN0 z.1)‖ ≤ Bm := by
    intro t ht z
    refine (fe_Xi_bound hC0 hCφ _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    have : 0 ≤ 8 / coreRadius β N ^ 2 := by positivity
    linarith [hCf t ht z.1]
  have hGN : ∀ t, ‖fe_GG ζ β φ f hN0 t‖ ≤ Bm := fun t =>
    fe_norm_le _ _ _ (fun Z => hGb t Z)
  have hAN : ∀ t, ‖fe_AA ζ β φ f hN0 t‖ ≤ Bm := fun t => by
    rw [fe_AA_eq ζ β hζ hf hN1 hN0 φ hφ t]
    exact fe_norm_le _ _ _ (fun Z => hAb t _)
  have hBN : ∀ t ∈ Icc 0 T, ‖fe_BB ζ β φ f hN0 t‖ ≤ Bm := fun t ht => by
    haveI := flx_prob_base ζ hζ β hf hN1 ht
    haveI : IsProbabilityMeasure (firstMarginal (N := N) ζ β f t hN0) := by
      unfold firstMarginal
      exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply _).aemeasurable).mpr inferInstance
    exact fe_norm_le _ _ _ (fun z => hBb t ht z)
  -- measurability in time
  have hJoint : Measurable (fun p : ℝ × Config N => particleFlow ζ β p.1 p.2) := tag_flow_meas ζ hζ β hN1
  have hz0J : Measurable (fun p : ℝ × Config N => particleFlow ζ β p.1 p.2 ⟨0, hN0⟩) := fe_gflow ζ β hζ hN1 hN0
  have hF0J : Measurable (fun p : ℝ × Config N => newtonForce ζ β (particleFlow ζ β p.1 p.2) ⟨0, hN0⟩) :=
    (fe_force_meas ζ β hζ hN0).comp hJoint
  have hq1 : Measurable (fun p : ℝ × Config N => (p.1, (particleFlow ζ β p.1 p.2 ⟨0, hN0⟩,
      newtonForce ζ β (particleFlow ζ β p.1 p.2) ⟨0, hN0⟩))) :=
    measurable_fst.prodMk (hz0J.prodMk hF0J)
  have hGJ : Measurable (fun p : ℝ × Config N => fe_Psi φ (p.1, particleFlow ζ β p.1 p.2 ⟨0, hN0⟩,
      newtonForce ζ β (particleFlow ζ β p.1 p.2) ⟨0, hN0⟩)) :=
    (fe_Psi_cont hφ).measurable.comp hq1
  have hq2 : Measurable (fun p : ℝ × Config N => (p.1, (particleFlow ζ β p.1 p.2 ⟨0, hN0⟩, (0 : Pos)))) :=
    measurable_fst.prodMk (hz0J.prodMk measurable_const)
  have hAJ : Measurable (fun p : ℝ × Config N => fe_Psi φ (p.1, particleFlow ζ β p.1 p.2 ⟨0, hN0⟩, 0)) :=
    (fe_Psi_cont hφ).measurable.comp hq2
  have hGm0 : StronglyMeasurable (fun t : ℝ => ∫ Z : Config N, fe_Psi φ (t, particleFlow ζ β t Z ⟨0, hN0⟩,
      newtonForce ζ β (particleFlow ζ β t Z) ⟨0, hN0⟩) ∂(productLaw f 0 N)) :=
    hGJ.stronglyMeasurable.integral_prod_right'
  have hGm : StronglyMeasurable (fe_GG ζ β φ f hN0) := hGm0
  have hAm0 : StronglyMeasurable (fun t : ℝ => ∫ Z : Config N, fe_Psi φ (t, particleFlow ζ β t Z ⟨0, hN0⟩, 0)
      ∂(productLaw f 0 N)) := hAJ.stronglyMeasurable.integral_prod_right'
  have hAm : StronglyMeasurable (fe_AA ζ β φ f hN0) := by
    have key : fe_AA ζ β φ f hN0 = fun t => ∫ Z : Config N, fe_Psi φ (t, particleFlow ζ β t Z ⟨0, hN0⟩, 0)
        ∂(productLaw f 0 N) := funext fun t => fe_AA_eq ζ β hζ hf hN1 hN0 φ hφ t
    rw [key]
    exact hAm0
  have hHm : Measurable (fun p : ℝ × Pos => fe_H ζ β f hN0 p.1 p.2) := by
    exact (fe_H_sm ζ β hζ hf hN1 hN0).measurable
  have hz0x : Measurable (fun p : ℝ × Config N => (particleFlow ζ β p.1 p.2 ⟨0, hN0⟩).1) := by
    exact measurable_fst.comp hz0J
  have hpair : Measurable (fun p : ℝ × Config N => ((p.1, (particleFlow ζ β p.1 p.2 ⟨0, hN0⟩).1) : ℝ × Pos)) := by
    exact measurable_fst.prodMk hz0x
  have hH1' := hHm.comp hpair
  have hH1 : Measurable (fun p : ℝ × Config N => fe_H ζ β f hN0 p.1 (particleFlow ζ β p.1 p.2 ⟨0, hN0⟩).1) := hH1'
  have hq3 : Measurable (fun p : ℝ × Config N => (p.1, (particleFlow ζ β p.1 p.2 ⟨0, hN0⟩,
      fe_H ζ β f hN0 p.1 (particleFlow ζ β p.1 p.2 ⟨0, hN0⟩).1))) :=
    measurable_fst.prodMk (hz0J.prodMk hH1)
  have hBJ : Measurable (fun p : ℝ × Config N => fe_Xi φ (p.1, particleFlow ζ β p.1 p.2 ⟨0, hN0⟩,
      fe_H ζ β f hN0 p.1 (particleFlow ζ β p.1 p.2 ⟨0, hN0⟩).1)) :=
    (fe_Xi_cont hφ).measurable.comp hq3
  have hBm0 : StronglyMeasurable (fun t : ℝ => ∫ Z : Config N, fe_Xi φ (t, particleFlow ζ β t Z ⟨0, hN0⟩,
      fe_H ζ β f hN0 t (particleFlow ζ β t Z ⟨0, hN0⟩).1) ∂(productLaw f 0 N)) :=
    hBJ.stronglyMeasurable.integral_prod_right'
  have hBm' : StronglyMeasurable (fe_BB ζ β φ f hN0) := by
    have key : fe_BB ζ β φ f hN0 = fun t => ∫ Z : Config N, fe_Xi φ (t, particleFlow ζ β t Z ⟨0, hN0⟩,
        fe_H ζ β f hN0 t (particleFlow ζ β t Z ⟨0, hN0⟩).1) ∂(productLaw f 0 N) :=
      funext fun t => fe_BB_eq ζ β hζ hf hN1 hN0 φ hφ t
    rw [key]
    exact hBm0
  -- integrability on (0,T)
  have hAint : IntegrableOn (fe_AA ζ β φ f hN0) (Ioo 0 T) :=
    fe_intOn hAm (fun t _ => (hAN t))
  have hGint : IntegrableOn (fe_GG ζ β φ f hN0) (Ioo 0 T) :=
    fe_intOn hGm (fun t _ => hGN t)
  have hBint : IntegrableOn (fe_BB ζ β φ f hN0) (Ioo 0 T) :=
    fe_intOn hBm' (fun t ht => hBN t (Ioo_subset_Icc_self ht))
  have hpt : ∀ t ∈ Icc 0 T, fe_GG ζ β φ f hN0 t = fe_AA ζ β φ f hN0 t + fe_BB ζ β φ f hN0 t + fe_II φ J t :=
    fun t ht => fe_pt ζ β hζ hf hN φ hφ hs J t ht (hJ t ht)
  have hIIint : IntegrableOn (fe_II φ J) (Ioo 0 T) := by
    refine ((hGint.sub hAint).sub hBint).congr_fun (fun t ht => ?_) measurableSet_Ioo
    have := hpt t (Ioo_subset_Icc_self ht)
    show fe_GG ζ β φ f hN0 t - fe_AA ζ β φ f hN0 t - fe_BB ζ β φ f hN0 t = fe_II φ J t
    linarith
  -- the Fubini step
  have hzero : ∫ t in Ioo 0 T, fe_GG ζ β φ f hN0 t = 0 := by
    haveI : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp [Measure.restrict_apply_univ, Real.volume_Ioo]⟩
    have hint : Integrable (Function.uncurry fun (t : ℝ) (Z : Config N) => fe_Psi φ (t,
        particleFlow ζ β t Z ⟨0, hN0⟩, newtonForce ζ β (particleFlow ζ β t Z) ⟨0, hN0⟩))
        ((volume.restrict (Ioo 0 T)).prod (productLaw f 0 N)) :=
      fe_int_bdd hGJ Bm (fun p => hGb p.1 p.2)
    have hswap := integral_integral_swap (μ := volume.restrict (Ioo 0 T)) (ν := productLaw f 0 N) hint
    have hz : (fun Z : Config N => ∫ t in Ioo 0 T, fe_Psi φ (t, particleFlow ζ β t Z ⟨0, hN0⟩,
        newtonForce ζ β (particleFlow ζ β t Z) ⟨0, hN0⟩)) =ᵐ[productLaw f 0 N] fun _ => (0 : ℝ) :=
      (fe_good_ae_base ζ hζ β hf hN1).mono fun Z hZ => fe_time_zero ζ β hζ hφ hs hsub hT hN0 Z hZ
    rw [integral_congr_ae hz] at hswap
    simpa [fe_GG] using hswap
  -- assembly
  have hI1eq : ∀ t ∈ Icc 0 T, ∫ z, fderiv ℝ φ (t, z) (1, (z.2, fluxField (N := N) ζ β f t hN0 z.1))
      ∂(firstMarginal (N := N) ζ β f t hN0) = fe_AA ζ β φ f hN0 t + fe_BB ζ β φ f hN0 t := by
    intro t ht
    haveI := flx_prob_base ζ hζ β hf hN1 ht
    haveI : IsProbabilityMeasure (firstMarginal (N := N) ζ β f t hN0) := by
      unfold firstMarginal
      exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply _).aemeasurable).mpr inferInstance
    have hA1 : Measurable (fun z : Phase => fe_Psi φ (t, z, 0)) :=
      (fe_Psi_cont hφ).measurable.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    have hB1 : Measurable (fun z : Phase => fe_Xi φ (t, z, fluxField (N := N) ζ β f t hN0 z.1)) :=
      (fe_Xi_cont hφ).measurable.comp (measurable_const.prodMk
        (measurable_id.prodMk ((fe_flux_meas_base ζ β hζ hf hN1 hN0 t).comp measurable_fst)))
    unfold fe_AA fe_BB
    rw [← integral_add (fe_int_bdd hA1 Bm (fun z => hAb t z)) (fe_int_bdd hB1 Bm (fun z => hBb t ht z))]
    congr 1
    funext z
    exact fe_Psi_split2 φ t z _
  have hI1int : IntegrableOn (fun t => ∫ z, fderiv ℝ φ (t, z) (1, (z.2, fluxField (N := N) ζ β f t hN0 z.1))
      ∂(firstMarginal (N := N) ζ β f t hN0)) (Ioo 0 T) :=
    (hAint.add hBint).congr_fun (fun t ht => (hI1eq t (Ioo_subset_Icc_self ht)).symm) measurableSet_Ioo
  refine ⟨hI1int, hIIint, ?_⟩
  have e1 : ∫ t in Ioo 0 T, ∫ z, fderiv ℝ φ (t, z) (1, (z.2, fluxField (N := N) ζ β f t hN0 z.1))
      ∂(firstMarginal (N := N) ζ β f t hN0) = ∫ t in Ioo 0 T, (fe_AA ζ β φ f hN0 t + fe_BB ζ β φ f hN0 t) :=
    setIntegral_congr_fun measurableSet_Ioo (fun t ht => hI1eq t (Ioo_subset_Icc_self ht))
  have e2 : ∫ t in Ioo 0 T, (fe_AA ζ β φ f hN0 t + fe_BB ζ β φ f hN0 t) =
      (∫ t in Ioo 0 T, fe_AA ζ β φ f hN0 t) + ∫ t in Ioo 0 T, fe_BB ζ β φ f hN0 t :=
    integral_add hAint hBint
  have e3 : ∫ t in Ioo 0 T, fe_GG ζ β φ f hN0 t = ∫ t in Ioo 0 T,
      (fe_AA ζ β φ f hN0 t + fe_BB ζ β φ f hN0 t + fe_II φ J t) :=
    setIntegral_congr_fun measurableSet_Ioo (fun t ht => hpt t (Ioo_subset_Icc_self ht))
  have e4 : ∫ t in Ioo 0 T, (fe_AA ζ β φ f hN0 t + fe_BB ζ β φ f hN0 t + fe_II φ J t) =
      (∫ t in Ioo 0 T, fe_AA ζ β φ f hN0 t) + (∫ t in Ioo 0 T, fe_BB ζ β φ f hN0 t) +
        ∫ t in Ioo 0 T, fe_II φ J t := by
    exact (integral_add (hAint.add hBint) hIIint).trans (congrArg₂ (· + ·) (integral_add hAint hBint) rfl)
  have e5 : ∫ t in Ioo 0 T, (∫ z, fderiv ℝ φ (t, z) (0, (0, J t z))) = ∫ t in Ioo 0 T, fe_II φ J t := rfl
  rw [e5, e1, e2]
  linarith [e3, e4, hzero]

/-- F8 for `ChaosData` (corollary of `flx_F8_proofG`). -/
theorem flx_F8_proof (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hF6 : flx_F6Stmt ζ β T pad C₀ c₀)
    (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (N : ℕ) (hN : 2 ≤ N) (J : ℝ → Phase → Pos)
    (hJ : ∀ t ∈ Icc 0 T, flx_Rep ζ β f N hN t (J t)) :
    flx_Eq ζ β T f N hN J :=
  flx_F8_proofG ζ hζ β hβ T pad C₀ c₀ (ChaosData T pad C₀ c₀) (fun _ h => h.toBaseData)
    ((flx_F6Stmt_iff ζ β T pad C₀ c₀).1 hF6) f hf N hN J hJ

/-- Corollary of `fe_flux_meas_base` for `ChaosData` (used by modules outside the flux chain). -/
lemma fe_flux_meas (ζ : ℝ → ℝ) (β : ℝ) (hζ : Cutoff ζ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN1 : 1 ≤ N) (hN0 : 0 < N) (t : ℝ) :
    Measurable (fun x : Pos => fluxField (N := N) ζ β f t hN0 x) :=
  fe_flux_meas_base (ζ := ζ) (β := β) (hζ := hζ) (T := T) (pad := pad) (C₀ := C₀) (c₀ := c₀) (f := f) (hf := hf.toBaseData) (N := N) (hN1 := hN1) (hN0 := hN0) (t := t)

/-- Corollary of `fe_fluxField_eq_base` for `ChaosData` (used by modules outside the flux chain). -/
lemma fe_fluxField_eq (ζ : ℝ → ℝ) (β : ℝ) (hζ : Cutoff ζ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN1 : 1 ≤ N) (hN0 : 0 < N) (t : ℝ) (x : Pos) :
    fluxField (N := N) ζ β f t hN0 x = fe_H ζ β f hN0 t x :=
  fe_fluxField_eq_base (ζ := ζ) (β := β) (hζ := hζ) (T := T) (pad := pad) (C₀ := C₀) (c₀ := c₀) (f := f) (hf := hf.toBaseData) (N := N) (hN1 := hN1) (hN0 := hN0) (t := t) (x := x)

/-- Corollary of `fe_int_first_base` for `ChaosData` (used by modules outside the flux chain). -/
lemma fe_int_first (ζ : ℝ → ℝ) (β : ℝ) (hζ : Cutoff ζ) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN1 : 1 ≤ N) (hN0 : 0 < N) (t : ℝ) (g : Phase → ℝ)
    (hg : Measurable g) :
    ∫ z, g z ∂(firstMarginal (N := N) ζ β f t hN0) =
      ∫ Z : Config N, g (particleFlow ζ β t Z ⟨0, hN0⟩) ∂(productLaw f 0 N) :=
  fe_int_first_base (ζ := ζ) (β := β) (hζ := hζ) (T := T) (pad := pad) (C₀ := C₀) (c₀ := c₀) (f := f) (hf := hf.toBaseData) (N := N) (hN1 := hN1) (hN0 := hN0) (t := t) (g := g) (hg := hg)

end ChaosF.Proofs

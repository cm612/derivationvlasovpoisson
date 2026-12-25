module

public import ChaosF.Final.Proofs.SmcXEqB
public import ChaosF.Final.Proofs.SmcXDefs

/-! # Part F, flux correction (F8): the equation in `D'` (`smx_F8_proof`).

For a smooth compactly supported test `phi`, the derivative of `phi(t, Z_1(t))` along the Newton flow is
`Dphi(1,(V_1, F_1))`; its expectation vanishes after integration over `(0,T)` (fundamental theorem, Fubini). The
pointwise identity `E[Dphi(t,Z_1(t))(1,(V_1,F_1))] = int Dphi(1,(z.2,0)) dg + int Dphi(0,(0,fluxField)) dg +
int Dphi(0,(0,J_t)) dz` comes from the representation `smx_Rep` and the exchangeability of the particles.
The hypothesis `hF6` (second clause: spatial density bounded uniformly in `t`) gives a uniform bound of `fluxField`. -/

@[expose] public section

namespace ChaosF.Proofs.SmcX

open MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal ContDiff

/-- `Psi(t,z,F) = Dphi(t,z)(1,(z.2,F))`. -/
noncomputable def smx_e_Psi (φ : ℝ × Phase → ℝ) (q : ℝ × Phase × Pos) : ℝ :=
  fderiv ℝ φ (q.1, q.2.1) (1, (q.2.1.2, q.2.2))

/-- `Xi(t,z,H) = Dphi(t,z)(0,(0,H))`. -/
noncomputable def smx_e_Xi (φ : ℝ × Phase → ℝ) (q : ℝ × Phase × Pos) : ℝ :=
  fderiv ℝ φ (q.1, q.2.1) (0, (0, q.2.2))

lemma smx_e_Psi_cont {φ : ℝ × Phase → ℝ} (hφ : ContDiff ℝ ∞ φ) : Continuous (smx_e_Psi φ) := by
  have h1 : Continuous fun q : ℝ × Phase × Pos => fderiv ℝ φ (q.1, q.2.1) :=
    (hφ.continuous_fderiv (by simp)).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h2 : Continuous fun q : ℝ × Phase × Pos => ((1 : ℝ), (q.2.1.2, q.2.2)) := by fun_prop
  exact h1.clm_apply h2

lemma smx_e_Xi_cont {φ : ℝ × Phase → ℝ} (hφ : ContDiff ℝ ∞ φ) : Continuous (smx_e_Xi φ) := by
  have h1 : Continuous fun q : ℝ × Phase × Pos => fderiv ℝ φ (q.1, q.2.1) :=
    (hφ.continuous_fderiv (by simp)).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h2 : Continuous fun q : ℝ × Phase × Pos => ((0 : ℝ), ((0 : Pos), q.2.2)) := by fun_prop
  exact h1.clm_apply h2

/-- Support facts of the test function: the derivative is bounded, and vanishes off a velocity ball `R`
and outside `tsupport`. -/
lemma smx_e_supp_facts {φ : ℝ × Phase → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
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

lemma smx_e_Psi_bound {φ : ℝ × Phase → ℝ} {Cφ R : ℝ} (hC0 : 0 ≤ Cφ) (hR0 : 0 ≤ R)
    (hCφ : ∀ p w, ‖fderiv ℝ φ p w‖ ≤ Cφ * ‖w‖)
    (hR : ∀ (t : ℝ) (z : Phase), R < ‖z.2‖ → ∀ w, fderiv ℝ φ (t, z) w = 0) (q : ℝ × Phase × Pos) :
    ‖smx_e_Psi φ q‖ ≤ Cφ * (1 + R + ‖q.2.2‖) := by
  unfold smx_e_Psi
  by_cases h : ‖q.2.1.2‖ ≤ R
  · refine (hCφ _ _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    have hv := norm_nonneg q.2.2
    have hv' := norm_nonneg q.2.1.2
    rw [Prod.norm_def, Prod.norm_def, norm_one]
    refine max_le ?_ (max_le ?_ ?_) <;> linarith
  · rw [hR _ _ (not_le.mp h)]
    simp only [norm_zero]
    exact mul_nonneg hC0 (by linarith [norm_nonneg q.2.2])

lemma smx_e_Xi_bound {φ : ℝ × Phase → ℝ} {Cφ : ℝ} (hC0 : 0 ≤ Cφ)
    (hCφ : ∀ p w, ‖fderiv ℝ φ p w‖ ≤ Cφ * ‖w‖) (q : ℝ × Phase × Pos) :
    ‖smx_e_Xi φ q‖ ≤ Cφ * ‖q.2.2‖ := by
  unfold smx_e_Xi
  refine (hCφ _ _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  simp [Prod.norm_def]

lemma smx_e_Psi_split (φ : ℝ × Phase → ℝ) (q : ℝ × Phase × Pos) :
    smx_e_Psi φ q = smx_e_Psi φ (q.1, q.2.1, 0) + inner ℝ (smx_e_psi φ q.1 q.2.1) q.2.2 := by
  show fderiv ℝ φ (q.1, q.2.1) (1, (q.2.1.2, q.2.2)) =
    fderiv ℝ φ (q.1, q.2.1) (1, (q.2.1.2, 0)) + inner ℝ (smx_e_psi φ q.1 q.2.1) q.2.2
  rw [smx_e_psi_inner, ← map_add]
  congr 1
  ext <;> simp

lemma smx_e_gflow (β : ℝ) (K : Pos → Pos) {CK ε : ℝ} (hK : smx_Force ε CK K) {N : ℕ} (hN1 : 1 ≤ N) (hN0 : 0 < N) :
    Measurable (fun p : ℝ × Config N => General.flow K p.1 p.2 ⟨0, hN0⟩) :=
  (measurable_pi_apply _).comp (smx_flow_joint hK hN1)

lemma smx_e_force_meas (β : ℝ) (K : Pos → Pos) {CK ε : ℝ} (hK : smx_Force ε CK K) {N : ℕ} (hN0 : 0 < N) :
    Measurable (fun Y : Config N => CoulombCutoff.particleForce K Y ⟨0, hN0⟩) := by
  have hε : 0 < ε := hK.pos
  unfold CoulombCutoff.particleForce
  have hsum : Measurable (fun Y : Config N => ∑ j ∈ Finset.univ.erase (⟨0, hN0⟩ : Fin N),
      K ((Y ⟨0, hN0⟩).1 - (Y j).1)) :=
    Finset.measurable_sum _ (fun j _ => (smx_r_cf_meas hK).comp ((measurable_fst.comp
      (measurable_pi_apply _)).sub (measurable_fst.comp (measurable_pi_apply _))))
  exact hsum.const_smul ((N : ℝ)⁻¹)

lemma smx_e_force_bound (β : ℝ) (K : Pos → Pos) {CK ε : ℝ} (hK : smx_Force ε CK K) {N : ℕ} (hN0 : 0 < N) (Y : Config N) :
    ‖CoulombCutoff.particleForce K Y ⟨0, hN0⟩‖ ≤ CK / ε ^ 2 := by
  have hε : 0 < ε := hK.pos
  have hc0 : 0 ≤ CK / ε ^ 2 := (norm_nonneg _).trans (hK.bound 0)
  unfold CoulombCutoff.particleForce
  rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹)]
  have hS : ‖∑ j ∈ Finset.univ.erase (⟨0, hN0⟩ : Fin N),
      K ((Y ⟨0, hN0⟩).1 - (Y j).1)‖ ≤ (N : ℝ) * (CK / ε ^ 2) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _ => smx_r_cf_bound hK _)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.erase (⟨0, hN0⟩ : Fin N)).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_erase_le).trans (by simp)
    exact mul_le_mul_of_nonneg_right hcard hc0
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
  calc (N : ℝ)⁻¹ * _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (CK / ε ^ 2)) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = CK / ε ^ 2 := by field_simp

/-- The flux field at time `t` as a jointly measurable function of `(t,x)`. -/
noncomputable def smx_e_H (K : Pos → Pos) (f : ℝ → Phase → ℝ) {N : ℕ} (hN0 : 0 < N) (t : ℝ) (x : Pos) : Pos :=
  ∫ Z : Config N, CoulombCutoff.coulombKernel 1 (x - (General.flow K t Z ⟨0, hN0⟩).1) ∂(productLaw f 0 N)

lemma smx_e_H_sm (β : ℝ) (K : Pos → Pos) {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN1 : 1 ≤ N) (hN0 : 0 < N) :
    StronglyMeasurable (fun p : ℝ × Pos => smx_e_H K f hN0 p.1 p.2) := by
  haveI := tag_productLaw_prob hf N
  have hgz : Measurable (fun q : (ℝ × Pos) × Config N => (General.flow K q.1.1 q.2 ⟨0, hN0⟩).1) :=
    (measurable_fst.comp (smx_e_gflow β K hK hN1 hN0)).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hm : Measurable (fun q : (ℝ × Pos) × Config N =>
      CoulombCutoff.coulombKernel 1 (q.1.2 - (General.flow K q.1.1 q.2 ⟨0, hN0⟩).1)) :=
    smx_r_K_meas.comp ((measurable_snd.comp measurable_fst).sub hgz)
  exact hm.stronglyMeasurable.integral_prod_right'

lemma smx_e_fluxField_eq (β : ℝ) (K : Pos → Pos) {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN1 : 1 ≤ N) (hN0 : 0 < N) (t : ℝ) (x : Pos) :
    General.fluxField (N := N) K f t hN0 x = smx_e_H K f hN0 t x := by
  unfold General.fluxField smx_e_H
  have hm0 : Measurable (fun Z : Config N => General.flow K t Z ⟨0, hN0⟩) :=
    (measurable_pi_apply _).comp (smx_e_flow_meas β hK hN1 t)
  rw [smx_e_first_eq K f t hN1 (smx_e_flow_meas β hK hN1 t) hN0,
    integral_map (f := fun z' : Phase => CoulombCutoff.coulombKernel 1 (x - z'.1)) hm0.aemeasurable
      (smx_r_K_meas.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable]

lemma smx_e_int_first (β : ℝ) (K : Pos → Pos) {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN1 : 1 ≤ N) (hN0 : 0 < N) (t : ℝ) (g : Phase → ℝ)
    (hg : Measurable g) :
    ∫ z, g z ∂(General.firstMarginal (N := N) K f t hN0) =
      ∫ Z : Config N, g (General.flow K t Z ⟨0, hN0⟩) ∂(productLaw f 0 N) := by
  have hm0 : Measurable (fun Z : Config N => General.flow K t Z ⟨0, hN0⟩) :=
    (measurable_pi_apply _).comp (smx_e_flow_meas β hK hN1 t)
  rw [smx_e_first_eq K f t hN1 (smx_e_flow_meas β hK hN1 t) hN0,
    integral_map hm0.aemeasurable hg.aestronglyMeasurable]

lemma smx_e_intOn {F : ℝ → ℝ} {T C : ℝ} (hF : StronglyMeasurable F) (hC : ∀ t ∈ Ioo 0 T, ‖F t‖ ≤ C) :
    IntegrableOn F (Ioo 0 T) :=
  (integrable_const C).mono' hF.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using hC t ht)

/-- The pointwise identity at a fixed time: `E[Dphi(t,Z_1)(1,(V_1,F_1))] = A_t + B_t + int Dphi(0,(0,J_t))`. -/
lemma smx_e_pt (β : ℝ) (K : Pos → Pos) {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN : 2 ≤ N) (φ : ℝ × Phase → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (J : ℝ → Phase → Pos) (t : ℝ) (ht : t ∈ Icc 0 T)
    (hJt : smx_Rep K f N hN t (J t)) :
    ∫ Z : Config N, smx_e_Psi φ (t, General.flow K t Z ⟨0, by omega⟩,
        CoulombCutoff.particleForce K (General.flow K t Z) ⟨0, by omega⟩) ∂(productLaw f 0 N) =
      (∫ z, smx_e_Psi φ (t, z, 0) ∂(General.firstMarginal (N := N) K f t (by omega))) +
      (∫ z, smx_e_Xi φ (t, z, General.fluxField (N := N) K f t (by omega) z.1) ∂(General.firstMarginal (N := N) K f t (by omega))) +
      ∫ z, smx_e_Xi φ (t, z, J t z) ∂(volume : Measure Phase) := by
  have hN0 : 0 < N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN2 : 1 < N := by omega
  haveI := tag_productLaw_prob hf N
  haveI := smx_prob β hK hf hN1 ht
  haveI : IsFiniteMeasure (General.firstMarginal (N := N) K f t hN0) := by unfold General.firstMarginal; infer_instance
  obtain ⟨Cφ, R, hC0, hR0, hCφ, hRz, hnz⟩ := smx_e_supp_facts hφ hs
  obtain ⟨Bψ, hψB⟩ := smx_e_psi_bdd hφ hs
  have hz0 : Measurable (fun Z : Config N => General.flow K t Z ⟨0, hN0⟩) :=
    (measurable_pi_apply _).comp (smx_e_flow_meas β hK hN1 t)
  have hF0 : Measurable (fun Z : Config N => CoulombCutoff.particleForce K (General.flow K t Z) ⟨0, hN0⟩) :=
    (smx_e_force_meas β K hK hN0).comp (smx_e_flow_meas β hK hN1 t)
  have hA : Measurable (fun Z : Config N => smx_e_Psi φ (t, General.flow K t Z ⟨0, hN0⟩, 0)) :=
    (smx_e_Psi_cont hφ).measurable.comp (measurable_const.prodMk (hz0.prodMk measurable_const))
  have hIn : Measurable (fun Z : Config N => inner ℝ (smx_e_psi φ t (General.flow K t Z ⟨0, hN0⟩))
      (CoulombCutoff.particleForce K (General.flow K t Z) ⟨0, hN0⟩)) :=
    ((smx_e_psi_cont hφ t).measurable.comp hz0).inner hF0
  have hAb : ∀ Z : Config N, ‖smx_e_Psi φ (t, General.flow K t Z ⟨0, hN0⟩, 0)‖ ≤ Cφ * (1 + R) := by
    intro Z
    have := smx_e_Psi_bound hC0 hR0 hCφ hRz (t, General.flow K t Z ⟨0, hN0⟩, 0)
    simpa using this
  have hInb : ∀ Z : Config N, ‖inner ℝ (smx_e_psi φ t (General.flow K t Z ⟨0, hN0⟩))
      (CoulombCutoff.particleForce K (General.flow K t Z) ⟨0, hN0⟩)‖ ≤ Bψ * (CK / ε ^ 2) := fun Z =>
    (norm_inner_le_norm _ _).trans (mul_le_mul (hψB t _) (smx_e_force_bound β K hK hN0 _)
      (norm_nonneg _) ((norm_nonneg _).trans (hψB t 0)))
  have hint1 : Integrable (fun Z : Config N => smx_e_Psi φ (t, General.flow K t Z ⟨0, hN0⟩, 0))
      (productLaw f 0 N) := smx_e_int_bdd hA _ hAb
  have hint2 : Integrable (fun Z : Config N => inner ℝ (smx_e_psi φ t (General.flow K t Z ⟨0, hN0⟩))
      (CoulombCutoff.particleForce K (General.flow K t Z) ⟨0, hN0⟩)) (productLaw f 0 N) :=
    smx_e_int_bdd hIn _ hInb
  have hsplit : ∀ Z : Config N, smx_e_Psi φ (t, General.flow K t Z ⟨0, hN0⟩,
      CoulombCutoff.particleForce K (General.flow K t Z) ⟨0, hN0⟩) =
      smx_e_Psi φ (t, General.flow K t Z ⟨0, hN0⟩, 0) + inner ℝ (smx_e_psi φ t (General.flow K t Z ⟨0, hN0⟩))
        (CoulombCutoff.particleForce K (General.flow K t Z) ⟨0, hN0⟩) :=
    fun Z => smx_e_Psi_split φ _
  have hT1 : ∫ z, smx_e_Psi φ (t, z, 0) ∂(General.firstMarginal (N := N) K f t hN0) =
      ∫ Z : Config N, smx_e_Psi φ (t, General.flow K t Z ⟨0, hN0⟩, 0) ∂(productLaw f 0 N) :=
    smx_e_int_first β K hK hf hN1 hN0 t _ ((smx_e_Psi_cont hφ).measurable.comp
      (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
  have hT2 := smx_e_force_pair β hK hf hN2 t (smx_e_psi φ t) (smx_e_psi_cont hφ t).measurable Bψ (hψB t)
  obtain ⟨_, _, hrep⟩ := hJt
  have hR := hrep (smx_e_psi φ t) (smx_e_psi_cont hφ t).measurable ⟨Bψ, hψB t⟩
  have hX : ∫ z, smx_e_Xi φ (t, z, J t z) ∂(volume : Measure Phase) =
      ∫ z, inner ℝ (smx_e_psi φ t z) (J t z) ∂(volume : Measure Phase) :=
    integral_congr_ae (ae_of_all _ fun z => (smx_e_psi_inner φ t z (J t z)).symm)
  have hX2 : ∫ z, smx_e_Xi φ (t, z, General.fluxField (N := N) K f t hN0 z.1) ∂(General.firstMarginal (N := N) K f t hN0) =
      ∫ z, inner ℝ (smx_e_psi φ t z) (General.fluxField (N := N) K f t hN0 z.1) ∂(General.firstMarginal (N := N) K f t hN0) :=
    integral_congr_ae (ae_of_all _ fun z => (smx_e_psi_inner φ t z _).symm)
  rw [integral_congr_ae (ae_of_all _ hsplit), integral_add hint1 hint2, hT1, hT2, hX, hX2]
  linarith [hR]

end ChaosF.Proofs.SmcX

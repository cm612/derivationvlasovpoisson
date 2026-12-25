module

public import ChaosF.Final.Proofs.SmcXEq

@[expose] public section

namespace ChaosF.Proofs.SmcX

open MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal ContDiff

lemma smx_e_Psi_split2 (φ : ℝ × Phase → ℝ) (t : ℝ) (z : Phase) (F : Pos) :
    smx_e_Psi φ (t, z, F) = smx_e_Psi φ (t, z, 0) + smx_e_Xi φ (t, z, F) := by
  unfold smx_e_Psi smx_e_Xi
  rw [← map_add]
  congr 1
  ext <;> simp

/-- The time-integrand of the Newton identity along a good trajectory integrates to zero over `(0,T)`. -/
lemma smx_e_time_zero (β : ℝ) (K : Pos → Pos) {CK ε : ℝ} (hK : smx_Force ε CK K) {T : ℝ} {φ : ℝ × Phase → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ioo 0 T ×ˢ (univ : Set Phase)) (hT : 0 < T) {N : ℕ} (hN0 : 0 < N)
    (Z : Config N) (hZ : Z ∈ General.goodInitial K) :
    ∫ t in Ioo 0 T, smx_e_Psi φ (t, General.flow K t Z ⟨0, hN0⟩,
      CoulombCutoff.particleForce K (General.flow K t Z) ⟨0, hN0⟩) = 0 := by
  have hN1 : 1 ≤ N := hN0
  obtain ⟨Cφ, R, hC0, hR0, hCφ, hRz, hnz⟩ := smx_e_supp_facts hφ hs
  set g : ℝ → ℝ := fun t => smx_e_Psi φ (t, General.flow K t Z ⟨0, hN0⟩,
      CoulombCutoff.particleForce K (General.flow K t Z) ⟨0, hN0⟩) with hg
  have hd : ∀ t, HasDerivAt (fun s => φ (s, General.flow K s Z ⟨0, hN0⟩)) (g t) t :=
    fun t => smx_e_hasDeriv hφ hZ ⟨0, hN0⟩ t
  have hgb : ∀ t, ‖g t‖ ≤ Cφ * (1 + R + CK / ε ^ 2) := by
    intro t
    refine (smx_e_Psi_bound hC0 hR0 hCφ hRz _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    linarith [smx_e_force_bound β K hK hN0 (General.flow K t Z)]
  have hgm : Measurable g := by
    have hz : Measurable (fun t : ℝ => General.flow K t Z ⟨0, hN0⟩) :=
      (measurable_pi_apply _).comp ((smx_flow_joint hK hN1).comp (measurable_id.prodMk measurable_const))
    have hF : Measurable (fun t : ℝ => CoulombCutoff.particleForce K (General.flow K t Z) ⟨0, hN0⟩) :=
      (smx_e_force_meas β K hK hN0).comp ((smx_flow_joint hK hN1).comp (measurable_id.prodMk measurable_const))
    exact (smx_e_Psi_cont hφ).measurable.comp (measurable_id.prodMk (hz.prodMk hF))
  have hII : IntervalIntegrable g volume (-1) (T + 1) :=
    (intervalIntegrable_const (c := Cφ * (1 + R + CK / ε ^ 2))).mono_fun' hgm.aestronglyMeasurable
      (ae_of_all _ fun t => hgb t)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hII
  have h1 : φ (T + 1, General.flow K (T + 1) Z ⟨0, hN0⟩) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have : T + 1 < T := (hsub h).1.2
    linarith
  have h0 : φ (-1, General.flow K (-1) Z ⟨0, hN0⟩) = 0 := by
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
    have hpt : (x, General.flow K x Z ⟨0, hN0⟩) ∉ tsupport φ := fun h => hnot (hsub h).1
    show smx_e_Psi φ (x, General.flow K x Z ⟨0, hN0⟩, CoulombCutoff.particleForce K (General.flow K x Z) ⟨0, hN0⟩) = 0
    unfold smx_e_Psi
    rw [hnz _ hpt]
    rfl
  have hset : ∫ t in Ioc (-1 : ℝ) (T + 1), g t = ∫ t in Ioo 0 T, g t :=
    setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc hsub2 hdiff
  rw [intervalIntegral.integral_of_le (by linarith : (-1 : ℝ) ≤ T + 1)] at hint0
  rw [← hset]
  exact hint0

/-- Time-dependent pieces of the identity (all integrals over the product law or the first marginal). -/
noncomputable def smx_e_GG (K : Pos → Pos) (φ : ℝ × Phase → ℝ) (f : ℝ → Phase → ℝ) {N : ℕ} (hN0 : 0 < N)
    (t : ℝ) : ℝ :=
  ∫ Z : Config N, smx_e_Psi φ (t, General.flow K t Z ⟨0, hN0⟩, CoulombCutoff.particleForce K (General.flow K t Z) ⟨0, hN0⟩)
    ∂(productLaw f 0 N)

noncomputable def smx_e_AA (K : Pos → Pos) (φ : ℝ × Phase → ℝ) (f : ℝ → Phase → ℝ) {N : ℕ} (hN0 : 0 < N)
    (t : ℝ) : ℝ :=
  ∫ z, smx_e_Psi φ (t, z, 0) ∂(General.firstMarginal (N := N) K f t hN0)

noncomputable def smx_e_BB (K : Pos → Pos) (φ : ℝ × Phase → ℝ) (f : ℝ → Phase → ℝ) {N : ℕ} (hN0 : 0 < N)
    (t : ℝ) : ℝ :=
  ∫ z, smx_e_Xi φ (t, z, General.fluxField (N := N) K f t hN0 z.1) ∂(General.firstMarginal (N := N) K f t hN0)

noncomputable def smx_e_II (φ : ℝ × Phase → ℝ) (J : ℝ → Phase → Pos) (t : ℝ) : ℝ :=
  ∫ z, smx_e_Xi φ (t, z, J t z) ∂(volume : Measure Phase)

lemma smx_e_norm_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (g : α → ℝ) (C : ℝ)
    (h : ∀ x, ‖g x‖ ≤ C) : ‖∫ x, g x ∂μ‖ ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := C) (ae_of_all _ h)
  simpa using this

lemma smx_e_flux_meas (β : ℝ) (K : Pos → Pos) {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN1 : 1 ≤ N) (hN0 : 0 < N) (t : ℝ) :
    Measurable (fun x : Pos => General.fluxField (N := N) K f t hN0 x) := by
  have hH : Measurable (fun p : ℝ × Pos => smx_e_H K f hN0 p.1 p.2) := by
    exact (smx_e_H_sm β K hK hf hN1 hN0).measurable
  have hc : Measurable (fun x : Pos => ((t, x) : ℝ × Pos)) := by
    exact measurable_const.prodMk measurable_id
  have key : (fun x : Pos => General.fluxField (N := N) K f t hN0 x) = fun x => smx_e_H K f hN0 t x := by
    funext x
    exact smx_e_fluxField_eq β K hK hf hN1 hN0 t x
  rw [key]
  have hcomp : Measurable (fun x : Pos => smx_e_H K f hN0 (t, x).1 (t, x).2) := hH.comp hc
  exact hcomp

lemma smx_e_AA_eq (β : ℝ) (K : Pos → Pos) {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN1 : 1 ≤ N) (hN0 : 0 < N) (φ : ℝ × Phase → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    smx_e_AA K φ f hN0 t = ∫ Z : Config N, smx_e_Psi φ (t, General.flow K t Z ⟨0, hN0⟩, 0) ∂(productLaw f 0 N) :=
  smx_e_int_first β K hK hf hN1 hN0 t _ ((smx_e_Psi_cont hφ).measurable.comp
    (measurable_const.prodMk (measurable_id.prodMk measurable_const)))

lemma smx_e_BB_eq (β : ℝ) (K : Pos → Pos) {CK ε : ℝ} (hK : smx_Force ε CK K) {T pad C₀ c₀ : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C₀ c₀ f) {N : ℕ} (hN1 : 1 ≤ N) (hN0 : 0 < N) (φ : ℝ × Phase → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    smx_e_BB K φ f hN0 t = ∫ Z : Config N, smx_e_Xi φ (t, General.flow K t Z ⟨0, hN0⟩,
      smx_e_H K f hN0 t (General.flow K t Z ⟨0, hN0⟩).1) ∂(productLaw f 0 N) := by
  have hgm : Measurable (fun z : Phase => smx_e_Xi φ (t, z, General.fluxField (N := N) K f t hN0 z.1)) :=
    (smx_e_Xi_cont hφ).measurable.comp (measurable_const.prodMk
      (measurable_id.prodMk ((smx_e_flux_meas β K hK hf hN1 hN0 t).comp measurable_fst)))
  unfold smx_e_BB
  rw [smx_e_int_first β K hK hf hN1 hN0 t _ hgm]
  congr 1
  funext Z
  rw [smx_e_fluxField_eq β K hK hf hN1 hN0]

lemma smx_e_Psi_bd_F {φ : ℝ × Phase → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) {N : ℕ} (hN0 : 0 < N)
    (β : ℝ) (K : Pos → Pos) {CK ε : ℝ} (hK : smx_Force ε CK K) (t : ℝ) (Z : Config N) (Cφ R Cf : ℝ) (hC0 : 0 ≤ Cφ) (hR0 : 0 ≤ R)
    (hCf0 : 0 ≤ Cf) (hCφ : ∀ p w, ‖fderiv ℝ φ p w‖ ≤ Cφ * ‖w‖)
    (hRz : ∀ (t : ℝ) (z : Phase), R < ‖z.2‖ → ∀ (w : ℝ × Phase), fderiv ℝ φ (t, z) w = 0) :
    ‖smx_e_Psi φ (t, General.flow K t Z ⟨0, hN0⟩, CoulombCutoff.particleForce K (General.flow K t Z) ⟨0, hN0⟩)‖ ≤
      Cφ * (1 + R + CK / ε ^ 2 + Cf) := by
  refine (smx_e_Psi_bound hC0 hR0 hCφ hRz _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  linarith [smx_e_force_bound β K hK hN0 (General.flow K t Z)]

set_option maxHeartbeats 700000 in
/-- `F8`: the equation in `D'` for the flux `J`, from the representation `smx_Rep` at each time. -/
theorem smx_F8_proof (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β T pad C₀ c₀ C₁ : ℝ) (hF6 : smx_F6Stmt ζ β T pad C₀ c₀ C₁)
    (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (N : ℕ) (hN : 2 ≤ N) {K : Pos → Pos}
    (hKc : smc_Core ζ β C₁ N K) (J : ℝ → Phase → Pos)
    (hJ : ∀ t ∈ Icc 0 T, smx_Rep K f N hN t (J t)) :
    smx_Eq K f T N hN J := by
  intro φ hφ hs hsub
  have hT : 0 < T := hf.T_pos
  have hN0 : 0 < N := by omega
  have hN1 : 1 ≤ N := by omega
  obtain ⟨Cφ, R, hC0, hR0, hCφ, hRz, hnz⟩ := smx_e_supp_facts hφ hs
  obtain ⟨C, hC, hbd⟩ := hF6
  have hK := smx_force_of_core ζ hζ β C₁ N (by omega) K hKc
  have hMρ : 0 ≤ C * (1 + (N : ℝ) ^ (1 / 2 : ℝ) * likelihoodScale N) :=
    mul_nonneg hC.le (add_nonneg zero_le_one (mul_nonneg (by positivity) (by unfold likelihoodScale; positivity)))
  obtain ⟨Cf, hCf0, hCf⟩ : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ t ∈ Icc 0 T, ∀ x : Pos,
      ‖General.fluxField (N := N) K f t hN0 x‖ ≤ Cf := by
    refine ⟨C * (1 + (N : ℝ) ^ (1 / 2 : ℝ) * likelihoodScale N) * (3 * volume.real (Metric.ball (0 : Pos) 1) * 1) + 1,
      add_nonneg (mul_nonneg hMρ (mul_nonneg (mul_nonneg (by norm_num) measureReal_nonneg) zero_le_one)) zero_le_one,
      fun t ht x => ?_⟩
    haveI := smx_prob β hK hf hN1 ht
    haveI : IsProbabilityMeasure (General.firstMarginal (N := N) K f t hN0) := by
      unfold General.firstMarginal
      exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply _).aemeasurable).mpr inferInstance
    exact smx_e_field_unif (General.firstMarginal (N := N) K f t hN0) hMρ (smx_M_ac β hK hf hN0 t)
      (hbd f hf N hN K hKc t ht).2 x
  have hvol : 0 ≤ volume.real (Metric.ball (0 : Pos) 1) := measureReal_nonneg
  have hc8 : 0 ≤ C₁ / (coreRadius β N) ^ 2 := (norm_nonneg _).trans (hK.bound 0)
  haveI := tag_productLaw_prob hf N
  set Bm : ℝ := Cφ * (1 + R + C₁ / (coreRadius β N) ^ 2 + Cf) with hBm
  have hBmpos : 0 ≤ Bm := mul_nonneg hC0 (by
    have : 0 ≤ C₁ / coreRadius β N ^ 2 := (norm_nonneg _).trans (hK.bound 0)
    linarith)
  have hGb : ∀ t (Z : Config N), ‖smx_e_Psi φ (t, General.flow K t Z ⟨0, hN0⟩,
      CoulombCutoff.particleForce K (General.flow K t Z) ⟨0, hN0⟩)‖ ≤ Bm :=
    fun t Z => smx_e_Psi_bd_F hφ hs hN0 β K hK t Z Cφ R Cf hC0 hR0 hCf0 hCφ hRz
  have hAb : ∀ t (z : Phase), ‖smx_e_Psi φ (t, z, 0)‖ ≤ Bm := by
    intro t z
    refine (smx_e_Psi_bound hC0 hR0 hCφ hRz _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    simp only [norm_zero, add_zero]
    have : 0 ≤ C₁ / coreRadius β N ^ 2 := (norm_nonneg _).trans (hK.bound 0)
    linarith
  have hBb : ∀ t ∈ Icc 0 T, ∀ z : Phase, ‖smx_e_Xi φ (t, z, General.fluxField (N := N) K f t hN0 z.1)‖ ≤ Bm := by
    intro t ht z
    refine (smx_e_Xi_bound hC0 hCφ _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    have : 0 ≤ C₁ / coreRadius β N ^ 2 := (norm_nonneg _).trans (hK.bound 0)
    linarith [hCf t ht z.1]
  have hGN : ∀ t, ‖smx_e_GG K φ f hN0 t‖ ≤ Bm := fun t =>
    smx_e_norm_le _ _ _ (fun Z => hGb t Z)
  have hAN : ∀ t, ‖smx_e_AA K φ f hN0 t‖ ≤ Bm := fun t => by
    rw [smx_e_AA_eq β K hK hf hN1 hN0 φ hφ t]
    exact smx_e_norm_le _ _ _ (fun Z => hAb t _)
  have hBN : ∀ t ∈ Icc 0 T, ‖smx_e_BB K φ f hN0 t‖ ≤ Bm := fun t ht => by
    haveI := smx_prob β hK hf hN1 ht
    haveI : IsProbabilityMeasure (General.firstMarginal (N := N) K f t hN0) := by
      unfold General.firstMarginal
      exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply _).aemeasurable).mpr inferInstance
    exact smx_e_norm_le _ _ _ (fun z => hBb t ht z)
  -- measurability in time
  have hJoint : Measurable (fun p : ℝ × Config N => General.flow K p.1 p.2) := smx_flow_joint hK hN1
  have hz0J : Measurable (fun p : ℝ × Config N => General.flow K p.1 p.2 ⟨0, hN0⟩) := smx_e_gflow β K hK hN1 hN0
  have hF0J : Measurable (fun p : ℝ × Config N => CoulombCutoff.particleForce K (General.flow K p.1 p.2) ⟨0, hN0⟩) :=
    (smx_e_force_meas β K hK hN0).comp hJoint
  have hq1 : Measurable (fun p : ℝ × Config N => (p.1, (General.flow K p.1 p.2 ⟨0, hN0⟩,
      CoulombCutoff.particleForce K (General.flow K p.1 p.2) ⟨0, hN0⟩))) :=
    measurable_fst.prodMk (hz0J.prodMk hF0J)
  have hGJ : Measurable (fun p : ℝ × Config N => smx_e_Psi φ (p.1, General.flow K p.1 p.2 ⟨0, hN0⟩,
      CoulombCutoff.particleForce K (General.flow K p.1 p.2) ⟨0, hN0⟩)) :=
    (smx_e_Psi_cont hφ).measurable.comp hq1
  have hq2 : Measurable (fun p : ℝ × Config N => (p.1, (General.flow K p.1 p.2 ⟨0, hN0⟩, (0 : Pos)))) :=
    measurable_fst.prodMk (hz0J.prodMk measurable_const)
  have hAJ : Measurable (fun p : ℝ × Config N => smx_e_Psi φ (p.1, General.flow K p.1 p.2 ⟨0, hN0⟩, 0)) :=
    (smx_e_Psi_cont hφ).measurable.comp hq2
  have hGm0 : StronglyMeasurable (fun t : ℝ => ∫ Z : Config N, smx_e_Psi φ (t, General.flow K t Z ⟨0, hN0⟩,
      CoulombCutoff.particleForce K (General.flow K t Z) ⟨0, hN0⟩) ∂(productLaw f 0 N)) :=
    hGJ.stronglyMeasurable.integral_prod_right'
  have hGm : StronglyMeasurable (smx_e_GG K φ f hN0) := hGm0
  have hAm0 : StronglyMeasurable (fun t : ℝ => ∫ Z : Config N, smx_e_Psi φ (t, General.flow K t Z ⟨0, hN0⟩, 0)
      ∂(productLaw f 0 N)) := hAJ.stronglyMeasurable.integral_prod_right'
  have hAm : StronglyMeasurable (smx_e_AA K φ f hN0) := by
    have key : smx_e_AA K φ f hN0 = fun t => ∫ Z : Config N, smx_e_Psi φ (t, General.flow K t Z ⟨0, hN0⟩, 0)
        ∂(productLaw f 0 N) := funext fun t => smx_e_AA_eq β K hK hf hN1 hN0 φ hφ t
    rw [key]
    exact hAm0
  have hHm : Measurable (fun p : ℝ × Pos => smx_e_H K f hN0 p.1 p.2) := by
    exact (smx_e_H_sm β K hK hf hN1 hN0).measurable
  have hz0x : Measurable (fun p : ℝ × Config N => (General.flow K p.1 p.2 ⟨0, hN0⟩).1) := by
    exact measurable_fst.comp hz0J
  have hpair : Measurable (fun p : ℝ × Config N => ((p.1, (General.flow K p.1 p.2 ⟨0, hN0⟩).1) : ℝ × Pos)) := by
    exact measurable_fst.prodMk hz0x
  have hH1' := hHm.comp hpair
  have hH1 : Measurable (fun p : ℝ × Config N => smx_e_H K f hN0 p.1 (General.flow K p.1 p.2 ⟨0, hN0⟩).1) := hH1'
  have hq3 : Measurable (fun p : ℝ × Config N => (p.1, (General.flow K p.1 p.2 ⟨0, hN0⟩,
      smx_e_H K f hN0 p.1 (General.flow K p.1 p.2 ⟨0, hN0⟩).1))) :=
    measurable_fst.prodMk (hz0J.prodMk hH1)
  have hBJ : Measurable (fun p : ℝ × Config N => smx_e_Xi φ (p.1, General.flow K p.1 p.2 ⟨0, hN0⟩,
      smx_e_H K f hN0 p.1 (General.flow K p.1 p.2 ⟨0, hN0⟩).1)) :=
    (smx_e_Xi_cont hφ).measurable.comp hq3
  have hBm0 : StronglyMeasurable (fun t : ℝ => ∫ Z : Config N, smx_e_Xi φ (t, General.flow K t Z ⟨0, hN0⟩,
      smx_e_H K f hN0 t (General.flow K t Z ⟨0, hN0⟩).1) ∂(productLaw f 0 N)) :=
    hBJ.stronglyMeasurable.integral_prod_right'
  have hBm' : StronglyMeasurable (smx_e_BB K φ f hN0) := by
    have key : smx_e_BB K φ f hN0 = fun t => ∫ Z : Config N, smx_e_Xi φ (t, General.flow K t Z ⟨0, hN0⟩,
        smx_e_H K f hN0 t (General.flow K t Z ⟨0, hN0⟩).1) ∂(productLaw f 0 N) :=
      funext fun t => smx_e_BB_eq β K hK hf hN1 hN0 φ hφ t
    rw [key]
    exact hBm0
  -- integrability on (0,T)
  have hAint : IntegrableOn (smx_e_AA K φ f hN0) (Ioo 0 T) :=
    smx_e_intOn hAm (fun t _ => (hAN t))
  have hGint : IntegrableOn (smx_e_GG K φ f hN0) (Ioo 0 T) :=
    smx_e_intOn hGm (fun t _ => hGN t)
  have hBint : IntegrableOn (smx_e_BB K φ f hN0) (Ioo 0 T) :=
    smx_e_intOn hBm' (fun t ht => hBN t (Ioo_subset_Icc_self ht))
  have hpt : ∀ t ∈ Icc 0 T, smx_e_GG K φ f hN0 t = smx_e_AA K φ f hN0 t + smx_e_BB K φ f hN0 t + smx_e_II φ J t :=
    fun t ht => smx_e_pt β K hK hf hN φ hφ hs J t ht (hJ t ht)
  have hIIint : IntegrableOn (smx_e_II φ J) (Ioo 0 T) := by
    refine ((hGint.sub hAint).sub hBint).congr_fun (fun t ht => ?_) measurableSet_Ioo
    have := hpt t (Ioo_subset_Icc_self ht)
    show smx_e_GG K φ f hN0 t - smx_e_AA K φ f hN0 t - smx_e_BB K φ f hN0 t = smx_e_II φ J t
    linarith
  -- the Fubini step
  have hzero : ∫ t in Ioo 0 T, smx_e_GG K φ f hN0 t = 0 := by
    haveI : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := ⟨by simp [Measure.restrict_apply_univ, Real.volume_Ioo]⟩
    have hint : Integrable (Function.uncurry fun (t : ℝ) (Z : Config N) => smx_e_Psi φ (t,
        General.flow K t Z ⟨0, hN0⟩, CoulombCutoff.particleForce K (General.flow K t Z) ⟨0, hN0⟩))
        ((volume.restrict (Ioo 0 T)).prod (productLaw f 0 N)) :=
      smx_e_int_bdd hGJ Bm (fun p => hGb p.1 p.2)
    have hswap := integral_integral_swap (μ := volume.restrict (Ioo 0 T)) (ν := productLaw f 0 N) hint
    have hz : (fun Z : Config N => ∫ t in Ioo 0 T, smx_e_Psi φ (t, General.flow K t Z ⟨0, hN0⟩,
        CoulombCutoff.particleForce K (General.flow K t Z) ⟨0, hN0⟩)) =ᵐ[productLaw f 0 N] fun _ => (0 : ℝ) :=
      (smx_e_good_ae β hK hf hN1).mono fun Z hZ => smx_e_time_zero β K hK hφ hs hsub hT hN0 Z hZ
    rw [integral_congr_ae hz] at hswap
    simpa [smx_e_GG] using hswap
  -- assembly
  have hI1eq : ∀ t ∈ Icc 0 T, ∫ z, fderiv ℝ φ (t, z) (1, (z.2, General.fluxField (N := N) K f t hN0 z.1))
      ∂(General.firstMarginal (N := N) K f t hN0) = smx_e_AA K φ f hN0 t + smx_e_BB K φ f hN0 t := by
    intro t ht
    haveI := smx_prob β hK hf hN1 ht
    haveI : IsProbabilityMeasure (General.firstMarginal (N := N) K f t hN0) := by
      unfold General.firstMarginal
      exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply _).aemeasurable).mpr inferInstance
    have hA1 : Measurable (fun z : Phase => smx_e_Psi φ (t, z, 0)) :=
      (smx_e_Psi_cont hφ).measurable.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    have hB1 : Measurable (fun z : Phase => smx_e_Xi φ (t, z, General.fluxField (N := N) K f t hN0 z.1)) :=
      (smx_e_Xi_cont hφ).measurable.comp (measurable_const.prodMk
        (measurable_id.prodMk ((smx_e_flux_meas β K hK hf hN1 hN0 t).comp measurable_fst)))
    unfold smx_e_AA smx_e_BB
    rw [← integral_add (smx_e_int_bdd hA1 Bm (fun z => hAb t z)) (smx_e_int_bdd hB1 Bm (fun z => hBb t ht z))]
    congr 1
    funext z
    exact smx_e_Psi_split2 φ t z _
  have hI1int : IntegrableOn (fun t => ∫ z, fderiv ℝ φ (t, z) (1, (z.2, General.fluxField (N := N) K f t hN0 z.1))
      ∂(General.firstMarginal (N := N) K f t hN0)) (Ioo 0 T) :=
    (hAint.add hBint).congr_fun (fun t ht => (hI1eq t (Ioo_subset_Icc_self ht)).symm) measurableSet_Ioo
  refine ⟨hI1int, hIIint, ?_⟩
  have e1 : ∫ t in Ioo 0 T, ∫ z, fderiv ℝ φ (t, z) (1, (z.2, General.fluxField (N := N) K f t hN0 z.1))
      ∂(General.firstMarginal (N := N) K f t hN0) = ∫ t in Ioo 0 T, (smx_e_AA K φ f hN0 t + smx_e_BB K φ f hN0 t) :=
    setIntegral_congr_fun measurableSet_Ioo (fun t ht => hI1eq t (Ioo_subset_Icc_self ht))
  have e2 : ∫ t in Ioo 0 T, (smx_e_AA K φ f hN0 t + smx_e_BB K φ f hN0 t) =
      (∫ t in Ioo 0 T, smx_e_AA K φ f hN0 t) + ∫ t in Ioo 0 T, smx_e_BB K φ f hN0 t :=
    integral_add hAint hBint
  have e3 : ∫ t in Ioo 0 T, smx_e_GG K φ f hN0 t = ∫ t in Ioo 0 T,
      (smx_e_AA K φ f hN0 t + smx_e_BB K φ f hN0 t + smx_e_II φ J t) :=
    setIntegral_congr_fun measurableSet_Ioo (fun t ht => hpt t (Ioo_subset_Icc_self ht))
  have e4 : ∫ t in Ioo 0 T, (smx_e_AA K φ f hN0 t + smx_e_BB K φ f hN0 t + smx_e_II φ J t) =
      (∫ t in Ioo 0 T, smx_e_AA K φ f hN0 t) + (∫ t in Ioo 0 T, smx_e_BB K φ f hN0 t) +
        ∫ t in Ioo 0 T, smx_e_II φ J t := by
    exact (integral_add (hAint.add hBint) hIIint).trans (congrArg₂ (· + ·) (integral_add hAint hBint) rfl)
  have e5 : ∫ t in Ioo 0 T, (∫ z, fderiv ℝ φ (t, z) (0, (0, J t z))) = ∫ t in Ioo 0 T, smx_e_II φ J t := rfl
  rw [e5, e1, e2]
  linarith [e3, e4, hzero]

end ChaosF.Proofs.SmcX

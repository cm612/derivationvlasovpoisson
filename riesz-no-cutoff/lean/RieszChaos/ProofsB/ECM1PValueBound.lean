module

public import RieszChaos.ProofsB.ECM1GradAux
public import RieszChaos.Proofs.BeInitialCore
public import RieszChaos.ProofsB.HSVolterra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.M6

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- `kpC` vanishes at equal times. -/
lemma m2_kpC_self_zero {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Kx : ℝ → Phase → Phase → ℝ} (hK : WKernel μ Kx)
    {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous Tx)
    {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (t : ℝ) (z z' : Phase) :
    kpC hK Tx t t z z' = 0 := by
  unfold kpC
  simp

/-- `kp10P` vanishes at equal times. -/
lemma m2_kp10P_self_zero {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Kx : ℝ → Phase → Phase → ℝ} (hK : WKernel μ Kx)
    {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous Tx)
    {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (t : ℝ) (z z' : Phase) :
    kp10P hK Tx t t z z' = 0 := by
  unfold kp10P
  have hc : ∀ w : Phase, kpC hK Tx t t w z = 0 :=
    fun w => m2_kpC_self_zero hK hTc hM t w z
  have hc' : ∀ w : Phase, kpC hK Tx t t w z' = 0 :=
    fun w => m2_kpC_self_zero hK hTc hM t w z'
  have hzero : (fun w : Phase => kpC hK Tx t t w z * kpC hK Tx t t w z') =
      fun _ => 0 := by
    funext w
    rw [hc w, hc' w, zero_mul]
  rw [m2_kpC_self_zero hK hTc hM t z z', m2_kpC_self_zero hK hTc hM t z' z, hzero]
  simp


/-- Joint continuity of the clamped phase kernel `(r,z,z') ↦ kp10P r t z z'`
for a general weak kernel family and continuous bounded generator. -/
lemma m2_kp10P_clamped_joint_cont {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Kx : ℝ → Phase → Phase → ℝ}
    {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} {M : ℝ}
    (hK : WKernel μ Kx) (hTc : Continuous Tx) (hM : ∀ r, ‖Tx r‖ ≤ M)
    (a b t : ℝ) :
    Continuous (fun q : ℝ × (Phase × Phase) =>
      kp10P hK Tx (kpProj a b q.1) t q.2.1 q.2.2) := by
  have h' : Continuous (fun q : (ℝ × ℝ) × (Phase × Phase) =>
      kp10P hK Tx q.1.1 q.1.2 q.2.1 q.2.2) :=
    kp10_joint_cont (Tx := Tx) (hK := hK) hTc hM
  have hmap : Continuous (fun q : ℝ × (Phase × Phase) =>
      ((kpProj a b q.1, t), q.2)) :=
    (((kpProj_continuous a b).comp continuous_fst).prodMk continuous_const).prodMk continuous_snd
  exact h'.comp hmap

lemma m2_comp1_bound {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Kx : ℝ → Phase → Phase → ℝ} {Pk : ℝ → Phase → Phase → ℝ} {G : ℝ → ℝ}
    (hKc : Continuous fun q : ℝ × (Phase × Phase) => Kx q.1 q.2.1 q.2.2)
    {CK : ℝ} (hCK0 : 0 ≤ CK) (hKb : ∀ r z z', |Kx r z z'| ≤ CK)
    (hPkc : Continuous fun q : ℝ × (Phase × Phase) => Pk q.1 q.2.1 q.2.2)
    {B0 : ℝ} (hB00 : 0 ≤ B0) (hPb : ∀ r z z', |Pk r z z'| ≤ B0)
    {CR : ℝ} (hCR0 : 0 ≤ CR)
    (hcol : ∀ r z', ∫⁻ z, ‖Kx r z z'‖ₑ ∂μ ≤ ENNReal.ofReal CR)
    (hGnn : ∀ r, 0 ≤ G r) (hGge : ∀ (r : ℝ) (p : Phase × Phase), |Pk r p.1 p.2| ≤ G r) :
    ∀ u z z',
      |kernelComposition μ (transposedKernel (Kx u)) (Pk u) z z'| ≤ CR * G u := by
  intro u z0 z0'
  unfold kernelComposition
  have hint_abs : Integrable (fun w : Phase => |Kx u w z0|) μ := by
    have hcont : Continuous (fun w : Phase => Kx u w z0) :=
      hKc.comp (f := fun w : Phase => (u, (w, z0)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    exact Integrable.mono' (integrable_const CK) hcont.abs.aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs, abs_abs]; exact hKb u w z0)
  have hint_prod : Integrable (fun w : Phase => |Kx u w z0| * |Pk u w z0'|) μ := by
    have hcontK : Continuous (fun w : Phase => |Kx u w z0|) :=
      (hKc.comp (f := fun w : Phase => (u, (w, z0)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))).abs
    have hcontP : Continuous (fun w : Phase => |Pk u w z0'|) := by
      have h := hPkc.comp (f := fun w : Phase => (u, (w, z0')))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      exact h.abs
    exact Integrable.mono' (integrable_const (CK * B0))
      (hcontK.mul hcontP).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
        exact mul_le_mul (hKb u w z0) (hPb u w z0') (abs_nonneg _) hCK0)
  have h1 : |∫ w : Phase, Kx u w z0 * Pk u w z0' ∂μ|
      ≤ ∫ w : Phase, |Kx u w z0| * |Pk u w z0'| ∂μ := by
    calc |∫ w : Phase, Kx u w z0 * Pk u w z0' ∂μ|
        = ‖∫ w : Phase, Kx u w z0 * Pk u w z0' ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ w : Phase, ‖Kx u w z0 * Pk u w z0'‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ w : Phase, |Kx u w z0| * |Pk u w z0'| ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          simp only [Real.norm_eq_abs, abs_mul]
  have h2 : ∫ w : Phase, |Kx u w z0| * |Pk u w z0'| ∂μ
      ≤ ∫ w : Phase, |Kx u w z0| * G u ∂μ := by
    refine integral_mono_ae hint_prod (hint_abs.mul_const (G u))
      (ae_of_all _ fun w => ?_)
    exact mul_le_mul_of_nonneg_left (hGge u (w, z0')) (abs_nonneg _)
  have h3 : ∫ w : Phase, |Kx u w z0| * G u ∂μ
      = (∫ w : Phase, |Kx u w z0| ∂μ) * G u := by
    rw [integral_mul_const]
  have h4 : ∫ w : Phase, |Kx u w z0| ∂μ ≤ CR := by
    have hcont : Continuous (fun w : Phase => Kx u w z0) :=
      hKc.comp (f := fun w : Phase => (u, (w, z0)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    exact m4_abs_integral_le_of_lintegral hcont hCR0 (hcol u z0)
  have h5 : (∫ w : Phase, |Kx u w z0| ∂μ) * G u ≤ CR * G u :=
    mul_le_mul_of_nonneg_right h4 (hGnn u)
  exact h1.trans (h2.trans (h3.le.trans h5))

lemma m2_comp2_bound {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Kx : ℝ → Phase → Phase → ℝ} {Pk : ℝ → Phase → Phase → ℝ} {G : ℝ → ℝ}
    (hKc : Continuous fun q : ℝ × (Phase × Phase) => Kx q.1 q.2.1 q.2.2)
    {CK : ℝ} (hCK0 : 0 ≤ CK) (hKb : ∀ r z z', |Kx r z z'| ≤ CK)
    (hPkc : Continuous fun q : ℝ × (Phase × Phase) => Pk q.1 q.2.1 q.2.2)
    {B0 : ℝ} (hB00 : 0 ≤ B0) (hPb : ∀ r z z', |Pk r z z'| ≤ B0)
    {CR : ℝ} (hCR0 : 0 ≤ CR)
    (hcol : ∀ r z', ∫⁻ z, ‖Kx r z z'‖ₑ ∂μ ≤ ENNReal.ofReal CR)
    (hGnn : ∀ r, 0 ≤ G r) (hGge : ∀ (r : ℝ) (p : Phase × Phase), |Pk r p.1 p.2| ≤ G r) :
    ∀ u z z',
      |kernelComposition μ (Pk u) (Kx u) z z'| ≤ CR * G u := by
  intro u z0 z0'
  unfold kernelComposition
  have hint_abs : Integrable (fun w : Phase => |Kx u w z0'|) μ := by
    have hcont : Continuous (fun w : Phase => Kx u w z0') :=
      hKc.comp (f := fun w : Phase => (u, (w, z0')))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    exact Integrable.mono' (integrable_const CK) hcont.abs.aestronglyMeasurable
      (ae_of_all _ fun w => by rw [Real.norm_eq_abs, abs_abs]; exact hKb u w z0')
  have hint_prod : Integrable (fun w : Phase => |Pk u z0 w| * |Kx u w z0'|) μ := by
    have hcontK : Continuous (fun w : Phase => |Kx u w z0'|) :=
      (hKc.comp (f := fun w : Phase => (u, (w, z0')))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))).abs
    have hcontP : Continuous (fun w : Phase => |Pk u z0 w|) := by
      have h := hPkc.comp (f := fun w : Phase => (u, (z0, w)))
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      exact h.abs
    exact Integrable.mono' (integrable_const (B0 * CK))
      (hcontP.mul hcontK).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
        exact mul_le_mul (hPb u z0 w) (hKb u w z0') (abs_nonneg _) hB00)
  have h1 : |∫ w : Phase, Pk u z0 w * Kx u w z0' ∂μ|
      ≤ ∫ w : Phase, |Pk u z0 w| * |Kx u w z0'| ∂μ := by
    calc |∫ w : Phase, Pk u z0 w * Kx u w z0' ∂μ|
        = ‖∫ w : Phase, Pk u z0 w * Kx u w z0' ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ w : Phase, ‖Pk u z0 w * Kx u w z0'‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ w : Phase, |Pk u z0 w| * |Kx u w z0'| ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          simp only [Real.norm_eq_abs, abs_mul]
  have h2 : ∫ w : Phase, |Pk u z0 w| * |Kx u w z0'| ∂μ
      ≤ ∫ w : Phase, G u * |Kx u w z0'| ∂μ := by
    refine integral_mono_ae hint_prod (hint_abs.const_mul (G u))
      (ae_of_all _ fun w => ?_)
    exact mul_le_mul_of_nonneg_right (hGge u (z0, w)) (abs_nonneg _)
  have h3 : ∫ w : Phase, G u * |Kx u w z0'| ∂μ
      = G u * ∫ w : Phase, |Kx u w z0'| ∂μ := by
    rw [integral_const_mul]
  have h4 : ∫ w : Phase, |Kx u w z0'| ∂μ ≤ CR := by
    have hcont : Continuous (fun w : Phase => Kx u w z0') :=
      hKc.comp (f := fun w : Phase => (u, (w, z0')))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    exact m4_abs_integral_le_of_lintegral hcont hCR0 (hcol u z0')
  have h5 : G u * ∫ w : Phase, |Kx u w z0'| ∂μ ≤ G u * CR :=
    mul_le_mul_of_nonneg_left h4 (hGnn u)
  have h6 : G u * CR = CR * G u := mul_comm _ _
  exact h1.trans (h2.trans (h3.le.trans (h5.trans h6.le)))


lemma m2_b_cont_abstract {Kx : ℝ → Phase → Phase → ℝ}
    (hKc : Continuous fun q : ℝ × (Phase × Phase) => Kx q.1 q.2.1 q.2.2) :
    Continuous fun q : ℝ × (Phase × Phase) =>
      Kx q.1 q.2.1 q.2.2 + Kx q.1 q.2.2 q.2.1 := by
  have h2 : Continuous fun q : ℝ × (Phase × Phase) => Kx q.1 q.2.2 q.2.1 :=
    hKc.comp (f := fun q : ℝ × (Phase × Phase) => (q.1, (q.2.2, q.2.1)))
      (continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk
        (continuous_fst.comp continuous_snd)))
  exact hKc.add h2

lemma m2_comp1_cont_abstract {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Kx : ℝ → Phase → Phase → ℝ} {Pk : ℝ → Phase → Phase → ℝ}
    (hKc : Continuous fun q : ℝ × (Phase × Phase) => Kx q.1 q.2.1 q.2.2)
    {CK : ℝ} (hKb : ∀ r z z', |Kx r z z'| ≤ CK)
    (hPkc : Continuous fun q : ℝ × (Phase × Phase) => Pk q.1 q.2.1 q.2.2)
    {B0 : ℝ} (hPb : ∀ r z z', |Pk r z z'| ≤ B0) :
    Continuous fun q : ℝ × (Phase × Phase) =>
      kernelComposition μ (transposedKernel (Kx q.1)) (Pk q.1) q.2.1 q.2.2 := by
  have hT : Continuous fun q : ℝ × (Phase × Phase) =>
      transposedKernel (Kx q.1) q.2.1 q.2.2 :=
    hKc.comp (f := fun q : ℝ × (Phase × Phase) => (q.1, (q.2.2, q.2.1)))
      (continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk
        (continuous_fst.comp continuous_snd)))
  exact bi_comp_cont (μ := μ) (G := fun u => transposedKernel (Kx u)) (H := Pk)
    hT (fun y z w => by show |Kx y w z| ≤ CK; exact hKb y w z) hPkc hPb

lemma m2_comp2_cont_abstract {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Kx : ℝ → Phase → Phase → ℝ} {Pk : ℝ → Phase → Phase → ℝ}
    (hKc : Continuous fun q : ℝ × (Phase × Phase) => Kx q.1 q.2.1 q.2.2)
    {CK : ℝ} (hKb : ∀ r z z', |Kx r z z'| ≤ CK)
    (hPkc : Continuous fun q : ℝ × (Phase × Phase) => Pk q.1 q.2.1 q.2.2)
    {B0 : ℝ} (hPb : ∀ r z z', |Pk r z z'| ≤ B0) :
    Continuous fun q : ℝ × (Phase × Phase) =>
      kernelComposition μ (Pk q.1) (Kx q.1) q.2.1 q.2.2 :=
  bi_comp_cont (μ := μ) (G := Pk) (H := fun u => Kx u)
    hPkc hPb hKc hKb

set_option maxHeartbeats 790000 in
/-- **Full-range value bound for the canonical `Pkernel`** (the `C / d_N`
bound), proved from the integrated time-integral estimate `m4_H1` via the
Bloch/Volterra identity `bi_core` and a scalar Grönwall argument. -/
theorem m2_canonP_bound_all {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hb : ExactCoulombBase σ T0 χ f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
        |m6CanonP hb hΦ N s t z z'| ≤ C / softCutoffScale σ N := by
  classical
  obtain ⟨B, hB0, hB⟩ := m4_H1 hb hΦ
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hΦf : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  haveI hopen : (vlasovMeasure f 0).IsOpenPosMeasure := by
    refine be_openPos_of_pos ?_ ?_
    · exact ((hf.regularity.slice_contDiff 0 ⟨le_rfl, hT0.le⟩).continuous).measurable
    · exact hf.positive
  obtain ⟨CR, hCR0, hRC⟩ := m4_Kx_rowcol hf hΦf hT0 hχ
  obtain ⟨CTR, hCTR0, TRu, hTRrep, hTRcont, hTRnorm⟩ :=
    ecm1_regTR_uniform hf hΦf hT0 hχ
  have hTd_uni : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ softTimeInterval T0,
      ‖m6Td hb hΦ N t‖ ≤ CTR := by
    intro N hN t ht
    have hR : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
    have h1 : m6Td hb hΦ N t = TRu (softCutoffScale σ N) t :=
      m4_represents_unique (m6Td_rep hb hΦ hN t ht) (hTRrep _ hR t ht)
    rw [h1]
    exact hTRnorm _ hR t ht
  have hM : ∀ N : ℕ, 1 ≤ N → ∀ r : ℝ, ‖m6TX hb hΦ N r‖ ≤ CTR := by
    intro N hN r
    exact hTd_uni N hN _ ⟨(kpProj_mem hT0.le r).1, (kpProj_mem hT0.le r).2⟩
  refine ⟨B * Real.exp (2 * CR * T0), by positivity, fun N hN s hs t ht z z' => ?_⟩
  have hR : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  have hR1 : softCutoffScale σ N ≤ 1 := by
    rcases Nat.eq_or_lt_of_le hN with h | h
    · rw [← h]; exact le_of_eq (softCutoffScale_one σ)
    · exact le_of_lt (softCutoffScale_lt_one hb.hσ0 h)
  let R : ℝ := softCutoffScale σ N
  let Tx : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) :=
    m6TX hb hΦ N
  let Kx : ℝ → Phase → Phase → ℝ := fun r z z' =>
    regularisedPulledBackKernel 2 χ R f Φ (kpProj 0 T0 r) z z'
  have hK : WKernel (vlasovMeasure f 0) Kx := m6W hf hΦf hT0 hχ hR
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  have hTc : Continuous Tx := m6TX_cont hb hΦ hN
  have hMb : ∀ r, ‖Tx r‖ ≤ CTR := hM N hN
  have hKrep : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r) := m6TX_rep hb hΦ hN
  have hmem : ∀ r : ℝ, kpProj 0 T0 r ∈ softTimeInterval T0 := fun r =>
    ⟨(kpProj_mem hT0.le r).1, (kpProj_mem hT0.le r).2⟩
  obtain ⟨B0, hB00, hB0⟩ := kp10_bdd_R hK hTc hMb (R := T0) hT0.le
  -- the clamped kernel family and operator family in the initial time
  let Pk : ℝ → Phase → Phase → ℝ := fun r z z' =>
    kp10P hK Tx (kpProj 0 T0 r) t z z'
  let Pc : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) :=
    fun r => bi_Pg Tx t (kpProj 0 T0 r)
  have hproj : Continuous (kpProj 0 T0) := kpProj_continuous 0 T0
  have hPk_cont : Continuous (fun q : ℝ × (Phase × Phase) => Pk q.1 q.2.1 q.2.2) := by
    change Continuous (fun q : ℝ × (Phase × Phase) =>
      kp10P hK Tx (kpProj 0 T0 q.1) t q.2.1 q.2.2)
    exact m2_kp10P_clamped_joint_cont hK hTc hMb 0 T0 t
  have hPb : ∀ r z z', |Pk r z z'| ≤ B0 := by
    intro r z z'
    have hr : kpProj 0 T0 r ∈ Set.Icc (-T0) T0 := by
      constructor <;> linarith [(kpProj_mem hT0.le r).1, (kpProj_mem hT0.le r).2,
        neg_abs_le T0, abs_nonneg T0, hT0.le]
    have ht' : t ∈ Set.Icc (-T0) T0 := by
      constructor <;> linarith [ht.1, ht.2, hT0.le]
    exact hB0 _ hr t ht' z z'
  have hPgc : Continuous (fun u : ℝ => bi_Pg Tx t u) := by
    have hV : Continuous fun u => pr_U Tx t u :=
      (kp_pr_U_cont hTc hMb).comp (continuous_const.prodMk continuous_id)
    have hA : Continuous fun u => (pr_U Tx t u)† :=
      ContinuousLinearMap.adjoint.isometry.continuous.comp hV
    unfold bi_Pg
    exact continuous_const.sub (hA.mul hV)
  have hPcc : Continuous Pc := hPgc.comp hproj
  have hPrep : ∀ r, RepresentsIntegralOperator (Pk r) (Pc r) := by
    intro r
    have hprep := kp10_represents hK hTc hMb hKrep (kpProj 0 T0 r) t
    have hop : Pc r = P_R (fun a b => pr_U Tx a b) (kpProj 0 T0 r) t := by
      simp only [Pc, bi_Pg, P_R, ContinuousLinearMap.mul_def]
    rw [hop]
    exact hprep
  have hPcI : ∀ r ∈ Set.Icc 0 T0, Pc r = bi_Pg Tx t r := by
    intro r hr
    simp only [Pc]
    rw [kpProj_of_mem hr]
  have hcanon : ∀ s0 t0 z0 z0',
      m6CanonP hb hΦ N s0 t0 z0 z0' = kp10P hK Tx s0 t0 z0 z0' := by
    intro s0 t0 z0 z0'
    simp only [m6CanonP]
    rw [dite_eq_right (by omega : N ≠ 0)]
  have hvolterra : ∀ s' ∈ softTimeInterval T0, ∀ z0 z0' : Phase,
      kp10P hK Tx s' t z0 z0' =
        -∫ u in s'..t, bi_Gk (vlasovMeasure f 0) Kx Pk u z0 z0' := by
    intro s' hs' z0 z0'
    have hsI : s' ∈ Set.Icc (0 : ℝ) T0 := hs'
    have htI : t ∈ Set.Icc (0 : ℝ) T0 := ht
    have hcore := bi_core (μ := vlasovMeasure f 0) (a := 0) (b := T0) (t := t)
      hTc hMb (Kc := Kx) (Pk := Pk) (CK := CK) (CP := B0)
      hK.cont hCK hKrep hPk_cont hPb hPcc hPrep hPcI hsI htI z0 z0'
    have hPs : Pk s' z0 z0' = kp10P hK Tx s' t z0 z0' := by
      simp only [Pk]
      rw [kpProj_of_mem hsI]
    have hPt : Pk t z0 z0' = 0 := by
      simp only [Pk]
      rw [kpProj_of_mem htI]
      exact m2_kp10P_self_zero hK hTc hMb t z0 z0'
    rw [hPs, hPt, zero_sub] at hcore
    exact neg_eq_iff_eq_neg.mp hcore
  -- the sup bound `G`
  let G : ℝ → ℝ := fun r => sSup (Set.range (fun p : Phase × Phase => |Pk r p.1 p.2|))
  have hG_bdd : ∀ r, BddAbove (Set.range (fun p : Phase × Phase => |Pk r p.1 p.2|)) := by
    intro r
    refine ⟨B0, ?_⟩
    rintro y ⟨p, rfl⟩
    exact hPb r p.1 p.2
  have hG_nonneg : ∀ r, 0 ≤ G r := by
    intro r
    have hmemrange : |Pk r (0 : Phase) (0 : Phase)| ∈
        Set.range (fun p : Phase × Phase => |Pk r p.1 p.2|) :=
      ⟨((0 : Phase), (0 : Phase)), rfl⟩
    exact le_trans (abs_nonneg _) (le_csSup (hG_bdd r) hmemrange)
  have hG_ub : ∀ r, G r ≤ B0 := by
    intro r
    exact csSup_le ⟨|Pk r (0 : Phase) (0 : Phase)|,
      ⟨((0 : Phase), (0 : Phase)), rfl⟩⟩ (by
        rintro y ⟨p, rfl⟩
        exact hPb r p.1 p.2)
  have hG_ge : ∀ r (p : Phase × Phase), |Pk r p.1 p.2| ≤ G r := by
    intro r p
    exact le_csSup (hG_bdd r) ⟨p, rfl⟩
  -- Lipschitz continuity of `G` on `[0,T0]`
  have hLip : ∀ s1 ∈ Set.Icc (0 : ℝ) T0, ∀ s2 ∈ Set.Icc (0 : ℝ) T0,
      |G s2 - G s1| ≤ (2 * CK + 2 * CK * B0) * |s2 - s1| := by
    intro s1 hs1 s2 hs2
    have hdiff : ∀ p : Phase × Phase,
        |Pk s2 p.1 p.2 - Pk s1 p.1 p.2| ≤ (2 * CK + 2 * CK * B0) * |s2 - s1| := by
      intro p
      have hcore := bi_core (μ := vlasovMeasure f 0) (a := 0) (b := T0) (t := t)
        hTc hMb (Kc := Kx) (Pk := Pk) (CK := CK) (CP := B0)
        hK.cont hCK hKrep hPk_cont hPb hPcc hPrep hPcI hs1 hs2 p.1 p.2
      rw [hcore]
      have hbi : ∀ u ∈ Set.uIoc s1 s2,
          ‖bi_Gk (vlasovMeasure f 0) Kx Pk u p.1 p.2‖ ≤
            2 * CK + CK * B0 + B0 * CK := fun u _ => by
        rw [Real.norm_eq_abs]
        exact bi_Gk_bound (μ := vlasovMeasure f 0) hCK hPb u p.1 p.2
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := s1) (b := s2) (C := 2 * CK + CK * B0 + B0 * CK)
        (f := fun u => bi_Gk (vlasovMeasure f 0) Kx Pk u p.1 p.2) hbi
      rw [Real.norm_eq_abs] at hint
      have heq : 2 * CK + CK * B0 + B0 * CK = 2 * CK + 2 * CK * B0 := by ring
      rwa [heq] at hint
    have h2 : G s2 ≤ G s1 + (2 * CK + 2 * CK * B0) * |s2 - s1| := by
      refine csSup_le ⟨|Pk s2 (0 : Phase) (0 : Phase)|,
        ⟨((0 : Phase), (0 : Phase)), rfl⟩⟩ ?_
      rintro y ⟨p, rfl⟩
      change |Pk s2 p.1 p.2| ≤ G s1 + (2 * CK + 2 * CK * B0) * |s2 - s1|
      have htri : |Pk s2 p.1 p.2| ≤
          |Pk s1 p.1 p.2| + |Pk s2 p.1 p.2 - Pk s1 p.1 p.2| := by
        have := abs_add_le (Pk s1 p.1 p.2) (Pk s2 p.1 p.2 - Pk s1 p.1 p.2)
        rwa [show Pk s1 p.1 p.2 + (Pk s2 p.1 p.2 - Pk s1 p.1 p.2) =
          Pk s2 p.1 p.2 by ring] at this
      exact htri.trans (add_le_add (hG_ge s1 p) (hdiff p))
    have h3 : G s1 ≤ G s2 + (2 * CK + 2 * CK * B0) * |s2 - s1| := by
      refine csSup_le ⟨|Pk s1 (0 : Phase) (0 : Phase)|,
        ⟨((0 : Phase), (0 : Phase)), rfl⟩⟩ ?_
      rintro y ⟨p, rfl⟩
      change |Pk s1 p.1 p.2| ≤ G s2 + (2 * CK + 2 * CK * B0) * |s2 - s1|
      have htri : |Pk s1 p.1 p.2| ≤
          |Pk s2 p.1 p.2| + |Pk s1 p.1 p.2 - Pk s2 p.1 p.2| := by
        have := abs_add_le (Pk s2 p.1 p.2) (Pk s1 p.1 p.2 - Pk s2 p.1 p.2)
        rwa [show Pk s2 p.1 p.2 + (Pk s1 p.1 p.2 - Pk s2 p.1 p.2) =
          Pk s1 p.1 p.2 by ring] at this
      have htri' : |Pk s1 p.1 p.2| ≤
          |Pk s2 p.1 p.2| + |Pk s2 p.1 p.2 - Pk s1 p.1 p.2| := by
        rwa [abs_sub_comm (Pk s1 p.1 p.2) (Pk s2 p.1 p.2)] at htri
      exact htri'.trans (add_le_add (hG_ge s2 p) (hdiff p))
    have hL0 : 0 ≤ 2 * CK + 2 * CK * B0 := by nlinarith [hCK0, hB00]
    rw [abs_le]
    constructor <;> linarith
  have hGcont : ContinuousOn G (Set.Icc (0 : ℝ) T0) := by
    have hLipOn : LipschitzOnWith (Real.toNNReal (2 * CK + 2 * CK * B0)) G
        (Set.Icc (0 : ℝ) T0) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      have hL0 : 0 ≤ 2 * CK + 2 * CK * B0 := by nlinarith [hCK0, hB00]
      rw [Real.coe_toNNReal _ hL0, dist_eq_norm, dist_eq_norm,
        Real.norm_eq_abs, Real.norm_eq_abs]
      rw [abs_sub_comm (G x) (G y), abs_sub_comm x y]
      exact hLip x hx y hy
    exact hLipOn.continuousOn
  -- the two composition bounds
  have hcomp1 : ∀ u ∈ softTimeInterval T0, ∀ z0 z0' : Phase,
      |kernelComposition (vlasovMeasure f 0) (transposedKernel (Kx u)) (Pk u) z0 z0'| ≤
        CR * G u := fun u _ z0 z0' =>
    m2_comp1_bound (μ := vlasovMeasure f 0) hK.cont hCK0 hCK hPk_cont hB00 hPb hCR0
      (fun r z' => (hRC _ hR _ (hmem r)).2 z') hG_nonneg hG_ge u z0 z0'
  have hcomp2 : ∀ u ∈ softTimeInterval T0, ∀ z0 z0' : Phase,
      |kernelComposition (vlasovMeasure f 0) (Pk u) (Kx u) z0 z0'| ≤ CR * G u :=
    fun u _ z0 z0' =>
    m2_comp2_bound (μ := vlasovMeasure f 0) hK.cont hCK0 hCK hPk_cont hB00 hPb hCR0
      (fun r z' => (hRC _ hR _ (hmem r)).2 z') hG_nonneg hG_ge u z0 z0'


  -- decomposition of `bi_Gk` and its continuity pieces
  let b : ℝ → Phase × Phase → ℝ := fun u p => Kx u p.1 p.2 + Kx u p.2 p.1
  let c1 : ℝ → Phase × Phase → ℝ := fun u p =>
    kernelComposition (vlasovMeasure f 0) (transposedKernel (Kx u)) (Pk u) p.1 p.2
  let c2 : ℝ → Phase × Phase → ℝ := fun u p =>
    kernelComposition (vlasovMeasure f 0) (Pk u) (Kx u) p.1 p.2
  have hbi_decomp : ∀ u (p : Phase × Phase),
      bi_Gk (vlasovMeasure f 0) Kx Pk u p.1 p.2 = -b u p + c1 u p + c2 u p := by
    intro u p
    simp only [bi_Gk, b, c1, c2, transposedKernel]
  have hb_cont_abs : Continuous fun q : ℝ × (Phase × Phase) => b q.1 q.2 :=
    m2_b_cont_abstract hK.cont
  have hc1_cont_abs : Continuous fun q : ℝ × (Phase × Phase) => c1 q.1 q.2 :=
    m2_comp1_cont_abstract (μ := vlasovMeasure f 0) hK.cont hCK hPk_cont hPb
  have hc2_cont_abs : Continuous fun q : ℝ × (Phase × Phase) => c2 q.1 q.2 :=
    m2_comp2_cont_abstract (μ := vlasovMeasure f 0) hK.cont hCK hPk_cont hPb
  -- Grönwall inequalities for `G`, forward and backward in time
  have hGron_le : ∀ s0 ∈ Set.Icc (0 : ℝ) T0, s0 ≤ t →
      G s0 ≤ B / R + 2 * CR * (∫ u in s0..t, G u) := by
    intro s0 hs0 hle
    have hsS : s0 ∈ softTimeInterval T0 := hs0
    refine csSup_le ⟨|Pk s0 (0 : Phase) (0 : Phase)|,
      ⟨((0 : Phase), (0 : Phase)), rfl⟩⟩ ?_
    rintro y ⟨p, rfl⟩
    change |Pk s0 p.1 p.2| ≤ B / R + 2 * CR * (∫ u in s0..t, G u)
    have hvol := hvolterra s0 hsS p.1 p.2
    have hPs : Pk s0 p.1 p.2 = kp10P hK Tx s0 t p.1 p.2 := by
      simp only [Pk]; rw [kpProj_of_mem hsS]
    rw [← hPs] at hvol
    have ib_p : IntervalIntegrable (fun u => b u p) volume s0 t :=
      (hb_cont_abs.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have i1_p : IntervalIntegrable (fun u => c1 u p) volume s0 t :=
      (hc1_cont_abs.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have i2_p : IntervalIntegrable (fun u => c2 u p) volume s0 t :=
      (hc2_cont_abs.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have ineg_p : IntervalIntegrable (fun u => -b u p) volume s0 t := ib_p.neg
    have hI1_p : IntervalIntegrable (fun u => -b u p + c1 u p) volume s0 t :=
      ineg_p.add i1_p
    have hsplit : (∫ u in s0..t, bi_Gk (vlasovMeasure f 0) Kx Pk u p.1 p.2) =
        -(∫ u in s0..t, b u p) + (∫ u in s0..t, c1 u p) + (∫ u in s0..t, c2 u p) := by
      have hcongr : (fun u => bi_Gk (vlasovMeasure f 0) Kx Pk u p.1 p.2) =
          fun u => -b u p + c1 u p + c2 u p := funext fun u => hbi_decomp u p
      rw [hcongr]
      rw [intervalIntegral.integral_add hI1_p i2_p,
        intervalIntegral.integral_add ineg_p i1_p, intervalIntegral.integral_neg]
    have hrepr : Pk s0 p.1 p.2 =
        (∫ u in s0..t, b u p) - (∫ u in s0..t, c1 u p) - (∫ u in s0..t, c2 u p) := by
      rw [hvol, hsplit]; ring
    have hb_bound : |∫ u in s0..t, b u p| ≤ B / R := by
      have h := hB N hN s0 hsS t ht p.1 p.2
      simpa only [R, b, Kx] using h
    have hGint : IntervalIntegrable (fun u => G u) volume s0 t :=
      (hGcont.mono (Set.Icc_subset_Icc hs0.1 ht.2)).intervalIntegrable_of_Icc hle
    have hc1_bound : |∫ u in s0..t, c1 u p| ≤ CR * (∫ u in s0..t, G u) := by
      calc |∫ u in s0..t, c1 u p| ≤ ∫ u in s0..t, |c1 u p| :=
            intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ u in s0..t, CR * G u := by
            refine intervalIntegral.integral_mono_on hle
              ((hc1_cont_abs.comp (continuous_id.prodMk continuous_const)).abs.intervalIntegrable _ _)
              ?_ ?_
            · exact hGint.const_mul CR
            · intro u hu
              have huS : u ∈ softTimeInterval T0 :=
                ⟨le_trans hs0.1 hu.1, le_trans hu.2 ht.2⟩
              exact hcomp1 u huS p.1 p.2
        _ = CR * (∫ u in s0..t, G u) := by rw [intervalIntegral.integral_const_mul]
    have hc2_bound : |∫ u in s0..t, c2 u p| ≤ CR * (∫ u in s0..t, G u) := by
      calc |∫ u in s0..t, c2 u p| ≤ ∫ u in s0..t, |c2 u p| :=
            intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ u in s0..t, CR * G u := by
            refine intervalIntegral.integral_mono_on hle
              ((hc2_cont_abs.comp (continuous_id.prodMk continuous_const)).abs.intervalIntegrable _ _)
              ?_ ?_
            · exact hGint.const_mul CR
            · intro u hu
              have huS : u ∈ softTimeInterval T0 :=
                ⟨le_trans hs0.1 hu.1, le_trans hu.2 ht.2⟩
              exact hcomp2 u huS p.1 p.2
        _ = CR * (∫ u in s0..t, G u) := by rw [intervalIntegral.integral_const_mul]
    have htri : |Pk s0 p.1 p.2| ≤
        |∫ u in s0..t, b u p| + |∫ u in s0..t, c1 u p| + |∫ u in s0..t, c2 u p| := by
      rw [hrepr]
      calc |(∫ u in s0..t, b u p) - (∫ u in s0..t, c1 u p) - (∫ u in s0..t, c2 u p)|
          ≤ |(∫ u in s0..t, b u p) - (∫ u in s0..t, c1 u p)| +
              |∫ u in s0..t, c2 u p| := abs_sub _ _
        _ ≤ (|∫ u in s0..t, b u p| + |∫ u in s0..t, c1 u p|) +
              |∫ u in s0..t, c2 u p| := by
            exact add_le_add (abs_sub _ _) (le_refl _)
        _ = _ := by rfl
    have hs1 : |∫ u in s0..t, b u p| + |∫ u in s0..t, c1 u p| + |∫ u in s0..t, c2 u p|
        ≤ B / R + |∫ u in s0..t, c1 u p| + |∫ u in s0..t, c2 u p| :=
      add_le_add (add_le_add hb_bound (le_refl _)) (le_refl _)
    have hs2 : B / R + |∫ u in s0..t, c1 u p| + |∫ u in s0..t, c2 u p|
        ≤ B / R + CR * (∫ u in s0..t, G u) + |∫ u in s0..t, c2 u p| :=
      add_le_add (add_le_add (le_refl _) hc1_bound) (le_refl _)
    have hs3 : B / R + CR * (∫ u in s0..t, G u) + |∫ u in s0..t, c2 u p|
        ≤ B / R + CR * (∫ u in s0..t, G u) + CR * (∫ u in s0..t, G u) :=
      add_le_add (le_refl _) hc2_bound
    calc |Pk s0 p.1 p.2|
        ≤ |∫ u in s0..t, b u p| + |∫ u in s0..t, c1 u p| + |∫ u in s0..t, c2 u p| := htri
      _ ≤ B / R + |∫ u in s0..t, c1 u p| + |∫ u in s0..t, c2 u p| := hs1
      _ ≤ B / R + CR * (∫ u in s0..t, G u) + |∫ u in s0..t, c2 u p| := hs2
      _ ≤ B / R + CR * (∫ u in s0..t, G u) + CR * (∫ u in s0..t, G u) := hs3
      _ = B / R + 2 * CR * (∫ u in s0..t, G u) := by ring
  have hGron_ge : ∀ s0 ∈ Set.Icc (0 : ℝ) T0, t ≤ s0 →
      G s0 ≤ B / R + 2 * CR * (∫ u in t..s0, G u) := by
    intro s0 hs0 hle
    have hsS : s0 ∈ softTimeInterval T0 := hs0
    refine csSup_le ⟨|Pk s0 (0 : Phase) (0 : Phase)|,
      ⟨((0 : Phase), (0 : Phase)), rfl⟩⟩ ?_
    rintro y ⟨p, rfl⟩
    change |Pk s0 p.1 p.2| ≤ B / R + 2 * CR * (∫ u in t..s0, G u)
    have hvol := hvolterra s0 hsS p.1 p.2
    have hPs : Pk s0 p.1 p.2 = kp10P hK Tx s0 t p.1 p.2 := by
      simp only [Pk]; rw [kpProj_of_mem hsS]
    rw [← hPs] at hvol
    have hvol' : Pk s0 p.1 p.2 =
        ∫ u in t..s0, bi_Gk (vlasovMeasure f 0) Kx Pk u p.1 p.2 := by
      have hsym : (∫ u in s0..t, bi_Gk (vlasovMeasure f 0) Kx Pk u p.1 p.2) =
          -∫ u in t..s0, bi_Gk (vlasovMeasure f 0) Kx Pk u p.1 p.2 :=
        intervalIntegral.integral_symm t s0
      rw [hvol, hsym, neg_neg]
    have ib_p : IntervalIntegrable (fun u => b u p) volume t s0 :=
      (hb_cont_abs.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have i1_p : IntervalIntegrable (fun u => c1 u p) volume t s0 :=
      (hc1_cont_abs.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have i2_p : IntervalIntegrable (fun u => c2 u p) volume t s0 :=
      (hc2_cont_abs.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
    have ineg_p : IntervalIntegrable (fun u => -b u p) volume t s0 := ib_p.neg
    have hI1_p : IntervalIntegrable (fun u => -b u p + c1 u p) volume t s0 :=
      ineg_p.add i1_p
    have hsplit : (∫ u in t..s0, bi_Gk (vlasovMeasure f 0) Kx Pk u p.1 p.2) =
        -(∫ u in t..s0, b u p) + (∫ u in t..s0, c1 u p) + (∫ u in t..s0, c2 u p) := by
      have hcongr : (fun u => bi_Gk (vlasovMeasure f 0) Kx Pk u p.1 p.2) =
          fun u => -b u p + c1 u p + c2 u p := funext fun u => hbi_decomp u p
      rw [hcongr]
      rw [intervalIntegral.integral_add hI1_p i2_p,
        intervalIntegral.integral_add ineg_p i1_p, intervalIntegral.integral_neg]
    have hrepr : Pk s0 p.1 p.2 =
        -(∫ u in t..s0, b u p) + (∫ u in t..s0, c1 u p) + (∫ u in t..s0, c2 u p) := by
      rw [hvol', hsplit]
    have hb_bound : |∫ u in t..s0, b u p| ≤ B / R := by
      have h := hB N hN t ht s0 hsS p.1 p.2
      simpa only [R, b, Kx] using h
    have hGint : IntervalIntegrable (fun u => G u) volume t s0 :=
      (hGcont.mono (Set.Icc_subset_Icc ht.1 hs0.2)).intervalIntegrable_of_Icc hle
    have hc1_bound : |∫ u in t..s0, c1 u p| ≤ CR * (∫ u in t..s0, G u) := by
      calc |∫ u in t..s0, c1 u p| ≤ ∫ u in t..s0, |c1 u p| :=
            intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ u in t..s0, CR * G u := by
            refine intervalIntegral.integral_mono_on hle
              ((hc1_cont_abs.comp (continuous_id.prodMk continuous_const)).abs.intervalIntegrable _ _)
              ?_ ?_
            · exact hGint.const_mul CR
            · intro u hu
              have huS : u ∈ softTimeInterval T0 :=
                ⟨le_trans ht.1 hu.1, le_trans hu.2 hs0.2⟩
              exact hcomp1 u huS p.1 p.2
        _ = CR * (∫ u in t..s0, G u) := by rw [intervalIntegral.integral_const_mul]
    have hc2_bound : |∫ u in t..s0, c2 u p| ≤ CR * (∫ u in t..s0, G u) := by
      calc |∫ u in t..s0, c2 u p| ≤ ∫ u in t..s0, |c2 u p| :=
            intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ u in t..s0, CR * G u := by
            refine intervalIntegral.integral_mono_on hle
              ((hc2_cont_abs.comp (continuous_id.prodMk continuous_const)).abs.intervalIntegrable _ _)
              ?_ ?_
            · exact hGint.const_mul CR
            · intro u hu
              have huS : u ∈ softTimeInterval T0 :=
                ⟨le_trans ht.1 hu.1, le_trans hu.2 hs0.2⟩
              exact hcomp2 u huS p.1 p.2
        _ = CR * (∫ u in t..s0, G u) := by rw [intervalIntegral.integral_const_mul]
    have htri : |Pk s0 p.1 p.2| ≤
        |∫ u in t..s0, b u p| + |∫ u in t..s0, c1 u p| + |∫ u in t..s0, c2 u p| := by
      rw [hrepr]
      calc |-(∫ u in t..s0, b u p) + (∫ u in t..s0, c1 u p) + (∫ u in t..s0, c2 u p)|
          ≤ |-(∫ u in t..s0, b u p) + (∫ u in t..s0, c1 u p)| +
              |∫ u in t..s0, c2 u p| := abs_add_le _ _
        _ ≤ (|-(∫ u in t..s0, b u p)| + |∫ u in t..s0, c1 u p|) +
              |∫ u in t..s0, c2 u p| := by
            exact add_le_add (abs_add_le _ _) (le_refl _)
        _ = |∫ u in t..s0, b u p| + |∫ u in t..s0, c1 u p| +
              |∫ u in t..s0, c2 u p| := by rw [abs_neg]
    have hs1 : |∫ u in t..s0, b u p| + |∫ u in t..s0, c1 u p| + |∫ u in t..s0, c2 u p|
        ≤ B / R + |∫ u in t..s0, c1 u p| + |∫ u in t..s0, c2 u p| :=
      add_le_add (add_le_add hb_bound (le_refl _)) (le_refl _)
    have hs2 : B / R + |∫ u in t..s0, c1 u p| + |∫ u in t..s0, c2 u p|
        ≤ B / R + CR * (∫ u in t..s0, G u) + |∫ u in t..s0, c2 u p| :=
      add_le_add (add_le_add (le_refl _) hc1_bound) (le_refl _)
    have hs3 : B / R + CR * (∫ u in t..s0, G u) + |∫ u in t..s0, c2 u p|
        ≤ B / R + CR * (∫ u in t..s0, G u) + CR * (∫ u in t..s0, G u) :=
      add_le_add (le_refl _) hc2_bound
    calc |Pk s0 p.1 p.2|
        ≤ |∫ u in t..s0, b u p| + |∫ u in t..s0, c1 u p| + |∫ u in t..s0, c2 u p| := htri
      _ ≤ B / R + |∫ u in t..s0, c1 u p| + |∫ u in t..s0, c2 u p| := hs1
      _ ≤ B / R + CR * (∫ u in t..s0, G u) + |∫ u in t..s0, c2 u p| := hs2
      _ ≤ B / R + CR * (∫ u in t..s0, G u) + CR * (∫ u in t..s0, G u) := hs3
      _ = B / R + 2 * CR * (∫ u in t..s0, G u) := by ring
  -- scalar Grönwall for `G`
  let A : ℝ := B / R
  let Kg : ℝ := 2 * CR
  have hA0 : 0 ≤ A := by positivity
  have hKg0 : 0 ≤ Kg := by positivity
  have hG_bound : ∀ s0 ∈ Set.Icc (0 : ℝ) T0, G s0 ≤ A * Real.exp (Kg * T0) := by
    intro s0 hs0
    rcases le_total s0 t with hle | hle
    · let Grev : ℝ → ℝ := fun v => G (t - v)
      have ht0 : (0 : ℝ) ≤ t := ht.1
      have hcont_rev : ContinuousOn Grev (Set.Icc (0 : ℝ) t) := by
        refine hGcont.comp (continuous_const.sub continuous_id).continuousOn ?_
        intro v hv
        exact ⟨by linarith [hv.2], by linarith [hv.1, ht.2]⟩
      have hbound_rev : ∀ v ∈ Set.Icc (0 : ℝ) t,
          Grev v ≤ A + Kg * (∫ u in (0 : ℝ)..v, Grev u) := by
        intro v hv
        have htv : t - v ∈ Set.Icc (0 : ℝ) T0 :=
          ⟨by linarith [hv.2], by linarith [hv.1, ht.2]⟩
        have h1 := hGron_le (t - v) htv (by linarith [hv.1])
        have hsubst : (∫ u in (0 : ℝ)..v, Grev u) = ∫ u in t - v..t, G u := by
          have hcomp := intervalIntegral.integral_comp_sub_mul (f := G)
            (a := (0 : ℝ)) (b := v) (c := 1) (d := t) one_ne_zero
          simpa [Grev] using hcomp
        rw [hsubst]
        exact h1
      have hgr := RieszChaos.ProofsB.hsvolterra_integral_gronwall_bound
        (g := Grev) (a := (0 : ℝ)) (b := t) (A := A) (K := Kg)
        ht0 hKg0 hcont_rev (fun v _ => hG_nonneg _) hbound_rev
      have hv : t - s0 ∈ Set.Icc (0 : ℝ) t :=
        ⟨by linarith [hle], by linarith [hs0.1]⟩
      have hres := hgr (t - s0) hv
      have hGeq : Grev (t - s0) = G s0 := by
        simp only [Grev, sub_sub_cancel]
      rw [hGeq] at hres
      refine hres.trans ?_
      have hexp : Kg * (t - s0 - 0) ≤ Kg * T0 := by
        apply mul_le_mul_of_nonneg_left _ hKg0
        linarith [hs0.1, ht.2]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hA0
    · have hgr := RieszChaos.ProofsB.hsvolterra_integral_gronwall_bound
        (g := G) (a := t) (b := T0) (A := A) (K := Kg)
        ht.2 hKg0 (hGcont.mono (Set.Icc_subset_Icc ht.1 le_rfl))
        (fun s _ => hG_nonneg s) (fun s hs => hGron_ge s ⟨ht.1.trans hs.1, hs.2⟩ hs.1)
      have hres := hgr s0 ⟨hle, hs0.2⟩
      refine hres.trans ?_
      have hexp : Kg * (s0 - t) ≤ Kg * T0 := by
        apply mul_le_mul_of_nonneg_left _ hKg0
        linarith [hs0.2, ht.1]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hA0
  -- conclude
  have hsT0 : s ∈ Set.Icc (0 : ℝ) T0 := hs
  have hGs := hG_bound s hsT0
  have hcanon_s : m6CanonP hb hΦ N s t z z' = kp10P hK Tx s t z z' := hcanon s t z z'
  have hPkeq : kp10P hK Tx s t z z' = Pk s z z' := by
    simp only [Pk]; rw [kpProj_of_mem hsT0]
  rw [hcanon_s, hPkeq]
  have hpge := hG_ge s (z, z')
  refine hpge.trans (hGs.trans ?_)
  simp only [A, Kg, R]
  rw [div_mul_eq_mul_div]

set_option maxHeartbeats 790000 in
/-- Abstract Volterra identity for the canonical kernel `kp10P` with a clamped
family in the initial-time variable, obtained from `bi_core`. -/
lemma m2_kp10P_volterra_abstract {μ : Measure Phase} [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] {T0 : ℝ} (hT0 : 0 ≤ T0) {t M CK B0 : ℝ}
    {Kx : ℝ → Phase → Phase → ℝ} {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hK : WKernel μ Kx) (hTc : Continuous Tx) (hMb : ∀ r, ‖Tx r‖ ≤ M)
    (hKrep : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r))
    (hKb : ∀ r z z', |Kx r z z'| ≤ CK)
    (hPk_cont : Continuous fun q : ℝ × (Phase × Phase) =>
      kp10P hK Tx (kpProj 0 T0 q.1) t q.2.1 q.2.2)
    (hPb : ∀ r z z', |kp10P hK Tx (kpProj 0 T0 r) t z z'| ≤ B0)
    (ht : t ∈ Set.Icc (0 : ℝ) T0) :
    ∀ s ∈ softTimeInterval T0, ∀ z z' : Phase,
      kp10P hK Tx s t z z' =
        -∫ u in s..t, bi_Gk μ Kx
          (fun r z z' => kp10P hK Tx (kpProj 0 T0 r) t z z') u z z' := by
  intro s hs z z'
  have hsI : s ∈ Set.Icc (0 : ℝ) T0 := hs
  have htI : t ∈ Set.Icc (0 : ℝ) T0 := ht
  have hPc_cont : Continuous fun u : ℝ => bi_Pg Tx t (kpProj 0 T0 u) := by
    have hPgc : Continuous (fun u : ℝ => bi_Pg Tx t u) := by
      have hV : Continuous fun u => pr_U Tx t u :=
        (kp_pr_U_cont hTc hMb).comp (continuous_const.prodMk continuous_id)
      have hA : Continuous fun u => (pr_U Tx t u)† :=
        ContinuousLinearMap.adjoint.isometry.continuous.comp hV
      unfold bi_Pg
      exact continuous_const.sub (hA.mul hV)
    exact hPgc.comp (kpProj_continuous 0 T0)
  have hPrep : ∀ r : ℝ, RepresentsIntegralOperator
      (fun z z' => kp10P hK Tx (kpProj 0 T0 r) t z z')
      (bi_Pg Tx t (kpProj 0 T0 r)) := by
    intro r
    have hprep := kp10_represents hK hTc hMb hKrep (kpProj 0 T0 r) t
    have hop : bi_Pg Tx t (kpProj 0 T0 r) =
        P_R (fun a b => pr_U Tx a b) (kpProj 0 T0 r) t := by
      simp only [bi_Pg, P_R, ContinuousLinearMap.mul_def]
    rw [hop]
    exact hprep
  have hPcI : ∀ r ∈ Set.Icc (0 : ℝ) T0,
      bi_Pg Tx t (kpProj 0 T0 r) = bi_Pg Tx t r := by
    intro r hr
    rw [kpProj_of_mem hr]
  have hcore := bi_core (μ := μ) (a := 0) (b := T0) (t := t)
    hTc hMb (Kc := Kx)
    (Pk := fun r z z' => kp10P hK Tx (kpProj 0 T0 r) t z z')
    (CK := CK) (CP := B0) hK.cont hKb hKrep hPk_cont hPb
    hPc_cont hPrep hPcI hsI htI z z'
  have hPs : kp10P hK Tx (kpProj 0 T0 s) t z z' = kp10P hK Tx s t z z' := by
    rw [kpProj_of_mem hsI]
  have hPt : kp10P hK Tx (kpProj 0 T0 t) t z z' = 0 := by
    rw [kpProj_of_mem htI]
    exact m2_kp10P_self_zero hK hTc hMb t z z'
  rw [hPs, hPt, zero_sub] at hcore
  exact neg_eq_iff_eq_neg.mp hcore

end RieszChaos.ProofsB.M6

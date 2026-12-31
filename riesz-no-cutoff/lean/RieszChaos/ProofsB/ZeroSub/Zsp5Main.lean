module

public import RieszChaos.ProofsB.ZeroSub.Zsp5Core
public import RieszChaos.ProofsB.ZeroSub.Zsp5Cont
public import RieszChaos.ProofsB.ZeroSub.Zsp7Aux
public import RieszChaos.ProofsB.ZeroSub.Zsp9Ibp
public import RieszChaos.ProofsB.ZeroSub.Zsp4Unif

/-! # L5 `zsp_5_quad`: centring of `T^R - T` and the assembly -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- A function of the position averaged against the one-particle law, via the spatial density. -/
theorem zsp5_avg {g : ℝ → Phase → ℝ} {t : ℝ} (hc : Continuous (g t)) (hpos : ∀ z, 0 < g t z)
    {G : Pos → Pos} (x : Pos)
    (hint : Integrable (fun z : Phase => G (x - z.1)) (vlasovMeasure g t)) :
    ∫ z : Phase, G (x - z.1) ∂(vlasovMeasure g t) =
      ∫ y : Pos, spatialDensity g t y • G (x - y) := by
  have hnn : ∀ z, 0 ≤ g t z := fun z => (hpos z).le
  have hG : Integrable (fun z : Phase => g t z • G (x - z.1)) (volume : Measure Phase) := by
    have h := (integrable_withDensity_iff_integrable_smul' (f := fun z => ENNReal.ofReal (g t z))
      hc.measurable.ennreal_ofReal (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)).1 hint
    simpa only [ENNReal.toReal_ofReal (hnn _)] using h
  have hG' : Integrable (fun z : Phase => g t z • G (x - z.1)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hG
  rw [zsp9_vlasov_integral hc hnn, Measure.volume_eq_prod, integral_prod _ hG']
  congr 1
  funext y
  dsimp only
  rw [integral_smul_const]
  rfl

/-- Separate centring of `T^R - T` under the law at level `N`. -/
theorem zsp5_Q_centred {D : LinearisedData α T f} (hα1 : 1 < α) (hα2 : α ≤ maxSubcriticalAlpha)
    (H : ZsbFamily α T f F (rieszField α f)) (hχ : SmoothCutoff χ) (hb : ZspBasic D F)
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) :
    IsSeparatelyCentred (vlasovMeasure (F N) s) (zsp5Q α χ R (F N) s) := by
  have hα : IsRieszExponent α :=
    ⟨hα1, lt_of_le_of_lt hα2 (by unfold maxSubcriticalAlpha; norm_num)⟩
  obtain ⟨Cρ, CΨ, hCρ, hCΨ, hmom⟩ := zsp5_moments H
  obtain ⟨hρ, hΨ⟩ := hmom N hN s hs
  have htr := H.trans N hN
  have hZ := H.prob N s hs
  have hFm : Measurable (F N s) := H.meas N s hs
  have hψm : Measurable (velocityScore (F N) s) := H.score_meas N hN s hs
  have hFpos : ∀ z, 0 < F N s z := htr.positive s hs
  have hC1 : ContDiff ℝ 1 (F N s) := (H.smooth N s hs).of_le (by exact_mod_cast le_top)
  haveI hprob : IsProbabilityMeasure (vlasovMeasure (F N) s) := by
    refine ⟨?_⟩
    unfold vlasovMeasure
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hZ.2.1 (Eventually.of_forall hZ.1), hZ.2.2,
      ENNReal.ofReal_one]
  set μ := vlasovMeasure (F N) s with hμ
  have hKm := pr_rieszKernel_measurable α
  have hKRm := pr_regKernel_measurable (α := α) hχ hR
  obtain ⟨A8, hA80, hA8⟩ := H.decay 8
  have hERm : Measurable fun x : Pos => regularisedRieszField α χ R (F N) s x := by
    have h := (zsp2r_regField hα htr hA80 (fun t ht z => hA8 N hN t ht z) hχ hR).1
    exact (h.comp_continuous (f := fun x : Pos => (s, x))
      (continuous_const.prodMk continuous_id) (fun x => ⟨hs, mem_univ _⟩)).measurable
  have hEm : Measurable fun x : Pos => rieszField α (F N) s x := H.field_meas N hN s hs
  -- integrability of the two kernels against the law
  obtain ⟨c, hc, hwt⟩ := hb.weight 0 le_rfl one_pos
  obtain ⟨CK, hCK, hKrow⟩ := zsp4_riesz_row hα
  have hKint : ∀ (G : Pos → Pos), Measurable G → (∀ u, ‖G u‖ ≤ ‖rieszKernel α u‖) → ∀ x : Pos,
      Integrable (fun z : Phase => G (x - z.1)) μ := by
    intro G hGm hG x
    have hm : Measurable fun z : Phase => G (x - z.1) :=
      hGm.comp (measurable_const.sub measurable_fst)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have h := (hwt N hN s hs).2 (fun u => ENNReal.ofReal ‖rieszKernel α u‖)
      hKm.norm.ennreal_ofReal x
    simp only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h
    have hle : ∀ z : Phase, ‖G (x - z.1)‖ₑ ≤ ENNReal.ofReal ‖rieszKernel α (x - z.1)‖ := by
      intro z
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hG _)
    refine lt_of_le_of_lt ((lintegral_mono hle).trans h) ?_
    exact ENNReal.mul_lt_top hc (lt_of_le_of_lt (hKrow x) hCK)
  have hG1 : ∀ u : Pos, ‖regularisedKernel α χ R u‖ ≤ ‖rieszKernel α u‖ := fun u =>
    zsp4_regKernel_le_riesz hχ hR u
  -- the difference of the force kernels
  set V : Pos → Pos → Pos := fun x y =>
    (regularisedKernel α χ R (x - y) - rieszKernel α (x - y)) -
      (regularisedRieszField α χ R (F N) s x - rieszField α (F N) s x) with hV
  have hQe : ∀ a b : Phase, zsp5Q α χ R (F N) s a b =
      inner ℝ (velocityScore (F N) s a) (V a.1 b.1) := by
    intro a b
    simp only [hV]
    unfold zsp5Q regularisedLinearisedKernel linearisedKernel regularisedForceKernel
      linearisedForceKernel
    rw [← inner_sub_right]
    congr 1
    change _ = (regularisedKernel α χ R (position a - position b) -
      rieszKernel α (position a - position b)) -
      (regularisedRieszField α χ R (F N) s (position a) - rieszField α (F N) s (position a))
    abel
  constructor
  · intro a
    have i1 := hKint _ hKRm hG1 a.1
    have i2 := hKint _ hKm (fun _ => le_rfl) a.1
    have hsub : Integrable (fun b : Phase =>
        regularisedKernel α χ R (a.1 - b.1) - rieszKernel α (a.1 - b.1)) μ := i1.sub i2
    have hVi : Integrable (fun b : Phase => V a.1 b.1) μ := hsub.sub (integrable_const _)
    have h0 : ∫ b : Phase, V a.1 b.1 ∂μ = 0 := by
      simp only [hV]
      rw [integral_sub hsub (integrable_const _), integral_sub i1 i2,
        hμ, zsp5_avg hC1.continuous hFpos (G := regularisedKernel α χ R) a.1 i1,
        zsp5_avg hC1.continuous hFpos (G := rieszKernel α) a.1 i2, ← hμ, integral_const,
        probReal_univ, one_smul]
      unfold regularisedRieszField rieszField
      exact sub_self _
    change ∫ b : Phase, zsp5Q α χ R (F N) s a b ∂μ = 0
    simp only [hQe]
    rw [integral_inner hVi, h0, inner_zero_right]
  · intro b
    change ∫ a : Phase, zsp5Q α χ R (F N) s a b ∂μ = 0
    simp only [hQe]
    set G : Pos → Pos := fun x => V x b.1 with hG
    have hGm : Measurable G := by
      have h1 : Measurable fun x : Pos => x - b.1 := measurable_id.sub measurable_const
      exact ((hKRm.comp h1).sub (hKm.comp h1)).sub (hERm.sub hEm)
    -- integrability of `‖ψ‖ ‖G‖`
    have hα3 : (0 : ℝ) < 3 - α := by have := hα.2; linarith
    obtain ⟨CE, hCE, hEb⟩ := zsp4_field_unif hα hχ hCρ
    have hρ' : ∀ y : Pos, ∫⁻ v, ENNReal.ofReal (F N s (y, v)) ∂(volume : Measure Pos) ≤
        Cρ * ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) := hρ
    have hERb : ∀ x : Pos, ‖regularisedRieszField α χ R (F N) s x‖ₑ ≤ CE :=
      hEb (F N) s hZ.1 hρ' R hR
    obtain ⟨CF, hCF, hfield⟩ := H.field
    set C1 : ℝ≥0∞ := CE + ENNReal.ofReal CF with hC1def
    have hC1T : C1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hCE.ne, ENNReal.ofReal_ne_top⟩
    set k : Pos → ℝ≥0∞ := fun x => bkBall α (2 * R) (x - b.1) + 1 with hk
    have hkm : Measurable k :=
      ((bkBall_measurable α (2 * R)).comp (measurable_id.sub measurable_const)).add
        measurable_const
    have hGk : ∀ x : Pos, ‖G x‖ₑ ≤ (1 + C1) * k x := by
      intro x
      have h1 : ‖G x‖ₑ ≤ bkBall α (2 * R) (x - b.1) + C1 := by
        refine (enorm_sub_le).trans (add_le_add (zsp5_cut hα hχ hR _) ?_)
        refine (enorm_sub_le).trans (add_le_add (hERb x) ?_)
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hfield N hN s hs x).1
      refine h1.trans ?_
      simp only [hk]
      rw [add_mul, one_mul, mul_add, mul_one]
      exact add_le_add le_self_add le_add_self
    have hkfin : ∀ (g : Phase → ℝ≥0∞), Measurable g → ∀ Cg : ℝ≥0∞, Cg < ⊤ →
        (∀ x : Pos, ∫⁻ v, ENNReal.ofReal (F N s (x, v)) * g (x, v) ≤
          Cg * ENNReal.ofReal (bkA x)) →
        ∫⁻ z, g z * k z.1 ∂μ ≠ ⊤ := by
      intro g hg Cg hCg hgb
      have hdm : Measurable fun w : Phase => ENNReal.ofReal (F N s w) := hFm.ennreal_ofReal
      have hm : Measurable fun z : Phase => g z * k z.1 := hg.mul (hkm.comp measurable_fst)
      rw [hμ, vlasovMeasure, lintegral_withDensity_eq_lintegral_mul _ hdm hm]
      have hm2 : Measurable fun z : Phase => ENNReal.ofReal (F N s z) * (g z * k z.1) :=
        hdm.mul hm
      change ∫⁻ z : Phase, ENNReal.ofReal (F N s z) * (g z * k z.1) ≠ ⊤
      rw [Measure.volume_eq_prod, lintegral_prod _ hm2.aemeasurable]
      have hin : ∀ x : Pos, ∫⁻ v : Pos, ENNReal.ofReal (F N s (x, v)) * (g (x, v) * k x) ≤
          Cg * (bkBall α (2 * R) (x - b.1) + ENNReal.ofReal (bkA x)) := by
        intro x
        have e : ∀ v : Pos, ENNReal.ofReal (F N s (x, v)) * (g (x, v) * k x) =
            (ENNReal.ofReal (F N s (x, v)) * g (x, v)) * k x := fun v => (mul_assoc _ _ _).symm
        simp only [e]
        have hmv : Measurable fun v : Pos => ENNReal.ofReal (F N s (x, v)) * g (x, v) :=
          (hdm.mul hg).comp measurable_prodMk_left
        rw [lintegral_mul_const _ hmv]
        refine (mul_le_mul_left (hgb x) _).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_right ?_ _
        simp only [hk]
        rw [mul_add, mul_one]
        exact add_le_add (mul_le_of_le_one_left zero_le
          (ENNReal.ofReal_le_one.2 (bkA_le_one x))) le_rfl
      refine ne_top_of_le_ne_top ?_ (lintegral_mono hin)
      have hbm : Measurable fun x : Pos => bkBall α (2 * R) (x - b.1) :=
        (bkBall_measurable α (2 * R)).comp (measurable_id.sub measurable_const)
      rw [lintegral_const_mul' _ _ hCg.ne, lintegral_add_left hbm,
        lintegral_sub_right_eq_self (μ := (volume : Measure Pos)) (bkBall α (2 * R)) b.1]
      refine ENNReal.mul_ne_top hCg.ne (ENNReal.add_ne_top.2 ⟨?_, bkA_integral_lt_top.ne⟩)
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (bk_ball_integral_lt_top hα).ne) (zsp5_ball hα (by linarith))
    have hk1 : ∫⁻ z, k z.1 ∂μ ≠ ⊤ := by
      have h := hkfin (fun _ => 1) measurable_const Cρ hCρ (fun x => by simpa using hρ x)
      simpa using h
    have hkψ2 : ∫⁻ z, ENNReal.ofReal ‖velocityScore (F N) s z‖ ^ 2 * k z.1 ∂μ ≠ ⊤ := by
      refine hkfin _ (hψm.norm.ennreal_ofReal.pow_const 2) CΨ hCΨ (fun x => ?_)
      refine le_trans (le_of_eq (lintegral_congr fun v => ?_)) (hΨ x)
      rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (hZ.1 _), mul_comm]
    have hkψ : ∫⁻ z, ENNReal.ofReal ‖velocityScore (F N) s z‖ * k z.1 ∂μ ≠ ⊤ := by
      have h := zsp5_cs (μ := μ) (ψ := fun z => ‖velocityScore (F N) s z‖) hψm.norm
        (k := fun z : Phase => k z.1) (a := fun _ => 1) (hkm.comp measurable_fst)
        measurable_const
      simp only [mul_one, one_pow] at h
      intro htop
      rw [htop] at h
      exact absurd (top_le_iff.1 (by simpa using h)) (ENNReal.mul_ne_top hkψ2 hk1)
    have hdom : Integrable (fun z : Phase => ‖velocityScore (F N) s z‖ * ‖G z.1‖) μ := by
      have hm : Measurable fun z : Phase => ‖velocityScore (F N) s z‖ * ‖G z.1‖ :=
        hψm.norm.mul (hGm.comp measurable_fst).norm
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z =>
        mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hle : ∀ z : Phase, ENNReal.ofReal (‖velocityScore (F N) s z‖ * ‖G z.1‖) ≤
          (1 + C1) * (ENNReal.ofReal ‖velocityScore (F N) s z‖ * k z.1) := by
        intro z
        rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm (G z.1), mul_left_comm]
        exact mul_le_mul_right (hGk z.1) _
      refine lt_of_le_of_lt (lintegral_mono hle) ?_
      have hc1 : 1 + C1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hC1T⟩
      rw [lintegral_const_mul' _ _ hc1]
      exact (ENNReal.mul_ne_top hc1 hkψ).lt_top
    -- the density and its derivative are integrable
    have hfd : Integrable (fun z => ‖fderiv ℝ (F N s) z‖) := by
      obtain ⟨Cd, hCd, hd⟩ := H.deriv 1 one_pos (1 / 4) (by norm_num) (by norm_num)
      obtain ⟨c2, hc2, hw2⟩ := hb.weight (1 / 4) (by norm_num) (by norm_num)
      have hw : Integrable (fun z => F N s z ^ (-(1 / 4 : ℝ))) μ := by
        refine ⟨(hFm.pow_const _).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z =>
          Real.rpow_nonneg (hFpos z).le _)]
        exact lt_of_le_of_lt (hw2 N hN s hs).1 hc2
      have h34 : Integrable (fun z => F N s z ^ (3 / 4 : ℝ)) (volume : Measure Phase) := by
        rw [hμ, vlasovMeasure] at hw
        have h := (integrable_withDensity_iff_integrable_smul'
          (f := fun z => ENNReal.ofReal (F N s z)) hFm.ennreal_ofReal
          (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)).1 hw
        refine h.congr (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (hFpos z).le, smul_eq_mul]
        conv_lhs => rw [← Real.rpow_one (F N s z)]
        rw [← Real.rpow_mul (hFpos z).le, one_mul, ← Real.rpow_add (hFpos z)]
        norm_num
      refine (h34.const_mul Cd).mono'
        ((hC1.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable)
        (Eventually.of_forall fun z => ?_)
      have h := (hd N hN s hs z).1
      rw [norm_iteratedFDeriv_one, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num] at h
      rwa [norm_norm]
    -- truncation of the field
    set Gn : ℕ → Pos → Pos := fun n => {x | ‖G x‖ ≤ n}.indicator G with hGn
    have hGnm : ∀ n, Measurable (Gn n) := fun n =>
      hGm.indicator (measurableSet_le hGm.norm measurable_const)
    have h0 : ∀ n, ∫ z, inner ℝ (velocityScore (F N) s z) (Gn n z.1) ∂μ = 0 := by
      intro n
      refine zsp7_centre hC1 hFpos hZ.2.1 hfd (hGnm n) (CG := (n : ℝ)) (Nat.cast_nonneg n)
        (fun x => ?_)
      simp only [hGn]
      by_cases h : x ∈ {x | ‖G x‖ ≤ n}
      · rw [indicator_of_mem h]; exact h
      · rw [indicator_of_notMem h, norm_zero]; exact Nat.cast_nonneg n
    have hlim : Tendsto (fun n => ∫ z, inner ℝ (velocityScore (F N) s z) (Gn n z.1) ∂μ) atTop
        (𝓝 (∫ z, inner ℝ (velocityScore (F N) s z) (G z.1) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun z => ‖velocityScore (F N) s z‖ * ‖G z.1‖)
        (fun n => (hψm.inner ((hGnm n).comp measurable_fst)).aestronglyMeasurable) hdom
        (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
      · refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        exact norm_indicator_le_norm_self _ _
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨n0, hn0⟩ := exists_nat_ge ‖G z.1‖
        filter_upwards [eventually_ge_atTop n0] with n hn
        have h : z.1 ∈ {x | ‖G x‖ ≤ n} := hn0.trans (Nat.cast_le.2 hn)
        simp only [hGn]
        rw [indicator_of_mem h]
    simp only [h0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- L5. Model: `ProcessRegErrors` (`varSup_reg_errors`), `ProcessCompCont`, `ProcessQuadInc`,
`ProcessPairEnvelope.varSup_process_pair_envelope` (reused as is). -/
theorem zsp_5_quad (hα1 : 1 < α) (hα2 : α ≤ maxSubcriticalAlpha) (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f)) (D : LinearisedData α T f) (hχ : SmoothCutoff χ)
    (P : ZsbArray D F χ) (hP : ZsbRegular P) (hb : ZspBasic D F) (hz : ZspBack D P)
    (hl : ZspPLip D P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, R ≤ 1 → ∀ N : ℕ, ∀ hN : 1 ≤ N,
      ∀ s ∈ processTimeInterval T, ∃ e : Config N → ℝ≥0∞, Measurable e ∧
        (∫⁻ z, e z ∂productLaw (F N) s N) ≤ ENNReal.ofReal (C * R ^ (2 - α)) ∧
        ∀ z, ∀ t ∈ Icc s T,
          ENNReal.ofReal |pairKernelAverage (zspQuad D P R hR N hN s t) z| ≤ e z := by
  have hα : IsRieszExponent α :=
    ⟨hα1, lt_of_le_of_lt hα2 (by unfold maxSubcriticalAlpha; norm_num)⟩
  exact zsp5_main hα1 hα2 hf H D hχ P hP hb hz hl
    (fun R hR hR1 N hN s hs => zsp5_Q_centred hα1 hα2 H hχ hb hR hR1 hN hs)
    (fun R hR _ N hN s hs z z' => zsp5c_quad_cont hα hχ hb hP hR H hN hs z z')
    (fun R hR _ N hN s hs t ht => zsp5c_quad_meas hα hχ hb hP hR H hN hs ht)
    (fun R hR _ N hN s hs t ht z z' => zsp5c_quad_integrable hα hχ hb hP hR H hN hs ht z z')

end RieszChaos.ProofsB

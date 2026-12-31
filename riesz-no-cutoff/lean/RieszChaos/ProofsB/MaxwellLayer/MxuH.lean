module

public import RieszChaos.ProofsB.MaxwellLayer.MxuB
public import RieszChaos.ProofsB.MaxwellLayer.MxkB1
public import RieszChaos.ProofsB.MaxwellLayer.MxkB2
public import RieszChaos.ProofsB.MaxwellLayer.MxkB3
public import RieszChaos.ProofsB.ExactCoulombCutoffL1

/-! # Integrability of the kernel of a polynomially bounded symbol -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

lemma mxu_bracket_measurable : Measurable (fun z : Phase => japaneseBracket z) := by
  unfold japaneseBracket phaseNormSq
  fun_prop

/-- The density times a power of the Japanese bracket is majorised by a product of position and
velocity decays. -/
lemma mxu_bracket_majorant {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      f t z * japaneseBracket z ^ k ≤ A * (mxkPhi z.1 * mxkPhi z.2) := by
  obtain ⟨C, hC, H⟩ := h.schwartz.bound 0 (k + 8)
  refine ⟨C, hC, fun t ht z => ?_⟩
  have hpos : 0 < f t z := h.positive t ht z
  have hBsq := mxk_bracket_sq z
  set B := japaneseBracket z with hBdef
  have hH := H t ht z
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hpos.le] at hH
  have hsq : (1 + ‖z.1‖ ^ 2) ^ 2 * (1 + ‖z.2‖ ^ 2) ^ 2 ≤ B ^ 8 := by
    have ha : 0 ≤ ‖z.1‖ ^ 2 := by positivity
    have hb : 0 ≤ ‖z.2‖ ^ 2 := by positivity
    have key : (1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2) ≤ (B ^ 2) ^ 2 := by
      rw [hBsq]
      nlinarith [sq_nonneg (‖z.1‖ ^ 2 - 1), sq_nonneg (‖z.2‖ ^ 2 - 1), mul_nonneg ha hb]
    have e8 : B ^ 8 = (B ^ 2) ^ 4 := by ring
    rw [e8]
    have e2 : (1 + ‖z.1‖ ^ 2) ^ 2 * (1 + ‖z.2‖ ^ 2) ^ 2
        = ((1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2)) ^ 2 := by ring
    rw [e2]
    have hnn : 0 ≤ (1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2) := by positivity
    calc ((1 + ‖z.1‖ ^ 2) * (1 + ‖z.2‖ ^ 2)) ^ 2 ≤ ((B ^ 2) ^ 2) ^ 2 :=
          pow_le_pow_left₀ hnn key 2
      _ = (B ^ 2) ^ 4 := by ring
  have hBpos : 0 < B ^ 8 := pow_pos (lt_of_lt_of_le one_pos (mxk_bracket_one_le z)) 8
  have hfB : f t z * B ^ k * B ^ 8 ≤ C := by
    have e : B ^ k * B ^ 8 = B ^ (k + 8) := by rw [pow_add]
    calc f t z * B ^ k * B ^ 8 = B ^ (k + 8) * f t z := by rw [← e]; ring
      _ ≤ C := hH
  have hinv : 1 / B ^ 8 ≤ mxkPhi z.1 * mxkPhi z.2 := by
    rw [mxkPhi_eq, mxkPhi_eq, ← mul_inv, div_eq_mul_inv, one_mul]
    exact inv_anti₀ (by positivity) hsq
  have hmaj : f t z * B ^ k ≤ C / B ^ 8 := by
    rw [le_div_iff₀ hBpos]; exact hfB
  calc f t z * B ^ k ≤ C / B ^ 8 := hmaj
    _ = C * (1 / B ^ 8) := by ring
    _ ≤ C * (mxkPhi z.1 * mxkPhi z.2) := mul_le_mul_of_nonneg_left hinv hC

/-- The majorant in `ENNReal` form. -/
lemma mxu_pt_bound {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ENNReal.ofReal (f t z) * ENNReal.ofReal (japaneseBracket z ^ k) ≤
        ENNReal.ofReal A * (ENNReal.ofReal (mxkPhi z.1) * ENNReal.ofReal (mxkPhi z.2)) := by
  obtain ⟨A, hA, H⟩ := mxu_bracket_majorant h k
  refine ⟨A, hA, fun t ht z => ?_⟩
  rw [← ENNReal.ofReal_mul (h.positive t ht z).le, ← ENNReal.ofReal_mul (mxkPhi_nonneg z.1),
    ← ENNReal.ofReal_mul hA]
  exact ENNReal.ofReal_le_ofReal (H t ht z)

/-- The single weighted integral against the Vlasov measure is bounded uniformly in the point. -/
lemma mxu_M1 {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) (k : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal (japaneseBracket w ^ k) * ENNReal.ofReal (‖x - w.1‖ ^ (-(2 : ℝ)))
        ∂(vlasovMeasure f t) ≤ C := by
  obtain ⟨A, hA, hpt⟩ := mxu_pt_bound h k
  obtain ⟨CK, hCK, hconv⟩ := mxk_conv_uniform
  refine ⟨ENNReal.ofReal A * (CK * ∫⁻ y, ENNReal.ofReal (mxkPhi y)), ?_, ?_⟩
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top hCK mxk_phi_lintegral_lt_top')
  intro t ht x
  have hm := mxk_meas_of_cont h ht
  have hF : Measurable (fun w : Phase => ENNReal.ofReal (japaneseBracket w ^ k) *
      ENNReal.ofReal (‖x - w.1‖ ^ (-(2 : ℝ)))) := by
    exact (((mxu_bracket_measurable.pow_const _)).ennreal_ofReal).mul
      (((measurable_const.sub measurable_fst).norm.pow_const _).ennreal_ofReal)
  rw [mxk_vlasov_lintegral hm _ hF]
  have hprod : ∫⁻ w : Phase, (ENNReal.ofReal (mxkPhi w.1) * ENNReal.ofReal (‖x - w.1‖ ^ (-(2 : ℝ))))
      * ENNReal.ofReal (mxkPhi w.2) = (∫⁻ x', ENNReal.ofReal (mxkPhi x') *
        ENNReal.ofReal (‖x - x'‖ ^ (-(2 : ℝ)))) * ∫⁻ y, ENNReal.ofReal (mxkPhi y) := by
    rw [Measure.volume_eq_prod]
    refine lintegral_prod_mul (f := fun x' => ENNReal.ofReal (mxkPhi x') *
        ENNReal.ofReal (‖x - x'‖ ^ (-(2 : ℝ)))) (g := fun y => ENNReal.ofReal (mxkPhi y)) ?_ ?_
    · exact ((ENNReal.measurable_ofReal.comp mxkPhi_measurable).mul
        (((measurable_const.sub measurable_id).norm.pow_const _).ennreal_ofReal)).aemeasurable
    · exact (ENNReal.measurable_ofReal.comp mxkPhi_measurable).aemeasurable
  calc ∫⁻ w : Phase, ENNReal.ofReal (f t w) * (ENNReal.ofReal (japaneseBracket w ^ k) *
        ENNReal.ofReal (‖x - w.1‖ ^ (-(2 : ℝ))))
      ≤ ∫⁻ w : Phase, ENNReal.ofReal A * ((ENNReal.ofReal (mxkPhi w.1) *
          ENNReal.ofReal (‖x - w.1‖ ^ (-(2 : ℝ)))) * ENNReal.ofReal (mxkPhi w.2)) := by
        apply lintegral_mono
        intro w
        have hw := hpt t ht w
        calc ENNReal.ofReal (f t w) * (ENNReal.ofReal (japaneseBracket w ^ k) *
              ENNReal.ofReal (‖x - w.1‖ ^ (-(2 : ℝ))))
            = (ENNReal.ofReal (f t w) * ENNReal.ofReal (japaneseBracket w ^ k)) *
                ENNReal.ofReal (‖x - w.1‖ ^ (-(2 : ℝ))) := by ring
          _ ≤ (ENNReal.ofReal A * (ENNReal.ofReal (mxkPhi w.1) * ENNReal.ofReal (mxkPhi w.2))) *
                ENNReal.ofReal (‖x - w.1‖ ^ (-(2 : ℝ))) := by gcongr
          _ = _ := by ring
    _ = ENNReal.ofReal A * ((∫⁻ x', ENNReal.ofReal (mxkPhi x') *
          ENNReal.ofReal (‖x - x'‖ ^ (-(2 : ℝ)))) * ∫⁻ y, ENNReal.ofReal (mxkPhi y)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hprod]
    _ ≤ ENNReal.ofReal A * (CK * ∫⁻ y, ENNReal.ofReal (mxkPhi y)) := by
        gcongr
        exact hconv x

/-- The double weighted integral against the product Vlasov measure is bounded uniformly. -/
lemma mxu_M2 {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) (k : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ profileTimeInterval T,
      ∫⁻ p, ENNReal.ofReal (japaneseBracket p.1 ^ k) * (ENNReal.ofReal (japaneseBracket p.2 ^ k) *
        ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ (-(2 : ℝ))))
        ∂((vlasovMeasure f t).prod (vlasovMeasure f t)) ≤ C := by
  obtain ⟨C1, hC1, hM1⟩ := mxu_M1 h k
  obtain ⟨A, hA, hpt⟩ := mxu_pt_bound h k
  refine ⟨ENNReal.ofReal A * ((∫⁻ y, ENNReal.ofReal (mxkPhi y)) *
      (∫⁻ y, ENNReal.ofReal (mxkPhi y))) * C1, ?_, ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top mxk_phi_lintegral_lt_top' mxk_phi_lintegral_lt_top')) hC1
  intro t ht
  have hm := mxk_meas_of_cont h ht
  have m1 : Measurable (fun p : Phase × Phase => ENNReal.ofReal (japaneseBracket p.1 ^ k)) :=
    ((mxu_bracket_measurable.comp measurable_fst).pow_const _).ennreal_ofReal
  have m2 : Measurable (fun p : Phase × Phase => ENNReal.ofReal (japaneseBracket p.2 ^ k)) :=
    ((mxu_bracket_measurable.comp measurable_snd).pow_const _).ennreal_ofReal
  have m3 : Measurable (fun p : Phase × Phase =>
      ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ (-(2 : ℝ)))) :=
    ((((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).norm.pow_const _)).ennreal_ofReal
  have hmeasF : Measurable (fun p : Phase × Phase => ENNReal.ofReal (japaneseBracket p.1 ^ k) *
      (ENNReal.ofReal (japaneseBracket p.2 ^ k) *
        ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ (-(2 : ℝ))))) := m1.mul (m2.mul m3)
  rw [lintegral_prod _ hmeasF.aemeasurable]
  have hF2 : Measurable (fun z : Phase => ENNReal.ofReal (japaneseBracket z ^ k)) :=
    (mxu_bracket_measurable.pow_const _).ennreal_ofReal
  calc ∫⁻ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal (japaneseBracket z ^ k) *
        (ENNReal.ofReal (japaneseBracket w ^ k) * ENNReal.ofReal (‖z.1 - w.1‖ ^ (-(2 : ℝ))))
          ∂(vlasovMeasure f t) ∂(vlasovMeasure f t)
      ≤ ∫⁻ z : Phase, ENNReal.ofReal (japaneseBracket z ^ k) * C1 ∂(vlasovMeasure f t) := by
        have key : ∀ z : Phase, ∫⁻ w : Phase, ENNReal.ofReal (japaneseBracket z ^ k) *
            (ENNReal.ofReal (japaneseBracket w ^ k) * ENNReal.ofReal (‖z.1 - w.1‖ ^ (-(2 : ℝ))))
            ∂(vlasovMeasure f t) = ENNReal.ofReal (japaneseBracket z ^ k) *
              ∫⁻ w : Phase, ENNReal.ofReal (japaneseBracket w ^ k) *
                ENNReal.ofReal (‖z.1 - w.1‖ ^ (-(2 : ℝ))) ∂(vlasovMeasure f t) := by
          intro z
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_mono
        intro z
        exact (le_of_eq (key z)).trans (mul_le_mul' le_rfl (hM1 t ht z.1))
    _ = (∫⁻ z : Phase, ENNReal.ofReal (japaneseBracket z ^ k) ∂(vlasovMeasure f t)) * C1 := by
        rw [lintegral_mul_const' _ _ hC1.ne]
    _ = (∫⁻ z : Phase, ENNReal.ofReal (f t z) * ENNReal.ofReal (japaneseBracket z ^ k)) * C1 := by
        rw [mxk_vlasov_lintegral hm _ hF2]
    _ ≤ (∫⁻ z : Phase, ENNReal.ofReal A * (ENNReal.ofReal (mxkPhi z.1) * ENNReal.ofReal (mxkPhi z.2))) * C1 :=
        mul_le_mul' (lintegral_mono (fun z => hpt t ht z)) le_rfl
    _ = ENNReal.ofReal A * ((∫⁻ y, ENNReal.ofReal (mxkPhi y)) *
          (∫⁻ y, ENNReal.ofReal (mxkPhi y))) * C1 := by
        have hP : ∫⁻ a : Phase, ENNReal.ofReal (mxkPhi a.1) * ENNReal.ofReal (mxkPhi a.2)
            ∂(Measure.prod volume volume) =
            (∫⁻ y, ENNReal.ofReal (mxkPhi y)) * (∫⁻ y, ENNReal.ofReal (mxkPhi y)) :=
          lintegral_prod_mul (f := fun y => ENNReal.ofReal (mxkPhi y))
            (g := fun y => ENNReal.ofReal (mxkPhi y))
            (ENNReal.measurable_ofReal.comp mxkPhi_measurable).aemeasurable
            (ENNReal.measurable_ofReal.comp mxkPhi_measurable).aemeasurable
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.volume_eq_prod, hP]

/-- A nonnegative measurable function with finite lower integral is integrable. -/
lemma mxu_integrable_of_lintegral {α : Type*} [MeasurableSpace α] {ν : Measure α} {g : α → ℝ}
    (hm : Measurable g) (hg : ∀ a, 0 ≤ g a) {C : ℝ≥0∞} (hC : C < ⊤)
    (hle : ∫⁻ a, ENNReal.ofReal (g a) ∂ν ≤ C) : Integrable g ν := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hg)]
  exact lt_of_le_of_lt hle hC

/-- The kernel of a polynomially bounded symbol is integrable, uniformly in the time, with first
norm bounded by a constant times the size of the symbol. -/
theorem mxu_ker_bound : MxuKerBound := by
  intro T f h k
  obtain ⟨C2, hC2, hM2⟩ := mxu_M2 h k
  refine ⟨2 * C2.toReal, mul_nonneg (by norm_num) ENNReal.toReal_nonneg, ?_⟩
  intro s hs x hx M hM hb
  set μ := vlasovMeasure f s with hμ
  obtain ⟨C1, hC1, hM1⟩ := mxu_M1 h k
  have hBnn : ∀ z : Phase, 0 ≤ japaneseBracket z ^ k :=
    fun z => pow_nonneg (le_trans zero_le_one (mxk_bracket_one_le z)) k
  -- the pointwise bound of the kernel
  have hpt : ∀ p : Phase × Phase, |ker x (rieszKernel 2) p.1 p.2| ≤
      (2 * M) * (japaneseBracket p.1 ^ k * (japaneseBracket p.2 ^ k *
        ‖p.1.1 - p.2.1‖ ^ (-(2 : ℝ)))) := by
    intro p
    have h1 := abs_real_inner_le_norm (x p.1 - x p.2) (rieszKernel 2 (p.1.1 - p.2.1))
    rw [norm_rieszKernel_two] at h1
    have hs' : ‖x p.1 - x p.2‖ ≤ M * japaneseBracket p.1 ^ k + M * japaneseBracket p.2 ^ k :=
      (norm_sub_le _ _).trans (add_le_add (hb p.1) (hb p.2))
    have hr : 0 ≤ ‖p.1.1 - p.2.1‖ ^ (-(2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    have ha : 1 ≤ japaneseBracket p.1 ^ k := one_le_pow₀ (mxk_bracket_one_le _)
    have hb' : 1 ≤ japaneseBracket p.2 ^ k := one_le_pow₀ (mxk_bracket_one_le _)
    have hab : japaneseBracket p.1 ^ k + japaneseBracket p.2 ^ k ≤
        2 * (japaneseBracket p.1 ^ k * japaneseBracket p.2 ^ k) := by nlinarith
    have hsum : M * japaneseBracket p.1 ^ k + M * japaneseBracket p.2 ^ k ≤
        M * (2 * (japaneseBracket p.1 ^ k * japaneseBracket p.2 ^ k)) := by
      have := mul_le_mul_of_nonneg_left hab hM
      nlinarith
    calc |ker x (rieszKernel 2) p.1 p.2|
        = |⟪x p.1 - x p.2, rieszKernel 2 (p.1.1 - p.2.1)⟫_ℝ| := rfl
      _ ≤ ‖x p.1 - x p.2‖ * ‖p.1.1 - p.2.1‖ ^ (-(2 : ℝ)) := h1
      _ ≤ (M * japaneseBracket p.1 ^ k + M * japaneseBracket p.2 ^ k) *
            ‖p.1.1 - p.2.1‖ ^ (-(2 : ℝ)) := by
          exact mul_le_mul_of_nonneg_right hs' hr
      _ ≤ (M * (2 * (japaneseBracket p.1 ^ k * japaneseBracket p.2 ^ k))) *
            ‖p.1.1 - p.2.1‖ ^ (-(2 : ℝ)) := mul_le_mul_of_nonneg_right hsum hr
      _ = _ := by ring
  have hmeas : Measurable (Function.uncurry (ker x (rieszKernel 2))) := by
    show Measurable (fun p : Phase × Phase =>
      ⟪x p.1 - x p.2, rieszKernel 2 (p.1.1 - p.2.1)⟫_ℝ)
    have hf : Measurable (fun p : Phase × Phase => x p.1 - x p.2) :=
      (hx.comp measurable_fst).sub (hx.comp measurable_snd)
    have hg : Measurable (fun p : Phase × Phase => rieszKernel 2 (p.1.1 - p.2.1)) :=
      (RieszChaos.Proofs.pr_rieszKernel_measurable 2).comp
        ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
    exact hf.inner hg
  have hsec : ∀ z : Phase, Measurable (ker x (rieszKernel 2) z) := fun z =>
    Measurable.of_uncurry_left (x := z) hmeas
  -- the weight `⟨w⟩^k |z - w|^(-2)` is integrable in `w`, for each `z`
  have hH : ∀ z : Phase,
      Integrable (fun w : Phase => japaneseBracket w ^ k * ‖z.1 - w.1‖ ^ (-(2 : ℝ))) μ := by
    intro z
    refine mxu_integrable_of_lintegral ?_ ?_ hC1 ?_
    · exact (mxu_bracket_measurable.pow_const _).mul
        ((measurable_const.sub measurable_fst).norm.pow_const _)
    · intro w
      exact mul_nonneg (hBnn w) (Real.rpow_nonneg (norm_nonneg _) _)
    · have e : ∀ w : Phase, ENNReal.ofReal (japaneseBracket w ^ k * ‖z.1 - w.1‖ ^ (-(2 : ℝ))) =
          ENNReal.ofReal (japaneseBracket w ^ k) * ENNReal.ofReal (‖z.1 - w.1‖ ^ (-(2 : ℝ))) :=
        fun w => ENNReal.ofReal_mul (hBnn w)
      calc ∫⁻ w, ENNReal.ofReal (japaneseBracket w ^ k * ‖z.1 - w.1‖ ^ (-(2 : ℝ))) ∂μ
          = ∫⁻ w, ENNReal.ofReal (japaneseBracket w ^ k) *
              ENNReal.ofReal (‖z.1 - w.1‖ ^ (-(2 : ℝ))) ∂μ := lintegral_congr e
        _ ≤ C1 := hM1 s hs z.1
  have hint : ∀ z : Phase, Integrable (ker x (rieszKernel 2) z) μ := by
    intro z
    refine Integrable.mono' ((hH z).const_mul (2 * M * japaneseBracket z ^ k))
      (hsec z).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs]
    refine le_of_le_of_eq (hpt (z, w)) ?_
    ring
  have hG : Integrable (fun p : Phase × Phase => japaneseBracket p.1 ^ k *
      (japaneseBracket p.2 ^ k * ‖p.1.1 - p.2.1‖ ^ (-(2 : ℝ)))) (μ.prod μ) := by
    refine mxu_integrable_of_lintegral ?_ ?_ hC2 ?_
    · exact ((mxu_bracket_measurable.comp measurable_fst).pow_const _).mul
        (((mxu_bracket_measurable.comp measurable_snd).pow_const _).mul
          ((((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).norm).pow_const _))
    · intro p
      exact mul_nonneg (hBnn p.1) (mul_nonneg (hBnn p.2) (Real.rpow_nonneg (norm_nonneg _) _))
    · refine (lintegral_congr fun p => ?_).le.trans (hM2 s hs)
      rw [ENNReal.ofReal_mul (hBnn p.1), ENNReal.ofReal_mul (hBnn p.2)]
  have hnn : 0 ≤ᵐ[μ.prod μ] fun p : Phase × Phase => |ker x (rieszKernel 2) p.1 p.2| :=
    ae_of_all _ fun p => abs_nonneg _
  have hmeasAbs : Measurable (fun p : Phase × Phase => |ker x (rieszKernel 2) p.1 p.2|) :=
    continuous_abs.measurable.comp hmeas
  refine ⟨hint, ?_, ?_⟩
  · refine Integrable.mono' (hG.const_mul (2 * M)) hmeas.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    refine le_of_le_of_eq (hpt p) ?_
    ring
  · have hle : ∫⁻ p, ENNReal.ofReal |ker x (rieszKernel 2) p.1 p.2| ∂(μ.prod μ) ≤
        ENNReal.ofReal (2 * M) * C2 := by
      calc ∫⁻ p, ENNReal.ofReal |ker x (rieszKernel 2) p.1 p.2| ∂(μ.prod μ)
          ≤ ∫⁻ p, ENNReal.ofReal (2 * M) * (ENNReal.ofReal (japaneseBracket p.1 ^ k) *
              (ENNReal.ofReal (japaneseBracket p.2 ^ k) *
                ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ (-(2 : ℝ))))) ∂(μ.prod μ) := by
            apply lintegral_mono
            intro p
            refine (ENNReal.ofReal_le_ofReal (hpt p)).trans (le_of_eq ?_)
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (hBnn p.1),
              ENNReal.ofReal_mul (hBnn p.2)]
        _ = ENNReal.ofReal (2 * M) * ∫⁻ p, (ENNReal.ofReal (japaneseBracket p.1 ^ k) *
              (ENNReal.ofReal (japaneseBracket p.2 ^ k) *
                ENNReal.ofReal (‖p.1.1 - p.2.1‖ ^ (-(2 : ℝ))))) ∂(μ.prod μ) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (2 * M) * C2 := mul_le_mul' le_rfl (hM2 s hs)
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeasAbs.aestronglyMeasurable]
    have hfin : ENNReal.ofReal (2 * M) * C2 ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC2.ne
    calc (∫⁻ p, ENNReal.ofReal |ker x (rieszKernel 2) p.1 p.2| ∂(μ.prod μ)).toReal
        ≤ (ENNReal.ofReal (2 * M) * C2).toReal := ENNReal.toReal_mono hfin hle
      _ = 2 * C2.toReal * M := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
          ring

end RieszChaos.ProofsB.Mxw

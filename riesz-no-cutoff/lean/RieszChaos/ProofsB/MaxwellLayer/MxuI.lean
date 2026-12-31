module

public import RieszChaos.ProofsB.MaxwellLayer.MxuH
public import RieszChaos.ProofsB.MaxwellLayer.MxkK2
public import RieszChaos.ProofsB.MaxwellLayer.MxeB
public import RieszChaos.ProofsB.E4Inc.E4IncPhysAdapter

/-! # Symbols and fields: integrability of the kernels and linearity of the centred pair average -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The bracket moment of the Vlasov measure is bounded uniformly in the time. -/
lemma mxi_moment {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) (k : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t ∈ profileTimeInterval T,
      ∫⁻ w, ENNReal.ofReal (japaneseBracket w ^ k) ∂(vlasovMeasure f t) ≤ C := by
  obtain ⟨A, hA, hpt⟩ := mxu_pt_bound h k
  refine ⟨ENNReal.ofReal A * ((∫⁻ y, ENNReal.ofReal (mxkPhi y)) *
      (∫⁻ y, ENNReal.ofReal (mxkPhi y))), ?_, ?_⟩
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top mxk_phi_lintegral_lt_top' mxk_phi_lintegral_lt_top')
  intro t ht
  have hm := mxk_meas_of_cont h ht
  have hB : Measurable (fun w : Phase => ENNReal.ofReal (japaneseBracket w ^ k)) :=
    (mxu_bracket_measurable.pow_const _).ennreal_ofReal
  have hP : ∫⁻ a : Phase, ENNReal.ofReal (mxkPhi a.1) * ENNReal.ofReal (mxkPhi a.2)
      ∂(Measure.prod volume volume) =
      (∫⁻ y, ENNReal.ofReal (mxkPhi y)) * (∫⁻ y, ENNReal.ofReal (mxkPhi y)) :=
    lintegral_prod_mul (f := fun y => ENNReal.ofReal (mxkPhi y))
      (g := fun y => ENNReal.ofReal (mxkPhi y))
      (ENNReal.measurable_ofReal.comp mxkPhi_measurable).aemeasurable
      (ENNReal.measurable_ofReal.comp mxkPhi_measurable).aemeasurable
  calc ∫⁻ w, ENNReal.ofReal (japaneseBracket w ^ k) ∂(vlasovMeasure f t)
      = ∫⁻ w, ENNReal.ofReal (f t w) * ENNReal.ofReal (japaneseBracket w ^ k) :=
        mxk_vlasov_lintegral hm _ hB
    _ ≤ ∫⁻ w : Phase, ENNReal.ofReal A * (ENNReal.ofReal (mxkPhi w.1) *
          ENNReal.ofReal (mxkPhi w.2)) := lintegral_mono (fun w => hpt t ht w)
    _ = ENNReal.ofReal A * ((∫⁻ y, ENNReal.ofReal (mxkPhi y)) *
          (∫⁻ y, ENNReal.ofReal (mxkPhi y))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.volume_eq_prod, hP]

/-- The kernel of a symbol `g` and a field `L` is integrable in each variable and jointly, for a
field bounded by `C (|y|^(-2) + 1)` which is odd. -/
lemma mxi_ker_hyp {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) (k : ℕ) {L : Pos → Pos}
    (hLm : Measurable L) (hLodd : ∀ y, L (-y) = -L y) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ y, ‖L y‖ ≤ C * (‖y‖ ^ (-(2 : ℝ)) + 1)) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {x : Phase → Pos} (hx : Measurable x) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ z, ‖x z‖ ≤ M * japaneseBracket z ^ k) :
    Measurable (Function.uncurry (ker x L)) ∧
      Integrable (Function.uncurry (ker x L)) ((vlasovMeasure f s).prod (vlasovMeasure f s)) ∧
      (∀ z, Integrable (ker x L z) (vlasovMeasure f s)) ∧
      (∀ z', Integrable (fun w => ker x L w z') (vlasovMeasure f s)) := by
  set μ := vlasovMeasure f s with hμ
  obtain ⟨C1, hC1, hM1⟩ := mxu_M1 h k
  obtain ⟨C2, hC2, hM2⟩ := mxu_M2 h k
  obtain ⟨CB, hCB, hMB⟩ := mxi_moment h k
  have hBnn : ∀ z : Phase, 0 ≤ japaneseBracket z ^ k :=
    fun z => pow_nonneg (le_trans zero_le_one (mxk_bracket_one_le z)) k
  have hrnn : ∀ y : Pos, 0 ≤ ‖y‖ ^ (-(2 : ℝ)) + 1 := fun y =>
    add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) zero_le_one
  -- measurability of the kernel
  have hmeas : Measurable (Function.uncurry (ker x L)) := by
    show Measurable (fun p : Phase × Phase => ⟪x p.1 - x p.2, L (p.1.1 - p.2.1)⟫_ℝ)
    have hf : Measurable (fun p : Phase × Phase => x p.1 - x p.2) :=
      (hx.comp measurable_fst).sub (hx.comp measurable_snd)
    have hg : Measurable (fun p : Phase × Phase => L (p.1.1 - p.2.1)) :=
      hLm.comp ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
    exact hf.inner hg
  have hsec : ∀ z : Phase, Measurable (ker x L z) := fun z =>
    Measurable.of_uncurry_left (x := z) hmeas
  -- the pointwise bound
  have hpt : ∀ p : Phase × Phase, ‖ker x L p.1 p.2‖ ≤
      (2 * M * C) * (japaneseBracket p.1 ^ k * (japaneseBracket p.2 ^ k *
        ‖p.1.1 - p.2.1‖ ^ (-(2 : ℝ))) + japaneseBracket p.1 ^ k * japaneseBracket p.2 ^ k) := by
    intro p
    have h1 := abs_real_inner_le_norm (x p.1 - x p.2) (L (p.1.1 - p.2.1))
    have hs' : ‖x p.1 - x p.2‖ ≤ M * japaneseBracket p.1 ^ k + M * japaneseBracket p.2 ^ k :=
      (norm_sub_le _ _).trans (add_le_add (hb p.1) (hb p.2))
    have hLy := hL (p.1.1 - p.2.1)
    have ha : 1 ≤ japaneseBracket p.1 ^ k := one_le_pow₀ (mxk_bracket_one_le _)
    have hb' : 1 ≤ japaneseBracket p.2 ^ k := one_le_pow₀ (mxk_bracket_one_le _)
    have hab : japaneseBracket p.1 ^ k + japaneseBracket p.2 ^ k ≤
        2 * (japaneseBracket p.1 ^ k * japaneseBracket p.2 ^ k) := by nlinarith
    have hMab : M * japaneseBracket p.1 ^ k + M * japaneseBracket p.2 ^ k ≤
        (2 * M) * (japaneseBracket p.1 ^ k * japaneseBracket p.2 ^ k) := by
      have := mul_le_mul_of_nonneg_left hab hM
      nlinarith
    calc ‖ker x L p.1 p.2‖ = |⟪x p.1 - x p.2, L (p.1.1 - p.2.1)⟫_ℝ| := by
          rw [Real.norm_eq_abs]; rfl
      _ ≤ ‖x p.1 - x p.2‖ * ‖L (p.1.1 - p.2.1)‖ := h1
      _ ≤ (M * japaneseBracket p.1 ^ k + M * japaneseBracket p.2 ^ k) *
            (C * (‖p.1.1 - p.2.1‖ ^ (-(2 : ℝ)) + 1)) :=
          mul_le_mul hs' hLy (norm_nonneg _)
            (add_nonneg (mul_nonneg hM (hBnn p.1)) (mul_nonneg hM (hBnn p.2)))
      _ ≤ ((2 * M) * (japaneseBracket p.1 ^ k * japaneseBracket p.2 ^ k)) *
            (C * (‖p.1.1 - p.2.1‖ ^ (-(2 : ℝ)) + 1)) :=
          mul_le_mul_of_nonneg_right hMab (mul_nonneg hC (hrnn _))
      _ = _ := by ring
  -- the weight in the second variable, integrable for each first variable
  have hMom : Integrable (fun w : Phase => japaneseBracket w ^ k) μ :=
    mxu_integrable_of_lintegral (mxu_bracket_measurable.pow_const _) hBnn hCB (hMB s hs)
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
  -- rows
  have hrow : ∀ z : Phase, Integrable (ker x L z) μ := by
    intro z
    have hdom : Integrable (fun w : Phase => (2 * M * C * japaneseBracket z ^ k) *
        (japaneseBracket w ^ k * ‖z.1 - w.1‖ ^ (-(2 : ℝ)) + japaneseBracket w ^ k)) μ :=
      ((hH z).add hMom).const_mul _
    exact Integrable.mono' hdom (hsec z).aestronglyMeasurable
      (ae_of_all _ fun w => le_trans (hpt (z, w)) (le_of_eq (by beta_reduce; ring)))
  -- the joint integrability
  have hG1 : Integrable (fun p : Phase × Phase => japaneseBracket p.1 ^ k * japaneseBracket p.2 ^ k)
      (μ.prod μ) := by
    refine mxu_integrable_of_lintegral ?_ ?_ (ENNReal.mul_lt_top hCB hCB) ?_
    · exact ((mxu_bracket_measurable.comp measurable_fst).pow_const _).mul
        ((mxu_bracket_measurable.comp measurable_snd).pow_const _)
    · intro p
      exact mul_nonneg (hBnn p.1) (hBnn p.2)
    · have e : ∀ p : Phase × Phase, ENNReal.ofReal (japaneseBracket p.1 ^ k * japaneseBracket p.2 ^ k) =
          ENNReal.ofReal (japaneseBracket p.1 ^ k) * ENNReal.ofReal (japaneseBracket p.2 ^ k) :=
        fun p => ENNReal.ofReal_mul (hBnn p.1)
      rw [lintegral_congr e]
      calc ∫⁻ p : Phase × Phase, ENNReal.ofReal (japaneseBracket p.1 ^ k) *
            ENNReal.ofReal (japaneseBracket p.2 ^ k) ∂(μ.prod μ)
          = (∫⁻ w, ENNReal.ofReal (japaneseBracket w ^ k) ∂μ) *
              (∫⁻ w, ENNReal.ofReal (japaneseBracket w ^ k) ∂μ) :=
            lintegral_prod_mul (f := fun w => ENNReal.ofReal (japaneseBracket w ^ k))
              (g := fun w => ENNReal.ofReal (japaneseBracket w ^ k))
              ((ENNReal.measurable_ofReal.comp (mxu_bracket_measurable.pow_const _))).aemeasurable
              ((ENNReal.measurable_ofReal.comp (mxu_bracket_measurable.pow_const _))).aemeasurable
        _ ≤ CB * CB := mul_le_mul' (hMB s hs) (hMB s hs)
  have hG2 : Integrable (fun p : Phase × Phase =>
      japaneseBracket p.1 ^ k * (japaneseBracket p.2 ^ k * ‖p.1.1 - p.2.1‖ ^ (-(2 : ℝ))))
      (μ.prod μ) := by
    refine mxu_integrable_of_lintegral ?_ ?_ hC2 ?_
    · exact ((mxu_bracket_measurable.comp measurable_fst).pow_const _).mul
        (((mxu_bracket_measurable.comp measurable_snd).pow_const _).mul
          ((((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)).norm).pow_const _))
    · intro p
      exact mul_nonneg (hBnn p.1) (mul_nonneg (hBnn p.2) (Real.rpow_nonneg (norm_nonneg _) _))
    · refine (lintegral_congr fun p => ?_).le.trans (hM2 s hs)
      rw [ENNReal.ofReal_mul (hBnn p.1), ENNReal.ofReal_mul (hBnn p.2)]
  -- the kernel is jointly integrable
  have hjoint : Integrable (Function.uncurry (ker x L)) (μ.prod μ) := by
    have hdom : Integrable (fun p : Phase × Phase => (2 * M * C) *
        (japaneseBracket p.1 ^ k * (japaneseBracket p.2 ^ k * ‖p.1.1 - p.2.1‖ ^ (-(2 : ℝ))) +
          japaneseBracket p.1 ^ k * japaneseBracket p.2 ^ k)) (μ.prod μ) :=
      (hG2.add hG1).const_mul _
    exact Integrable.mono' hdom hmeas.aestronglyMeasurable
      (ae_of_all _ fun p => le_trans (hpt p) (le_of_eq (by beta_reduce; ring)))
  refine ⟨hmeas, hjoint, hrow, ?_⟩
  intro z'
  refine (hrow z').congr (ae_of_all _ fun w => ?_)
  -- the kernel is symmetric because the field is odd
  show ker x L z' w = ker x L w z'
  simp only [ker, position]
  rw [show w.1 - z'.1 = -(z'.1 - w.1) by abel, hLodd, show x w - x z' = -(x z' - x w) by abel,
    inner_neg_left, inner_neg_right, neg_neg]

/-- The kernel of a sum of symbols is the sum of the kernels. -/
lemma mxi_ker_add (g1 g2 : Phase → Pos) (L : Pos → Pos) :
    ker (fun z => g1 z + g2 z) L = fun z z' => ker g1 L z z' + ker g2 L z z' := by
  funext z z'
  unfold ker
  rw [show g1 z + g2 z - (g1 z' + g2 z') = (g1 z - g1 z') + (g2 z - g2 z') by abel,
    inner_add_left]

/-- The kernel of a scalar multiple of a symbol is the scalar multiple of the kernel. -/
lemma mxi_ker_smul (r : ℝ) (g : Phase → Pos) (L : Pos → Pos) :
    ker (fun z => r • g z) L = fun z z' => r * ker g L z z' := by
  funext z z'
  unfold ker
  rw [show r • g z - r • g z' = r • (g z - g z') by rw [smul_sub], real_inner_smul_left]

/-- Separate centring is additive for kernels which are integrable in each variable and jointly. -/
lemma mxi_sepC_add {μ : Measure Phase} [SFinite μ] {P Q : Phase → Phase → ℝ}
    (hP : Integrable (fun p : Phase × Phase => P p.1 p.2) (μ.prod μ))
    (hQ : Integrable (fun p : Phase × Phase => Q p.1 p.2) (μ.prod μ))
    (hPr : ∀ z, Integrable (P z) μ) (hQr : ∀ z, Integrable (Q z) μ)
    (hPc : ∀ z', Integrable (fun w => P w z') μ) (hQc : ∀ z', Integrable (fun w => Q w z') μ) :
    separatelyCentredKernel μ (fun a b => P a b + Q a b) =
      fun z z' => separatelyCentredKernel μ P z z' + separatelyCentredKernel μ Q z z' := by
  funext z z'
  have e1 : ∫ w, (P z w + Q z w) ∂μ = (∫ w, P z w ∂μ) + ∫ w, Q z w ∂μ :=
    integral_add (hPr z) (hQr z)
  have e2 : ∫ w, (P w z' + Q w z') ∂μ = (∫ w, P w z' ∂μ) + ∫ w, Q w z' ∂μ :=
    integral_add (hPc z') (hQc z')
  have inner : ∀ w, ∫ w', (P w w' + Q w w') ∂μ = (∫ w', P w w' ∂μ) + ∫ w', Q w w' ∂μ :=
    fun w => integral_add (hPr w) (hQr w)
  have e3 : ∫ w, (∫ w', (P w w' + Q w w') ∂μ) ∂μ =
      (∫ w, (∫ w', P w w' ∂μ) ∂μ) + ∫ w, (∫ w', Q w w' ∂μ) ∂μ := by
    simp_rw [inner]
    exact integral_add hP.integral_prod_left hQ.integral_prod_left
  unfold separatelyCentredKernel
  beta_reduce
  rw [e1, e2, e3]
  ring

/-- Separate centring commutes with scalar multiples, for every kernel. -/
lemma mxi_sepC_smul (μ : Measure Phase) (r : ℝ) (P : Phase → Phase → ℝ) :
    separatelyCentredKernel μ (fun a b => r * P a b) =
      fun z z' => r * separatelyCentredKernel μ P z z' := by
  funext z z'
  unfold separatelyCentredKernel
  beta_reduce
  simp only [integral_const_mul]
  ring

/-- Additivity of the pair statistic in the symbol, for square integrable kernels: the centred
kernel of the sum of two symbols is the sum of the centred kernels. -/
lemma mxi_B_add {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) (k1 k2 : ℕ) {L : Pos → Pos}
    (hLm : Measurable L) (hLodd : ∀ y, L (-y) = -L y) {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ y, ‖L y‖ ≤ C * (‖y‖ ^ (-(2 : ℝ)) + 1)) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {g1 g2 : Phase → Pos} (hg1 : Measurable g1) (hg2 : Measurable g2) {M1 M2 : ℝ}
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hb1 : ∀ z, ‖g1 z‖ ≤ M1 * japaneseBracket z ^ k1)
    (hb2 : ∀ z, ‖g2 z‖ ≤ M2 * japaneseBracket z ^ k2) {N : ℕ} (Z : Config N) :
    B f s (fun z => g1 z + g2 z) L Z = B f s g1 L Z + B f s g2 L Z := by
  obtain ⟨-, hj1, hr1, hc1⟩ := mxi_ker_hyp h k1 hLm hLodd hC hL hs hg1 hM1 hb1
  obtain ⟨-, hj2, hr2, hc2⟩ := mxi_ker_hyp h k2 hLm hLodd hC hL hs hg2 hM2 hb2
  obtain ⟨Φ, hΦ⟩ := mxe_frame h
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := mxe_prob h hΦ hs
  unfold B
  rw [mxi_ker_add, mxi_sepC_add hj1 hj2 hr1 hr2 hc1 hc2,
    RieszChaos.ProofsB.E4Inc.pairKernelAverage_add']

/-- Homogeneity of the pair statistic in the symbol; no integrability is needed. -/
lemma mxi_B_smul (f : ℝ → Phase → ℝ) (s r : ℝ) (g : Phase → Pos) (L : Pos → Pos) {N : ℕ}
    (Z : Config N) : B f s (fun z => r • g z) L Z = r * B f s g L Z := by
  unfold B
  rw [mxi_ker_smul, mxi_sepC_smul, RieszChaos.ProofsB.E4Inc.pairKernelAverage_const_mul']

/-- The hypotheses of the first norm bound hold for the kernel of a symbol and the Riesz kernel. -/
lemma mxi_first_hyp {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) (k : ℕ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {x : Phase → Pos} (hx : Measurable x) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ z, ‖x z‖ ≤ M * japaneseBracket z ^ k) :
    Measurable (Function.uncurry (ker x (rieszKernel 2))) ∧
      Integrable (Function.uncurry (ker x (rieszKernel 2)))
        ((vlasovMeasure f s).prod (vlasovMeasure f s)) ∧
      (∀ z, Integrable (ker x (rieszKernel 2) z) (vlasovMeasure f s)) ∧
      (∀ z', Integrable (fun w => ker x (rieszKernel 2) w z') (vlasovMeasure f s)) :=
  mxi_ker_hyp h k (RieszChaos.Proofs.pr_rieszKernel_measurable 2) (fun y => rieszKernel_neg 2 y)
    zero_le_one
    (fun y => by rw [norm_rieszKernel_two, one_mul]; exact le_add_of_nonneg_right zero_le_one)
    hs hx hM hb

/-- The hypotheses of the first norm bound hold for a symbol with uniform polynomial bounds. -/
lemma mxi_symbol_first {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) (k : ℕ)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds T a) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ z, ‖a s z‖ ≤ M * japaneseBracket z ^ k) :
    Measurable (Function.uncurry (ker (a s) (rieszKernel 2))) ∧
      Integrable (Function.uncurry (ker (a s) (rieszKernel 2)))
        ((vlasovMeasure f s).prod (vlasovMeasure f s)) ∧
      (∀ z, Integrable (ker (a s) (rieszKernel 2) z) (vlasovMeasure f s)) ∧
      (∀ z', Integrable (fun w => ker (a s) (rieszKernel 2) w z') (vlasovMeasure f s)) :=
  mxi_first_hyp h k hs (ha.smooth s hs).continuous.measurable hM hb

end RieszChaos.ProofsB.Mxw

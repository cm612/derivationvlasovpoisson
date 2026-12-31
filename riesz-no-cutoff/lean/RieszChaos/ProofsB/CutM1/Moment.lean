module

public import RieszChaos.ProofsB.CutM1.WeightDefs
public import RieszChaos.Proofs.Mass
public import RieszChaos.ProofsB.S11.GoodComplement.MomentsCore

/-!
# General-D polynomial moments under a weighted-decay law

From `CutLawDecay` (uniform weighted decay of the law family `F`, all
polynomial orders) we derive:

* all one-particle polynomial moments of `japaneseBracket`;
* the `L^{4/3}` pair bound for the Newton force `Kforce`, and hence the
  `L^{4/3}` moment and integrability of `crudeH α`;
* the `L^8` moment of the polynomial symbol weight `cutCrudeWeight`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.CutM1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S11

lemma jb_continuous : Continuous (fun z : Phase => japaneseBracket z) := by
  unfold japaneseBracket phaseNormSq
  fun_prop

lemma jb_measurable : Measurable (fun z : Phase => japaneseBracket z) :=
  jb_continuous.measurable

/-- One-particle polynomial moments of `japaneseBracket` under a
weighted-decay law, uniform in `N` and `s ∈ [0,T]`. -/
lemma cut_jb_pow_moment_of_decay {T : ℝ} {F : ℕ → ℝ → Phase → ℝ}
    (hF : CutLawDecay T F) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T,
      Integrable (fun z : Phase => japaneseBracket z ^ k) (vlasovMeasure (F N) s) ∧
      (∫ z : Phase, japaneseBracket z ^ k ∂(vlasovMeasure (F N) s)) ≤ C := by
  obtain ⟨Cdec, hCdec0, hdec⟩ := hF.decay (k + 8)
  let J : ℝ := ∫ z : Phase, japaneseBracket z ^ (-(8 : ℝ))
  have hI8 : Integrable (fun z : Phase => japaneseBracket z ^ (-(8 : ℝ))) :=
    RieszChaos.Proofs.pr_jb_rpow_integrable (r := 8) (by norm_num)
  have hJ0 : 0 ≤ J :=
    integral_nonneg fun z => Real.rpow_nonneg (by linarith [RieszChaos.Proofs.pr_jb_one_le z]) _
  refine ⟨Cdec * J, mul_nonneg hCdec0 hJ0, fun N hN s hs => ?_⟩
  have hmF : Measurable (F N s) := hF.measurable N hN s hs
  have hmjb : Measurable (fun z : Phase => japaneseBracket z ^ k) :=
    (jb_measurable.pow_const k)
  have hdecay : ∀ z : Phase,
      ‖F N s z‖ * japaneseBracket z ^ k ≤ Cdec * japaneseBracket z ^ (-(8 : ℝ)) := by
    intro z
    have hjbpos : 0 < japaneseBracket z :=
      lt_of_lt_of_le zero_lt_one (RieszChaos.Proofs.pr_jb_one_le z)
    have h := hdec N hN s hs z
    have hsplit : japaneseBracket z ^ (k + 8) = japaneseBracket z ^ k * japaneseBracket z ^ 8 := by
      rw [pow_add]
    have heq : japaneseBracket z ^ k * ‖F N s z‖ * japaneseBracket z ^ 8 =
        japaneseBracket z ^ (k + 8) * ‖F N s z‖ := by
      rw [hsplit]; ring
    have hle : japaneseBracket z ^ k * ‖F N s z‖ * japaneseBracket z ^ 8 ≤ Cdec := by
      rw [heq]; exact h
    have hpow8pos : 0 < japaneseBracket z ^ 8 := pow_pos hjbpos 8
    have hdiv : japaneseBracket z ^ k * ‖F N s z‖ ≤ Cdec / japaneseBracket z ^ 8 := by
      rw [le_div_iff₀ hpow8pos]
      linarith
    have hrpow : japaneseBracket z ^ (-(8 : ℝ)) = (japaneseBracket z ^ 8)⁻¹ := by
      rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num,
        RieszChaos.Proofs.pr_rpow_neg_nat hjbpos 8]
    rw [hrpow]
    calc ‖F N s z‖ * japaneseBracket z ^ k
        = japaneseBracket z ^ k * ‖F N s z‖ := by ring
      _ ≤ Cdec / japaneseBracket z ^ 8 := hdiv
      _ = Cdec * (japaneseBracket z ^ 8)⁻¹ := by rw [div_eq_mul_inv]
  have hlintegral_le : ∫⁻ z : Phase, ENNReal.ofReal (japaneseBracket z ^ k)
        ∂(vlasovMeasure (F N) s) ≤ ENNReal.ofReal (Cdec * J) := by
    unfold vlasovMeasure
    rw [lintegral_withDensity_eq_lintegral_mul (volume) (hmF.ennreal_ofReal) hmjb.ennreal_ofReal]
    have hbound : ∀ z : Phase,
        ENNReal.ofReal (F N s z) * ENNReal.ofReal (japaneseBracket z ^ k) ≤
          ENNReal.ofReal (Cdec * japaneseBracket z ^ (-(8 : ℝ))) := by
      intro z
      have hjb0 : 0 ≤ japaneseBracket z ^ k :=
        pow_nonneg (by linarith [RieszChaos.Proofs.pr_jb_one_le z]) k
      rw [mul_comm, ← ENNReal.ofReal_mul hjb0]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : japaneseBracket z ^ k * F N s z ≤
          japaneseBracket z ^ k * ‖F N s z‖ :=
        mul_le_mul_of_nonneg_left (Real.le_norm_self _) hjb0
      calc japaneseBracket z ^ k * F N s z
          ≤ japaneseBracket z ^ k * ‖F N s z‖ := h1
        _ = ‖F N s z‖ * japaneseBracket z ^ k := by ring
        _ ≤ Cdec * japaneseBracket z ^ (-(8 : ℝ)) := hdecay z
    have hmono := lintegral_mono (μ := (volume : Measure Phase)) hbound
    have hconst : ∫⁻ z : Phase, ENNReal.ofReal (Cdec * japaneseBracket z ^ (-(8 : ℝ)))
        ∂(volume : Measure Phase) = ENNReal.ofReal (Cdec * J) := by
      rw [show (fun z : Phase => ENNReal.ofReal (Cdec * japaneseBracket z ^ (-(8 : ℝ)))) =
          fun z => ENNReal.ofReal Cdec * ENNReal.ofReal (japaneseBracket z ^ (-(8 : ℝ))) by
        funext z; rw [ENNReal.ofReal_mul hCdec0]]
      rw [lintegral_const_mul _ ((jb_measurable.pow_const (-(8 : ℝ))).ennreal_ofReal)]
      have hJeq : ∫⁻ z : Phase, ENNReal.ofReal (japaneseBracket z ^ (-(8 : ℝ)))
            ∂(volume : Measure Phase) = ENNReal.ofReal J :=
        (ofReal_integral_eq_lintegral_ofReal hI8
          (Eventually.of_forall fun z => Real.rpow_nonneg
            (by linarith [RieszChaos.Proofs.pr_jb_one_le z]) _)).symm
      rw [hJeq, ← ENNReal.ofReal_mul hCdec0]
    exact hmono.trans (le_of_eq hconst)
  have hfin : ∫⁻ z : Phase, ENNReal.ofReal (japaneseBracket z ^ k)
      ∂(vlasovMeasure (F N) s) < ⊤ :=
    lt_of_le_of_lt hlintegral_le ENNReal.ofReal_lt_top
  have hnn : ∀ z : Phase, 0 ≤ japaneseBracket z ^ k := fun z =>
    pow_nonneg (by linarith [RieszChaos.Proofs.pr_jb_one_le z]) k
  have hint : Integrable (fun z : Phase => japaneseBracket z ^ k) (vlasovMeasure (F N) s) := by
    refine ⟨hmjb.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
    exact hfin
  constructor
  · exact hint
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hmjb.aestronglyMeasurable]
    calc (∫⁻ z : Phase, ENNReal.ofReal (japaneseBracket z ^ k) ∂(vlasovMeasure (F N) s)).toReal
        ≤ (ENNReal.ofReal (Cdec * J)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlintegral_le
      _ = Cdec * J := ENNReal.toReal_ofReal (mul_nonneg hCdec0 hJ0)


/-! ## `L^{4/3}` moments of the Newton force under a weighted-decay law -/

lemma cut_isRieszExponent_four_thirds_of_le_two {α : ℝ}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    IsRieszExponent ((4 / 3 : ℝ) * α) := by
  refine ⟨by nlinarith [hα.1], by nlinarith [hα.2, hα2]⟩

/-- One-particle `L^{4/3}` bound for the bare Newton force kernel under a
weighted-decay law, uniform in `N`, `s`, and the base point. -/
lemma cut_Kforce_rpow43_vlasovMeasure_le_of_decay
    {α T : ℝ} {F : ℕ → ℝ → Phase → ℝ} (hF : CutLawDecay T F)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    ∃ Kr : ℝ, 0 ≤ Kr ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ c : Phase,
        ∫⁻ z : Phase,
            ENNReal.ofReal
              ((RieszChaos.ProofsB.S10.R1.Kforce α c z) ^ (4 / 3 : ℝ))
            ∂(vlasovMeasure (F N) s) ≤ ENNReal.ofReal Kr := by
  obtain ⟨Cdec, hCdec0, hdec⟩ := hF.decay 8
  let β : ℝ := (4 / 3 : ℝ) * α
  have hβ : IsRieszExponent β := cut_isRieszExponent_four_thirds_of_le_two hα hα2
  obtain ⟨M, hMtop, hM⟩ := RieszChaos.ProofsB.S10.R1.bkA_conv_rpow_uniform hβ
  let IA : ℝ≥0∞ := ∫⁻ v : Pos, ENNReal.ofReal (RieszChaos.Proofs.bkA v)
  have hIA : IA < ⊤ := RieszChaos.Proofs.bkA_integral_lt_top
  let cc : ℝ≥0∞ := ENNReal.ofReal (Cdec * 2 ^ 8)
  have hKrTop : cc * IA * M < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIA)
    (lt_top_iff_ne_top.mpr hMtop)
  let Kr : ℝ := (cc * IA * M).toReal
  refine ⟨Kr, ENNReal.toReal_nonneg, fun N hN s hs c => ?_⟩
  let g : Pos → ℝ≥0∞ := fun u => ENNReal.ofReal (‖u‖ ^ (-β))
  have hg : Measurable g := RieszChaos.ProofsB.S10.R1.measurable_ofReal_rpow_norm β
  have hmF : Measurable (F N s) := hF.measurable N hN s hs
  have hEqfun : (fun z : Phase => ENNReal.ofReal
        ((RieszChaos.ProofsB.S10.R1.Kforce α c z) ^ (4 / 3 : ℝ))) =
      fun z : Phase => g (position c - position z) := by
    funext z
    rw [RieszChaos.ProofsB.S10.R1.Kforce_rpow43_eq_kernel hα c z]
    unfold g β
    rw [RieszChaos.ProofsB.S10.norm_rieszKernel_eq_rpow hβ, norm_sub_rev]
  have hmeaspos : Measurable (fun z : Phase => position c - position z) :=
    measurable_const.sub measurable_fst
  have hmeasg : Measurable (fun z : Phase => g (position c - position z)) :=
    hg.comp hmeaspos
  have hdensity : ∫⁻ z : Phase, g (position c - position z)
        ∂(vlasovMeasure (F N) s) =
      ∫⁻ z : Phase, ENNReal.ofReal (F N s z) * g (position c - position z)
        ∂(volume : Measure Phase) := by
    unfold vlasovMeasure
    exact lintegral_withDensity_eq_lintegral_mul (volume) (hmF.ennreal_ofReal) hmeasg
  rw [hEqfun, hdensity]
  -- Pointwise domination of the density by `bkA` weights.
  let bk : Pos → ℝ≥0∞ := fun y => ENNReal.ofReal (RieszChaos.Proofs.bkA y)
  have hbk_meas : Measurable bk := by
    unfold bk RieszChaos.Proofs.bkA
    exact (((measurable_const.add measurable_norm).pow_const (-(4 : ℝ))).ennreal_ofReal)
  have hFbound : ∀ z : Phase,
      ENNReal.ofReal (F N s z) ≤
        cc * (bk z.1 * bk z.2) := by
    intro z
    have hjbpos : 0 < japaneseBracket z :=
      lt_of_lt_of_le zero_lt_one (RieszChaos.Proofs.pr_jb_one_le z)
    have hd8 := hdec N hN s hs z
    have hnorm : ‖F N s z‖ ≤ Cdec * japaneseBracket z ^ (-(8 : ℝ)) := by
      rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num,
        RieszChaos.Proofs.pr_rpow_neg_nat hjbpos 8, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hjbpos 8)]
      simpa [mul_comm] using hd8
    have hle : F N s z ≤ Cdec * japaneseBracket z ^ (-(8 : ℝ)) :=
      (Real.le_norm_self _).trans hnorm
    have hjb := RieszChaos.Proofs.pr_jb_pow_bound z
    let a1 : ℝ := (1 + ‖z.1‖) ^ (-(4 : ℝ))
    let a2 : ℝ := (1 + ‖z.2‖) ^ (-(4 : ℝ))
    have ha10 : 0 ≤ a1 := Real.rpow_nonneg (by positivity) _
    have ha20 : 0 ≤ a2 := Real.rpow_nonneg (by positivity) _
    have hle2 : F N s z ≤ (Cdec * 2 ^ 8) * (a1 * a2) := by
      have h1 := hle.trans (mul_le_mul_of_nonneg_left hjb hCdec0)
      dsimp [a1, a2]
      linarith
    have h1 : ENNReal.ofReal (F N s z) ≤ ENNReal.ofReal ((Cdec * 2 ^ 8) * (a1 * a2)) :=
      ENNReal.ofReal_le_ofReal hle2
    have h2 : ENNReal.ofReal ((Cdec * 2 ^ 8) * (a1 * a2)) =
        cc * (bk z.1 * bk z.2) := by
      have ha : ENNReal.ofReal (a1 * a2) = ENNReal.ofReal a1 * ENNReal.ofReal a2 := by
        rw [ENNReal.ofReal_mul ha10]
      have hcc : cc = ENNReal.ofReal (Cdec * 2 ^ 8) := rfl
      have hbk1 : bk z.1 = ENNReal.ofReal a1 := rfl
      have hbk2 : bk z.2 = ENNReal.ofReal a2 := rfl
      rw [hcc, hbk1, hbk2, ENNReal.ofReal_mul (mul_nonneg hCdec0 (by positivity)), ha]
    exact h1.trans_eq h2
  -- Factor the phase-space integral into space and velocity.
  let Fint : Phase → ℝ≥0∞ := fun z =>
    (g (position c - position z) * bk z.1) * bk z.2
  have hFint_meas : Measurable Fint :=
    (hmeasg.mul (hbk_meas.comp measurable_fst)).mul (hbk_meas.comp measurable_snd)
  have hdom : ∫⁻ z : Phase, ENNReal.ofReal (F N s z) * g (position c - position z)
        ∂(volume : Measure Phase) ≤ cc * ∫⁻ z : Phase, Fint z ∂volume := by
    have h1 : (fun z : Phase => ENNReal.ofReal (F N s z) * g (position c - position z)) ≤
        fun z => cc * Fint z := by
      intro z
      have h := mul_le_mul_of_nonneg_right (hFbound z) (bot_le : (0 : ℝ≥0∞) ≤ g (position c - position z))
      calc ENNReal.ofReal (F N s z) * g (position c - position z)
          ≤ (cc * (bk z.1 * bk z.2)) * g (position c - position z) := h
        _ = cc * Fint z := by dsimp [Fint]; ring
    calc ∫⁻ z : Phase, ENNReal.ofReal (F N s z) * g (position c - position z)
          ∂(volume : Measure Phase)
        ≤ ∫⁻ z : Phase, cc * Fint z ∂(volume : Measure Phase) :=
          lintegral_mono (μ := (volume : Measure Phase)) h1
      _ = cc * ∫⁻ z : Phase, Fint z ∂(volume : Measure Phase) :=
          lintegral_const_mul cc hFint_meas
  have hfactor : ∫⁻ z : Phase, Fint z ∂(volume : Measure Phase) =
      (∫⁻ x : Pos, g (position c - x) * bk x ∂(volume : Measure Pos)) * IA := by
    rw [Measure.volume_eq_prod]
    have hfun : Fint = fun z : Pos × Pos =>
        (g (position c - z.1) * bk z.1) * bk z.2 := by
      funext z; rfl
    rw [hfun]
    exact lintegral_prod_mul
      ((hg.comp (measurable_const.sub measurable_id)).mul
        (hbk_meas)).aemeasurable hbk_meas.aemeasurable
  have hspace : ∫⁻ x : Pos, g (position c - x) * bk x ∂(volume : Measure Pos) ≤ M := by
    have h := hM (position c)
    simpa [g, β, bk, RieszChaos.Proofs.bkA, mul_comm] using h
  calc ∫⁻ z : Phase, ENNReal.ofReal (F N s z) * g (position c - position z)
        ∂(volume : Measure Phase)
      ≤ cc * ∫⁻ z : Phase, Fint z ∂(volume : Measure Phase) := hdom
    _ = cc * ((∫⁻ x : Pos, g (position c - x) * bk x ∂(volume : Measure Pos)) * IA) := by
        rw [hfactor]
    _ ≤ cc * (M * IA) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        exact mul_le_mul_of_nonneg_right hspace zero_le
    _ = cc * IA * M := by ring
    _ = ENNReal.ofReal Kr := (ENNReal.ofReal_toReal hKrTop.ne).symm

/-- The `L^{4/3}` pair bound for `Kforce` under the product law, uniform in
the pair, `N` and `s`. -/
lemma cut_Kforce_rpow43_pair_le_of_decay
    {α T : ℝ} {F : ℕ → ℝ → Phase → ℝ} (hF : CutLawDecay T F)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    ∃ Kr : ℝ, 0 ≤ Kr ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ a b : Fin N, a ≠ b →
        ∫⁻ Z : Config N,
            ENNReal.ofReal
              ((RieszChaos.ProofsB.S10.R1.Kforce α (Z a) (Z b)) ^ (4 / 3 : ℝ))
            ∂(productLaw (F N) s N) ≤ ENNReal.ofReal Kr := by
  obtain ⟨Kr, hKr0, hKr⟩ := cut_Kforce_rpow43_vlasovMeasure_le_of_decay hF hα hα2
  refine ⟨Kr, hKr0, fun N hN s hs a b hab => ?_⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure (F N) s) := hF.probability N hN s hs
  haveI := hprob
  let β : ℝ := (4 / 3 : ℝ) * α
  have hβ : IsRieszExponent β := cut_isRieszExponent_four_thirds_of_le_two hα hα2
  let K : Phase → Phase → ℝ≥0∞ := fun z c =>
    ENNReal.ofReal ((RieszChaos.ProofsB.S10.R1.Kforce α c z) ^ (4 / 3 : ℝ))
  have hKmeas : Measurable (Function.uncurry K) := by
    have hpos : Measurable (fun p : Phase × Phase => position p.1 - position p.2) :=
      (measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)
    have hnorm : Measurable (fun p : Phase × Phase =>
        ENNReal.ofReal ‖rieszKernel β (position p.1 - position p.2)‖) :=
      (((RieszChaos.Proofs.pr_rieszKernel_measurable _).comp hpos).norm).ennreal_ofReal
    have hEq : Function.uncurry K = fun p : Phase × Phase =>
        ENNReal.ofReal ‖rieszKernel β (position p.1 - position p.2)‖ := by
      funext p
      simp only [Function.uncurry, K, β]
      have h := RieszChaos.ProofsB.S10.R1.Kforce_rpow43_eq_kernel hα p.2 p.1
      simpa [norm_sub_rev] using congrArg ENNReal.ofReal h
    rw [hEq]
    exact hnorm
  have hKA : ∀ c : Phase, ∫⁻ z : Phase, K z c ∂(vlasovMeasure (F N) s) ≤ ENNReal.ofReal Kr := by
    intro c
    simpa [K] using hKr N hN s hs c
  have hmain := RieszChaos.ProofsB.S10.R1.productLaw_left_le
    (f := F N) (s := s) (N := N) (a0 := a) (a1 := b) hab (F := K) hKmeas hKA
  -- `K (Z b) (Z a) = ofReal ((Kforce α (Z a) (Z b))^{4/3})` definitionally.
  simpa only [K] using hmain

end RieszChaos.ProofsB.CutM1

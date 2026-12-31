module

public import RieszChaos.ProofsB.Cut.CoulSymbolDefs
public import RieszChaos.ProofsB.Cut.CoulMixtureRows
public import RieszChaos.ProofsB.Cut.MixSliceData
public import RieszChaos.ProofsB.Cut.DiscardMean
public import RieszChaos.ProofsB.Cut.DiscardOrdinary

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter RieszChaos.Proofs
open scoped InnerProductSpace ENNReal

/-- The separately centred bare kernel of the score is the symmetrised linearised kernel. -/
theorem coul_bare_score_aux {f : ℝ → Phase → ℝ} {s : ℝ} (hf : Measurable (f s))
    (hn : ∀ z, 0 ≤ f s z) [IsProbabilityMeasure (vlasovMeasure f s)]
    {C : ℝ} (hC : 0 ≤ C) (hF : ∀ z, f s z ≤ C * japaneseBracket z^(-(8:ℝ)))
    (hψ : Measurable (velocityScore f s)) {L : ℝ} (hL : ∀ z, ‖velocityScore f s z‖ ≤ L)
    (hcentre : ∀ {G : Pos → Pos}, Measurable G →
      Integrable (fun x : Pos => ‖G x‖ * (1+‖x‖)^(-(4:ℝ))) →
      ∫ z : Phase, ⟪velocityScore f s z,G z.1⟫_ℝ ∂vlasovMeasure f s = 0)
    {Cf : ℝ≥0∞} (hCf : Cf ≠ ⊤)
    (hEC : ∀ x : Pos, (∫⁻ z : Phase, ENNReal.ofReal ‖rieszKernel 2 (x-position z)‖
      ∂vlasovMeasure f s) ≤ Cf)
    (z w : Phase) :
    separatelyCentredKernel (vlasovMeasure f s)
      (fun x y => ⟪velocityScore f s x - velocityScore f s y,
        rieszKernel 2 (position x - position y)⟫_ℝ) z w =
      bKernel (linearisedKernel 2 f) s z w := by
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  let μ := vlasovMeasure f s
  let Q : Phase → Phase → ℝ := fun x y =>
    ⟪velocityScore f s x - velocityScore f s y, rieszKernel 2 (position x - position y)⟫_ℝ
  let E := rieszField 2 f s
  have hKm : Measurable (rieszKernel 2 : Pos → Pos) := pr_rieszKernel_measurable 2
  have hbare (x : Pos) : Integrable (fun y : Phase => rieszKernel 2 (x-position y)) μ :=
    cut_slice_riesz_row hα hf hn hC hF x
  have hOpp (x : Pos) :
      ∫ y : Phase, ⟪velocityScore f s y, rieszKernel 2 (x-position y)⟫_ℝ ∂μ = 0 := by
    refine hcentre (G := fun y => rieszKernel 2 (x-y))
      (hKm.comp (measurable_const.sub measurable_id)) ?_
    refine (pr_kernel_weight_integrable hα x).congr (Filter.Eventually.of_forall fun y => ?_)
    show ‖rieszKernel 2 (y-x)‖ * (1 + ‖y‖) ^ (-(4 : ℝ)) =
      ‖rieszKernel 2 (x-y)‖ * (1 + ‖y‖) ^ (-(4 : ℝ))
    rw [show x-y = -(y-x) by abel, rieszKernel_neg, norm_neg]
  have hOppI (x : Pos) :
      Integrable (fun y : Phase => ⟪velocityScore f s y, rieszKernel 2 (x-position y)⟫_ℝ) μ := by
    refine ((hbare x).norm.const_mul L).mono'
      ((hψ.inner (hKm.comp (measurable_const.sub measurable_fst))).aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hL y) (norm_nonneg _))
  have hE (x : Pos) : (∫ y : Phase, rieszKernel 2 (x-position y) ∂μ) = E x :=
    cut_slice_kernel_fubini hf hn (fun y => rieszKernel 2 (x-y)) (hbare x)
  have hEb (x : Pos) : ‖E x‖ ≤ Cf.toReal := by
    have hi := hbare x
    rw [← hE x]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
    rw [ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun _ => norm_nonneg _),
      ENNReal.ofReal_toReal hCf]
    exact hEC x
  have hRow (x : Phase) : (∫ y : Phase, Q x y ∂μ) = ⟪velocityScore f s x, E (position x)⟫_ℝ := by
    simp only [Q, inner_sub_left]
    rw [integral_sub ((hbare (position x)).const_inner _) (hOppI (position x)), hOpp, sub_zero,
      integral_inner (hbare (position x)), hE]
  have hSym (x y : Phase) : Q x y = Q y x := by
    simp only [Q]
    rw [show position y - position x = -(position x - position y) by abel, rieszKernel_neg,
      show velocityScore f s y - velocityScore f s x =
        -(velocityScore f s x - velocityScore f s y) by abel,
      inner_neg_left, inner_neg_right, neg_neg]
  have hCol (y : Phase) : (∫ x : Phase, Q x y ∂μ) = ⟪velocityScore f s y, E (position y)⟫_ℝ :=
    (integral_congr_ae (Filter.Eventually.of_forall fun x => hSym x y)).trans (hRow y)
  have hEm : Measurable E := cut_slice_kernel_measurable hf hKm
  have hEi : Integrable (fun x : Pos => ‖E x‖ * (1+‖x‖)^(-(4:ℝ))) :=
    pr_bounded_weight_integrable hEm (M := Cf.toReal) hEb
  have hdbl : (∫ x : Phase, (∫ y : Phase, Q x y ∂μ) ∂μ) = 0 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x => hRow x)]
    exact hcentre (G := E) hEm hEi
  unfold separatelyCentredKernel
  change Q z w - (∫ y, Q z y ∂μ) - (∫ x, Q x w ∂μ) + (∫ x, ∫ y, Q x y ∂μ ∂μ) = _
  rw [hRow z, hCol w, hdbl, add_zero]
  simp only [Q, inner_sub_left]
  unfold bKernel symmetrisedKernel transposedKernel linearisedKernel linearisedForceKernel
  rw [show position w - position z = -(position z - position w) by abel, rieszKernel_neg]
  simp only [inner_sub_right, inner_sub_left, inner_neg_right]
  ring

/-- For the score of the law the kernel is the symmetrised linearised kernel. -/
theorem cut_coul_symbol_bare_score (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hcent : cut_mix_centring_at D)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) (_hα : D.α = 2)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Icc 0 D.T) :
    cut_coul_mix_bare D N s = bKernel (linearisedKernel 2 (D.F N)) s := by
  obtain ⟨B,hB,hdec⟩ := cut_mix_density_bracket D hm 8
  obtain ⟨Cc,_,hCc,_,H⟩ := cut_coul_mixture_pair_rows D hm
  have ht := profileTimeInterval_subset hs
  have hA : D.a N s = velocityScore (D.F N) s := congrFun (ha N) s
  obtain ⟨L,hL,hscore,hcentre⟩ := hcent N hN s hs
  have _ := D.prob N hN s ht
  have hf := D.meas N hN s ht
  have hψ : Measurable (velocityScore (D.F N) s) := by
    rw [← hA]
    exact cut_mix_trial_score_meas D N hN ht
  funext z w
  unfold cut_coul_mix_bare cut_coul_part
  rw [hA]
  exact coul_bare_score_aux hf (fun z => (hdec N s ht z).1) hB (fun z => (hdec N s ht z).2)
    hψ hscore hcentre hCc.ne (fun x => (H N hN s hs x).1) z w

/-- A real function with finite first moment of its absolute value and bounded row lintegral has
a bounded integral. -/
theorem coul_abs_integral_le {μ : Measure Phase} [IsProbabilityMeasure μ] {G : Phase → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hi : Integrable G μ)
    (h : ∫⁻ w, ENNReal.ofReal |G w| ∂μ ≤ ENNReal.ofReal B) : |∫ w, G w ∂μ| ≤ B := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply (ENNReal.ofReal_le_ofReal_iff hB).1
  rw [ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ fun _ => norm_nonneg _)]
  exact h

/-- A function on the phase space with finite lintegral of its absolute value is integrable. -/
theorem coul_integrable_of_lintegral {μ : Measure Phase} {G : Phase → ℝ} (hG : Measurable G)
    (h : ∫⁻ w, ENNReal.ofReal |G w| ∂μ < ⊤) : Integrable G μ := by
  refine ⟨hG.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  simp only [Real.eNorm_eq_ofReal_abs]
  exact h

/-- The separately centred kernel of a pair kernel with bounded row and column lintegrals is
measurable and integrable under the product of a probability measure. -/
theorem coul_centred_integrable_gen {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : Phase → Phase → ℝ} (hQm : Measurable (Function.uncurry Q)) {B : ℝ} (hB0 : 0 ≤ B)
    (hrowB : ∀ z, (∫⁻ w, ENNReal.ofReal |Q z w| ∂μ) ≤ ENNReal.ofReal B)
    (hcolB : ∀ w, (∫⁻ z, ENNReal.ofReal |Q z w| ∂μ) ≤ ENNReal.ofReal B) :
    Measurable (Function.uncurry (separatelyCentredKernel μ Q)) ∧
    Integrable (Function.uncurry (separatelyCentredKernel μ Q)) (μ.prod μ) := by
  have hQi : Integrable (Function.uncurry Q) (μ.prod μ) :=
    (cut_discard_pair_of_row_lintegral (μ := μ) hQm hB0 hrowB).1
  have hmz (z : Phase) : Measurable (fun w => Q z w) :=
    hQm.comp (measurable_const.prodMk measurable_id)
  have hmw (w : Phase) : Measurable (fun z => Q z w) :=
    hQm.comp (measurable_id.prodMk measurable_const)
  have hiz (z : Phase) : Integrable (fun w => Q z w) μ :=
    coul_integrable_of_lintegral (hmz z) ((hrowB z).trans_lt ENNReal.ofReal_lt_top)
  have hiw (w : Phase) : Integrable (fun z => Q z w) μ :=
    coul_integrable_of_lintegral (hmw w) ((hcolB w).trans_lt ENNReal.ofReal_lt_top)
  have hR1B (z : Phase) : |∫ w, Q z w ∂μ| ≤ B := coul_abs_integral_le hB0 (hiz z) (hrowB z)
  have hR2B (w : Phase) : |∫ z, Q z w ∂μ| ≤ B := coul_abs_integral_le hB0 (hiw w) (hcolB w)
  have hR1m : Measurable (fun z => ∫ w, Q z w ∂μ) :=
    (hQm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hR2m : Measurable (fun w => ∫ z, Q z w ∂μ) :=
    (hQm.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have hR1i : Integrable (fun p : Phase × Phase => ∫ w, Q p.1 w ∂μ) (μ.prod μ) :=
    (integrable_const B).mono' (hR1m.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hR1B p.1)
  have hR2i : Integrable (fun p : Phase × Phase => ∫ z, Q z p.2 ∂μ) (μ.prod μ) :=
    (integrable_const B).mono' (hR2m.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hR2B p.2)
  have hfun : Function.uncurry (separatelyCentredKernel μ Q) = fun p : Phase × Phase =>
      Q p.1 p.2 - (∫ w, Q p.1 w ∂μ) - (∫ z, Q z p.2 ∂μ) + ∫ w, (∫ w', Q w w' ∂μ) ∂μ :=
    funext fun p => rfl
  rw [hfun]
  refine ⟨?_, ?_⟩
  · exact ((hQm.sub (hR1m.comp measurable_fst)).sub (hR2m.comp measurable_snd)).add
      measurable_const
  · exact ((hQi.sub hR1i).sub hR2i).add (integrable_const _)

/-- The separately centred bare kernel of a bounded symbol is integrable under the product law. -/
theorem coul_pair_integrable_aux {μ : Measure Phase} [IsProbabilityMeasure μ]
    {a : Phase → Pos} {L : ℝ} (hL : 0 ≤ L) (ha : ∀ z, ‖a z‖ ≤ L) (hψ : Measurable a)
    {Cf : ℝ≥0∞} (hCf : Cf ≠ ⊤)
    (hrow : ∀ z, (∫⁻ w, ENNReal.ofReal ‖rieszKernel 2 (position z - position w)‖ ∂μ) ≤ Cf)
    (hcol : ∀ w, (∫⁻ z, ENNReal.ofReal ‖rieszKernel 2 (position z - position w)‖ ∂μ) ≤ Cf) :
    Measurable (Function.uncurry (separatelyCentredKernel μ
      (fun z w => ⟪a z - a w, rieszKernel 2 (position z - position w)⟫_ℝ))) ∧
    Integrable (Function.uncurry (separatelyCentredKernel μ
      (fun z w => ⟪a z - a w, rieszKernel 2 (position z - position w)⟫_ℝ))) (μ.prod μ) := by
  have hB0 : 0 ≤ 2 * L * Cf.toReal := mul_nonneg (mul_nonneg (by norm_num) hL) ENNReal.toReal_nonneg
  have hBe : ENNReal.ofReal (2 * L * Cf.toReal) = ENNReal.ofReal (2 * L) * Cf := by
    rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal hCf]
  have hpt (z w : Phase) : ENNReal.ofReal
      |⟪a z - a w, rieszKernel 2 (position z - position w)⟫_ℝ| ≤
      ENNReal.ofReal (2 * L) * ENNReal.ofReal ‖rieszKernel 2 (position z - position w)‖ := by
    rw [← ENNReal.ofReal_mul (by linarith)]
    apply ENNReal.ofReal_le_ofReal
    have hn : ‖a z - a w‖ ≤ 2 * L := (norm_sub_le _ _).trans (by linarith [ha z, ha w])
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  refine coul_centred_integrable_gen (B := 2 * L * Cf.toReal) ?_ hB0 ?_ ?_
  · have hm1 : Measurable (fun p : Phase × Phase => a p.1 - a p.2) :=
      (hψ.comp measurable_fst).sub (hψ.comp measurable_snd)
    have hm2 : Measurable (fun p : Phase × Phase =>
        rieszKernel 2 (position p.1 - position p.2)) :=
      (pr_rieszKernel_measurable 2).comp ((measurable_fst.comp measurable_fst).sub
        (measurable_fst.comp measurable_snd))
    exact hm1.inner hm2
  · intro z
    calc (∫⁻ w, ENNReal.ofReal |⟪a z - a w, rieszKernel 2 (position z - position w)⟫_ℝ| ∂μ)
        ≤ ∫⁻ w, ENNReal.ofReal (2 * L) * ENNReal.ofReal
            ‖rieszKernel 2 (position z - position w)‖ ∂μ := lintegral_mono fun w => hpt z w
      _ = ENNReal.ofReal (2 * L) * ∫⁻ w, ENNReal.ofReal
            ‖rieszKernel 2 (position z - position w)‖ ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (2 * L) * Cf := mul_le_mul' le_rfl (hrow z)
      _ = _ := hBe.symm
  · intro w
    calc (∫⁻ z, ENNReal.ofReal |⟪a z - a w, rieszKernel 2 (position z - position w)⟫_ℝ| ∂μ)
        ≤ ∫⁻ z, ENNReal.ofReal (2 * L) * ENNReal.ofReal
            ‖rieszKernel 2 (position z - position w)‖ ∂μ := lintegral_mono fun z => hpt z w
      _ = ENNReal.ofReal (2 * L) * ∫⁻ z, ENNReal.ofReal
            ‖rieszKernel 2 (position z - position w)‖ ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (2 * L) * Cf := mul_le_mul' le_rfl (hcol w)
      _ = _ := hBe.symm

/-- The pair average of the Coulomb kernel is integrable under the product law. -/
theorem cut_coul_symbol_bare_integrable (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (ha : cut_mix_symbol D) (_hα : D.α = 2)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Icc 0 D.T) :
    Integrable (pairKernelAverage (N := N) (cut_coul_mix_bare D N s))
      (productLaw (D.F N) s N) := by
  have ht := profileTimeInterval_subset hs
  obtain ⟨L,hL,hLb⟩ := cut_mix_symbol_bounded D hm ha hN hs
  obtain ⟨Cc,_,hCc,_,H⟩ := cut_coul_mixture_pair_rows D hm
  have := D.prob N hN s ht
  have hψ := cut_mix_trial_score_meas D N hN ht
  have hcol (w : Phase) : (∫⁻ z : Phase, ENNReal.ofReal ‖rieszKernel 2 (position z - position w)‖
      ∂vlasovMeasure (D.F N) s) ≤ Cc := by
    have e : ∀ z : Phase, ‖rieszKernel 2 (position z - position w)‖ =
        ‖rieszKernel 2 (position w - position z)‖ := fun z => by
      rw [show position w - position z = -(position z - position w) by abel, rieszKernel_neg,
        norm_neg]
    simp only [e]
    exact (H N hN s hs (position w)).1
  obtain ⟨hPm, hPi⟩ := coul_pair_integrable_aux (μ := vlasovMeasure (D.F N) s) hL hLb hψ hCc.ne
    (fun z => (H N hN s hs (position z)).1) hcol
  unfold cut_coul_mix_bare cut_coul_part
  rw [productLaw_eq_pi]
  exact (cut_discard_pair_first hN hPm hPi).1

end RieszChaos.ProofsB

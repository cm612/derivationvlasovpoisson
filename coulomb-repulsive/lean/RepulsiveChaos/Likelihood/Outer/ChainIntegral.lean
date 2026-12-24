module
public import RepulsiveChaos.Likelihood.Outer.ChainDifferential
public import RepulsiveChaos.Likelihood.Outer.CentreAverage

/-! Continuous mark derivatives under the bounded reference-law integrals.
Time is only a continuous parameter here, so no bound on time derivatives
of the score is needed. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology CoulombCutoff
open scoped ENNReal

abbrev PairPhase := Phase × Phase
abbrev PairDual := PairPhase →L[ℝ] ℝ

/-- Uniformly bounded continuous parametric integrands and their mark
derivatives can be integrated over a finite measure. -/
theorem outer_pair_integral {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    (μ : Measure A) [IsFiniteMeasure μ]
    (F : ℝ → PairPhase → A → ℝ) (D : ℝ → PairPhase → A → PairDual)
    (hF : Continuous (fun p : (ℝ × PairPhase) × A => F p.1.1 p.1.2 p.2))
    (hD : Continuous (fun p : (ℝ × PairPhase) × A => D p.1.1 p.1.2 p.2))
    {M B : ℝ} (hM : ∀ s p a, ‖F s p a‖ ≤ M) (hB : ∀ s p a, ‖D s p a‖ ≤ B)
    (hderiv : ∀ s p a, HasFDerivAt (fun x => F s x a) (D s p a) p) :
    Continuous (fun p : ℝ × PairPhase => ∫ a, F p.1 p.2 a ∂μ) ∧
    Continuous (fun p : ℝ × PairPhase => ∫ a, D p.1 p.2 a ∂μ) ∧
    (∀ s p, HasFDerivAt (fun x => ∫ a, F s x a ∂μ) (∫ a, D s p a ∂μ) p) := by
  have hFm (p : ℝ × PairPhase) : Continuous (F p.1 p.2) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hDm (p : ℝ × PairPhase) : Continuous (D p.1 p.2) :=
    hD.comp (continuous_const.prodMk continuous_id)
  refine ⟨?_,?_,?_⟩
  · exact continuous_of_dominated (bound:=fun _ => M)
      (fun p => (hFm p).aestronglyMeasurable) (fun p => ae_of_all _ (hM p.1 p.2))
      (integrable_const _) (ae_of_all _ fun a => hF.comp (continuous_id.prodMk continuous_const))
  · exact continuous_of_dominated (bound:=fun _ => B)
      (fun p => (hDm p).aestronglyMeasurable) (fun p => ae_of_all _ (hB p.1 p.2))
      (integrable_const _) (ae_of_all _ fun a => hD.comp (continuous_id.prodMk continuous_const))
  · intro s p
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s:=univ) (bound:=fun _ => B)
      (F':=fun p a => D s p a) univ_mem
    · exact Eventually.of_forall fun x => (hFm (s,x)).aestronglyMeasurable
    · exact Integrable.of_bound (hFm (s,p)).aestronglyMeasurable M (ae_of_all _ (hM s p))
    · exact (hDm (s,p)).aestronglyMeasurable
    · exact ae_of_all _ fun a x _ => hB s x a
    · exact integrable_const _
    · exact ae_of_all _ fun a x _ => hderiv s x a

/-- The first projection in pair space, retaining the first mark. -/
noncomputable def pairKeepFirst : PairPhase →L[ℝ] PairPhase :=
  (ContinuousLinearMap.inl ℝ Phase Phase).comp (ContinuousLinearMap.fst ℝ Phase Phase)

/-- The second projection in pair space. -/
noncomputable def pairKeepSecond : PairPhase →L[ℝ] PairPhase :=
  (ContinuousLinearMap.inr ℝ Phase Phase).comp (ContinuousLinearMap.snd ℝ Phase Phase)

theorem outer_pair_keep_first_apply (p : PairPhase) : pairKeepFirst p = (p.1,0) := rfl
theorem outer_pair_keep_second_apply (p : PairPhase) : pairKeepSecond p = (0,p.2) := rfl

/-- Derivative of the separately centered kernel in both marks. -/
noncomputable def outerCenterD (μ : Measure Phase) (D : ℝ → PairPhase → PairDual)
    (s : ℝ) (p : PairPhase) : PairDual :=
  D s p -
    (∫ a, (D s (p.1,a)).comp pairKeepFirst ∂μ) -
    (∫ a, (D s (a,p.2)).comp pairKeepSecond ∂μ)

/-- Both spatial derivatives and continuity survive centering under a fixed
probability measure. The bounds here are only for domination. -/
theorem outer_pair_center (μ : Measure Phase) [IsProbabilityMeasure μ]
    (U : ℝ → PairPhase → ℝ) (D : ℝ → PairPhase → PairDual)
    (hU : Continuous (Function.uncurry U)) (hD : Continuous (Function.uncurry D))
    {M B : ℝ} (hM : ∀ s p, ‖U s p‖ ≤ M) (hB : ∀ s p, ‖D s p‖ ≤ B)
    (hderiv : ∀ s p, HasFDerivAt (U s) (D s p) p) :
    let C := fun (s : ℝ) (p : PairPhase) => centreKernel μ (fun a b => U s (a,b)) p.1 p.2
    Continuous (Function.uncurry C) ∧ Continuous (Function.uncurry (outerCenterD μ D)) ∧
    (∀ s p, HasFDerivAt (C s) (outerCenterD μ D s p) p) ∧
    (∀ s p, ‖C s p‖ ≤ 4*M) ∧
    (∀ s p, ‖outerCenterD μ D s p‖ ≤ B*(1+‖pairKeepFirst‖+‖pairKeepSecond‖)) := by
  dsimp only
  let F₁ := fun (s : ℝ) (p : PairPhase) (a : Phase) => U s (p.1,a)
  let D₁ := fun (s : ℝ) (p : PairPhase) (a : Phase) => (D s (p.1,a)).comp pairKeepFirst
  let F₂ := fun (s : ℝ) (p : PairPhase) (a : Phase) => U s (a,p.2)
  let D₂ := fun (s : ℝ) (p : PairPhase) (a : Phase) => (D s (a,p.2)).comp pairKeepSecond
  have hmap₁ : Continuous (fun p : (ℝ × PairPhase) × Phase => (p.1.1,(p.1.2.1,p.2))) := by fun_prop
  have hmap₂ : Continuous (fun p : (ℝ × PairPhase) × Phase => (p.1.1,(p.2,p.1.2.2))) := by fun_prop
  have hc₁ : Continuous (fun p : (ℝ × PairPhase) × Phase => F₁ p.1.1 p.1.2 p.2) := hU.comp hmap₁
  have hc₂ : Continuous (fun p : (ℝ × PairPhase) × Phase => F₂ p.1.1 p.1.2 p.2) := hU.comp hmap₂
  let L₁ : PairDual →L[ℝ] PairDual :=
    (ContinuousLinearMap.compL ℝ PairPhase PairPhase ℝ).flip pairKeepFirst
  let L₂ : PairDual →L[ℝ] PairDual :=
    (ContinuousLinearMap.compL ℝ PairPhase PairPhase ℝ).flip pairKeepSecond
  have hdc₁ : Continuous (fun p : (ℝ × PairPhase) × Phase => D₁ p.1.1 p.1.2 p.2) :=
    L₁.continuous.comp (hD.comp hmap₁)
  have hdc₂ : Continuous (fun p : (ℝ × PairPhase) × Phase => D₂ p.1.1 p.1.2 p.2) :=
    L₂.continuous.comp (hD.comp hmap₂)
  have hdb₁ (s : ℝ) (p : PairPhase) (a : Phase) : ‖D₁ s p a‖ ≤ B*‖pairKeepFirst‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hB _ _) (norm_nonneg _))
  have hdb₂ (s : ℝ) (p : PairPhase) (a : Phase) : ‖D₂ s p a‖ ≤ B*‖pairKeepSecond‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hB _ _) (norm_nonneg _))
  have hd₁ (s : ℝ) (p : PairPhase) (a : Phase) : HasFDerivAt (fun x => F₁ s x a) (D₁ s p a) p := by
    have hm : HasFDerivAt (fun x : PairPhase => (x.1,a)) pairKeepFirst p :=
      (hasFDerivAt_prodMk_left (𝕜:=ℝ) p.1 a).comp p
        (ContinuousLinearMap.fst ℝ Phase Phase).hasFDerivAt
    exact (hderiv s (p.1,a)).comp p hm
  have hd₂ (s : ℝ) (p : PairPhase) (a : Phase) : HasFDerivAt (fun x => F₂ s x a) (D₂ s p a) p := by
    have hm : HasFDerivAt (fun x : PairPhase => (a,x.2)) pairKeepSecond p :=
      (hasFDerivAt_prodMk_right (𝕜:=ℝ) a p.2).comp p
        (ContinuousLinearMap.snd ℝ Phase Phase).hasFDerivAt
    exact (hderiv s (a,p.2)).comp p hm
  obtain ⟨h1,h1d,h1der⟩ := outer_pair_integral μ F₁ D₁ hc₁ hdc₁ (fun s p a => hM _ _) hdb₁ hd₁
  obtain ⟨h2,h2d,h2der⟩ := outer_pair_integral μ F₂ D₂ hc₂ hdc₂ (fun s p a => hM _ _) hdb₂ hd₂
  have hb₁ (s : ℝ) (p : PairPhase) : ‖∫ a, F₁ s p a ∂μ‖ ≤ M := by
    simpa using (norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ fun a => hM s (p.1,a)))
  have hb₂ (s : ℝ) (p : PairPhase) : ‖∫ a, F₂ s p a ∂μ‖ ≤ M := by
    simpa using (norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ fun a => hM s (a,p.2)))
  have hc3 : Continuous (fun s => ∫ a, ∫ b, U s (a,b) ∂μ ∂μ) := by
    refine continuous_of_dominated (bound:=fun _ => M) ?_ ?_ (integrable_const _) ?_
    · intro s
      have hc : Continuous (fun a : Phase => (s,(a,(0 : Phase)))) := by fun_prop
      have hj := h1.comp hc
      exact hj.aestronglyMeasurable
    · intro s
      exact ae_of_all _ fun a => hb₁ s (a,0)
    · refine ae_of_all _ fun a => ?_
      have hc : Continuous (fun s : ℝ => (s,(a,(0 : Phase)))) := by fun_prop
      exact h1.comp hc
  have hb3 (s : ℝ) : ‖∫ a, ∫ b, U s (a,b) ∂μ ∂μ‖ ≤ M := by
    simpa using (norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ fun a => hb₁ s (a,0)))
  have hdB₁ (s : ℝ) (p : PairPhase) : ‖∫ a, D₁ s p a ∂μ‖ ≤ B*‖pairKeepFirst‖ := by
    simpa using (norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ (hdb₁ s p)))
  have hdB₂ (s : ℝ) (p : PairPhase) : ‖∫ a, D₂ s p a ∂μ‖ ≤ B*‖pairKeepSecond‖ := by
    simpa using (norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ (hdb₂ s p)))
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (((hU.sub h1).sub h2).add (hc3.comp continuous_fst))
  · exact (hD.sub h1d).sub h2d
  · intro s p
    exact (((hderiv s p).sub (h1der s p)).sub (h2der s p)).add_const _
  · intro s p
    unfold centreKernel
    calc
      _ ≤ ‖U s p-∫ a, U s (p.1,a) ∂μ-∫ a, U s (a,p.2) ∂μ‖ +
          ‖∫ a, ∫ b, U s (a,b) ∂μ ∂μ‖ := norm_add_le _ _
      _ ≤ (‖U s p-∫ a, U s (p.1,a) ∂μ‖+‖∫ a, U s (a,p.2) ∂μ‖)+M :=
        add_le_add (norm_sub_le _ _) (hb3 s)
      _ ≤ (M+M+M)+M := add_le_add
        (add_le_add ((norm_sub_le _ _).trans (add_le_add (hM s p) (hb₁ s p))) (hb₂ s p)) le_rfl
      _ = 4*M := by ring
  · intro s p
    unfold outerCenterD
    calc
      _ ≤ ‖D s p - ∫ a, D₁ s p a ∂μ‖ + ‖∫ a, D₂ s p a ∂μ‖ := norm_sub_le _ _
      _ ≤ (B+B*‖pairKeepFirst‖)+B*‖pairKeepSecond‖ :=
        add_le_add ((norm_sub_le _ _).trans (add_le_add (hB s p) (hdB₁ s p))) (hdB₂ s p)
      _ = _ := by ring

end RepulsiveChaos

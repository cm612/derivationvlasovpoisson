module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs
public import RieszChaos.ProofsB.ZeroSub.Zsp2Zero
public import RieszChaos.ProofsB.ZeroSub.Zsp2RegA
public import RieszChaos.ProofsB.ZeroSub.Zsp2RegB
public import RieszChaos.ProofsB.ZeroSub.Zsp2RegC

/-! # L2 `zsp_2_back`: the backward equation in the initial time -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- L2. Model: `Proofs/BeInitial*`, `be_terminal_data`. -/
theorem zsp_2_back (hα1 : 1 < α) (hα2 : α ≤ maxSubcriticalAlpha) (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f)) (D : LinearisedData α T f) (hχ : SmoothCutoff χ)
    (P : ZsbArray D F χ) (hP : ZsbRegular P) (hb : ZspBasic D F) :
    ZspBack D P := by
  intro R hR N hN t ht
  have hα : IsRieszExponent α :=
    ⟨hα1, lt_of_le_of_lt hα2 (by unfold maxSubcriticalAlpha; norm_num)⟩
  have hT : 0 < T := H.hT
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have htr := H.trans N hN
  have hΦ := D.frame.characteristics
  have hFc : ∀ s ∈ profileTimeInterval T, Continuous (F N s) := fun s hs => zsp2r_slice htr hs
  have hFp : ∀ s ∈ profileTimeInterval T, ∀ z, 0 < F N s z := htr.positive
  have hF0c : Continuous (F N 0) := hFc 0 h0
  have hF0p : ∀ z, 0 < F N 0 z := hFp 0 h0
  -- the law at time zero
  have hprob : IsProbabilityMeasure (vlasovMeasure (F N) 0) := by
    have hZ := H.prob N 0 h0
    refine ⟨?_⟩
    unfold vlasovMeasure
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hZ.2.1 (Eventually.of_forall hZ.1), hZ.2.2,
      ENNReal.ofReal_one]
  have hopen : (vlasovMeasure (F N) 0).IsOpenPosMeasure :=
    be_openPos_of_pos hF0c.measurable hF0p
  -- decay and score
  obtain ⟨A, hA0, hA'⟩ := H.decay 8
  have hA : ∀ s ∈ profileTimeInterval T, ∀ z : Phase, (1 + ‖z‖) ^ (8 : ℕ) * F N s z ≤ A :=
    hA' N hN
  have hsc : ∀ l : ℝ, 0 < l → l < 1 / 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ z : Phase, ‖velocityScore (F N) s z‖ ≤ C * F N s z ^ (-l) := by
    intro l hl hl'
    obtain ⟨C, hC, h⟩ := H.score l hl hl'
    exact ⟨C, hC, fun s hs => (h N hN s hs).1⟩
  have hflow : ∀ s ∈ profileTimeInterval T, ∀ z, F N s (D.Φ s 0 z) = F N 0 z := by
    intro s hs z
    rw [hb.density N hN s hs, hΦ.composition 0 h0 s hs 0 h0, hΦ.identity 0 h0]
  -- (R1)
  obtain ⟨Cs, hCs0, hCs⟩ := hsc (1 / 16) (by norm_num) (by norm_num)
  obtain ⟨hKc, CK, hCK, hKb⟩ := zsp2r_R1 (χ := χ) hα hT htr hΦ (hb.density N hN) hA0 hA hχ hR
    hCs0 hCs
  -- the weights
  set V : Phase → ℝ := fun z => F N 0 z ^ (-(1 / 16 : ℝ)) with hVd
  set W : Phase → ℝ := fun z => 1 + F N 0 z ^ (-(1 / 8 : ℝ)) with hWd
  have hV0 : ∀ z, 0 ≤ V z := fun z => Real.rpow_nonneg (hF0p z).le _
  have hVV : ∀ z, V z * V z = F N 0 z ^ (-(1 / 8 : ℝ)) := by
    intro z
    simp only [hVd]
    rw [← Real.rpow_add (hF0p z)]
    norm_num
  have hwm : ∀ p : ℝ, Measurable (fun z => F N 0 z ^ (-p)) := fun p =>
    hF0c.measurable.pow_const _
  have hfin : ∀ p : ℝ, 0 ≤ p → p < 1 →
      ∫⁻ z, ENNReal.ofReal (F N 0 z ^ (-p)) ∂(vlasovMeasure (F N) 0) < ⊤ := by
    intro p hp hp'
    obtain ⟨c, hc, h⟩ := hb.weight p hp hp'
    exact lt_of_le_of_lt (h N hN 0 h0).1 hc
  have hwi : Integrable (fun z => F N 0 z ^ (-(1 / 8 : ℝ))) (vlasovMeasure (F N) 0) := by
    refine ⟨(hwm _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun z => Real.rpow_nonneg (hF0p z).le _)]
    exact hfin _ (by norm_num) (by norm_num)
  have hWi : Integrable W (vlasovMeasure (F N) 0) := (integrable_const 1).add hwi
  have hWc : Continuous W :=
    continuous_const.add (hF0c.rpow_const fun z => Or.inl (hF0p z).ne')
  have hW1 : ∀ z, 1 ≤ W z := fun z =>
    le_add_of_nonneg_right (Real.rpow_nonneg (hF0p z).le _)
  have hVW : ∀ z, V z * V z ≤ W z := fun z => by
    rw [hVV]
    exact le_add_of_nonneg_left zero_le_one
  -- the backward kernel
  obtain ⟨CP, hCP, hPb'⟩ := hP.2.1 R hR (1 / 32) (by norm_num) (by norm_num)
  have hPb : ∀ s ∈ profileTimeInterval T, ∀ r ∈ profileTimeInterval T, ∀ z w,
      |(P R hR N hN).P s r z w| ≤ CP * V z * V w := by
    intro s hs r hr z w
    have h := hPb' N hN s hs r hr
    dsimp only at h
    have h' := (h.2.2 z w).2.2
    have e : (-(2 * (1 / 32 : ℝ))) = -(1 / 16 : ℝ) := by norm_num
    rw [e] at h'
    refine le_trans ?_ h'
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (norm_nonneg _)) (abs_nonneg _)) (norm_nonneg _)
  have hPc : ∀ r ∈ profileTimeInterval T,
      ContinuousOn (fun p : ℝ × (Phase × Phase) => (P R hR N hN).P p.1 r p.2.1 p.2.2)
        (profileTimeInterval T ×ˢ Set.univ) := by
    intro r hr
    exact (hP.1 R hR N hN).comp (f := fun p : ℝ × (Phase × Phase) => ((p.1, r), p.2))
      ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
      (fun p hp => ⟨⟨hp.1, hr⟩, mem_univ _⟩)
  -- (R2)
  have hKsl : ∀ s ∈ profileTimeInterval T, Continuous fun p : Phase × Phase =>
      regularisedPulledBackKernel α χ R (F N) D.Φ s p.1 p.2 := fun s hs =>
    hKc.comp_continuous (f := fun p : Phase × Phase => (s, p))
      (continuous_const.prodMk continuous_id) (fun p => ⟨hs, mem_univ _⟩)
  have hTc : ContinuousOn (P R hR N hN).TR (profileTimeInterval T) := by
    refine zsp2r_norm_continuousOn (G := fun z => CK * V z) ((hwm _).const_mul CK) ?_
      (P R hR N hN).prop.represents (fun s hs => (hKsl s hs).measurable)
      (fun s hs z w => hKb s hs z w) (fun z w => ?_)
    · have e : (fun z => ENNReal.ofReal ((2 * (CK * V z)) ^ 2)) =
          fun z => ENNReal.ofReal (4 * CK ^ 2) * ENNReal.ofReal (F N 0 z ^ (-(1 / 8 : ℝ))) := by
        funext z
        rw [← ENNReal.ofReal_mul (by positivity), ← hVV]
        congr 1
        ring
      rw [e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin _ (by norm_num) (by norm_num)).ne
    · exact hKc.comp (f := fun s : ℝ => (s, (z, w)))
        (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs, mem_univ _⟩)
  -- the derivative in the initial time
  have hder := zsp2r_deriv (μ := vlasovMeasure (F N) 0) hT
    (K := regularisedPulledBackKernel α χ R (F N) D.Φ)
    (P := fun s => (P R hR N hN).P s t) (t := t) (TR := (P R hR N hN).TR)
    (UR := (P R hR N hN).UR) ht (P R hR N hN).prop hTc
    (fun s hs => (P R hR N hN).represents s hs t ht) hKc (hPc t ht) (V := V) (W := W)
    hWc hWi hV0 hW1 hVW hCK hCP hKb (fun s hs => hPb s hs t ht)
  refine ⟨fun z w => zsp2_zero_kernel hT (fun M _ => H.prob M 0 h0)
    (fun M hM => zsp2r_slice (H.trans M hM) h0) P hP R hR N hN t ht z w, hder.1,
    fun s hs => ⟨fun z w => hder.2 s hs z w, ?_⟩⟩
  -- (R3)
  obtain ⟨c1, hc1, h1⟩ := hb.weight (3 / 32) (by norm_num) (by norm_num)
  obtain ⟨c2, hc2, h2⟩ := hb.weight (1 / 16) (by norm_num) (by norm_num)
  obtain ⟨Cl, hCl0, hCl⟩ := hsc (1 / 32) (by norm_num) (by norm_num)
  have hPsl : Continuous fun p : Phase × Phase => (P R hR N hN).P s t p.1 p.2 :=
    (hPc t ht).comp_continuous (f := fun p : Phase × Phase => (s, p))
      (continuous_const.prodMk continuous_id) (fun p => ⟨hs, mem_univ _⟩)
  have hQ : ∀ z w, |(P R hR N hN).P s t z w| ≤
      CP * F N 0 z ^ (-(1 / 16 : ℝ)) * F N 0 w ^ (-(1 / 16 : ℝ)) := hPb s hs t ht
  have key : ∀ k : Phase → Phase → ℝ, Measurable (Function.uncurry k) → ∀ M : ℝ, 0 ≤ M →
      (∀ z w, |k z w| ≤ Cl * F N 0 z ^ (-(1 / 32 : ℝ)) *
        (‖rieszKernel α ((D.Φ s 0 z).1 - (D.Φ s 0 w).1)‖ + M)) →
      Integrable (fun p : Phase × Phase => (P R hR N hN).P s t p.1 p.2 * k p.1 p.2)
        ((vlasovMeasure (F N) 0).prod (vlasovMeasure (F N) 0)) := by
    intro k hkm M hM hk
    refine zsp2r_R3 (α := α) hα (μs := vlasovMeasure (F N) s) (F0 := F N 0) (Fs := F N s)
      (X := D.Φ s 0) hF0c.measurable (hFc s hs).measurable hF0p (hFp s hs)
      (hb.push N hN 0 h0 s hs) (hflow s hs) (a := 1 / 16) (l := 1 / 32) (c := c1 + c2)
      (ENNReal.add_lt_top.2 ⟨hc1, hc2⟩) ?_ ?_ ?_ hPsl.measurable hkm hCP hCl0 hM hQ hk
    · have e : (-((1 / 16 : ℝ) + 1 / 32)) = -(3 / 32 : ℝ) := by norm_num
      rw [e]
      exact (h1 N hN 0 h0).1.trans le_self_add
    · exact (h2 N hN s hs).1.trans le_add_self
    · intro g hg x
      exact ((h2 N hN s hs).2 g hg x).trans (mul_le_mul_left le_add_self _)
  have hψb : ∀ z, ‖velocityScore (F N) s (D.Φ s 0 z)‖ ≤ Cl * F N 0 z ^ (-(1 / 32 : ℝ)) := by
    intro z
    have h := hCl s hs (D.Φ s 0 z)
    rwa [hflow s hs z] at h
  have hXc : Continuous (D.Φ s 0) :=
    hΦ.contDiffOn.continuousOn.comp_continuous (f := fun z : Phase => (s, z))
      (continuous_const.prodMk continuous_id) (fun z => ⟨hs, mem_univ _⟩)
  have hψm : Measurable fun z => velocityScore (F N) s (D.Φ s 0 z) :=
    ((zsp2r_score_continuousOn hT htr).comp_continuous
      (f := fun z : Phase => (s, D.Φ s 0 z)) (continuous_const.prodMk hXc)
      (fun z => ⟨hs, mem_univ _⟩)).measurable
  constructor
  · obtain ⟨CE, hCE, hE⟩ := H.field
    refine key (pulledBackKernel α (F N) D.Φ s) ?_ CE hCE (fun z w => ?_)
    · have hx : Measurable fun p : Phase × Phase => (D.Φ s 0 p.1).1 :=
        (continuous_fst.comp (hXc.comp continuous_fst)).measurable
      have hy : Measurable fun p : Phase × Phase => (D.Φ s 0 p.2).1 :=
        (continuous_fst.comp (hXc.comp continuous_snd)).measurable
      have hK : Measurable fun p : Phase × Phase =>
          rieszKernel α ((D.Φ s 0 p.1).1 - (D.Φ s 0 p.2).1) :=
        (pr_rieszKernel_measurable α).comp (hx.sub hy)
      have hEm : Measurable fun p : Phase × Phase => rieszField α (F N) s (D.Φ s 0 p.1).1 :=
        (H.field_meas N hN s hs).comp hx
      show Measurable fun p : Phase × Phase => inner ℝ (velocityScore (F N) s (D.Φ s 0 p.1))
        (rieszKernel α ((D.Φ s 0 p.1).1 - (D.Φ s 0 p.2).1) -
          rieszField α (F N) s (D.Φ s 0 p.1).1)
      exact (hψm.comp measurable_fst).inner (hK.sub hEm)
    · show |inner ℝ (velocityScore (F N) s (D.Φ s 0 z))
        (rieszKernel α ((D.Φ s 0 z).1 - (D.Φ s 0 w).1) -
          rieszField α (F N) s (D.Φ s 0 z).1)| ≤ _
      refine (abs_real_inner_le_norm _ _).trans ?_
      exact mul_le_mul (hψb z) ((norm_sub_le _ _).trans
        (add_le_add le_rfl (hE N hN s hs _).1)) (norm_nonneg _)
        ((norm_nonneg _).trans (hψb z))
  · obtain ⟨_, ME, hME, hE⟩ := zsp2r_regField hα htr hA0 hA hχ hR
    refine key (regularisedPulledBackKernel α χ R (F N) D.Φ s) (hKsl s hs).measurable ME hME
      (fun z w => ?_)
    show |inner ℝ (velocityScore (F N) s (D.Φ s 0 z))
      (regularisedKernel α χ R ((D.Φ s 0 z).1 - (D.Φ s 0 w).1) -
        regularisedRieszField α χ R (F N) s (D.Φ s 0 z).1)| ≤ _
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul (hψb z) ((norm_sub_le _ _).trans
      (add_le_add (zsp4_regKernel_le_riesz hχ hR _) (hE s hs _))) (norm_nonneg _)
      ((norm_nonneg _).trans (hψb z))

end RieszChaos.ProofsB

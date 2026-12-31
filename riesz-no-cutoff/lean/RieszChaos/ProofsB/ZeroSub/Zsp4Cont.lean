module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs
public import RieszChaos.ProofsB.ZeroSub.Zsp2Zero
public import RieszChaos.ProofsB.ZeroSub.Zsp2RegA
public import RieszChaos.ProofsB.ZeroSub.Zsp2RegB
public import RieszChaos.ProofsB.ZeroSub.Zsp2RegC

/-! # zsp_4: continuity of the time-zero operator family `TR` (B2), exported from `zsp_2_back` -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

theorem zsp4_TR_continuousOn (hα1 : 1 < α) (hα2 : α ≤ maxSubcriticalAlpha) (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f)) (D : LinearisedData α T f) (hχ : SmoothCutoff χ)
    (P : ZsbArray D F χ) (hP : ZsbRegular P) (hb : ZspBasic D F)
    (R : ℝ) (hR : 0 < R) (N : ℕ) (hN : 1 ≤ N) :
    ContinuousOn (P R hR N hN).TR (profileTimeInterval T) := by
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
  exact hTc

/-- B4: measurability of the regularised Riesz field on a time slice of the profile interval. -/
theorem zsp4_field_meas {F : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (htr : ZplTransported α T F (rieszField α f)) {A : ℝ} (hA0 : 0 ≤ A)
    (hdec : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, (1 + ‖z‖) ^ (8 : ℕ) * F t z ≤ A)
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun x : Pos => regularisedRieszField α χ R F t x) := by
  obtain ⟨hc, -⟩ := zsp2r_regField hα htr hA0 hdec hχ hR
  have hcs : Continuous (fun x : Pos => regularisedRieszField α χ R F t x) :=
    hc.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ _⟩)
  exact hcs.measurable

end RieszChaos.ProofsB

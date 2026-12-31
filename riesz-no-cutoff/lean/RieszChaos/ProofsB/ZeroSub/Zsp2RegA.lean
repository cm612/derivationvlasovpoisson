module

public import RieszChaos.ProofsB.Zero.ZplTransport
public import RieszChaos.Proofs.RegBackward1
public import RieszChaos.ProofsB.ZeroSub.Zsp4Score

/-! # zsp_2, (R1): joint regularity of the regularised pulled-back kernel of `F N` -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f F : ℝ → Phase → ℝ} {χ : ℝ → ℝ}

theorem zsp2r_uniqueDiff (hT : 0 < T) :
    UniqueDiffOn ℝ (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
  (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1)).prod uniqueDiffOn_univ

theorem zsp2r_slice (htr : ZplTransported α T F (rieszField α f)) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) : Continuous (F s) :=
  htr.contDiffOn.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨hs, mem_univ _⟩)

/-- The velocity score of a transported positive density is jointly continuous. -/
theorem zsp2r_score_continuousOn (hT : 0 < T) (htr : ZplTransported α T F (rieszField α f)) :
    ContinuousOn (fun p : ℝ × Phase => velocityScore F p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
  set S : Set (ℝ × Phase) := profileTimeInterval T ×ˢ (Set.univ : Set Phase) with hS
  set J : ℝ × Phase → ℝ := fun p => F p.1 p.2 with hJ
  set L : Pos →L[ℝ] ℝ × Phase :=
    (ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos) with hL
  set G : ℝ × Phase → Pos := fun p => (InnerProductSpace.toDual ℝ Pos).symm
    ((J p)⁻¹ • (fderivWithin ℝ J S p).comp L) with hG
  have hDJ : ContinuousOn (fderivWithin ℝ J S) S :=
    htr.contDiffOn.continuousOn_fderivWithin (zsp2r_uniqueDiff hT) le_rfl
  have hGc : ContinuousOn G S := by
    have h1 : ContinuousOn (fun p => (J p)⁻¹) S :=
      htr.contDiffOn.continuousOn.inv₀ (fun p hp => (htr.positive p.1 hp.1 p.2).ne')
    have h2 : ContinuousOn (fun p => (fderivWithin ℝ J S p).comp L) S :=
      hDJ.clm_comp continuousOn_const
    exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn (h1.smul h2)
  refine hGc.congr (fun p hp => ?_)
  obtain ⟨s, x, v⟩ := p
  have hs : s ∈ profileTimeInterval T := hp.1
  have hpos : 0 < F s (x, v) := htr.positive s hs (x, v)
  have hd : DifferentiableWithinAt ℝ J S (s, (x, v)) :=
    (htr.contDiffOn.differentiableOn one_ne_zero) _ hp
  have hin : HasFDerivAt (fun w : Pos => ((s, (x, w)) : ℝ × Phase)) L v := by
    have e : (fun w : Pos => ((s, (x, w)) : ℝ × Phase)) = fun w => L w + (s, (x, 0)) := by
      funext w
      simp [hL, Prod.ext_iff]
    rw [e]
    exact (L.hasFDerivAt).add_const _
  have hmaps : MapsTo (fun w : Pos => ((s, (x, w)) : ℝ × Phase)) univ S :=
    fun w _ => ⟨hs, mem_univ _⟩
  have hc0 : HasFDerivWithinAt (J ∘ fun w : Pos => ((s, (x, w)) : ℝ × Phase))
      ((fderivWithin ℝ J S (s, (x, v))).comp L) univ v :=
    HasFDerivWithinAt.comp (g := J) (f := fun w : Pos => ((s, (x, w)) : ℝ × Phase)) (t := S) v
      hd.hasFDerivWithinAt hin.hasFDerivWithinAt hmaps
  have hc : HasFDerivAt (fun w : Pos => F s (x, w)) ((fderivWithin ℝ J S (s, (x, v))).comp L) v :=
    hasFDerivWithinAt_univ.mp hc0
  have hlog := hc.log hpos.ne'
  show velocityScore F s (x, v) = G (s, (x, v))
  rw [velocityScore_of_pos F s (x, v) hpos]
  show gradient (fun w : Pos => Real.log (F s (x, w))) v = _
  unfold gradient
  rw [hlog.fderiv]

/-- Continuity of the spatial density of a transported decaying density. -/
theorem zsp2r_rho (htr : ZplTransported α T F (rieszField α f)) {A : ℝ} (hA0 : 0 ≤ A)
    (hdec : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, (1 + ‖z‖) ^ (8 : ℕ) * F t z ≤ A) :
    ContinuousOn (fun p : ℝ × Pos => spatialDensity F p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) ∧
    ∀ t ∈ profileTimeInterval T, ∀ y : Pos,
      0 ≤ spatialDensity F t y ∧ spatialDensity F t y ≤ A * (1 + ‖y‖) ^ (-(4 : ℝ)) * zsp4I0 := by
  have hF : ∀ t ∈ profileTimeInterval T, ∀ y v : Pos,
      F t (y, v) ≤ A * (1 + ‖y‖) ^ (-(4 : ℝ)) * (1 + ‖v‖) ^ (-(4 : ℝ)) := by
    intro t ht y v
    have h1 : F t (y, v) ≤ A * (1 + ‖((y, v) : Phase)‖) ^ (-(8 : ℝ)) := by
      have hp : (0 : ℝ) < (1 + ‖((y, v) : Phase)‖) ^ (8 : ℕ) := by positivity
      have e : (1 + ‖((y, v) : Phase)‖) ^ (-(8 : ℝ))
          = ((1 + ‖((y, v) : Phase)‖) ^ (8 : ℕ))⁻¹ := by
        rw [← Real.rpow_natCast, Real.rpow_neg (by positivity)]
        norm_num
      rw [e, ← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
      exact hdec t ht (y, v)
    have h2 := zsp4_weight_split (p := 8) (a := 4) (b := 4) (by norm_num) (by norm_num)
      (by norm_num) ((y, v) : Phase)
    calc F t (y, v) ≤ _ := h1
      _ ≤ A * ((1 + ‖y‖) ^ (-(4 : ℝ)) * (1 + ‖v‖) ^ (-(4 : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 hA0
      _ = _ := by ring
  have hpos : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ F t z :=
    fun t ht z => (htr.positive t ht z).le
  constructor
  · show ContinuousOn (fun p : ℝ × Pos => ∫ v : Pos, F p.1 (p.2, v))
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos))
    refine continuousOn_of_dominated (bound := fun v => A * (1 + ‖v‖) ^ (-(4 : ℝ))) ?_ ?_ ?_ ?_
    · intro p hp
      exact ((zsp2r_slice htr hp.1).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro p hp
      refine Eventually.of_forall fun v => ?_
      rw [Real.norm_of_nonneg (hpos _ hp.1 _)]
      refine (hF p.1 hp.1 p.2 v).trans ?_
      have h1 : (1 + ‖p.2‖) ^ (-(4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg p.2]) (by norm_num)
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA0 h1)
        (Real.rpow_nonneg (by positivity) _)
    · exact zsp4_I0_integrable.const_mul A
    · refine Eventually.of_forall fun v => ?_
      exact htr.contDiffOn.continuousOn.comp
        (f := fun p : ℝ × Pos => ((p.1, (p.2, v)) : ℝ × Phase))
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
  · intro t ht y
    refine ⟨integral_nonneg fun v => hpos t ht _, ?_⟩
    exact zsp4_int_bound (fun v => hpos t ht _) (fun v => hF t ht y v)

/-- Continuity of the regularised field of a transported decaying density. -/
theorem zsp2r_regField (hα : IsRieszExponent α) (htr : ZplTransported α T F (rieszField α f))
    {A : ℝ} (hA0 : 0 ≤ A)
    (hdec : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, (1 + ‖z‖) ^ (8 : ℕ) * F t z ≤ A)
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun p : ℝ × Pos => regularisedRieszField α χ R F p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Pos)) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖regularisedRieszField α χ R F t x‖ ≤ M := by
  obtain ⟨hρc, hρ⟩ := zsp2r_rho htr hA0 hdec
  have hKc := pr_regKernel_continuous hα hχ hR
  have hKb : ∀ y : Pos, ‖regularisedKernel α χ R y‖ ≤ R ^ (-α) := pr_regKernel_bound hα hχ hR
  set c : ℝ := A * zsp4I0 * R ^ (-α) with hc
  have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg hA0 zsp4_I0_nonneg) (Real.rpow_nonneg hR.le _)
  have hWint : Integrable (fun y : Pos => c * (1 + ‖y‖) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
    zsp4_I0_integrable.const_mul c
  have hbd : ∀ t ∈ profileTimeInterval T, ∀ x y : Pos,
      ‖spatialDensity F t y • regularisedKernel α χ R (x - y)‖ ≤
        c * (1 + ‖y‖) ^ (-(4 : ℝ)) := by
    intro t ht x y
    rw [norm_smul, Real.norm_of_nonneg (hρ t ht y).1]
    refine (mul_le_mul (hρ t ht y).2 (hKb _) (norm_nonneg _)
      ((hρ t ht y).1.trans (hρ t ht y).2)).trans_eq ?_
    rw [hc]; ring
  have hslice : ∀ t ∈ profileTimeInterval T, Continuous (spatialDensity F t) := fun t ht =>
    hρc.comp_continuous (f := fun y : Pos => (t, y)) (continuous_const.prodMk continuous_id)
      (fun _ => ⟨ht, mem_univ _⟩)
  constructor
  · unfold regularisedRieszField
    refine continuousOn_of_dominated (bound := fun y => c * (1 + ‖y‖) ^ (-(4 : ℝ))) ?_ ?_ hWint ?_
    · intro p hp
      exact ((hslice p.1 hp.1).smul
        (hKc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · intro p hp
      exact Eventually.of_forall fun y => hbd p.1 hp.1 p.2 y
    · refine Eventually.of_forall fun y => ?_
      have h1 : ContinuousOn (fun p : ℝ × Pos => spatialDensity F p.1 y)
          (profileTimeInterval T ×ˢ (univ : Set Pos)) :=
        hρc.comp (f := fun p : ℝ × Pos => (p.1, y))
          (continuous_fst.prodMk continuous_const).continuousOn (fun p hp => ⟨hp.1, mem_univ _⟩)
      have h2 : ContinuousOn (fun p : ℝ × Pos => regularisedKernel α χ R (p.2 - y))
          (profileTimeInterval T ×ˢ (univ : Set Pos)) :=
        (hKc.comp (continuous_snd.sub continuous_const)).continuousOn
      exact h1.smul h2
  · refine ⟨∫ y : Pos, c * (1 + ‖y‖) ^ (-(4 : ℝ)),
      integral_nonneg fun y => mul_nonneg hc0 (Real.rpow_nonneg (by positivity) _), ?_⟩
    intro t ht x
    unfold regularisedRieszField
    exact norm_integral_le_of_norm_le hWint (Eventually.of_forall fun y => hbd t ht x y)

/-- **(R1)**: the regularised pulled-back kernel of `F` is jointly continuous, with the weighted
bound `C F_0(z)^{-l}`. -/
theorem zsp2r_R1 (hα : IsRieszExponent α) (hT : 0 < T)
    (htr : ZplTransported α T F (rieszField α f)) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hdens : ∀ s ∈ profileTimeInterval T, ∀ z, F s z = F 0 (Φ 0 s z))
    {A : ℝ} (hA0 : 0 ≤ A)
    (hdec : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, (1 + ‖z‖) ^ (8 : ℕ) * F t z ≤ A)
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {l C : ℝ} (hC0 : 0 ≤ C)
    (hsc : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖velocityScore F t z‖ ≤ C * F t z ^ (-l)) :
    ContinuousOn (fun p : ℝ × (Phase × Phase) =>
        regularisedPulledBackKernel α χ R F Φ p.1 p.2.1 p.2.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set (Phase × Phase))) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T, ∀ z w : Phase,
      |regularisedPulledBackKernel α χ R F Φ s z w| ≤ M * F 0 z ^ (-l) := by
  obtain ⟨hEc, M, hM0, hM⟩ := zsp2r_regField hα htr hA0 hdec hχ hR
  set S : Set (ℝ × (Phase × Phase)) :=
    profileTimeInterval T ×ˢ (Set.univ : Set (Phase × Phase)) with hS
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hflow : ∀ g : ℝ × (Phase × Phase) → Phase, Continuous g →
      ContinuousOn (fun p => Φ p.1 0 (g p)) S := by
    intro g hg
    exact hΦ.contDiffOn.continuousOn.comp
      (f := fun p : ℝ × (Phase × Phase) => (p.1, g p))
      (continuous_fst.prodMk hg).continuousOn (fun p hp => ⟨hp.1, mem_univ _⟩)
  have h1 := hflow (fun p => p.2.1) (continuous_fst.comp continuous_snd)
  have h2 := hflow (fun p => p.2.2) (continuous_snd.comp continuous_snd)
  have hψ : ContinuousOn (fun p : ℝ × (Phase × Phase) => velocityScore F p.1 (Φ p.1 0 p.2.1)) S :=
    (zsp2r_score_continuousOn hT htr).comp
      (f := fun p : ℝ × (Phase × Phase) => (p.1, Φ p.1 0 p.2.1))
      (continuousOn_fst.prodMk h1) (fun p hp => ⟨hp.1, mem_univ _⟩)
  have hK : ContinuousOn (fun p : ℝ × (Phase × Phase) =>
      regularisedKernel α χ R ((Φ p.1 0 p.2.1).1 - (Φ p.1 0 p.2.2).1)) S :=
    (pr_regKernel_continuous hα hχ hR).comp_continuousOn
      ((continuous_fst.comp_continuousOn h1).sub (continuous_fst.comp_continuousOn h2))
  have hE : ContinuousOn (fun p : ℝ × (Phase × Phase) =>
      regularisedRieszField α χ R F p.1 (Φ p.1 0 p.2.1).1) S :=
    hEc.comp (f := fun p : ℝ × (Phase × Phase) => (p.1, (Φ p.1 0 p.2.1).1))
      (continuousOn_fst.prodMk (continuous_fst.comp_continuousOn h1))
      (fun p hp => ⟨hp.1, mem_univ _⟩)
  constructor
  · unfold regularisedPulledBackKernel regularisedLinearisedKernel regularisedForceKernel position
    exact hψ.inner (hK.sub hE)
  · have hRα : 0 ≤ R ^ (-α) := Real.rpow_nonneg hR.le _
    refine ⟨C * (R ^ (-α) + M), mul_nonneg hC0 (by linarith), fun s hs z w => ?_⟩
    have hF : F s (Φ s 0 z) = F 0 z := by
      rw [hdens s hs, hΦ.composition 0 h0 s hs 0 h0, hΦ.identity 0 h0]
    have hsc' := hsc s hs (Φ s 0 z)
    rw [hF] at hsc'
    unfold regularisedPulledBackKernel regularisedLinearisedKernel regularisedForceKernel position
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul hsc' ((norm_sub_le _ _).trans
      (add_le_add (pr_regKernel_bound hα hχ hR _) (hM s hs _))) (norm_nonneg _)
      ((norm_nonneg _).trans hsc')).trans_eq ?_
    ring

end RieszChaos.ProofsB

module

public import RieszChaos.ProofsB.S11Migrate.M7.Identity.M3EndpointCore
public import RieszChaos.ProofsB.S10.Corrected.Transport
public import RieszChaos.ProofsB.S5.Variation.S5InitialVariation

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

/-! ## Audited phase-slice differentiability of the characteristic family

These are the endpoint-relevant lemmas recovered from `m6/M7ConfigDiff.lean`
(which was left incomplete in its later Picard assembly).  No
configuration-mark differentiability is used here: only the `ContDiffOn`
fields already present in `IsVlasovCharacteristicFamily`. -/

noncomputable def m3FlowFwd (Φ : ℝ → ℝ → Phase → Phase) (p : ℝ × Phase) : Phase :=
  Φ p.1 0 p.2

noncomputable def m3FlowBwd (Φ : ℝ → ℝ → Phase → Phase) (p : ℝ × Phase) : Phase :=
  Φ 0 p.1 p.2

noncomputable def m3FlowSliceDeriv (Φ : ℝ → ℝ → Phase → Phase) (T s r : ℝ) (z : Phase) :
    Phase →L[ℝ] Phase :=
  ((fderivWithin ℝ (m3FlowFwd Φ)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) (s + r, Φ 0 s z)).comp
    (ContinuousLinearMap.inr ℝ ℝ Phase)).comp
  ((fderivWithin ℝ (m3FlowBwd Φ)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) (s, z)).comp
    (ContinuousLinearMap.inr ℝ ℝ Phase))

lemma m3Flow_uniqueDiffOn (T : ℝ) (hT : 0 < T) :
    UniqueDiffOn ℝ (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
  have h1 : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) (T + 1)) := uniqueDiffOn_Icc (by linarith)
  have h2 : UniqueDiffOn ℝ (Set.univ : Set Phase) := uniqueDiffOn_univ
  simpa [profileTimeInterval] using UniqueDiffOn.prod h1 h2

lemma m3_flow_slice_hasFDerivAt
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hT : 0 < T)
    {s r : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : Phase) :
    HasFDerivAt (fun w : Phase => Φ (s + r) s w) (m3FlowSliceDeriv Φ T s r z) z := by
  let S : Set (ℝ × Phase) := profileTimeInterval T ×ˢ (Set.univ : Set Phase)
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hsrP : s + r ∈ profileTimeInterval T :=
    ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr.2]⟩
  have h0P : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hs.1, hs.2]⟩
  have hSp : ∀ x : ℝ, x ∈ profileTimeInterval T → ∀ y : Phase, (x, y) ∈ S :=
    fun x hx y => ⟨hx, Set.mem_univ _⟩
  have hCdiff : DifferentiableOn ℝ (m3FlowFwd Φ) S :=
    hΦ.contDiffOn.differentiableOn (by simp)
  have hC : HasFDerivWithinAt (m3FlowFwd Φ)
      (fderivWithin ℝ (m3FlowFwd Φ) S (s + r, Φ 0 s z)) S (s + r, Φ 0 s z) :=
    (hCdiff (s + r, Φ 0 s z) (hSp (s + r) hsrP (Φ 0 s z))).hasFDerivWithinAt
  have hlin : HasFDerivAt (fun y : Phase => ((s + r, y) : ℝ × Phase))
      (ContinuousLinearMap.inr ℝ ℝ Phase) (Φ 0 s z) :=
    (hasFDerivAt_const (s + r) (Φ 0 s z)).prodMk (hasFDerivAt_id (Φ 0 s z))
  have h1 : HasFDerivAt (fun y : Phase => m3FlowFwd Φ (s + r, y))
      ((fderivWithin ℝ (m3FlowFwd Φ) S (s + r, Φ 0 s z)).comp
        (ContinuousLinearMap.inr ℝ ℝ Phase)) (Φ 0 s z) :=
    hC.comp_hasFDerivAt (Φ 0 s z) hlin (Filter.Eventually.of_forall fun y => hSp (s + r) hsrP y)
  have hBdiff : DifferentiableOn ℝ (m3FlowBwd Φ) S :=
    hΦ.contDiffOn_backward.differentiableOn (by simp)
  have hB : HasFDerivWithinAt (m3FlowBwd Φ)
      (fderivWithin ℝ (m3FlowBwd Φ) S (s, z)) S (s, z) :=
    (hBdiff (s, z) (hSp s hsP z)).hasFDerivWithinAt
  have hlin2 : HasFDerivAt (fun y : Phase => ((s, y) : ℝ × Phase))
      (ContinuousLinearMap.inr ℝ ℝ Phase) z :=
    (hasFDerivAt_const s z).prodMk (hasFDerivAt_id z)
  have h2 : HasFDerivAt (fun y : Phase => m3FlowBwd Φ (s, y))
      ((fderivWithin ℝ (m3FlowBwd Φ) S (s, z)).comp
        (ContinuousLinearMap.inr ℝ ℝ Phase)) z :=
    hB.comp_hasFDerivAt z hlin2 (Filter.Eventually.of_forall fun y => hSp s hsP y)
  have hcomp := h1.comp z h2
  have hfun : ((fun y : Phase => m3FlowFwd Φ (s + r, y)) ∘ (fun w : Phase => Φ 0 s w)) =
      fun w : Phase => Φ (s + r) s w := by
    funext w
    exact hΦ.composition (s + r) hsrP 0 h0P s hsP w
  rw [hfun] at hcomp
  exact hcomp

lemma m3_continuous_clm_comp_inr :
    Continuous (fun L : (ℝ × Phase) →L[ℝ] Phase =>
      L.comp (ContinuousLinearMap.inr ℝ ℝ Phase)) := by
  let M : Phase →L[ℝ] (ℝ × Phase) := ContinuousLinearMap.inr ℝ ℝ Phase
  have hM0 : 0 ≤ ‖M‖ := norm_nonneg M
  have hlip : LipschitzWith (Real.toNNReal ‖M‖)
      (fun L : (ℝ × Phase) →L[ℝ] Phase => L.comp M) := by
    refine LipschitzWith.of_dist_le_mul (fun L₁ L₂ => ?_)
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hM0]
    have hsub : L₁.comp M - L₂.comp M = (L₁ - L₂).comp M := by
      apply ContinuousLinearMap.ext
      intro v
      rfl
    rw [hsub]
    have hle : ‖((L₁ - L₂).comp M)‖ ≤ ‖L₁ - L₂‖ * ‖M‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) hM0) (fun v => ?_)
      calc ‖((L₁ - L₂).comp M) v‖
          ≤ ‖L₁ - L₂‖ * ‖M v‖ :=
              ContinuousLinearMap.le_opNorm (L₁ - L₂) (M v)
        _ ≤ ‖L₁ - L₂‖ * (‖M‖ * ‖v‖) := by
              exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm M v) (norm_nonneg _)
        _ = ‖L₁ - L₂‖ * ‖M‖ * ‖v‖ := by ring
    calc ‖((L₁ - L₂).comp M)‖ ≤ ‖L₁ - L₂‖ * ‖M‖ := hle
      _ = ‖M‖ * ‖L₁ - L₂‖ := by ring
  simpa [M] using hlip.continuous

lemma m3_flow_slice_deriv_continuousOn
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hT : 0 < T)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ContinuousOn (fun p : ℝ × Phase => m3FlowSliceDeriv Φ T s p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set Phase)) := by
  let S : Set (ℝ × Phase) := profileTimeInterval T ×ˢ (Set.univ : Set Phase)
  have huniq : UniqueDiffOn ℝ S := m3Flow_uniqueDiffOn T hT
  have hCcont : ContinuousOn (fderivWithin ℝ (m3FlowFwd Φ) S) S :=
    hΦ.contDiffOn.continuousOn_fderivWithin huniq (by norm_num)
  have hBcont : ContinuousOn (fderivWithin ℝ (m3FlowBwd Φ) S) S :=
    hΦ.contDiffOn_backward.continuousOn_fderivWithin huniq (by norm_num)
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hmemB : ∀ y : Phase, (s, y) ∈ S := fun y => ⟨hsP, Set.mem_univ _⟩
  have hBz : Continuous (fun z : Phase =>
      fderivWithin ℝ (m3FlowBwd Φ) S (s, z)) := by
    have h := hBcont.comp (f := fun z : Phase => (s, z))
      (continuous_const.prodMk continuous_id).continuousOn
      (s := Set.univ) (t := S) (fun y _ => hmemB y)
    exact continuousOn_univ.mp h
  have hBpost : ContinuousOn
      (fun p : ℝ × Phase => (fderivWithin ℝ (m3FlowBwd Φ) S (s, p.2)).comp
        (ContinuousLinearMap.inr ℝ ℝ Phase))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set Phase)) :=
    (m3_continuous_clm_comp_inr.comp (hBz.comp continuous_snd)).continuousOn
  have hBslice_z : Continuous (fun z : Phase => Φ 0 s z) := by
    have h := hΦ.contDiffOn_backward.continuousOn.comp
      (f := fun z : Phase => (s, z))
      (continuous_const.prodMk continuous_id).continuousOn
      (s := Set.univ) (t := S) (fun y _ => hmemB y)
    exact continuousOn_univ.mp h
  have hinner : Continuous (fun p : ℝ × Phase => ((s + p.1, Φ 0 s p.2) : ℝ × Phase)) :=
    (continuous_const.add continuous_fst).prodMk (hBslice_z.comp continuous_snd)
  have hmap : Set.MapsTo (fun p : ℝ × Phase => ((s + p.1, Φ 0 s p.2) : ℝ × Phase))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set Phase)) S := by
    intro p hp
    exact ⟨⟨by linarith [hs.1, hp.1.1], by linarith [hs.2, hp.1.2]⟩, Set.mem_univ _⟩
  have hCcomp : ContinuousOn
      (fun p : ℝ × Phase => fderivWithin ℝ (m3FlowFwd Φ) S (s + p.1, Φ 0 s p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set Phase)) :=
    hCcont.comp hinner.continuousOn hmap
  have hCpost : ContinuousOn
      (fun p : ℝ × Phase =>
        (fderivWithin ℝ (m3FlowFwd Φ) S (s + p.1, Φ 0 s p.2)).comp
          (ContinuousLinearMap.inr ℝ ℝ Phase))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set Phase)) :=
    m3_continuous_clm_comp_inr.comp_continuousOn hCcomp
  exact hCpost.clm_comp hBpost

lemma m3_flowSlice_fderiv_continuousOn
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hT : 0 < T)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (z : Phase) :
    ContinuousOn (fun r : ℝ => fderiv ℝ (fun w : Phase => Φ (s + r) s w) z)
      (Set.Icc (0 : ℝ) 1) := by
  have h := (m3_flow_slice_deriv_continuousOn (f := f) hΦ hT hs).comp
    (f := fun r : ℝ => (r, z)) (continuous_id.prodMk continuous_const).continuousOn
    (s := Set.Icc (0 : ℝ) 1) (t := Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set Phase))
    (fun r hr => ⟨hr, Set.mem_univ _⟩)
  refine h.congr ?_
  intro r hr
  exact ((m3_flow_slice_hasFDerivAt (f := f) hΦ hT hs hr z).fderiv)

lemma m3_flowSlice_fderiv_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (z : Phase) :
    fderiv ℝ (fun w : Phase => Φ s s w) z = ContinuousLinearMap.id ℝ Phase := by
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hfun : (fun w : Phase => Φ s s w) = fun w : Phase => w := by
    funext w
    exact hΦ.identity s hsP w
  rw [hfun]
  simp

lemma m3_clamped_rieszField_comp_continuousOn
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {H : ℝ} (hH : H ≤ 1) (z : Phase) :
    ContinuousOn (fun r : ℝ =>
      rieszField α f (s + r) (position (independentPath flow.Φ s r z)))
      (Set.Icc (0 : ℝ) H) := by
  have hind : Continuous (fun r : ℝ => independentPath flow.Φ s r z) :=
    m3_clamped_independentPath_continuous (f := f) hf hclamped s z
  have hmap : ContinuousOn (fun r : ℝ =>
      (s + r, position (independentPath flow.Φ s r z))) (Set.Icc (0 : ℝ) H) :=
    ((continuous_const.add continuous_id).prodMk
      (continuous_fst.comp hind)).continuousOn
  have hfield := RieszChaos.ProofsB.cut_path_field_continuous (α := α) hf flow
  refine hfield.comp hmap ?_
  intro r hr
  refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
  · linarith [hs.1, hr.1]
  · linarith [hs.2, hr.2, hH]

lemma m3_clamped_vlasovField_independentPath_continuousOn
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {H : ℝ} (hH : H ≤ 1) (z : Phase) :
    ContinuousOn (fun r : ℝ => vlasovField α f (s + r) (independentPath flow.Φ s r z))
      (Set.Icc (0 : ℝ) H) := by
  have hind : Continuous (fun r : ℝ => independentPath flow.Φ s r z) :=
    m3_clamped_independentPath_continuous (f := f) hf hclamped s z
  have hvel : ContinuousOn (fun r : ℝ =>
      velocity (independentPath flow.Φ s r z)) (Set.Icc (0 : ℝ) H) :=
    (continuous_snd.comp hind).continuousOn
  have hfield := m3_clamped_rieszField_comp_continuousOn
    hf flow hclamped hs hH z
  have hpair : ContinuousOn (fun r : ℝ =>
      (velocity (independentPath flow.Φ s r z),
        rieszField α f (s + r) (position (independentPath flow.Φ s r z))))
      (Set.Icc (0 : ℝ) H) := hvel.prodMk hfield
  simpa [vlasovField, velocity, position] using hpair

lemma m3_clamped_base_phaseNewton_continuous
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hT : 0 < T)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (Z : Config N) (k : Fin N)
    {H : ℝ} (hH : H ≤ 1) :
    ContinuousOn (fun r : ℝ => phaseNewtonGenerator α N Z
      (fun Z' : Config N => independentPath Φ s r (Z' k)))
      (Set.Icc (0 : ℝ) H) := by
  have hslice : ContinuousOn (fun r : ℝ =>
      fderiv ℝ (fun w : Phase => Φ (s + r) s w) (Z k)) (Set.Icc (0 : ℝ) H) :=
    (m3_flowSlice_fderiv_continuousOn (f := f) hΦ hT hs (Z k)).mono
      (Set.Icc_subset_Icc_right hH)
  let v : Phase := (velocity (Z k), newtonAccel α N Z k)
  have hlin : Continuous (fun L : Phase →L[ℝ] Phase => L v) :=
    (ContinuousLinearMap.apply ℝ Phase v).continuous
  have hcont : ContinuousOn (fun r : ℝ =>
      fderiv ℝ (fun w : Phase => Φ (s + r) s w) (Z k) v)
      (Set.Icc (0 : ℝ) H) := hlin.comp_continuousOn hslice
  refine hcont.congr ?_
  intro r _hr
  exact (phaseNewtonGenerator_single α Z (fun w : Phase => Φ (s + r) s w) k)

lemma m3_clamped_base_sigma_deriv_eq
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hT : 0 < T)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {N : ℕ} (hrow : IsSignScaleRow row) (hN : 2 ≤ N)
    (Z : Config N) (k : Fin N) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) (signH row N)) :
    derivWithin (fun σ : ℝ => independentPath Φ σ r (Z k))
        (profileTimeInterval T) s =
      vlasovField α f (s + r) (independentPath Φ s r (Z k)) -
        fderiv ℝ (fun w : Phase => Φ (s + r) s w) (Z k)
          (vlasovField α f s (Z k)) := by
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
    (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1)) s hsP
  have hHle1 : signH row N ≤ 1 :=
    signH_le_one'' row hrow (by omega)
  have hHlt1 : signH row N < 1 := signH_lt_one_of_two_le row hrow hN
  by_cases hsr : s + r = 0
  · have hs0 : s = 0 := by linarith [hs.1, hr.1]
    have hr0 : r = 0 := by linarith [hr.1, hs.1]
    subst hs0
    subst hr0
    have hconst : HasDerivWithinAt (fun σ : ℝ => independentPath Φ σ 0 (Z k)) 0
        (profileTimeInterval T) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (profileTimeInterval T) (Z k)).congr ?_ ?_
      · intro σ hσ
        simp [independentPath, hΦ.identity σ hσ (Z k)]
      · simp [independentPath, hΦ.identity 0 ⟨le_rfl, by linarith⟩ (Z k)]
    rw [hconst.derivWithin huniq]
    have hfd := m3_flowSlice_fderiv_zero hΦ hs (Z k)
    have h0mem : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
    have hid0 : independentPath Φ 0 0 (Z k) = Z k := by
      simp [independentPath, hΦ.identity 0 h0mem (Z k)]
    simp only [zero_add]
    rw [hfd, hid0]
    simp
  · have hpos : 0 < s + r := by
      rcases lt_or_eq_of_le (add_nonneg hs.1 hr.1) with h | h
      · exact h
      · exact absurd h.symm hsr
    have hlt : s + r < T + 1 := by linarith [hs.2, hr.2, hHlt1]
    have hd := independentPath_base_hasDerivWithinAt (f := f) hΦ hs hpos hlt (Z k)
    rw [hd.derivWithin huniq]

lemma m3_clamped_base_sigma_deriv_continuousOn
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 2 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (Z : Config N) (k : Fin N) :
    ContinuousOn (fun r : ℝ =>
      derivWithin (fun σ : ℝ => independentPath flow.Φ σ r (Z k))
        (profileTimeInterval T) s)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  have hHle1 : signH row N ≤ 1 :=
    signH_le_one'' row hrow (by omega)
  have hfirst := m3_clamped_vlasovField_independentPath_continuousOn
    hf flow hclamped hs hHle1 (Z k)
  have hslice : ContinuousOn (fun r : ℝ =>
      fderiv ℝ (fun w : Phase => flow.Φ (s + r) s w) (Z k))
      (Set.Icc (0 : ℝ) (signH row N)) :=
    (m3_flowSlice_fderiv_continuousOn (f := f) flow.characteristic hf.hT hs (Z k)).mono
      (Set.Icc_subset_Icc_right hHle1)
  let v := vlasovField α f s (Z k)
  have hlin : Continuous (fun L : Phase →L[ℝ] Phase => L v) :=
    (ContinuousLinearMap.apply ℝ Phase v).continuous
  have hsecond : ContinuousOn (fun r : ℝ =>
      fderiv ℝ (fun w : Phase => flow.Φ (s + r) s w) (Z k) (vlasovField α f s (Z k)))
      (Set.Icc (0 : ℝ) (signH row N)) := hlin.comp_continuousOn hslice
  have hcont := hfirst.sub hsecond
  refine hcont.congr ?_
  intro r hr
  exact (m3_clamped_base_sigma_deriv_eq (f := f) (row := row) (Φ := flow.Φ)
    flow.characteristic hf.hT hs hrow hN Z k hr)

lemma m3_clamped_base_offset_deriv_continuousOn
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 2 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (Z : Config N) (k : Fin N) :
    ContinuousOn (fun r : ℝ =>
      deriv (fun q : ℝ => independentPath flow.Φ s q (Z k)) r)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  have hHle1 : signH row N ≤ 1 :=
    signH_le_one'' row hrow (by omega)
  have hfield := m3_clamped_vlasovField_independentPath_continuousOn
    hf flow hclamped hs hHle1 (Z k)
  refine hfield.congr ?_
  intro r hr
  have hder := m3_clamped_independentPath_hasDerivAt (f := f) hclamped s (Z k) r
  change deriv (fun q : ℝ => independentPath flow.Φ s q (Z k)) r =
    vlasovField α f (s + r) (independentPath flow.Φ s r (Z k))
  rw [hder.deriv]
  have hmem : s + r ∈ profileTimeInterval T := by
    refine ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr.2, hHle1]⟩
  have hclamp : flowClamp T (s + r) = s + r := flowClamp_eq_of_mem hmem
  simp only [CoulombCutoff.vlasovField, vlasovField, flowClampedRieszField, hclamp,
    velocity, position]

/-- **Endpoint repair for the base background variation.**  Under `SgcPath`
plus the clamped-flow hypothesis, the `t = 0` background variation is
continuous in the offset on `[0, signH row N]`, including the corner
`(s,u) = (0,0)` that fails for a bare `IndependentVlasovFlow`. -/
theorem m3_clamped_base_backgroundVariation_continuousOn
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 2 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (n : ℕ) (i j k : Fin N) (Z : Config N) :
    ContinuousOn (fun r : ℝ =>
      backgroundVariationTs α T χ row flow.Φ n s N i j 0 k r Z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  have hHle1 : signH row N ≤ 1 :=
    signH_le_one'' row hrow (by omega)
  have hgen := m3_clamped_base_phaseNewton_continuous (f := f)
    flow.characteristic hf.hT hs (N := N) (Z := Z) (k := k) (H := signH row N) hHle1
  have hsigma := m3_clamped_base_sigma_deriv_continuousOn (f := f) (row := row)
    hf flow hclamped hrow hN hs Z k
  have hoff := m3_clamped_base_offset_deriv_continuousOn (f := f) (row := row)
    hf flow hclamped hrow hN hs Z k
  have hcont := (hgen.add hsigma).sub hoff
  refine hcont.congr ?_
  intro r _hr
  rfl

/-- The same endpoint repair on the tested side at `t = 0`; the base tested
iterate is `independentPath` at the tested mark. -/
theorem m3_clamped_base_testedVariation_continuousOn
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 2 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (n : ℕ) (i j start : Fin N) (Z : Config N) :
    ContinuousOn (fun r : ℝ =>
      testedVariationTs α T χ row flow.Φ n s N i j start 0 r Z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  have h := m3_clamped_base_backgroundVariation_continuousOn (f := f) (χ := χ)
    (row := row) hf flow hclamped hrow hN hs n i j start Z
  refine h.congr ?_
  intro r _hr
  simp only [testedVariationTs, backgroundVariationTs, testedPath_zero_eq,
    backgroundPath_zero_eq]

end RieszChaos.ProofsB.S11Migrate.M7

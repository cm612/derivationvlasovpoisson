module

public import RieszChaos.ProofsB.SoftReverse.SdkWk1
public import RieszChaos.ProofsB.ECM1WeakChainBase

/-! # Joint continuity of `sdyW` and the weak kernel `WKernel` (prefix `sdk_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform RieszChaos.ProofsB.M6

/-- `sdyE 3 d` is at most `1/d³`. -/
lemma sdk_E3_le {d : ℝ} (hd : 0 < d) (x : Pos) : sdyE 3 d x ≤ 1 / d ^ 3 := by
  unfold sdyE
  have hm : d ≤ max ‖x‖ d := le_max_right _ _
  have hp : 0 < max ‖x‖ d := lt_of_lt_of_le hd hm
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp.le, Real.rpow_natCast, one_div]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hd.le hm 3)

/-- Joint continuity of `(s, z, z') ↦ sdyW` on `[0,T] × Phase × Phase`. -/
lemma sdk_W_jointCont {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) :
    ContinuousOn (fun P : ℝ × (Phase × Phase) => sdyW χ d g Φ P.1 P.2.1 P.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
  have hcont1 : ContinuousOn (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1))
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hmap1 : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, P.2.1))
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase)))
      (softTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have hcont2 : ContinuousOn (fun P : ℝ × (Phase × Phase) => (P.1, P.2.2))
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
  have hmap2 : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, P.2.2))
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase)))
      (softTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have hΦ1 : ContinuousOn (fun P : ℝ × (Phase × Phase) => Φ P.1 0 P.2.1)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    ContinuousOn.comp (g := fun p : ℝ × Phase => Φ p.1 0 p.2)
      hD.frame.contDiffOn.continuousOn hcont1 hmap1
  have hΦ2 : ContinuousOn (fun P : ℝ × (Phase × Phase) => Φ P.1 0 P.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    ContinuousOn.comp (g := fun p : ℝ × Phase => Φ p.1 0 p.2)
      hD.frame.contDiffOn.continuousOn hcont2 hmap2
  have hA : ContinuousOn (fun P : ℝ × (Phase × Phase) => (P.1, Φ P.1 0 P.2.1))
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    continuousOn_fst.prodMk hΦ1
  have hAmap : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, Φ P.1 0 P.2.1))
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase)))
      (softTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have hψ : ContinuousOn (fun P : ℝ × (Phase × Phase) => velocityScore g P.1 (Φ P.1 0 P.2.1))
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    ContinuousOn.comp (g := fun p : ℝ × Phase => velocityScore g p.1 p.2)
      (sdk_score_continuousOn hD) hA hAmap
  have hdiff : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
      position (Φ P.1 0 P.2.1) - position (Φ P.1 0 P.2.2))
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    (continuous_fst.comp_continuousOn hΦ1).sub (continuous_fst.comp_continuousOn hΦ2)
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hKc := pr_regKernel_continuous hα hD.cutoff hD.d_pos
  have hK : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
      regularisedKernel 2 χ d (position (Φ P.1 0 P.2.1) - position (Φ P.1 0 P.2.2)))
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    hKc.comp_continuousOn hdiff
  have hEmap : MapsTo (fun P : ℝ × (Phase × Phase) => (P.1, position (Φ P.1 0 P.2.1)))
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase)))
      (softTimeInterval T ×ˢ (univ : Set Pos)) :=
    fun P hP => ⟨hP.1, mem_univ _⟩
  have hE : ContinuousOn (fun P : ℝ × (Phase × Phase) =>
      regularisedRieszField 2 χ d g P.1 (position (Φ P.1 0 P.2.1)))
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))) :=
    ContinuousOn.comp (g := fun p : ℝ × Pos => regularisedRieszField 2 χ d g p.1 p.2)
      (sdk_field_continuousOn hD)
      (continuous_fst.continuousOn.prodMk (continuous_fst.comp_continuousOn hΦ1)) hEmap
  have hfun : (fun P : ℝ × (Phase × Phase) => sdyW χ d g Φ P.1 P.2.1 P.2.2) =
      fun P => ⟪velocityScore g P.1 (Φ P.1 0 P.2.1),
        regularisedKernel 2 χ d (position (Φ P.1 0 P.2.1) - position (Φ P.1 0 P.2.2)) -
          regularisedRieszField 2 χ d g P.1 (position (Φ P.1 0 P.2.1))⟫_ℝ := rfl
  rw [hfun]
  exact hψ.inner (hK.sub hE)

set_option maxHeartbeats 400000 in
/-- The weak kernel property of the derivative-controlled kernel `sdyW` along the time map `kpProj`. -/
theorem sdk_WKernel {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) :
    WKernel (vlasovMeasure g 0) (fun r z z' => sdyW χ d g Φ (kpProj 0 T r) z z') := by
  have hmem : ∀ r, kpProj 0 T r ∈ softTimeInterval T := fun r =>
    ⟨(kpProj_mem hD.T_pos.le r).1, (kpProj_mem hD.T_pos.le r).2⟩
  have hd := hD.d_pos
  obtain ⟨C1, hC1, hW⟩ := sdk_W_bound C
  obtain ⟨C2, hC2, hDW⟩ := sdk_W_diff C
  obtain ⟨-, -, hcen⟩ := sdk_centred C
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hc : Continuous (fun p : ℝ × (Phase × Phase) => (kpProj 0 T p.1, p.2)) :=
      ((kpProj_continuous 0 T).comp continuous_fst).prodMk continuous_snd
    have hmemall : ∀ p : ℝ × (Phase × Phase), (kpProj 0 T p.1, p.2) ∈
        softTimeInterval T ×ˢ (univ : Set (Phase × Phase)) :=
      fun p => Set.mk_mem_prod (hmem p.1) (mem_univ _)
    have hcont := (sdk_W_jointCont hD).comp_continuous hc hmemall
    exact hcont
  · refine ⟨C1 / d ^ 2, by positivity, fun r z w => ?_⟩
    exact (hW d T χ g Φ hD (kpProj 0 T r) (hmem r) z w).2
  · intro r
    exact (hDW d T χ g Φ hD (kpProj 0 T r) (hmem r)).1
  · refine ⟨C2 * (1 / d ^ 3 + 1), by
      have : 0 ≤ 1 / d ^ 3 := by positivity
      positivity, fun r p => ?_⟩
    have h := (hDW d T χ g Φ hD (kpProj 0 T r) (hmem r)).2 p.1 p.2
    have he := sdk_E3_le hd (sdyX Φ (kpProj 0 T r) p.1 p.2)
    calc ‖fderiv ℝ (fun q : Phase × Phase => sdyW χ d g Φ (kpProj 0 T r) q.1 q.2) p‖
        ≤ C2 * (sdyE 3 d (sdyX Φ (kpProj 0 T r) p.1 p.2) + 1) := h
      _ ≤ C2 * (1 / d ^ 3 + 1) := mul_le_mul_of_nonneg_left (by linarith) hC2
  · intro r
    exact hcen d T χ g Φ hD (kpProj 0 T r) (hmem r)

end RieszChaos.ProofsB

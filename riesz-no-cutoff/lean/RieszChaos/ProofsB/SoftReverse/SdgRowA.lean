module

public import RieszChaos.ProofsB.SoftReverse.SdgBeta
public import RieszChaos.ProofsB.SoftReverse.SdgSup
public import RieszChaos.ProofsB.SoftReverse.SdtRowMain
public import RieszChaos.ProofsB.SoftReverse.SdtTime2

/-! # Inputs for the row bound (item (1)): L¹ constants and the time-integrated kernel

* `sdg_Lbound`: the row and column `L¹` norms of `W_u` are bounded by a constant depending only on `C`.
* `sdg_beta_kappa`: `∫_{z'} (∫_s^t sdyB)² ≤ c (t-s)(1+ℓ)` and `≤ c (t-s)²/d` with `c` depending only on `C`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace RieszChaos.ProofsB

/-- Continuity in the second mark of a slice of a function continuous on a set. -/
lemma sdg_slice_w {F : ℝ × Phase × Phase → ℝ} {S : Set (ℝ × Phase × Phase)} (hF : ContinuousOn F S)
    (u : ℝ) (z' : Phase) (hm : ∀ w : Phase, ((u, w, z') : ℝ × Phase × Phase) ∈ S) :
    Continuous (fun w : Phase => F (u, w, z')) :=
  hF.comp_continuous (continuous_const.prodMk (continuous_id.prodMk continuous_const)) hm

/-- Continuity in the last mark of a slice of a function continuous on a set. -/
lemma sdg_slice_z {F : ℝ × Phase × Phase → ℝ} {S : Set (ℝ × Phase × Phase)} (hF : ContinuousOn F S)
    (u : ℝ) (w : Phase) (hm : ∀ z' : Phase, ((u, w, z') : ℝ × Phase × Phase) ∈ S) :
    Continuous (fun z' : Phase => F (u, w, z')) :=
  hF.comp_continuous (continuous_const.prodMk (continuous_const.prodMk continuous_id)) hm

/-- Abstract `L¹` bound: `∫|W| ≤ CW (∫E + 1)` when `|W| ≤ CW (E+1)`. -/
lemma sdg_L1_aux {μ : Measure Phase} [IsProbabilityMeasure μ] {W E : Phase → ℝ} {CW Cr B : ℝ}
    (hCW0 : 0 ≤ CW) (hWc : Continuous (fun w => |W w|)) (hEc : Continuous E)
    (hE0 : ∀ w, 0 ≤ E w) (hEB : ∀ w, E w ≤ B) (hWle : ∀ w, |W w| ≤ CW * (E w + 1))
    (hEi : ∫ w, E w ∂μ ≤ Cr) : ∫ w, |W w| ∂μ ≤ CW * (Cr + 1) := by
  have hEi' : Integrable E μ :=
    sdg_integrable_of_bdd hEc (B := B) (fun w => by rw [abs_of_nonneg (hE0 w)]; exact hEB w)
  have hRi : Integrable (fun w => CW * (E w + 1)) μ := (hEi'.add (integrable_const 1)).const_mul CW
  have hWi : Integrable (fun w => |W w|) μ :=
    hRi.mono' hWc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_abs]; exact hWle w)
  have h1 := integral_mono hWi hRi hWle
  have h2 : ∫ w, CW * (E w + 1) ∂μ = CW * (∫ w, E w ∂μ + 1) := by
    rw [integral_const_mul, integral_add hEi' (integrable_const _), integral_const]
    simp
  have h3 : CW * (∫ w, E w ∂μ + 1) ≤ CW * (Cr + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hCW0
  linarith

set_option maxHeartbeats 800000 in
/-- The row and column `L¹` norms of `W_u` are bounded by a constant depending only on `C`. -/
theorem sdg_Lbound (C : ℝ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ u ∈ softTimeInterval T,
      (∀ z' : Phase, ∫ w, |sdyW χ d g Φ u w z'| ∂(vlasovMeasure g 0) ≤ L) ∧
      (∀ w : Phase, ∫ z', |sdyW χ d g Φ u w z'| ∂(vlasovMeasure g 0) ≤ L) := by
  obtain ⟨CW, hCW0, hCW⟩ := sdk_W_bound C
  obtain ⟨Cr1, hCr1, hr1⟩ := sdt_row_left 2 (by norm_num) (by norm_num) C
  obtain ⟨Cr2, hCr2, hr2⟩ := sdt_row 2 (by norm_num) (by norm_num) C
  refine ⟨CW * (max Cr1 Cr2 + 1), mul_nonneg hCW0 (by have := le_max_left Cr1 Cr2; linarith),
    fun d T χ g Φ hD u hu => ?_⟩
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  have hd : 0 < d := hD.d_pos
  have hEc := sdt_sdyE_joint_continuousOn hD.frame 2 hd
  have hWS : ContinuousOn (fun P : ℝ × Phase × Phase => sdyW χ d g Φ P.1 P.2.1 P.2.2)
      (softTimeInterval T ×ˢ (Set.univ : Set (Phase × Phase))) := sdk_W_jointCont hD
  constructor
  · intro z'
    have hm : ∀ w : Phase, ((u, w, z') : ℝ × Phase × Phase) ∈ softTimeInterval T ×ˢ (Set.univ : Set (Phase × Phase)) :=
      fun w => Set.mk_mem_prod hu (Set.mem_univ _)
    have hmE : ∀ w : Phase, ((u, w, z') : ℝ × Phase × Phase) ∈
        softTimeInterval T ×ˢ ((Set.univ : Set Phase) ×ˢ (Set.univ : Set Phase)) :=
      fun w => Set.mk_mem_prod hu (Set.mk_mem_prod (Set.mem_univ _) (Set.mem_univ _))
    refine sdg_L1_aux (μ := vlasovMeasure g 0) (W := fun w => sdyW χ d g Φ u w z')
      (E := fun w => sdyE 2 d (sdyX Φ u w z')) (CW := CW) (Cr := max Cr1 Cr2) (B := 1 / d ^ 2) hCW0
      ((sdg_slice_w hWS u z' hm).abs) (sdg_slice_w hEc u z' hmE)
      (fun w => sdk_E_nonneg hd _) (fun w => sdk_E_le hd _)
      (fun w => (hCW d T χ g Φ hD u hu w z').1) ?_
    exact le_trans (hr1 d T χ g Φ hD u hu z') (le_max_left _ _)
  · intro w
    have hmE : ∀ z' : Phase, ((u, w, z') : ℝ × Phase × Phase) ∈
        softTimeInterval T ×ˢ ((Set.univ : Set Phase) ×ˢ (Set.univ : Set Phase)) :=
      fun z' => Set.mk_mem_prod hu (Set.mk_mem_prod (Set.mem_univ _) (Set.mem_univ _))
    have hmW : ∀ z' : Phase, ((u, w, z') : ℝ × Phase × Phase) ∈ softTimeInterval T ×ˢ (Set.univ : Set (Phase × Phase)) :=
      fun z' => Set.mk_mem_prod hu (Set.mem_univ _)
    refine sdg_L1_aux (μ := vlasovMeasure g 0) (W := fun z' => sdyW χ d g Φ u w z')
      (E := fun z' => sdyE 2 d (sdyX Φ u w z')) (CW := CW) (Cr := max Cr1 Cr2) (B := 1 / d ^ 2) hCW0
      ((sdg_slice_z hWS u w hmW).abs) (sdg_slice_z hEc u w hmE)
      (fun z' => sdk_E_nonneg hd _) (fun z' => sdk_E_le hd _)
      (fun z' => (hCW d T χ g Φ hD u hu w z').1) ?_
    exact le_trans (hr2 d T χ g Φ hD u hu w) (le_max_right _ _)

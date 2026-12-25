module

public import ChaosF.Final.Proofs.WpoF

/-! # Job WPO, step W3c (E5): parameter lemma.

For `g : ℝ × Phase → Y` of class `C^1` on `W ×ˢ univ` (`W` open), a continuous compactly supported
`G : Phase → X` and a continuous bilinear `B : Y → X → Z`, the map `q ↦ ∫ B (g (q.1, q.2 - y)) (G y) dy` is
`C^1` on `W ×ˢ univ`, with derivative `∫ (B.flip (G y)) ∘ fderiv g (q.1, q.2 - y)`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

theorem wpo_flip_norm_le {Y X Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (B : Y →L[ℝ] X →L[ℝ] Z) (c : X) :
    ‖B.flip c‖ ≤ ‖B‖ * ‖c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ContinuousLinearMap.flip_apply]
  calc ‖B v c‖ ≤ ‖B‖ * ‖v‖ * ‖c‖ := ContinuousLinearMap.le_opNorm₂ B v c
    _ = (‖B‖ * ‖c‖) * ‖v‖ := by ring

/-- Local domination of the parameter integrand: bounds on a compact neighbourhood of `p0`. -/
theorem wpo_param_bounds {Y X Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {W : Set ℝ} (hW : IsOpen W) {g : ℝ × Phase → Y} (hg : ContDiffOn ℝ 1 g (W ×ˢ univ))
    (B : Y →L[ℝ] X →L[ℝ] Z) {G : Phase → X} (hGc : HasCompactSupport G)
    (p0 : ℝ × Phase) (hp0 : p0.1 ∈ W) :
    ∃ r > 0, ∃ C : ℝ, ball p0 r ⊆ W ×ˢ univ ∧ ∀ x ∈ ball p0 r, ∀ y : Phase,
      ‖B (g (x.1, x.2 - y)) (G y)‖ ≤ C * ‖G y‖ ∧
      ‖(B.flip (G y)).comp (fderiv ℝ g (x.1, x.2 - y))‖ ≤ C * ‖G y‖ := by
  obtain ⟨ε, hε, hWε⟩ := Metric.isOpen_iff.mp hW p0.1 hp0
  set r := ε / 2 with hr_def
  have hr : 0 < r := by positivity
  have hrε : r < ε := by linarith
  obtain ⟨R, hR⟩ := hGc.isCompact.isBounded.subset_closedBall (0 : Phase)
  have hR' : tsupport G ⊆ closedBall (0 : Phase) |R| :=
    hR.trans (closedBall_subset_closedBall (le_abs_self R))
  set S : Set (ℝ × Phase) := closedBall p0.1 r ×ˢ closedBall p0.2 (r + |R|) with hS_def
  have hSc : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hSU : S ⊆ W ×ˢ univ := by
    intro q hq
    exact ⟨hWε (closedBall_subset_ball hrε hq.1), mem_univ _⟩
  have hball : ball p0 r ⊆ W ×ˢ univ := fun x hx => by
    have h1 : dist x.1 p0.1 ≤ dist x p0 := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    have h2 : dist x.2 p0.2 ≤ dist x p0 := by
      rw [Prod.dist_eq]; exact le_max_right _ _
    apply hSU
    refine ⟨mem_closedBall.mpr ?_, mem_closedBall.mpr ?_⟩
    · linarith [mem_ball.mp hx]
    · have := mem_ball.mp hx
      linarith [abs_nonneg R]
  obtain ⟨C1, hC1⟩ := hSc.exists_bound_of_continuousOn (hg.continuousOn.mono hSU)
  obtain ⟨C2, hC2⟩ := hSc.exists_bound_of_continuousOn
    ((hg.continuousOn_fderiv_of_isOpen (hW.prod isOpen_univ) le_rfl).mono hSU)
  refine ⟨r, hr, ‖B‖ * (|C1| + |C2|), hball, fun x hx y => ?_⟩
  by_cases hy : G y = 0
  · simp [hy]
  · have hyR : y ∈ closedBall (0 : Phase) |R| := hR' (subset_tsupport G (Function.mem_support.mpr hy))
    have hyR' : ‖y‖ ≤ |R| := by simpa using hyR
    have hxS : (x.1, x.2 - y) ∈ S := by
      refine ⟨mem_closedBall.mpr ?_, mem_closedBall.mpr ?_⟩
      · have := mem_ball.mp hx
        have h1 : dist x.1 p0.1 ≤ dist x p0 := by
          rw [Prod.dist_eq]; exact le_max_left _ _
        simp only [dist_eq_norm] at this h1 ⊢
        linarith [mem_ball.mp hx, h1]
      · have hxd : dist x.2 p0.2 < r := lt_of_le_of_lt (by
          rw [Prod.dist_eq]; exact le_max_right _ _) (mem_ball.mp hx)
        rw [dist_eq_norm] at hxd ⊢
        have e : x.2 - y - p0.2 = (x.2 - p0.2) - y := by abel
        rw [e]
        calc ‖(x.2 - p0.2) - y‖ ≤ ‖x.2 - p0.2‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ r + |R| := by linarith
    have hg1 : ‖g (x.1, x.2 - y)‖ ≤ |C1| := (hC1 _ hxS).trans (le_abs_self C1)
    have hD1 : ‖(fderiv ℝ g (x.1, x.2 - y))‖ ≤ |C2| := (hC2 _ hxS).trans (le_abs_self C2)
    have hGn := norm_nonneg (G y)
    have hBn := norm_nonneg B
    have hsplit : ‖B‖ * (|C1| + |C2|) * ‖G y‖ = ‖B‖ * ‖G y‖ * |C2| + ‖B‖ * ‖G y‖ * |C1| := by ring
    have hpos : 0 ≤ ‖B‖ * ‖G y‖ * |C1| := by positivity
    constructor
    · have h2 : ‖B‖ * ‖g (x.1, x.2 - y)‖ * ‖G y‖ ≤ ‖B‖ * (|C1|) * ‖G y‖ := by
        apply mul_le_mul_of_nonneg_right _ hGn
        exact mul_le_mul_of_nonneg_left hg1 hBn
      have h3 : ‖B‖ * |C1| * ‖G y‖ ≤ ‖B‖ * (|C1| + |C2|) * ‖G y‖ := by
        apply mul_le_mul_of_nonneg_right _ hGn
        apply mul_le_mul_of_nonneg_left _ hBn
        linarith [abs_nonneg C2]
      exact (ContinuousLinearMap.le_opNorm₂ B _ _).trans (h2.trans h3)
    · have h4 : ‖B.flip (G y)‖ ≤ ‖B‖ * ‖G y‖ := wpo_flip_norm_le B (G y)
      have h5 : ‖(B.flip (G y)).comp (fderiv ℝ g (x.1, x.2 - y))‖ ≤ ‖B.flip (G y)‖ * |C2| :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left hD1 (norm_nonneg _))
      have h6 : ‖B.flip (G y)‖ * |C2| ≤ ‖B‖ * ‖G y‖ * |C2| :=
        mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
      linarith

theorem wpo_param_cont_y {Y X Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {W : Set ℝ} (hW : IsOpen W) {g : ℝ × Phase → Y} (hg : ContDiffOn ℝ 1 g (W ×ˢ univ))
    (B : Y →L[ℝ] X →L[ℝ] Z) {G : Phase → X} (hG : Continuous G) (x : ℝ × Phase) (hx : x.1 ∈ W) :
    Continuous (fun y : Phase => (B.flip (G y)).comp (fderiv ℝ g (x.1, x.2 - y))) := by
  have hfd_on := hg.continuousOn_fderiv_of_isOpen (hW.prod isOpen_univ) le_rfl
  have h1 : Continuous (fun y : Phase => fderiv ℝ g (x.1, x.2 - y)) :=
    hfd_on.comp_continuous (f := fun y : Phase => (x.1, x.2 - y))
      (continuous_const.prodMk (continuous_const.sub continuous_id)) (fun y => mk_mem_prod hx (mem_univ _))
  exact (B.flip.continuous.comp hG).clm_comp h1

theorem wpo_param_hasFDerivAt {Y X Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {W : Set ℝ} (hW : IsOpen W) {g : ℝ × Phase → Y} (hg : ContDiffOn ℝ 1 g (W ×ˢ univ))
    (B : Y →L[ℝ] X →L[ℝ] Z) {G : Phase → X} (hG : Continuous G) (hGc : HasCompactSupport G)
    (p0 : ℝ × Phase) (hp0 : p0.1 ∈ W) :
    ∃ r > 0, ∀ x ∈ ball p0 r, HasFDerivAt (fun q : ℝ × Phase => ∫ y : Phase, B (g (q.1, q.2 - y)) (G y))
      (∫ y : Phase, (B.flip (G y)).comp (fderiv ℝ g (x.1, x.2 - y))) x := by
  obtain ⟨r, hr, C, hball, hbd⟩ := wpo_param_bounds hW hg B hGc p0 hp0
  have hbdint : Integrable (fun y : Phase => C * ‖G y‖) :=
    Continuous.integrable_of_hasCompactSupport (hG.norm.const_mul C)
      (hGc.norm.comp_left (g := fun t : ℝ => C * t) (by simp))
  refine ⟨r, hr, fun x hx => ?_⟩
  have hxU : x.1 ∈ W := (hball hx).1
  have hcont_y : ∀ q ∈ ball p0 r, Continuous (fun y : Phase => g (q.1, q.2 - y)) := fun q hq =>
    hg.continuousOn.comp_continuous (f := fun y : Phase => (q.1, q.2 - y))
      (continuous_const.prodMk (continuous_const.sub continuous_id))
      (fun y => mk_mem_prod (hball hq).1 (mem_univ _))
  have hmeas : ∀ q ∈ ball p0 r, AEStronglyMeasurable (fun y : Phase => B (g (q.1, q.2 - y)) (G y)) volume :=
    fun q hq => (B.continuous₂.comp ((hcont_y q hq).prodMk hG)).aestronglyMeasurable
  have hdiff : ∀ y : Phase, ∀ q ∈ ball p0 r, HasFDerivAt (fun q : ℝ × Phase => B (g (q.1, q.2 - y)) (G y))
      ((B.flip (G y)).comp (fderiv ℝ g (q.1, q.2 - y))) q := by
    intro y q hq
    have hmem : (q.1, q.2 - y) ∈ W ×ˢ univ := mk_mem_prod (hball hq).1 (mem_univ _)
    have hgd : DifferentiableAt ℝ g (q.1, q.2 - y) :=
      ((hg.differentiableOn (by norm_num)).differentiableAt ((hW.prod isOpen_univ).mem_nhds hmem))
    have haff : HasFDerivAt (fun p : ℝ × Phase => (p.1, p.2 - y)) (ContinuousLinearMap.id ℝ (ℝ × Phase)) q := by
      have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).sub_const y)
      convert h using 1
      ext <;> simp
    have hg2 : HasFDerivAt (fun p : ℝ × Phase => g (p.1, p.2 - y)) ((fderiv ℝ g (q.1, q.2 - y)).comp
        (ContinuousLinearMap.id ℝ (ℝ × Phase))) q :=
      hgd.hasFDerivAt.comp q haff
    have hL := (B.flip (G y)).hasFDerivAt.comp q hg2
    exact hL
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball p0 r) (bound := fun y : Phase => C * ‖G y‖)
    (F := fun q y => B (g (q.1, q.2 - y)) (G y))
    (F' := fun q y => (B.flip (G y)).comp (fderiv ℝ g (q.1, q.2 - y)))
    (isOpen_ball.mem_nhds hx)
  · exact Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun q hq => hmeas q hq
  · exact Integrable.mono' hbdint (hmeas x hx) (ae_of_all _ fun y => (hbd x hx y).1)
  · exact (wpo_param_cont_y hW hg B hG x hxU).aestronglyMeasurable
  · exact ae_of_all _ fun y q hq => (hbd q hq y).2
  · exact hbdint
  · exact ae_of_all _ fun y q hq => hdiff y q hq

theorem wpo_param_contAt {Y X Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {W : Set ℝ} (hW : IsOpen W) {g : ℝ × Phase → Y} (hg : ContDiffOn ℝ 1 g (W ×ˢ univ))
    (B : Y →L[ℝ] X →L[ℝ] Z) {G : Phase → X} (hG : Continuous G) (hGc : HasCompactSupport G)
    (p0 : ℝ × Phase) (hp0 : p0.1 ∈ W) :
    ContinuousAt (fun x : ℝ × Phase => ∫ y : Phase, (B.flip (G y)).comp (fderiv ℝ g (x.1, x.2 - y))) p0 := by
  obtain ⟨r, hr, C, hball, hbd⟩ := wpo_param_bounds hW hg B hGc p0 hp0
  have hbdint : Integrable (fun y : Phase => C * ‖G y‖) :=
    Continuous.integrable_of_hasCompactSupport (hG.norm.const_mul C)
      (hGc.norm.comp_left (g := fun t : ℝ => C * t) (by simp))
  have hnhds : ball p0 r ∈ 𝓝 p0 := isOpen_ball.mem_nhds (mem_ball_self hr)
  apply continuousAt_of_dominated (bound := fun y : Phase => C * ‖G y‖)
  · exact Filter.eventually_of_mem hnhds fun x hx =>
      (wpo_param_cont_y hW hg B hG x (hball hx).1).aestronglyMeasurable
  · exact Filter.eventually_of_mem hnhds fun x hx => ae_of_all _ fun y => (hbd x hx y).2
  · exact hbdint
  · refine ae_of_all _ fun y => ?_
    have hfd_on := hg.continuousOn_fderiv_of_isOpen (hW.prod isOpen_univ) le_rfl
    have hmem : (p0.1, p0.2 - y) ∈ W ×ˢ univ := mk_mem_prod hp0 (mem_univ _)
    have h1 : ContinuousAt (fderiv ℝ g) (p0.1, p0.2 - y) :=
      hfd_on.continuousAt ((hW.prod isOpen_univ).mem_nhds hmem)
    have hf : ContinuousAt (fun x : ℝ × Phase => (x.1, x.2 - y)) p0 :=
      (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousAt
    have h2 : ContinuousAt (fun x : ℝ × Phase => fderiv ℝ g (x.1, x.2 - y)) p0 :=
      ContinuousAt.comp (f := fun x : ℝ × Phase => (x.1, x.2 - y)) h1 hf
    exact ContinuousAt.clm_comp continuousAt_const h2

theorem wpo_param_contDiffOn {Y X Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {W : Set ℝ} (hW : IsOpen W) {g : ℝ × Phase → Y} (hg : ContDiffOn ℝ 1 g (W ×ˢ univ))
    (B : Y →L[ℝ] X →L[ℝ] Z) {G : Phase → X} (hG : Continuous G) (hGc : HasCompactSupport G) :
    ContDiffOn ℝ 1 (fun q : ℝ × Phase => ∫ y : Phase, B (g (q.1, q.2 - y)) (G y)) (W ×ˢ univ) := by
  have hU : IsOpen (W ×ˢ (univ : Set Phase)) := hW.prod isOpen_univ
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU).2 ⟨?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨r, hr, hd⟩ := wpo_param_hasFDerivAt hW hg B hG hGc q hq.1
    exact (hd q (mem_ball_self hr)).differentiableAt.differentiableWithinAt
  · intro h
    simp at h
  · rw [contDiffOn_zero]
    intro q hq
    obtain ⟨r, hr, hd⟩ := wpo_param_hasFDerivAt hW hg B hG hGc q hq.1
    have hc := wpo_param_contAt hW hg B hG hGc q hq.1
    have heq : (fun x : ℝ × Phase => ∫ y : Phase, (B.flip (G y)).comp (fderiv ℝ g (x.1, x.2 - y)))
        =ᶠ[𝓝 q] fderiv ℝ (fun q : ℝ × Phase => ∫ y : Phase, B (g (q.1, q.2 - y)) (G y)) := by
      refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) fun x hx => ?_
      exact ((hd x hx).fderiv).symm
    exact (hc.congr heq).continuousWithinAt

end ChaosF.Proofs

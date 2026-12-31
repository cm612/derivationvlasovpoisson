module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs
public import RieszChaos.ProofsB.ZeroSub.Zsp5OpA
public import RieszChaos.ProofsB.ZeroSub.Zsp2RegA
public import RieszChaos.ProofsB.ZeroSub.Zsp4Force
public import RieszChaos.ProofsB.ZeroSub.Zsp4Score
public import RieszChaos.Proofs.BeKernel
public import RieszChaos.Proofs.KernelAdjoint

/-! # zsp_5 (a): the operator bound `‖(T^R - T)‖ ≤ C R^{3-α}` under the law at level `N` -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- The difference of the regularised and the true linearised kernel under the law at level `N`. -/
noncomputable def zsp5Q (α : ℝ) (χ : ℝ → ℝ) (R : ℝ) (f : ℝ → Phase → ℝ) (s : ℝ) (a b : Phase) : ℝ :=
  regularisedLinearisedKernel α χ R f s a b - linearisedKernel α f s a b

set_option maxHeartbeats 800000 in
/-- **Pointwise bound and operator bound of `T^R - T`**, uniformly in the level and the time. -/
theorem zsp5_op (hα1 : 1 < α) (hα2 : α ≤ maxSubcriticalAlpha)
    (H : ZsbFamily α T f F (rieszField α f)) (hχ : SmoothCutoff χ) :
    ∃ B E : ℝ, 0 ≤ B ∧ 0 ≤ E ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ profileTimeInterval T,
      ∀ R : ℝ, 0 < R → R ≤ 1 →
      Measurable (Function.uncurry (zsp5Q α χ R (F N) s)) ∧
      (∀ a b : Phase, ‖zsp5Q α χ R (F N) s a b‖ₑ ≤ ENNReal.ofReal ‖velocityScore (F N) s a‖ *
        (bkBall α (2 * R) (position a - position b) + ENNReal.ofReal E)) ∧
      (∀ (y : Phase) (a : Phase → ℝ≥0∞), Measurable a →
        ∫⁻ w, (bkBall α (2 * R) (position w - position y) + 1) * a w ^ 2
          ∂(vlasovMeasure (F N) s) ≠ ⊤ →
        ∫⁻ w, ‖zsp5Q α χ R (F N) s w y‖ₑ * a w ∂(vlasovMeasure (F N) s) ≠ ⊤) ∧
      ∀ a : Phase → ℝ≥0∞, Measurable a →
        ∫⁻ y, (∫⁻ w, ‖zsp5Q α χ R (F N) s w y‖ₑ * a w ∂(vlasovMeasure (F N) s)) ^ 2
            ∂(vlasovMeasure (F N) s) ≤
          ENNReal.ofReal ((B * R ^ (3 - α)) ^ 2) * ∫⁻ w, a w ^ 2 ∂(vlasovMeasure (F N) s) := by
  have hα : IsRieszExponent α :=
    ⟨hα1, lt_of_le_of_lt hα2 (by unfold maxSubcriticalAlpha; norm_num)⟩
  have hα3 : (0 : ℝ) < 3 - α := by have := hα.2; linarith
  obtain ⟨Cρ, CΨ, hCρ, hCΨ, hmom⟩ := zsp5_moments H
  set c0 : ℝ≥0∞ := ∫⁻ x in Metric.ball (0 : Pos) 2, ENNReal.ofReal (‖x‖ ^ (-α)) with hc0
  have hc0T : c0 < ⊤ := bk_ball_integral_lt_top hα
  set IA : ℝ≥0∞ := ∫⁻ y : Pos, ENNReal.ofReal (bkA y) with hIA
  have hIAT : IA < ⊤ := bkA_integral_lt_top
  -- the constants: `cr = 2 Cρ I`, `cc = CΨ (1 + Cρ IA) I`
  set M : ℝ≥0∞ := (CΨ * (1 + Cρ * IA)) * (2 * Cρ) * c0 ^ 2 with hM
  have hMT : M ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hCΨ.ne ?_)
      (ENNReal.mul_ne_top (by norm_num) hCρ.ne)) (ENNReal.pow_ne_top hc0T.ne)
    exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top hCρ.ne hIAT.ne⟩
  -- the field bound
  set ed : ℝ := (2 : ℝ) ^ (3 - α) with hed
  have hed0 : 0 ≤ ed := Real.rpow_nonneg (by norm_num) _
  set EE : ℝ≥0∞ := Cρ * (ENNReal.ofReal ed * c0) with hEE
  have hEET : EE ≠ ⊤ := ENNReal.mul_ne_top hCρ.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc0T.ne)
  refine ⟨Real.sqrt M.toReal * ed, EE.toReal, mul_nonneg (Real.sqrt_nonneg _) hed0,
    ENNReal.toReal_nonneg, fun N hN s hs R hR hR1 => ?_⟩
  obtain ⟨hρ, hΨ⟩ := hmom N hN s hs
  have htr := H.trans N hN
  have hZ := H.prob N s hs
  have hFm : Measurable (F N s) := H.meas N s hs
  have hψm : Measurable (velocityScore (F N) s) := H.score_meas N hN s hs
  haveI hprob : IsProbabilityMeasure (vlasovMeasure (F N) s) := by
    refine ⟨?_⟩
    unfold vlasovMeasure
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hZ.2.1 (Eventually.of_forall hZ.1), hZ.2.2,
      ENNReal.ofReal_one]
  obtain ⟨A8, hA80, hA8⟩ := H.decay 8
  have hERm : Measurable fun x : Pos => regularisedRieszField α χ R (F N) s x := by
    have h := (zsp2r_regField hα htr hA80 (fun t ht z => hA8 N hN t ht z) hχ hR).1
    exact (h.comp_continuous (f := fun x : Pos => (s, x))
      (continuous_const.prodMk continuous_id) (fun x => ⟨hs, mem_univ _⟩)).measurable
  have hEm : Measurable fun x : Pos => rieszField α (F N) s x := H.field_meas N hN s hs
  have hδ : (0 : ℝ) < 2 * R := by linarith
  set I : ℝ≥0∞ := ENNReal.ofReal ((2 * R) ^ (3 - α)) * c0 with hI
  have hball : ∫⁻ u, bkBall α (2 * R) u ≤ I := zsp5_ball hα hδ
  have hIE : Cρ * I ≤ EE := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal ?_) zero_le) zero_le
    exact Real.rpow_le_rpow hδ.le (by linarith) hα3.le
  have hfield : ∀ x : Pos, ‖regularisedRieszField α χ R (F N) s x - rieszField α (F N) s x‖ₑ ≤
      Cρ * I := fun x => zsp5_field (f := F N) hα hχ hFm hZ.1 hCρ hρ hR hball x
  have hKm := pr_rieszKernel_measurable α
  have hKRm := pr_regKernel_measurable (α := α) hχ hR
  have hQe : ∀ a b : Phase, zsp5Q α χ R (F N) s a b =
      inner ℝ (velocityScore (F N) s a)
        ((regularisedKernel α χ R (position a - position b) -
            rieszKernel α (position a - position b)) -
          (regularisedRieszField α χ R (F N) s (position a) -
            rieszField α (F N) s (position a))) := by
    intro a b
    unfold zsp5Q regularisedLinearisedKernel linearisedKernel regularisedForceKernel
      linearisedForceKernel
    rw [← inner_sub_right]
    congr 1
    abel
  have hpos : Measurable (fun p : Phase × Phase => position p.1 - position p.2) :=
    (measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)
  have hpos1 : Measurable (fun p : Phase × Phase => position p.1) :=
    measurable_fst.comp measurable_fst
  have hQm : Measurable (Function.uncurry (zsp5Q α χ R (F N) s)) := by
    have e : Function.uncurry (zsp5Q α χ R (F N) s) = fun p : Phase × Phase =>
        inner ℝ (velocityScore (F N) s p.1)
          ((regularisedKernel α χ R (position p.1 - position p.2) -
              rieszKernel α (position p.1 - position p.2)) -
            (regularisedRieszField α χ R (F N) s (position p.1) -
              rieszField α (F N) s (position p.1))) := funext fun p => hQe p.1 p.2
    rw [e]
    exact Measurable.inner (hψm.comp measurable_fst)
      (((hKRm.comp hpos).sub (hKm.comp hpos)).sub ((hERm.comp hpos1).sub (hEm.comp hpos1)))
  have hQb : ∀ a b : Phase, ‖zsp5Q α χ R (F N) s a b‖ₑ ≤
      ENNReal.ofReal ‖velocityScore (F N) s a‖ *
        (bkBall α (2 * R) (position a - position b) + Cρ * I) := by
    intro a b
    rw [hQe, Real.enorm_eq_ofReal_abs]
    refine (ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm _ _)).trans ?_
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm (_ - _)]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    exact (enorm_sub_le).trans (add_le_add (zsp5_cut hα hχ hR _) (hfield _))
  refine and_assoc.1 ⟨⟨hQm, fun a b => (hQb a b).trans ?_⟩, ?_⟩
  · rw [ENNReal.ofReal_toReal hEET]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hIE) zero_le
  -- the Schur bound
  set μ := vlasovMeasure (F N) s with hμ
  obtain ⟨κ, hκ⟩ : ∃ κ : Phase → Phase → ℝ≥0∞, κ = fun w y =>
    bkBall α (2 * R) (position w - position y) + Cρ * I := ⟨_, rfl⟩
  have hκm : Measurable (Function.uncurry κ) := by
    rw [hκ]
    exact ((bkBall_measurable α (2 * R)).comp hpos).add measurable_const
  have hrow : ∀ w : Phase, ∫⁻ y, κ w y ∂μ ≤ 2 * Cρ * I := fun w => by
    rw [hκ]
    exact zsp5_row (f := F N) hFm hZ.1 hZ.2.1 hZ.2.2 hCρ hρ hball w
  have hcol : ∀ y : Phase, ∫⁻ w, ENNReal.ofReal ‖velocityScore (F N) s w‖ ^ 2 * κ w y ∂μ ≤
      CΨ * (1 + Cρ * IA) * I := fun y => by
    rw [hκ]
    exact zsp5_col (f := F N) hFm hZ.1 hψm hCρ hCΨ
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc0T.ne) hΨ hball y
  have hIfin : I ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc0T.ne
  have hccT : CΨ * (1 + Cρ * IA) * I ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hCΨ.ne (ENNReal.add_ne_top.2
      ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top hCρ.ne hIAT.ne⟩)) hIfin
  have hS : ∀ a : Phase → ℝ≥0∞, Measurable a →
      ∫⁻ y, (∫⁻ w, ENNReal.ofReal ‖velocityScore (F N) s w‖ * κ w y * a w ∂μ) ^ 2 ∂μ ≤
        CΨ * (1 + Cρ * IA) * I * (2 * Cρ * I * ∫⁻ w, a w ^ 2 ∂μ) := fun a ha =>
    zsp5_schur (μ := μ) (ψ := fun w => ‖velocityScore (F N) s w‖) hψm.norm
    (fun _ => norm_nonneg _) hκm ha hccT hrow hcol
  refine ⟨fun y a ha hfin => ?_, fun a ha => ?_⟩
  · have hκy : Measurable fun w => κ w y := hκm.comp (measurable_id.prodMk measurable_const)
    have h1 := zsp5_cs (μ := μ) (ψ := fun w => ‖velocityScore (F N) s w‖) hψm.norm hκy ha
    have h2 : ∫⁻ w, κ w y * a w ^ 2 ∂μ ≠ ⊤ := by
      have hle : ∀ w, κ w y * a w ^ 2 ≤ (1 + Cρ * I) *
          ((bkBall α (2 * R) (position w - position y) + 1) * a w ^ 2) := by
        intro w
        rw [← mul_assoc, hκ]
        refine mul_le_mul_left ?_ _
        change bkBall α (2 * R) (position w - position y) + Cρ * I ≤ _
        rw [add_mul, one_mul, mul_add, mul_one]
        exact add_le_add le_self_add le_add_self
      refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
      have hc : 1 + Cρ * I ≠ ⊤ := ENNReal.add_ne_top.2
        ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top hCρ.ne
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc0T.ne)⟩
      rw [lintegral_const_mul' _ _ hc]
      exact ENNReal.mul_ne_top hc hfin
    have h3 : ∫⁻ w, ENNReal.ofReal ‖velocityScore (F N) s w‖ * κ w y * a w ∂μ ≠ ⊤ := by
      intro htop
      have := h1.trans (mul_le_mul' (hcol y) le_rfl)
      rw [htop] at this
      exact absurd (top_le_iff.1 (by simpa using this)) (ENNReal.mul_ne_top hccT h2)
    exact ne_top_of_le_ne_top h3 (lintegral_mono fun w =>
      mul_le_mul_left ((hQb w y).trans_eq (by rw [hκ])) _)
  have hle : ∀ y : Phase, ∫⁻ w, ‖zsp5Q α χ R (F N) s w y‖ₑ * a w ∂μ ≤
      ∫⁻ w, ENNReal.ofReal ‖velocityScore (F N) s w‖ * κ w y * a w ∂μ := fun y =>
    lintegral_mono fun w => mul_le_mul_of_nonneg_right ((hQb w y).trans_eq (by rw [hκ])) zero_le
  refine (lintegral_mono fun y => pow_le_pow_left₀ zero_le (hle y) 2).trans ((hS a ha).trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_of_eq ?_) zero_le
  have h2R : (2 * R) ^ (3 - α) = ed * R ^ (3 - α) := Real.mul_rpow (by norm_num) hR.le
  have hsq : (Real.sqrt M.toReal * ed * R ^ (3 - α)) ^ 2 =
      M.toReal * ((2 * R) ^ (3 - α)) ^ 2 := by
    rw [h2R, mul_assoc, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [hsq, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hMT,
    ENNReal.ofReal_pow (Real.rpow_nonneg hδ.le _), hM, hI]
  ring

end RieszChaos.ProofsB

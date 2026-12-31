module

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBounds02

/-! # Constants independent of the particle count and prediction radius
Adapted from the corresponding S5 force derivative estimates. -/
@[expose] public section
namespace RieszChaos.ProofsB
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff InnerProductSpace

lemma sge_iteratedFDeriv_scaledKernel_fst_le {α : ℝ} (_hα : 0 < α)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b → ∀ (X V : Pos), X ≠ 0 →
      ‖iteratedFDeriv ℝ k (fun q : Phase => rieszKernel α (b • q.1)) (X, V)‖ ≤
        C * b ^ k * ‖b • X‖ ^ (-α - (k : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := rieszKernel_iteratedFDeriv_le α k
  refine ⟨C, hC0, ?_⟩
  intro b hb X V hX
  have hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun Y : Pos => rieszKernel α (b • Y)) UPos := by
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (rieszKernel α) UPos :=
      contDiffOn_rieszKernel_UPos α
    have hlin : ContDiffOn ℝ (⊤ : ℕ∞) (fun Y : Pos => b • Y) UPos :=
      (contDiff_id.const_smul b).contDiffOn
    have hmaps : MapsTo (fun Y : Pos => b • Y) UPos UPos := by
      intro Y hY
      exact smul_ne_zero hb.ne' hY
    exact hcomp.comp hlin hmaps
  have h1 : ‖iteratedFDeriv ℝ k (fun q : Phase => (fun Y : Pos => rieszKernel α (b • Y)) q.1)
      (X, V)‖ ≤ ‖iteratedFDeriv ℝ k (fun Y : Pos => rieszKernel α (b • Y)) X‖ :=
    norm_iteratedFDeriv_comp_fst_le hg_smooth X hX V k
  have h2 := norm_iteratedFDeriv_comp_smul_le (g := rieszKernel α)
    (contDiffOn_rieszKernel_UPos α) hb X hX k
  have hbX : b • X ≠ 0 := smul_ne_zero hb.ne' hX
  have h3 := hC (b • X) hbX
  have hfun : (fun q : Phase => rieszKernel α (b • q.1)) =
      fun q : Phase => (fun Y : Pos => rieszKernel α (b • Y)) q.1 := rfl
  rw [hfun]
  calc ‖iteratedFDeriv ℝ k (fun q : Phase => (fun Y : Pos => rieszKernel α (b • Y)) q.1)
        (X, V)‖
      ≤ ‖iteratedFDeriv ℝ k (fun Y : Pos => rieszKernel α (b • Y)) X‖ := h1
    _ ≤ ‖iteratedFDeriv ℝ k (rieszKernel α) (b • X)‖ * b ^ k := h2
    _ ≤ (C * ‖b • X‖ ^ (-α - (k : ℝ))) * b ^ k :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = C * b ^ k * ‖b • X‖ ^ (-α - (k : ℝ)) := by ring

lemma sge_norm_iteratedFDeriv_scaledPredictionQ_outer
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ {lval : ℝ}, 0 < lval → ∀ (p : Phase),
      let b := signBPrime row N
      let h := signH row N
      let Y := b • p.1
      let W := (b / h) • p.2
      let B := predictionRadius row N lval W
      2 * B < ‖Y‖ →
      ‖iteratedFDeriv ℝ k
          (fun q : Phase => scaledPredictionQ α χ row N lval b h q) p‖ ≤
        C * h * b ^ (k - 1) * ‖Y‖ ^ (-α - (k : ℝ)) := by
  obtain ⟨Ck, hCk0, hCk⟩ := sge_iteratedFDeriv_scaledKernel_fst_le hα.pos k
  refine ⟨Ck, hCk0, ?_⟩
  intro N hN lval hl p
  set b : ℝ := signBPrime row N with hbdef
  set h : ℝ := signH row N with hhdef
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hbne : b ≠ 0 := hbpos.ne'
  dsimp only
  intro hOuter
  set Y : Pos := b • p.1 with hYdef
  set W : Pos := (b / h) • p.2 with hWdef
  set B : ℝ := predictionRadius row N lval W with hBdef
  have hB0 : 0 < B := predictionRadius_pos row hN hl W
  have hYne : Y ≠ 0 := by
    intro hY0
    have : ‖Y‖ = 0 := by rw [hY0, norm_zero]
    linarith
  have hp1 : p.1 ≠ 0 := by
    intro hp0
    apply hYne
    simp [hYdef, hp0]
  let Uset : Set Phase :=
    {q : Phase | 2 * predictionRadius row N lval ((b / h) • q.2) < ‖b • q.1‖}
  have hUopen : IsOpen Uset := by
    have hlin1 : Continuous (fun q : Phase => b • q.1) :=
      ((b • ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos).continuous)
    have hcont1 : Continuous (fun q : Phase => ‖b • q.1‖) :=
      continuous_norm.comp hlin1
    have hlin2 : Continuous (fun q : Phase => (b / h) • q.2) :=
      (((b / h) • ContinuousLinearMap.snd ℝ Pos Pos : Phase →L[ℝ] Pos).continuous)
    have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
    have hcont2 : Continuous (fun q : Phase =>
        predictionRadius row N lval ((b / h) • q.2)) :=
      (contDiff_predictionRadius row N lval hθpos).continuous.comp hlin2
    exact isOpen_lt (continuous_const.mul hcont2) hcont1
  have hpU : p ∈ Uset := by
    simpa [Uset, hYdef, hWdef, hBdef] using hOuter
  have hEqKernel : (fun q : Phase => scaledPredictionQ α χ row N lval b h q)
      =ᶠ[𝓝 p] fun q : Phase => (h / b) • rieszKernel α (b • q.1) := by
    exact Filter.eventually_of_mem (hUopen.mem_nhds hpU)
      (fun q hq => scaledPredictionQ_eq_kernel_of_two_mul_lt hχ row hN hl q hq)
  have hEqDeriv := eventuallyEq_iteratedFDeriv_eq_of_nhds (k := k) hEqKernel
  rw [hEqDeriv]
  have hKinf : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : Phase => rieszKernel α (b • q.1)) p :=
    (contDiffAt_rieszKernel α hYne).comp p
      ((b • ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos).contDiff.contDiffAt)
  have hKcd : ContDiffAt ℝ (k : WithTop ℕ∞)
      (fun q : Phase => rieszKernel α (b • q.1)) p :=
    hKinf.of_le (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hsmul := iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (f := fun q : Phase =>
    rieszKernel α (b • q.1)) (x := p) (i := k) (a := h / b) hKcd
  rw [hsmul, norm_smul]
  have hratio_abs : ‖h / b‖ = h / b :=
    Real.norm_of_nonneg (div_nonneg hhpos.le hbpos.le)
  rw [hratio_abs]
  have hKbound := hCk b hbpos p.1 p.2 hp1
  have hKbound' : ‖iteratedFDeriv ℝ k (fun q : Phase => rieszKernel α (b • q.1)) p‖ ≤
      Ck * b ^ k * ‖Y‖ ^ (-α - (k : ℝ)) := by
    simpa [Y, hYdef] using hKbound
  calc (h / b) * ‖iteratedFDeriv ℝ k (fun q : Phase => rieszKernel α (b • q.1)) p‖
      ≤ (h / b) * (Ck * b ^ k * ‖Y‖ ^ (-α - (k : ℝ))) := by
        exact mul_le_mul_of_nonneg_left hKbound' (div_nonneg hhpos.le hbpos.le)
    _ = Ck * h * b ^ (k - 1) * ‖Y‖ ^ (-α - (k : ℝ)) := by
        have hbpow : b ^ k = b * b ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          rw [pow_succ']
        field_simp [hbne]
        rw [hbpow]
        ring

#print axioms sge_iteratedFDeriv_scaledKernel_fst_le
#print axioms sge_norm_iteratedFDeriv_scaledPredictionQ_outer

end RieszChaos.ProofsB

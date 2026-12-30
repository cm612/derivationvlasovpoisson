module

public import RieszChaos.ProofsB.VarSup.ProcessAuxRow
public import RieszChaos.ProofsB.VarSup.Physical
public import RieszChaos.ProofsB.VarSup.Uniform

/-! # Uniform row and column bounds in the Vlasov frame (TeX 580–648) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set RieszChaos.Proofs
open scoped ENNReal Topology

variable {α β T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

theorem varSup_frame_norm (hβ : IsRieszExponent β) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (x y : Phase) :
    varSupFrameKernel β T Φ s x y =
      ENNReal.ofReal (1 + ‖rieszKernel β ((Φ s 0 x).1 - (Φ s 0 y).1)‖) := by
  rw [varSupFrameKernel_eq hs,varSupSing,ENNReal.ofReal_add zero_le_one (norm_nonneg _),
    ENNReal.ofReal_one]
  by_cases he : (Φ s 0 x).1 - (Φ s 0 y).1 = 0
  · have h : -β ≠ 0 := by linarith [hβ.1]
    rw [he,rieszKernel_zero,norm_zero,Real.zero_rpow h]
  rw [norm_rieszKernel _ he]

theorem varSup_frame_schur (hf : BaseProfile α T f) (hΦ : IsVlasovFrame α T f Φ)
    (hβ : IsRieszExponent β) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ s ∈ profileTimeInterval T, ∀ x,
      (∫⁻ y, varSupFrameKernel β T Φ s y x ∂vlasovMeasure f 0) ≤ M := by
  obtain ⟨C,hC,hk⟩ := varSup_aux_row hf hβ
  refine ⟨ENNReal.ofReal (1+C),ENNReal.ofReal_lt_top,?_⟩
  intro s hs x
  let _ := hf.isProbabilityMeasure_vlasovMeasure hΦ hs
  let K (y : Phase) := ‖rieszKernel β (y.1 - (Φ s 0 x).1)‖
  let F (y : Phase) := 1 + K y
  have hm : Measurable F :=
    measurable_const.add ((pr_rieszKernel_measurable β).comp
      (measurable_fst.sub measurable_const)).norm
  obtain ⟨hi,hb⟩ := hk s hs (Φ s 0 x).1
  have hi' : Integrable F (vlasovMeasure f s) := (integrable_const _).add hi
  have hp := hΦ.pushes_measure s hs
  simp_rw [varSup_frame_norm hβ hs]
  change (∫⁻ y, ENNReal.ofReal (F (Φ s 0 y)) ∂vlasovMeasure f 0) ≤ _
  rw [← lintegral_map hm.ennreal_ofReal hp.measurable,hp.map_eq,
    ← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun _ =>
      add_nonneg zero_le_one (norm_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  unfold F K
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  exact add_le_add_right hb _

theorem varSup_frame_uniform (hf : BaseProfile α T f) (hΦ : IsVlasovFrame α T f Φ)
    (hβ : IsRieszExponent β) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ s ∈ profileTimeInterval T, ∀ (A : ℝ), 0 ≤ A →
      ∀ (K : Phase → Phase → ℝ), Measurable (Function.uncurry K) →
      (∀ x y, |K x y| ≤ A * (1 + ‖rieszKernel β ((Φ s 0 x).1 - (Φ s 0 y).1)‖)) →
      VarSupUniform (vlasovMeasure f 0) K (ENNReal.ofReal A * M) := by
  obtain ⟨M,hM,h⟩ := varSup_frame_schur hf hΦ hβ
  refine ⟨M,hM,?_⟩
  intro s hs A hA K hm hb
  have hh (x y : Phase) : ‖K x y‖ₑ ≤ ENNReal.ofReal A * varSupFrameKernel β T Φ s x y := by
    rw [Real.eNorm_eq_ofReal_abs,varSup_frame_norm hβ hs,← ENNReal.ofReal_mul hA]
    exact ENNReal.ofReal_le_ofReal (hb x y)
  refine ⟨hm,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM,?_,?_⟩
  · intro x
    refine (lintegral_mono (hh x)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have he (y : Phase) : varSupFrameKernel β T Φ s x y = varSupFrameKernel β T Φ s y x := by
      unfold varSupFrameKernel varSupSing
      rw [norm_sub_rev]
    simp_rw [he]
    exact mul_le_mul_right (h s hs x) _
  · intro y
    refine (lintegral_mono (fun x => hh x y)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (h s hs y) _

end RieszChaos.ProofsB

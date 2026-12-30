module

public import RieszChaos.ProofsB.IndDbMeas
public import RieszChaos.ProofsB.VarSup.ProcessAuxRow
public import RieszChaos.ProofsB.VarSup.Uniform

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory RieszChaos.Proofs
open scoped ENNReal InnerProductSpace

/-- The score contracted against the centered outer force has a common
Schur bound independent of the radius of the sharp cut. -/
theorem varSup_outer_schur {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T, ∀ b : ℝ, 0 < b →
      VarSupUniform (vlasovMeasure f s)
        (fun x y => inner ℝ (velocityScore f s x) (ind_kout α f b s x y))
        (ENNReal.ofReal M) := by
  obtain ⟨A, hA, hrow⟩ := varSup_aux_row hf hα
  obtain ⟨B, hB, hscore⟩ := pr_score_bound hf.toC2
  refine ⟨B * (A + A), by positivity, ?_⟩
  intro s hs b _
  let μ := vlasovMeasure f s
  let _ : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure hΦ hs
  let K (x y : Phase) := rieszKernel α (position x - position y)
  have hsym (x y : Phase) : ‖K x y‖ = ‖K y x‖ :=
    be_K_norm_comm α (position x) (position y)
  have hout (v : Pos) : ‖ind_Kout α b v‖ ≤ ‖rieszKernel α v‖ := by
    unfold ind_Kout ind_Kin
    split_ifs <;> simp
  have hmean (x : Phase) :
      ‖∫ w : Phase, ind_Kout α b (position x - position w) ∂μ‖ ≤ A := by
    obtain ⟨hi, hle⟩ := hrow s hs x.1
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all _ fun _ => norm_nonneg _) hi (ae_of_all _ fun w => ?_)).trans hle)
    exact (hout _).trans_eq (hsym x w)
  have hpt (x y : Phase) :
      ‖inner ℝ (velocityScore f s x) (ind_kout α f b s x y)‖ ≤ B * (‖K x y‖ + A) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul (hscore s hs x) ?_
      (norm_nonneg _) hB)
    exact (norm_sub_le _ _).trans (add_le_add (hout _) (hmean x))
  have hbound (x : Phase) :
      (∫⁻ y, ENNReal.ofReal (B * (‖K y x‖ + A)) ∂μ) ≤ ENNReal.ofReal (B * (A + A)) := by
    obtain ⟨hi, hle⟩ := hrow s hs x.1
    change Integrable (fun y : Phase => ‖K y x‖) μ at hi
    change (∫ y, ‖K y x‖ ∂μ) ≤ A at hle
    have hg : Integrable (fun y : Phase => B * (‖K y x‖ + A)) μ :=
      (hi.add (integrable_const A)).const_mul B
    rw [← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun y => by positivity),
      integral_const_mul, integral_add hi (integrable_const A), integral_const, probReal_univ,
      one_smul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add hle le_rfl) hB)
  refine ⟨?_, ENNReal.ofReal_lt_top, ?_, ?_⟩
  · exact ((pr_score_continuous hf.toC2 hs).measurable.comp measurable_fst).inner
      (inddb_ind_kout_meas α b)
  · intro x
    refine (lintegral_mono (fun y => ?_)).trans (hbound x)
    rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs, ← hsym x y]
    exact ENNReal.ofReal_le_ofReal (hpt x y)
  · intro y
    refine (lintegral_mono (fun x => ?_)).trans (hbound y)
    rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hpt x y)

end RieszChaos.ProofsB

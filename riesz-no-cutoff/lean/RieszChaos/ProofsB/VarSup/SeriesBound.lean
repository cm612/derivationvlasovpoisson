module

public import RieszChaos.ProofsB.VarSup.Remainder
public import RieszChaos.ProofsB.VarSup.CountRep
public import RieszChaos.ProofsB.VarSup.DegreeRep
public import RieszChaos.ProofsB.VarSup.OpNorm
public import RieszChaos.ProofsB.VarSup.KernelBound

/-! # Hilbert–Schmidt remainder of the propagator product -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Function Set
open scoped ENNReal InnerProduct

/-- The endpoint majorant bounds the remainder at all earlier times. -/
theorem varSup_series_bound {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : ℝ → Phase → Phase → ℝ≥0∞} {α T : ℝ} {R : ℝ≥0∞}
    (h : VarSupRows μ K α T R) {t : ℝ} (ht : t ∈ Icc 0 T)
    (A : ℝ → Phase → Phase → ℝ)
    (hm : Measurable (fun p : ℝ × Phase × Phase => A p.1 p.2.1 p.2.2))
    (D : ℝ≥0∞) (hD : D < ⊤)
    (hA : ∀ s ∈ Icc 0 T, ∀ x y, ENNReal.ofReal |A s x y| ≤ D * K s x y)
    (hfin : (∫⁻ p : Phase × Phase,
      varSupMajorant μ (varSupP K T) D p.1 p.2 ^ 2 ∂μ.prod μ) < ⊤)
    (B : ℕ → VarSupOp μ) (ha : Summable (fun n => ‖B n‖))
    (hu : ∀ i, ∃ R', VarSupUniform μ (varSupSignedDyson μ A i t) R')
    (hr : ∀ i, RepresentsIntegralOperator (varSupSignedDyson μ A i t) (B i)) :
    let U := 1 + ∑' i, B i
    let V := U† * U - 1 - (B 0 + (B 0)†)
    ∃ hv : IsHilbertSchmidt V, hsNormSq V hv ≤
      (∫⁻ p : Phase × Phase, varSupMajorant μ (varSupP K T) D p.1 p.2 ^ 2 ∂μ.prod μ).toReal := by
  let P := varSupP K T
  let C := fun i => varSupSignedDyson μ A i t
  have hp : Measurable (uncurry P) :=
    varSupKernel_integral_meas (volume.restrict (Icc 0 T)) K h.meas
  have hs (x z : Phase) : P x z = P z x := lintegral_congr fun s => h.symm s x z
  have hc (i : ℕ) : Measurable (uncurry (C i)) :=
    (varSupSignedDyson_meas μ A hm i).comp
      (show Measurable (fun p : Phase × Phase => (t,p)) from measurable_const.prodMk measurable_id)
  have hd (i : ℕ) (x z : Phase) : ‖C i x z‖ₑ ≤ D^(i+1)*varSupPower μ P i x z := by
    rw [Real.eNorm_eq_ofReal_abs]
    exact varSupSignedDyson_le h A D hD hA i ht x z
  have hle (x z : Phase) :
      (∑' n, ‖varSupTerm μ A t n x z‖ₑ) ≤ varSupMajorant μ P D x z :=
    tsum_le_tsum fun n => varSupDegree_le μ P hp hs D C hd n x z
  have hrep := varSup_count_rep (varSupOpDegree B) (varSupTerm μ A t)
    (varSupOpDegree_norm B ha) (varSup_degree_rep C B hu hr)
    (varSupDegree_meas μ C hc) (varSupMajorant μ P D)
    (varSupMajorant_meas μ P hp D) hfin hle
  rw [(varSupOpDegree_sum B ha.of_norm ha).tsum_eq] at hrep
  have hk := (varSup_sum_HS μ (varSupTerm μ A t) (varSupDegree_meas μ C hc)
    (varSupMajorant μ P D) (varSupMajorant_meas μ P hp D) hfin hle).2
  have hv := Proofs.isHilbertSchmidt_of_representsIntegralOperator_proof hk hrep
  refine ⟨hv,(varSup_kernel_bound hk hrep hv).trans ?_⟩
  unfold kernelHSNormSq
  refine le_trans (le_of_eq (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
    hk.integrable_sq.aestronglyMeasurable)) ?_
  apply ENNReal.toReal_mono hfin.ne
  apply lintegral_mono
  intro p
  dsimp only
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.eNorm_eq_ofReal_abs]
  exact pow_le_pow_left (eNorm_tsum_le_tsum_eNorm.trans (hle p.1 p.2)) 2

end RieszChaos.ProofsB

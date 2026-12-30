module

public import RieszChaos.ProofsB.VarSup.Remainder
public import RieszChaos.ProofsB.VarSup.CountRep
public import RieszChaos.ProofsB.VarSup.DegreeRep
public import RieszChaos.ProofsB.VarSup.OpNorm
public import RieszChaos.Proofs.KernelHS

/-! # Hilbert–Schmidt remainder of the propagator product -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Function Set
open scoped ENNReal InnerProduct

/-- A represented signed Dyson series transfers the square-integrability of its
remainder kernel to the corresponding operator. -/
theorem varSup_series_HS {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : ℝ → Phase → Phase → ℝ≥0∞} {α T : ℝ} {R : ℝ≥0∞}
    (h : VarSupRows μ K α T R) (hT : 0 ≤ T)
    (A : ℝ → Phase → Phase → ℝ)
    (hm : Measurable (fun p : ℝ × Phase × Phase => A p.1 p.2.1 p.2.2))
    (D : ℝ≥0∞) (hD : D < ⊤)
    (hA : ∀ s ∈ Icc 0 T, ∀ x y, ENNReal.ofReal |A s x y| ≤ D * K s x y)
    (hfin : (∫⁻ p : Phase × Phase,
      varSupMajorant μ (varSupP K T) D p.1 p.2 ^ 2 ∂μ.prod μ) < ⊤)
    (B : ℕ → VarSupOp μ) (ha : Summable (fun n => ‖B n‖))
    (hu : ∀ i, ∃ R', VarSupUniform μ (varSupSignedDyson μ A i T) R')
    (hr : ∀ i, RepresentsIntegralOperator (varSupSignedDyson μ A i T) (B i)) :
    let U := 1 + ∑' i, B i
    IsHilbertSchmidt (U† * U - 1 - (B 0 + (B 0)†)) := by
  let P := varSupP K T
  let C := fun i => varSupSignedDyson μ A i T
  have hp : Measurable (uncurry P) :=
    varSupKernel_integral_meas (volume.restrict (Icc 0 T)) K h.meas
  have hs (x z : Phase) : P x z = P z x := lintegral_congr fun s => h.symm s x z
  have hc (i : ℕ) : Measurable (uncurry (C i)) :=
    (varSupSignedDyson_meas μ A hm i).comp
      (show Measurable (fun p : Phase × Phase => (T,p)) from measurable_const.prodMk measurable_id)
  have hd (i : ℕ) (x z : Phase) : ‖C i x z‖ₑ ≤ D^(i+1)*varSupPower μ P i x z := by
    rw [Real.eNorm_eq_ofReal_abs]
    exact varSupSignedDyson_le h A D hD hA i ⟨hT,le_rfl⟩ x z
  have hle (x z : Phase) :
      (∑' n, ‖varSupTerm μ A T n x z‖ₑ) ≤ varSupMajorant μ P D x z :=
    tsum_le_tsum fun n => varSupDegree_le μ P hp hs D C hd n x z
  have hrep := varSup_count_rep (varSupOpDegree B) (varSupTerm μ A T)
    (varSupOpDegree_norm B ha) (varSup_degree_rep C B hu hr)
    (varSupDegree_meas μ C hc) (varSupMajorant μ P D)
    (varSupMajorant_meas μ P hp D) hfin hle
  rw [(varSupOpDegree_sum B ha.of_norm ha).tsum_eq] at hrep
  exact RieszChaos.Proofs.isHilbertSchmidt_of_representsIntegralOperator_proof
    (varSup_remainder h hT A hm D hD hA hfin).2 hrep

end RieszChaos.ProofsB

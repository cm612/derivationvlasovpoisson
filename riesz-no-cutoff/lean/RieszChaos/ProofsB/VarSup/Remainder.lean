module

public import RieszChaos.ProofsB.VarSup.Degree
public import RieszChaos.ProofsB.VarSup.SignedDyson
public import RieszChaos.ProofsB.VarSup.SumHS

/-! # Absolute convergence and square-integrability of the signed kernel expansion -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Function Set
open scoped ENNReal

variable {X : Type} [MeasurableSpace X]

noncomputable def varSupTerm (μ : Measure X) (A : ℝ → X → X → ℝ)
    (t : ℝ) (n : ℕ) (x z : X) :=
  varSupDegree μ (fun i => varSupSignedDyson μ A i t) n x z

theorem varSup_remainder {μ : Measure X} [IsProbabilityMeasure μ]
    {K : ℝ → X → X → ℝ≥0∞} {α T : ℝ} {R : ℝ≥0∞}
    (h : VarSupRows μ K α T R) (hT : 0 ≤ T)
    (A : ℝ → X → X → ℝ) (hm : Measurable (fun p : ℝ × X × X => A p.1 p.2.1 p.2.2))
    (D : ℝ≥0∞) (hD : D < ⊤)
    (hA : ∀ s ∈ Icc 0 T, ∀ x y, ENNReal.ofReal |A s x y| ≤ D * K s x y)
    (hfin : (∫⁻ p : X × X, varSupMajorant μ (varSupP K T) D p.1 p.2 ^ 2 ∂μ.prod μ) < ⊤) :
    (∀ᵐ p ∂μ.prod μ, Summable (fun n => varSupTerm μ A T n p.1 p.2)) ∧
      IsHilbertSchmidtKernel μ (fun x z => ∑' n, varSupTerm μ A T n x z) := by
  let P := varSupP K T
  let B := fun i => varSupSignedDyson μ A i T
  have hp : Measurable (uncurry P) :=
    varSupKernel_integral_meas (volume.restrict (Icc 0 T)) K h.meas
  have hs (x z : X) : P x z = P z x := lintegral_congr fun s => h.symm s x z
  have hb (i) : Measurable (uncurry (B i)) :=
    (varSupSignedDyson_meas μ A hm i).comp
      (show Measurable (fun p : X × X => (T,p)) from measurable_const.prodMk measurable_id)
  have hd (i x z) : ‖B i x z‖ₑ ≤ D^(i+1)*varSupPower μ P i x z := by
    rw [Real.eNorm_eq_ofReal_abs]
    exact varSupSignedDyson_le h A D hD hA i ⟨hT,le_rfl⟩ x z
  refine varSup_sum_HS μ (varSupTerm μ A T) (varSupDegree_meas μ B hb)
    (varSupMajorant μ P D) (varSupMajorant_meas μ P hp D) hfin ?_
  intro x z
  exact tsum_le_tsum fun n => varSupDegree_le μ P hp hs D B hd n x z

end RieszChaos.ProofsB

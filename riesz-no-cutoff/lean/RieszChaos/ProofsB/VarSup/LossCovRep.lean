module

public import RieszChaos.ProofsB.VarSup.Uniform
public import RieszChaos.ProofsB.VarSup.Compose
public import RieszChaos.ProofsB.VarSup.Integrate
public import RieszChaos.Proofs.SchurOperator

/-! # Kernel calculus for the full covariance -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory RieszChaos.Proofs
open scoped ENNReal InnerProduct

variable {μ : Measure Phase} [IsProbabilityMeasure μ]
  {K L : Phase → Phase → ℝ} {A B : VarSupOp μ} {R S : ℝ≥0∞}

/-- A Schur bound on each summand justifies addition under the integral. -/
theorem varSup_loss_rep_add (hk : VarSupUniform μ K R) (hl : VarSupUniform μ L S)
    (ha : RepresentsIntegralOperator K A) (hb : RepresentsIntegralOperator L B) :
    RepresentsIntegralOperator (fun x y => K x y + L x y) (A + B) := by
  obtain ⟨_,hr⟩ := hk.schur.row
  obtain ⟨_,hc⟩ := hk.schur.column
  obtain ⟨_,hr'⟩ := hl.schur.row
  obtain ⟨_,hc'⟩ := hl.schur.column
  intro g
  filter_upwards [ha g, hb g, pr_schur_integrable_ae hk.meas hr hc g,
    pr_schur_integrable_ae hl.meas hr' hc' g, Lp.coeFn_add (A g) (B g)] with x h₁ h₂ i₁ i₂ h
  rw [show (A+B) g = A g + B g from rfl, h, Pi.add_apply, h₁, h₂, ← integral_add i₁ i₂]
  simp only [add_mul]

private theorem varSup_loss_product (A : VarSupOp μ) :
    (1 + A) * (1 + A)† - 1 = A + A† + A * A† := by
  rw [map_add, ContinuousLinearMap.adjoint_one, add_mul, one_mul, mul_add, mul_one]
  abel

/-- Propagating the covariance gives the symmetrised linear term plus
the scalar product of the two rows of the deviation kernel. -/
theorem varSup_loss_covariance_rep (hk : VarSupUniform μ K R)
    (ha : RepresentsIntegralOperator K A) :
    let F := fun x z => K x z + K z x + ∫ y, K x y * K z y ∂μ
    VarSupUniform μ F (R + R + R*R) ∧
    RepresentsIntegralOperator F ((1 + A) * (1 + A)† - 1) := by
  intro F
  have hadj : RepresentsIntegralOperator (fun x z => K z x) (A†) :=
    representsIntegralOperator_adjoint_proof hk.schur ha
  rw [varSup_loss_product]
  exact ⟨(hk.add hk.flip).add (hk.comp hk.flip),
    varSup_loss_rep_add (hk.add hk.flip) (hk.comp hk.flip)
      (varSup_loss_rep_add hk hk.flip ha hadj)
      (varSup_rep_comp hk.schur hk.flip.schur ha hadj)⟩

end RieszChaos.ProofsB

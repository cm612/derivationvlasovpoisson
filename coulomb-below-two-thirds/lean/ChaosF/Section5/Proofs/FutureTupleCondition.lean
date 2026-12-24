module
public import ChaosF.Section5.Proofs.FutureMatrixKernel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Marginal

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Integrate one independent label of a nonnegative tuple expression.
The remaining expression may use arbitrary labels other than j. This
is the common tool for trees, repeated edges and the triangle. -/
theorem future_tuple_condition {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (j : Fin N) (F G : (Fin N→α)→ℝ)
    (hFm : Measurable F) (hGm : Measurable G)
    (hF : ∀ Z,0≤F Z) (hG : ∀ Z,0≤G Z)
    (hFi : Integrable F (Measure.pi fun _ : Fin N=>μ))
    (hGi : Integrable G (Measure.pi fun _ : Fin N=>μ))
    (hdep : ∀ Z z,G (Function.update Z j z)=G Z)
    (hrow : ∀ Z,(∫⁻ z,ENNReal.ofReal (F (Function.update Z j z)) ∂μ)≤ENNReal.ofReal (G Z)) :
    (∫ Z,F Z ∂Measure.pi (fun _ : Fin N=>μ))≤∫ Z,G Z ∂Measure.pi (fun _ : Fin N=>μ) := by
  let F' := fun Z=>ENNReal.ofReal (F Z)
  let G' := fun Z=>ENNReal.ofReal (G Z)
  have hh : (∫⋯∫⁻_{j}, F' ∂(fun _ : Fin N=>μ))≤
      ∫⋯∫⁻_{j}, G' ∂(fun _ : Fin N=>μ) := by
    rw [lmarginal_singleton,lmarginal_singleton]
    intro Z
    simp only [G',hdep,lintegral_const,measure_univ,mul_one]
    exact hrow Z
  have he := lintegral_le_of_lmarginal_le ({j} : Finset (Fin N)) hFm.ennreal_ofReal hGm.ennreal_ofReal hh
  rw [← ofReal_integral_eq_lintegral_ofReal hFi (ae_of_all _ hF),← ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ hG)] at he
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hG)).mp he

/-- One leaf (real, bounded kernels). The second argument is the
label integrated out. No symmetry of U is needed. -/
theorem future_tuple_leaf {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (i j : Fin N) (hij : i≠j)
    (U : α→α→ℝ) (M m : ℝ)
    (hM : 0≤M) (hm : 0≤m) (hUm : Measurable (Function.uncurry U))
    (hUb : ∀ x y,0≤U x y ∧ U x y≤M) (hmean : ∀ x,∫ y,U x y ∂μ≤m)
    (G : (Fin N→α)→ℝ) (B : ℝ) (hB : 0≤B)
    (hGm : Measurable G) (hGb : ∀ Z,0≤G Z ∧ G Z≤B)
    (hdep : ∀ Z z,G (Function.update Z j z)=G Z) :
    (∫ Z,U (Z i) (Z j)*G Z ∂Measure.pi (fun _ : Fin N=>μ))≤m*∫ Z,G Z ∂Measure.pi (fun _ : Fin N=>μ) := by
  let P := Measure.pi (fun _ : Fin N=>μ)
  let F := fun Z : Fin N→α=>U (Z i) (Z j)*G Z
  have hp : Measurable (fun Z : Fin N→α=>(Z i,Z j)) := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hu : Measurable (fun Z : Fin N→α=>U (Z i) (Z j)) := hUm.comp hp
  have hFm : Measurable F := hu.mul hGm
  have hFi : Integrable F P := visit_integrable_bounded P F hFm (M*B) (fun Z=>
    ⟨mul_nonneg (hUb _ _).1 (hGb Z).1,mul_le_mul (hUb _ _).2 (hGb Z).2 (hGb Z).1 hM⟩)
  have hGi : Integrable G P := visit_integrable_bounded P G hGm B hGb
  have hh := future_tuple_condition μ j F (fun Z=>m*G Z) hFm (hGm.const_mul _) (fun Z=>mul_nonneg (hUb _ _).1 (hGb Z).1)
    (fun Z=>mul_nonneg hm (hGb Z).1) hFi (hGi.const_mul _) (fun Z z=>by rw [hdep])
    (fun Z=>by
      have hEq (z : α) : F (Function.update Z j z)=U (Z i) z*G Z := by unfold F; rw [Function.update_self,Function.update_of_ne hij,hdep]
      simp_rw [hEq,ENNReal.ofReal_mul (hUb _ _).1]
      have hUm' : Measurable (U (Z i)) := hUm.comp (show Measurable (fun z : α=>(Z i,z)) by fun_prop)
      have hUi := visit_integrable_bounded μ _ hUm' M (hUb (Z i))
      rw [lintegral_mul_const _ hUm'.ennreal_ofReal,← ofReal_integral_eq_lintegral_ofReal hUi (ae_of_all _ fun y=>(hUb _ _).1),
        ENNReal.ofReal_mul hm]
      simpa only [mul_comm] using mul_le_mul_right (ENNReal.ofReal_le_ofReal (hmean (Z i))) (ENNReal.ofReal (G Z)))
  rw [integral_const_mul] at hh
  exact hh

end ChaosF.Proofs

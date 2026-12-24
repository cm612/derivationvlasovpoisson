module
public import ThermalChaos.Setting.Equilibrium.Gaussian
public import CoulombCutoff.Infra.Flow.Density

@[expose] public section
namespace ThermalChaos.StopSmoothProofs
open ThermalChaos MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

theorem maxwell_nonneg (β : ℝ) (hβ : 0 ≤ β) (v : Pos) : 0 ≤ maxwell β v := by
  unfold maxwell
  positivity

theorem maxwell_continuous (β : ℝ) : Continuous (maxwell β) := by
  unfold maxwell
  fun_prop

theorem gauss_single_mgf (β : ℝ) (hβ : 0 < β) (d : Pos) (θ : ℝ) :
    ∫⁻ v, ENNReal.ofReal (Real.exp (θ*inner ℝ d v))
      ∂(volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v))) =
      ENNReal.ofReal (Real.exp (θ^2*‖d‖^2/(2*β))) := by
  let b : Pos := (θ/β) • d
  let C := Real.exp (θ^2*‖d‖^2/(2*β))
  have hC : 0 ≤ C := Real.exp_nonneg _
  have hEq (v : Pos) : maxwell β v * Real.exp (θ*inner ℝ d v) = C * maxwell β (v-b) := by
    have hsq : ‖v-b‖^2 = ‖v‖^2+ (θ/β)^2*‖d‖^2 - 2*(θ/β)*inner ℝ d v := by
      rw [norm_sub_sq_real]
      simp only [b,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,real_inner_comm v d]
      ring
    unfold maxwell C
    rw [hsq]
    have he : -β*‖v‖^2/2+θ*inner ℝ d v =
        θ^2*‖d‖^2/(2*β) + -β*(‖v‖^2+(θ/β)^2*‖d‖^2-2*(θ/β)*inner ℝ d v)/2 := by
      field_simp
      ring
    rw [mul_assoc,← Real.exp_add,he,Real.exp_add]
    ring
  have hM : Measurable (fun v : Pos => ENNReal.ofReal (maxwell β v)) :=
    (maxwell_continuous β).measurable.ennreal_ofReal
  have hE : Measurable (fun v : Pos => ENNReal.ofReal (Real.exp (θ*inner ℝ d v))) := by fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ hM hE]
  have he : (fun v => ENNReal.ofReal (maxwell β v)*ENNReal.ofReal (Real.exp (θ*inner ℝ d v))) =
      fun v => ENNReal.ofReal C*ENNReal.ofReal (maxwell β (v-b)) := by
    funext v
    rw [← ENNReal.ofReal_mul (maxwell_nonneg _ hβ.le _),hEq,ENNReal.ofReal_mul hC]
  change (∫⁻ v : Pos, ENNReal.ofReal (maxwell β v)*ENNReal.ofReal (Real.exp (θ*inner ℝ d v))) = _
  have hM' : Measurable (fun v : Pos => ENNReal.ofReal (maxwell β (v-b))) := hM.comp (measurable_id.sub_const b)
  rw [he,lintegral_const_mul _ hM']
  have hmp : MeasurePreserving (fun v : Pos => v-b) volume volume :=
    by simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure Pos) (-b)
  have htrans : (∫⁻ v : Pos, ENNReal.ofReal (maxwell β (v-b))) = ∫⁻ v : Pos, ENNReal.ofReal (maxwell β v) := hmp.lintegral_comp' hM.aemeasurable
  rw [htrans]
  have hmass : (∫⁻ v : Pos, ENNReal.ofReal (maxwell β v)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (EquilibriumProofs.ea_maxwell β hβ).1
      (Filter.Eventually.of_forall (maxwell_nonneg β hβ.le)),(EquilibriumProofs.ea_maxwell β hβ).2,ENNReal.ofReal_one]
  rw [hmass,mul_one]

theorem gauss_mgf_vel (β : ℝ) (hβ : 0 < β) {N : ℕ} (d : Fin N → Pos) (θ : ℝ) :
    ∫⁻ V, ENNReal.ofReal (Real.exp (θ * ∑ i, inner ℝ (d i) (V i)))
      ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v))) =
      ENNReal.ofReal (Real.exp (θ^2 * (∑ i, ‖d i‖^2) / (2 * β))) := by
  have hF : (fun V : Fin N → Pos => ENNReal.ofReal (Real.exp (θ * ∑ i, inner ℝ (d i) (V i)))) =
      fun V => ∏ i, ENNReal.ofReal (Real.exp (θ * inner ℝ (d i) (V i))) := by
    funext V
    rw [Finset.mul_sum,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)]
  rw [hF]
  let ν : Measure Pos := volume.withDensity (fun v => ENNReal.ofReal (maxwell β v))
  change (∫⁻ V, ∏ i, ENNReal.ofReal (Real.exp (θ*inner ℝ (d i) (V i))) ∂Measure.pi (fun _ : Fin N => ν)) = _
  rw [CoulombCutoff.lintegral_fin_prod_pi (μ:=fun _ : Fin N=>ν) (fun i v=>ENNReal.ofReal (Real.exp (θ*inner ℝ (d i) v))) (fun i=>by fun_prop)]
  change (∏ i : Fin N, ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (θ*inner ℝ (d i) v)) ∂(volume.withDensity (fun v : Pos=>ENNReal.ofReal (maxwell β v)))) = _
  simp_rw [gauss_single_mgf β hβ]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),← Real.exp_sum]
  congr 2
  rw [Finset.mul_sum,Finset.sum_div]

end ThermalChaos.StopSmoothProofs

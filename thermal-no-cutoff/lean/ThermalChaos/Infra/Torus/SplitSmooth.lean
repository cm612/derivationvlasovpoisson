module
public import ThermalChaos.Infra.Torus.MollifierAssembly
public import ThermalChaos.Infra.Torus.BoundsAssembly

@[expose] public section
namespace ThermalChaos.GreenProofs
open ThermalChaos ThermalChaos.Torus MeasureTheory Set Filter
open scoped Topology ENNReal

theorem ge_invRadius_locallyIntegrable :
    LocallyIntegrable invRadius (volume : Measure Pos) := by
  intro x
  refine ⟨Metric.ball 0 (‖x‖+1),Metric.isOpen_ball.mem_nhds (by simp),?_⟩
  change IntegrableOn (fun y : Pos => ‖y‖⁻¹) _ _
  simpa only [Real.rpow_neg_one] using
    (CoulombCutoff.integrableOn_rpow_norm_ball (s:=1) (r:=‖x‖+1) (by norm_num) (by positivity))

theorem ge_torusGreen_locallyIntegrable :
    LocallyIntegrable torusGreen (volume : Measure Pos) := by
  intro x
  let C : Set Pos := {y | ∀ i, y i ∈ Ico (x i-1/2) (x i+1/2)}
  have hC : IsAddFundamentalDomain latticeSub C volume := by
    apply box_isAddFundamentalDomain _ (fun _ => measurableSet_Ico)
    intro i t
    apply exists_unique_shift_Ico
    ring
  have hI : IntegrableOn torusGreen C := (unitCell_fundamental.integrableOn_iff hC
    (fun k z => by change torusGreen ((k:Pos)+z) = torusGreen z; rw [add_comm]; exact gb_torusGreen_spec.periodic z k k.2)).mp gb_torusGreen_spec.integrable_cell
  refine ⟨C,Metric.mem_nhds_iff.mpr ⟨1/4,by norm_num,?_⟩,hI⟩
  intro y hy i
  have hn : ‖y-x‖ < 1/4 := by simpa [Metric.mem_ball,dist_eq_norm] using hy
  have hi : |y i-x i| ≤ ‖y-x‖ := by simpa [PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (y-x) i
  have h := abs_lt.mp (hi.trans_lt hn)
  constructor <;> linarith

theorem ge_green_locallyIntegrable (g : Geometry) :
    LocallyIntegrable (green g) (volume : Measure Pos) := by
  cases g
  · exact ge_torusGreen_locallyIntegrable
  · exact ge_invRadius_locallyIntegrable

theorem ge_smooth (g : Geometry) (hg : ValidGeometry g) (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothGreen g a) := by
  obtain ⟨hc,hn,hr,hz,hcomp,hm⟩ := gd_nu_facts a ha
  have he : smoothGreen g a = MeasureTheory.convolution (nu a) (green g) (ContinuousLinearMap.mul ℝ ℝ) volume := by
    funext x
    unfold smoothGreen MeasureTheory.convolution
    congr 1
    funext y
    change green g (x-y)*nu a y = nu a y*green g (x-y)
    ring
  rw [he]
  exact hcomp.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hc (ge_green_locallyIntegrable g)

end ThermalChaos.GreenProofs

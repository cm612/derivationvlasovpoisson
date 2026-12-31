module

public import RieszChaos.ProofsB.Cut.AsmMovingSplit
public import RieszChaos.ProofsB.Cut.AsmMovingIntegrable

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter

/-- The exact pieces of the moving integrand suffice for joint
integrability of the full derivative on the time window. -/
theorem cut_asm_moving_joint_of_pieces (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (ha : cut_moving_symbol D N)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) {i j : Fin N} (hij : i ≠ j) :
    let h := signH D.row N
    let μ := productLaw (D.F N) s N
    let ν := volume.restrict (Ioc 0 h)
    let π := ν.prod μ
    Integrable (Function.uncurry (cutL D.χ D.row (cut_raw D n N) s i j)) π →
    Integrable (Function.uncurry (cut_asm_transport_jet D n s i j)) π →
    Integrable (Function.uncurry (cut_asm_switch_jet D n s i j)) π →
    Integrable (Function.uncurry (cut_asm_visit_jet D n s i j)) π →
    Integrable (fun p : ℝ × Config N =>
      fderiv ℝ (cut_moving_taper D n N i j (s+p.1)) (s,p.2)
        (1,RieszChaos.rieszParticleField D.α p.2)) π := by
  intro h μ ν π hL hT hS hV
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs'
  let : IsProbabilityMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  have hh : 0 < h := signH_pos D.row hN
  have htu : ∀ᵐ u ∂ν, u ∈ Ioc 0 h := ae_restrict_mem measurableSet_Ioc
  have htp : ∀ᵐ p : ℝ × Config N ∂π, p.1 ∈ Ioc 0 h :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := μ)).tendsto_ae.eventually htu
  have hbound : ∀ᵐ p : ℝ × Config N ∂π, ‖1-p.1/h‖ ≤ (1:ℝ) := by
    filter_upwards [htp] with p hp
    obtain ⟨h₀,h₁⟩ := cut_asm_taper_bounds hh ⟨hp.1.le,hp.2⟩
    simpa only [Real.norm_eq_abs,abs_of_nonneg h₀] using h₁
  have hcoef : AEStronglyMeasurable (fun p : ℝ × Config N => 1-p.1/h) π :=
    (measurable_const.sub (measurable_fst.div_const _)).aestronglyMeasurable
  have hpiece := ((hT.sub hS).add hV).bdd_mul hcoef hbound
  refine ((hL.const_mul (1/h)).add hpiece).congr ?_
  filter_upwards [htp] with p hp
  exact (cut_asm_moving_split D hf n hN ha s hs hij p.1 ⟨hp.1.le,hp.2⟩ p.2).symm

end RieszChaos.ProofsB

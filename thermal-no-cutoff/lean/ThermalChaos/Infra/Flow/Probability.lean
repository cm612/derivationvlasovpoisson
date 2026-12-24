module
public import ThermalChaos.Infra.Flow.Diagonal
public import ThermalChaos.Setting.Equilibrium.Norm

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem fe_maxwell_meas (β : ℝ) : Measurable (maxwell β) := by
  unfold maxwell
  fun_prop

theorem fe_maxwell_nonneg (β : ℝ) (hβ : 0<β) (v : Pos) : 0≤maxwell β v := by
  unfold maxwell
  positivity

theorem fe_thermal_meas (g : Geometry) (β : ℝ) (ρ : Position g→ℝ) (hρ : Measurable ρ) :
    Measurable (thermalDensity g β ρ) :=
  (hρ.comp measurable_fst).mul ((fe_maxwell_meas β).comp measurable_snd)

theorem fe_canonical_meas (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hCρ : 0<Cρ) (ρ : Position g→ℝ) (hρ : probabilityDensity g Cρ ρ) :
    Measurable (canonicalRho g s β ρ) := by
  unfold canonicalRho thermalShape
  have h := EquilibriumProofs.ea_potential_measurable g hg Cρ hCρ ρ hρ
  have hW : Measurable (W g) := by cases g <;> unfold W <;> fun_prop
  exact ((measurable_const.mul (hW.sub (measurable_const.mul h))).exp).div_const _

theorem fe_phase_probability (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) : IsProbabilityMeasure (phaseLaw g β ρ) := by
  letI : SigmaFinite (positionMeasure g) := by unfold positionMeasure; infer_instance
  have hρ := heq.density
  have hnn : ∀ᵐ z ∂phaseMeasure g, 0≤thermalDensity g β ρ z := by
    change ∀ᵐ z ∂(positionMeasure g).prod volume,0≤ρ z.1*maxwell β z.2
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const (fe_thermal_meas g β ρ hρ.1))).mpr
    filter_upwards [hρ.2.1] with x hx
    exact ae_of_all _ fun v=>mul_nonneg hx.1 (fe_maxwell_nonneg β hβ v)
  have hint : Integrable (thermalDensity g β ρ) (phaseMeasure g) := by
    unfold thermalDensity phaseMeasure
    exact hρ.2.2.1.mul_prod (EquilibriumProofs.ea_maxwell β hβ).1
  constructor
  rw [phaseLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal hint hnn]
  change ENNReal.ofReal (∫ z,ρ z.1*maxwell β z.2 ∂(positionMeasure g).prod volume)=1
  rw [integral_prod_mul,hρ.2.2.2,(EquilibriumProofs.ea_maxwell β hβ).2]
  simp

theorem fe_initial_density (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ) :
    initialLaw g β ρ N = (configMeasure g N).withDensity
      (fun Z => ENNReal.ofReal (canonicalProductDensity g s β ρ Z)) ∧
    Q g β ρ N = (initialLaw g β ρ N).map (fun Z i => Sum.inl (Z i)) := by
  letI : SigmaFinite (positionMeasure g) := by unfold positionMeasure; infer_instance
  letI : SigmaFinite (phaseMeasure g) := by unfold phaseMeasure; infer_instance
  letI : IsProbabilityMeasure (phaseLaw g β ρ) := fe_phase_probability g hg s β Cρ hβ hCρ ρ heq
  have hρ := heq.density
  have hc := fe_canonical_meas g hg s β Cρ hCρ ρ hρ
  have hphase : ∀ᵐ z ∂phaseMeasure g, ρ z.1 = canonicalRho g s β ρ z.1.val ∧ 0≤ρ z.1 := by
    change ∀ᵐ z ∂(positionMeasure g).prod volume, ρ z.1 = canonicalRho g s β ρ z.1.val ∧ 0≤ρ z.1
    have hm : MeasurableSet {z : Phase g | ρ z.1 = canonicalRho g s β ρ z.1.val ∧ 0≤ρ z.1} :=
      (measurableSet_eq_fun (hρ.1.comp measurable_fst) (hc.comp (measurable_subtype_coe.comp measurable_fst))).inter
        (measurableSet_le measurable_const (hρ.1.comp measurable_fst))
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    filter_upwards [heq.gibbs,hρ.2.1] with x hx hxn
    exact ae_of_all _ fun _=>⟨hx,hxn.1⟩
  constructor
  · unfold initialLaw phaseLaw configMeasure
    rw [fe_pi_withDensity _ _ (fe_thermal_meas g β ρ hρ.1)]
    apply withDensity_congr_ae
    have hall : ∀ᵐ Z ∂Measure.pi (fun _ : Fin N=>phaseMeasure g),
        ∀ i, ρ (Z i).1 = canonicalRho g s β ρ (Z i).1.val ∧ 0≤ρ (Z i).1 := by
      rw [ae_all_iff]
      intro i
      exact Measure.tendsto_eval_ae_ae (i:=i) (μ:=fun _ : Fin N=>phaseMeasure g) hphase
    filter_upwards [hall] with Z hZ
    unfold canonicalProductDensity
    rw [ENNReal.ofReal_prod_of_nonneg]
    · apply Finset.prod_congr rfl
      intro i hi
      rw [thermalDensity,(hZ i).1]
    · intro i hi
      rw [←(hZ i).1]
      exact mul_nonneg (hZ i).2 (fe_maxwell_nonneg β hβ _)
  · unfold Q initialLaw
    rw [Measure.pi_map_pi (fun _=>measurable_inl.aemeasurable)]

theorem laws_probability_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ) (ρ : Position g → ℝ)
    (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N) :
    IsProbabilityMeasure (initialLaw g β ρ N) ∧ IsProbabilityMeasure (Q g β ρ N) ∧
    (∀ t ≥ 0, IsProbabilityMeasure (F g s β ρ N t)) ∧
    initialLaw g β ρ N {Z | ¬distinct g (fun i => lift g (Z i))}=0 ∧
    Q g β ρ N = (initialLaw g β ρ N).map (fun Z i => Sum.inl (Z i)) ∧
    initialLaw g β ρ N = (configMeasure g N).withDensity
      (fun Z => ENNReal.ofReal (canonicalProductDensity g s β ρ Z)) := by
  letI := fe_phase_probability g hg s β Cρ hβ hCρ ρ heq
  haveI : IsProbabilityMeasure (initialLaw g β ρ N) := by unfold initialLaw;infer_instance
  obtain ⟨hD,hQ⟩ := fe_initial_density g hg s β Cρ hβ hCρ ρ heq N
  refine ⟨inferInstance,?_,?_,?_,hQ,hD⟩
  · rw [hQ]
    apply (Measure.isProbabilityMeasure_map_iff (measurable_pi_iff.mpr fun i=>measurable_inl.comp (measurable_pi_apply i)).aemeasurable).mpr inferInstance
  · intro t ht
    unfold F
    apply (Measure.isProbabilityMeasure_map_iff (((fd_cell_measurable g hg s N).2.2.2).comp (measurable_const.prodMk measurable_id)).aemeasurable).mpr inferInstance
  · rw [hD]
    exact withDensity_absolutelyContinuous _ _ (fe_diagonal_null g hg N)

end ThermalChaos.FlowProofs

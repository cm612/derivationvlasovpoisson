module
public import ThermalChaos.Partition.Repulsion.Integrable
public import ThermalChaos.Infra.Flow.Sublaw
@[expose] public section
namespace ThermalChaos.PartitionProofs
open ThermalChaos MeasureTheory InformationTheory Set
open scoped ENNReal
set_option linter.style.haveILetI false

/-- Embedding of configurations into killed configurations (all particles alive). -/
noncomputable def reInl (g : Geometry) (N : ℕ) : Config g N → KilledConfig g N :=
  fun Z i => Sum.inl (Z i)

theorem re_inl_meas (g : Geometry) (N : ℕ) : Measurable (reInl g N) :=
  measurable_pi_iff.2 fun i => measurable_inl.comp (measurable_pi_apply i)

theorem re_inl_emb (g : Geometry) (N : ℕ) (z0 : Phase g) : MeasurableEmbedding (reInl g N) := by
  refine MeasurableEmbedding.of_measurable_inverse (g := fun Y i => (Y i).elim id (fun _ => z0))
    (re_inl_meas g N) ?_ ?_ ?_
  · have h : Set.range (reInl g N) = ⋂ i, (fun Y : KilledConfig g N => Y i) ⁻¹' Set.range Sum.inl := by
      ext Y
      simp only [Set.mem_range, Set.mem_iInter, Set.mem_preimage]
      constructor
      · rintro ⟨Z, rfl⟩ i
        exact ⟨Z i, rfl⟩
      · intro hY
        choose f hf using hY
        exact ⟨f, funext fun i => (hf i)⟩
    rw [h]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_range_inl
  · exact measurable_pi_iff.2 fun i =>
      (Measurable.sumElim measurable_id measurable_const).comp (measurable_pi_apply i)
  · intro Z
    funext i
    rfl

theorem rei_llr_ae (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g .repel β Cρ ρ) (N : ℕ)
    (hN : 2 ≤ N) (t : ℝ) (ht : 0 ≤ t) :
    F g .repel β ρ N t ≪ Q g β ρ N ∧
    ∀ᵐ Z ∂initialLaw g β ρ N,
      llr (F g .repel β ρ N t) (Q g β ρ N) (killedFlow g .repel t Z) =
        -β * (B g ρ (fun i => (liveFlow g .repel t Z i).1) - B g ρ (configPos Z)) := by
  haveI hpp := FlowProofs.fe_phase_probability g hg .repel β Cρ hβ hCρ ρ heq
  have hlaw := laws_probability g hg .repel β Cρ hβ hCρ ρ heq N hN
  haveI hP : IsProbabilityMeasure (initialLaw g β ρ N) := hlaw.1
  obtain ⟨z0⟩ := nonempty_of_isProbabilityMeasure (phaseLaw g β ρ)
  have hemb := re_inl_emb g N z0
  have hflowM : Measurable (liveFlow g .repel t (N := N)) :=
    (flow_measurable g hg .repel N hN).2.1.comp (measurable_const.prodMk measurable_id)
  have hlifeM := (flow_measurable g hg .repel N hN).1
  have hGm : MeasurableSet (survivalDomain g .repel N t) := by
    have hset : survivalDomain g .repel N t = {Z | ENNReal.ofReal t < lifetime g .repel Z} := by
      ext Z
      exact (lifetime_facts g hg .repel N hN).2.1 Z t ht
    rw [hset]
    exact measurableSet_lt measurable_const hlifeM
  have hvol := FlowProofs.flow_volume_proof g hg .repel N hN t ht
  have hinvM : Measurable (inverseLive g .repel N t) := hvol.2.2.1
  obtain ⟨hI, hsub⟩ := FlowProofs.sublaw_density_proof g hg .repel β Cρ hβ hCρ ρ heq N hN t ht
    (survivalDomain g .repel N t) hGm subset_rfl
  have hae : ∀ᵐ Z ∂initialLaw g β ρ N, survives g .repel t Z := by
    have hd : ∀ᵐ Z ∂initialLaw g β ρ N, distinct g (fun i => lift g (Z i)) :=
      ae_iff.2 hlaw.2.2.2.1
    refine hd.mono fun Z hZ => ?_
    rw [(lifetime_facts g hg .repel N hN).2.1 Z t ht, repel_global_proof g hg N hN Z hZ]
    exact ENNReal.ofReal_lt_top
  have hPG : (initialLaw g β ρ N).restrict (survivalDomain g .repel N t) = initialLaw g β ρ N :=
    Measure.restrict_eq_self_of_ae_mem (hae.mono fun Z hZ => hZ)
  set I := liveFlow g .repel t '' survivalDomain g .repel N t with hIdef
  set h : Config g N → ℝ≥0∞ := fun Y =>
    ENNReal.ofReal (likelihoodFactor g .repel β ρ (inverseLive g .repel N t Y) t) with hhdef
  have hLM : Measurable (fun Z : Config g N => likelihoodFactor g .repel β ρ Z t) :=
    FlowProofs.fe_likelihood_meas g hg .repel β Cρ hCρ ρ heq.density N t
  have hhM : Measurable h := ENNReal.measurable_ofReal.comp (hLM.comp hinvM)
  set φ : Config g N → ℝ≥0∞ := I.indicator h with hφdef
  have hφM : Measurable φ := hhM.indicator hI
  have hμ' : (initialLaw g β ρ N).map (liveFlow g .repel t) =
      (initialLaw g β ρ N).withDensity φ := by
    have e1 : (initialLaw g β ρ N).map (liveFlow g .repel t) =
        ((initialLaw g β ρ N).restrict (survivalDomain g .repel N t)).map (liveFlow g .repel t) := by
      rw [hPG]
    rw [e1, hsub, hφdef, withDensity_indicator hI]
  have hμ'ac : (initialLaw g β ρ N).map (liveFlow g .repel t) ≪ initialLaw g β ρ N := by
    rw [hμ']
    exact withDensity_absolutelyContinuous _ _
  have hF : F g .repel β ρ N t = ((initialLaw g β ρ N).withDensity φ).map (reInl g N) := by
    unfold F
    rw [← hμ', Measure.map_map (re_inl_meas g N) hflowM]
    refine Measure.map_congr ?_
    filter_upwards [hae] with Z hZ
    show killedFlow g .repel t Z = reInl g N (liveFlow g .repel t Z)
    unfold killedFlow
    rw [if_pos hZ]
    rfl
  have hQ : Q g β ρ N = (initialLaw g β ρ N).map (reInl g N) := by
    unfold Q initialLaw
    exact (Measure.pi_map_pi (μ := fun _ => phaseLaw g β ρ)
      (f := fun _ => (Sum.inl : Phase g → KilledPhase g))
      (fun _ => measurable_inl.aemeasurable)).symm
  have hac : F g .repel β ρ N t ≪ Q g β ρ N := by
    rw [hF, hQ]
    exact Measure.AbsolutelyContinuous.map (withDensity_absolutelyContinuous _ _) (re_inl_meas g N)
  have hrn : ∀ᵐ x ∂(initialLaw g β ρ N),
      (F g .repel β ρ N t).rnDeriv (Q g β ρ N) (reInl g N x) = φ x := by
    rw [hF, hQ]
    haveI : IsFiniteMeasure ((initialLaw g β ρ N).withDensity φ) := by
      rw [← hμ']
      infer_instance
    have h1 := hemb.rnDeriv_map ((initialLaw g β ρ N).withDensity φ) (initialLaw g β ρ N)
    have h2 := Measure.rnDeriv_withDensity (initialLaw g β ρ N) hφM
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2]
  have hrn3 : ∀ᵐ x ∂((initialLaw g β ρ N).map (liveFlow g .repel t)),
      (F g .repel β ρ N t).rnDeriv (Q g β ρ N) (reInl g N x) = φ x :=
    hμ'ac.ae_le hrn
  have hrn4 : ∀ᵐ Z ∂initialLaw g β ρ N,
      (F g .repel β ρ N t).rnDeriv (Q g β ρ N) (reInl g N (liveFlow g .repel t Z)) =
        φ (liveFlow g .repel t Z) :=
    ae_of_ae_map hflowM.aemeasurable hrn3
  have hfin : ∀ᵐ Z ∂initialLaw g β ρ N,
      (F g .repel β ρ N t).rnDeriv (Q g β ρ N) (killedFlow g .repel t Z) =
        ENNReal.ofReal (likelihoodFactor g .repel β ρ Z t) := by
    filter_upwards [hrn4, hae] with Z h4 hZ
    have hkZ : killedFlow g .repel t Z = reInl g N (liveFlow g .repel t Z) := by
      unfold killedFlow
      rw [if_pos hZ]
      rfl
    have hmem : liveFlow g .repel t Z ∈ I := mem_image_of_mem _ hZ
    have hinv : inverseLive g .repel N t (liveFlow g .repel t Z) = Z :=
      hvol.2.2.2.1 Z hZ
    rw [hkZ, h4, hφdef, Set.indicator_of_mem hmem, hhdef]
    simp only [hinv]
  refine ⟨hac, hfin.mono fun Z hZ => ?_⟩
  unfold llr
  rw [hZ]
  unfold likelihoodFactor
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
  rw [show configPos Z = fun i => (Z i).1 from rfl]
  simp only [Sign.val]
  ring

theorem repel_entropy_identity_proof (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g .repel β Cρ ρ) (N : ℕ)
    (hN : 2 ≤ N) (t : ℝ) (ht : 0 ≤ t) :
    klDiv (F g .repel β ρ N t) (Q g β ρ N) ≠ ⊤ ∧
    Integrable (fun Z : Config g N => B g ρ (configPos Z)) (initialLaw g β ρ N) ∧
    Integrable (fun Z : Config g N => B g ρ (fun i => (liveFlow g .repel t Z i).1))
      (initialLaw g β ρ N) ∧
    (klDiv (F g .repel β ρ N t) (Q g β ρ N)).toReal =
      β * ((∫ Z, B g ρ (configPos Z) ∂initialLaw g β ρ N) -
        ∫ Z, B g ρ (fun i => (liveFlow g .repel t Z i).1) ∂initialLaw g β ρ N) := by
  obtain ⟨hac, hllr⟩ := rei_llr_ae g hg β Cρ hβ hCρ ρ heq N hN t ht
  have hlaw := laws_probability g hg .repel β Cρ hβ hCρ ρ heq N hN
  have hPF : IsProbabilityMeasure (F g .repel β ρ N t) := hlaw.2.2.1 t ht
  have hPQ : IsProbabilityMeasure (Q g β ρ N) := hlaw.2.1
  have h0 := rei_B_integrable g hg β Cρ hβ hCρ ρ heq N hN
  have h1 := rei_B_flow_integrable g hg β Cρ hβ hCρ ρ heq N hN t ht
  have hkm : Measurable (killedFlow g .repel t (N := N)) :=
    (flow_measurable g hg .repel N hN).2.2.1.comp (measurable_const.prodMk measurable_id)
  have hℓ : Integrable (fun Z : Config g N => -β * (B g ρ (fun i => (liveFlow g .repel t Z i).1) -
      B g ρ (configPos Z))) (initialLaw g β ρ N) := (h1.sub h0).const_mul (-β)
  have hint : Integrable (llr (F g .repel β ρ N t) (Q g β ρ N)) (F g .repel β ρ N t) := by
    unfold F
    rw [integrable_map_measure (measurable_llr _ _).aestronglyMeasurable hkm.aemeasurable]
    exact hℓ.congr (hllr.mono fun Z hZ => hZ.symm)
  refine ⟨klDiv_ne_top hac hint, h0, h1, ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  have himg : ∫ y, llr (F g .repel β ρ N t) (Q g β ρ N) y ∂(F g .repel β ρ N t) =
      ∫ Z, llr (F g .repel β ρ N t) (Q g β ρ N) (killedFlow g .repel t Z) ∂initialLaw g β ρ N :=
    integral_map hkm.aemeasurable (measurable_llr _ _).aestronglyMeasurable
  rw [himg, integral_congr_ae hllr, integral_const_mul, integral_sub h1 h0]
  ring

end ThermalChaos.PartitionProofs

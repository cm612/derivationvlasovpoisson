module
public import ThermalChaos.Infra.Flow.Probability
public import ThermalChaos.Infra.Flow.Likelihood

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem fe_restrict_map (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (hN : 2≤N)
    (t : ℝ) (ht : 0≤t) (G : Set (Config g N)) (hG : MeasurableSet G) (hs : G⊆survivalDomain g s N t) :
    MeasurableSet (liveFlow g s t '' G) ∧
    ((configMeasure g N).restrict G).map (liveFlow g s t) =
      (configMeasure g N).restrict (liveFlow g s t '' G) := by
  obtain ⟨hI,hinj,hS,hSF,hFS,hmp⟩ := flow_volume_proof g hg s N hN t ht
  let F : Config g N → Config g N := liveFlow g s t
  let S := inverseLive g s N t
  let D := survivalDomain g s N t
  let I := survivalImage g s N t
  have he : F '' G = I ∩ S ⁻¹' G := by
    ext Y
    constructor
    · rintro ⟨X,hX,rfl⟩
      exact ⟨mem_image_of_mem F (hs hX),by change inverseLive g s N t (liveFlow g s t X)∈G; rwa [hSF X (hs hX)]⟩
    · rintro ⟨hY,hSG⟩
      exact ⟨S Y,hSG,hFS Y hY⟩
  have hm : MeasurableSet (F '' G) := he ▸ hI.inter (hS hG)
  refine ⟨hm,?_⟩
  have hpre : F ⁻¹' (F '' G) ∩ D=G := by
    ext X
    constructor
    · rintro ⟨⟨Y,hY,he⟩,hX⟩
      exact hinj (hs hY) hX he ▸ hY
    · intro hX
      exact ⟨mem_image_of_mem F hX,hs hX⟩
  have hh := congrArg (fun μ : Measure (Config g N)=>μ.restrict (F '' G)) hmp.map_eq
  rw [Measure.restrict_map hmp.measurable hm,Measure.restrict_restrict (hmp.measurable hm),hpre,
    Measure.restrict_restrict hm] at hh
  have hsub : F '' G ⊆ survivalImage g s N t := Set.image_mono hs
  rw [inter_eq_left.mpr hsub] at hh
  exact hh

theorem fe_canonicalProduct_meas (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hCρ : 0<Cρ) (ρ : Position g→ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) :
    Measurable (canonicalProductDensity g s β ρ : Config g N→ℝ) := by
  unfold canonicalProductDensity
  exact Finset.measurable_prod _ fun i _=>
    ((fe_canonical_meas g hg s β Cρ hCρ ρ hρ).comp (measurable_subtype_coe.comp (measurable_pi_apply i).fst)).mul
      ((fe_maxwell_meas β).comp (measurable_pi_apply i).snd)

theorem fe_B_meas (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0<Cρ)
    (ρ : Position g→ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) :
    Measurable (B g ρ : (Fin N→Position g)→ℝ) := by
  unfold B
  have hgM := EquilibriumProofs.green_measurable_of g hg
  have hpM := EquilibriumProofs.ea_potential_measurable g hg Cρ hCρ ρ hρ
  refine ((measurable_const.mul (Finset.measurable_sum _ fun i _=>Finset.measurable_sum _ fun j _=>?_)).sub
    (Finset.measurable_sum _ fun i _=>hpM.comp (measurable_subtype_coe.comp (measurable_pi_apply i)))).add measurable_const
  exact hgM.comp ((measurable_subtype_coe.comp (measurable_pi_apply i)).sub (measurable_subtype_coe.comp (measurable_pi_apply j)))

theorem fe_likelihood_meas (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hCρ : 0<Cρ) (ρ : Position g→ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ) (t : ℝ) :
    Measurable (fun Z : Config g N=>likelihoodFactor g s β ρ Z t) := by
  have hF : Measurable (liveFlow g s t : Config g N→Config g N) :=
    (fd_cell_measurable g hg s N).2.2.1.comp (measurable_const.prodMk measurable_id)
  have hpos : Measurable (fun Z : Config g N=>fun i=>(Z i).1) :=
    measurable_pi_iff.mpr fun i=>(measurable_pi_apply i).fst
  have hB := fe_B_meas g hg Cρ hCρ ρ hρ N
  exact (measurable_const.mul ((hB.comp (hpos.comp hF)).sub (hB.comp hpos))).exp

theorem sublaw_density_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ) (ρ : Position g → ℝ)
    (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N)
    (t : ℝ) (ht : 0 ≤ t) (G : Set (Config g N)) (hG : MeasurableSet G)
    (hs : G ⊆ survivalDomain g s N t) :
    MeasurableSet (liveFlow g s t '' G) ∧
    ((initialLaw g β ρ N).restrict G).map (liveFlow g s t) =
      ((initialLaw g β ρ N).restrict (liveFlow g s t '' G)).withDensity
        (fun Y => ENNReal.ofReal (likelihoodFactor g s β ρ (inverseLive g s N t Y) t)) := by
  obtain ⟨hI,hmap⟩ := fe_restrict_map g hg s N hN t ht G hG hs
  obtain ⟨_,_,hS,hSF,hFS,hmp⟩ := flow_volume_proof g hg s N hN t ht
  let F : Config g N → Config g N := liveFlow g s t
  let S := inverseLive g s N t
  let μ := configMeasure g N
  let p := fun Z : Config g N=>ENNReal.ofReal (canonicalProductDensity g s β ρ Z)
  let l := fun Y : Config g N=>ENNReal.ofReal (likelihoodFactor g s β ρ (S Y) t)
  have hp : Measurable p := ENNReal.measurable_ofReal.comp (fe_canonicalProduct_meas g hg s β Cρ hCρ ρ heq.density N)
  have hl : Measurable l := ENNReal.measurable_ofReal.comp ((fe_likelihood_meas g hg s β Cρ hCρ ρ heq.density N t).comp hS)
  have hf := hmp.measurable
  refine ⟨hI,?_⟩
  rw [(fe_initial_density g hg s β Cρ hβ hCρ ρ heq N).1,restrict_withDensity hG,restrict_withDensity hI]
  change ((μ.restrict G).withDensity p).map F = ((μ.restrict (F '' G)).withDensity p).withDensity l
  rw [←withDensity_mul _ hp hl,←hmap]
  ext B hB
  rw [Measure.map_apply hf hB,withDensity_apply _ (hf hB),withDensity_apply _ hB,setLIntegral_map hB (hp.mul hl) hf]
  apply lintegral_congr_ae
  have hg' : ∀ᵐ Z ∂(μ.restrict G).restrict (F ⁻¹' B), Z ∈ G :=
    ae_mono (Measure.restrict_le_self) (ae_restrict_mem hG)
  filter_upwards [hg'] with Z hZ
  change p Z=p (F Z)*l (F Z)
  have hsf := hSF Z (hs hZ)
  have hlZ := fe_likelihood g hg s β Cρ hβ hCρ ρ heq N hN t Z (hs hZ)
  dsimp [p,l,F,S] at *
  have hL0 : 0≤likelihoodFactor g s β ρ Z t := Real.exp_nonneg _
  rw [hsf,hlZ,ENNReal.ofReal_mul hL0,mul_comm]

end ThermalChaos.FlowProofs

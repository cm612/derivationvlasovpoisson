module
public import ThermalChaos.Chaos.Prelude.Conditioning
public import ThermalChaos.Infra.Flow.Sublaw
public import ThermalChaos.Infra.Flow.Assembly

@[expose] public section
namespace ThermalChaos.ChaosProofs
open ThermalChaos ThermalChaos.FlowProofs MeasureTheory InformationTheory Set
open scoped ENNReal

/-- The measurable embedding of live configurations into the killed space. -/
def klLiveEmbed (g : Geometry) (N : ℕ) : Config g N → KilledConfig g N :=
  fun Z i=>Sum.inl (Z i)

theorem klLiveEmbed_meas (g : Geometry) (N : ℕ) : Measurable (klLiveEmbed g N) :=
  measurable_pi_iff.mpr fun i=>measurable_inl.comp (measurable_pi_apply i)

/-- Conditional law on the live configuration space: normalized likelihood on the image
of the surviving initial event. -/
theorem kl_live_density (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (ρ : Position g → ℝ)
    (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N)
    (t : ℝ) (ht : 0 ≤ t) (G : Set (Config g N)) (hG : MeasurableSet G)
    (hpos : 0 < initialLaw g β ρ N G) (hs : G ⊆ survivalDomain g s N t) :
    let P := initialLaw g β ρ N
    let L := (conditioned P G).map (liveFlow g s t)
    let I := liveFlow g s t '' G
    let d := I.indicator (fun Y => likelihoodFactor g s β ρ (inverseLive g s N t Y) t / (P G).toReal)
    Measurable d ∧ (∀ Y, 0 ≤ d Y) ∧
      L = P.withDensity (fun Y => ENNReal.ofReal (d Y)) ∧
      conditionalF g s β ρ G t = L.map (klLiveEmbed g N) ∧
      Q g β ρ N = P.map (klLiveEmbed g N) ∧
      ∀ Z ∈ G, d (liveFlow g s t Z) = likelihoodFactor g s β ρ Z t / (P G).toReal := by
  dsimp only
  let P := initialLaw g β ρ N
  let I := liveFlow g s t '' G
  let d := I.indicator (fun Y => likelihoodFactor g s β ρ (inverseLive g s N t Y) t / (P G).toReal)
  letI : IsProbabilityMeasure P := (laws_probability_proof g hg s β Cρ hβ hCρ ρ heq N hN).1
  have hf : Measurable (liveFlow g s t (N:=N)) :=
    (flow_measurable_proof g hg s N hN).2.1.comp (measurable_const.prodMk measurable_id)
  obtain ⟨hI,hsub⟩ := sublaw_density_proof g hg s β Cρ hβ hCρ ρ heq N hN t ht G hG hs
  have hvol := flow_volume_proof g hg s N hN t ht
  have hLM := (fe_likelihood_meas g hg s β Cρ hCρ ρ heq.density N t).comp hvol.2.2.1
  have hdM : Measurable d := (hLM.div_const _).indicator hI
  have hd0 (Y : Config g N) : 0 ≤ d Y := by
    change 0 ≤ I.indicator _ Y
    by_cases hY : Y∈I
    · rw [Set.indicator_of_mem hY]
      exact div_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
    · rw [Set.indicator_of_notMem hY]
  have hmass : 0 < (P G).toReal := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hL : (conditioned P G).map (liveFlow g s t) = P.withDensity (fun Y => ENNReal.ofReal (d Y)) := by
    unfold conditioned
    rw [Measure.map_smul _ hf.aemeasurable, hsub, ← withDensity_indicator hI]
    let h : Config g N → ℝ≥0∞ := fun Y=>ENNReal.ofReal (likelihoodFactor g s β ρ (inverseLive g s N t Y) t)
    have hm : Measurable h := ENNReal.measurable_ofReal.comp hLM
    change (P G)⁻¹ • P.withDensity (I.indicator h) = P.withDensity (fun Y=>ENNReal.ofReal (d Y))
    rw [← withDensity_smul _ (hm.indicator hI)]
    congr 1
    funext Y
    change (P G)⁻¹ * I.indicator h Y = ENNReal.ofReal (I.indicator (fun Y=>likelihoodFactor g s β ρ (inverseLive g s N t Y) t / (P G).toReal) Y)
    by_cases hY : Y ∈ I
    · rw [Set.indicator_of_mem hY,Set.indicator_of_mem hY,ENNReal.ofReal_div_of_pos hmass]
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _),div_eq_mul_inv,mul_comm]
    · simp [Set.indicator_of_notMem hY]
  refine ⟨hdM,hd0,hL,?_,?_,?_⟩
  · unfold conditionalF
    rw [Measure.map_map (klLiveEmbed_meas g N) hf]
    apply Measure.map_congr
    have hae : ∀ᵐ Z ∂conditioned P G, Z ∈ G := by
      unfold conditioned
      exact Measure.ae_smul_measure (ae_restrict_mem hG) _
    filter_upwards [hae] with Z hZ
    have hsurv : survives g s t Z := hs hZ
    unfold killedFlow
    rw [if_pos hsurv]
    rfl
  · exact (laws_probability_proof g hg s β Cρ hβ hCρ ρ heq N hN).2.2.2.2.1
  · intro Z hZ
    have hinv := hvol.2.2.2.1 Z (hs hZ)
    change I.indicator (fun Y=>likelihoodFactor g s β ρ (inverseLive g s N t Y) t / (P G).toReal) (liveFlow g s t Z) = _
    rw [Set.indicator_of_mem (mem_image_of_mem _ hZ),hinv]

end ThermalChaos.ChaosProofs

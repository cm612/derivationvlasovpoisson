module
public import ThermalChaos.Chaos.Prelude.Conditioning
public import ThermalChaos.Chaos.Defs
public import ThermalChaos.Partition.Repulsion.Laws
public import ThermalChaos.Infra.Flow

@[expose] public section
namespace ThermalChaos.ChaosProofs
open ThermalChaos ThermalChaos.FlowProofs MeasureTheory InformationTheory Set
open scoped ENNReal

theorem marginal_tv_general (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ)
    (hN : 2 ≤ N) (G : Set (Config g N)) (hGm : MeasurableSet G) (hsym : SymmetricEvent g G)
    (hpos : 0 < initialLaw g β ρ N G) (C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (hkl : ∀ t ∈ Icc 0 T, klDiv (conditionalF g s β ρ G t) (Q g β ρ N) ≤ ENNReal.ofReal C₁) :
    ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, ∀ t ∈ Icc 0 T,
      tvDist (marginal g hk (F g s β ρ N t)) (Q g β ρ k) / 2 ≤
        (initialLaw g β ρ N Gᶜ).toReal + Real.sqrt (C₁ * k / N) := by
  intro k hk1 hk t ht
  let P := initialLaw g β ρ N
  let P' := conditioned P G
  let f := fun Z : Config g N => killedFlow g s t Z
  let p := fun Z : KilledConfig g N => fun i : Fin k=>Z (Fin.castLE hk i)
  have hf : Measurable f := (flow_measurable g hg s N hN).2.2.1.comp (measurable_const.prodMk measurable_id)
  have hp : Measurable p := measurable_pi_iff.mpr (fun _=>measurable_pi_apply _)
  letI : IsProbabilityMeasure P := (laws_probability g hg s β Cρ hβ hCρ ρ heq N hN).1
  letI : IsProbabilityMeasure P' := conditioned_probability P G hpos
  have hP' : IsProbabilityMeasure (conditionalF g s β ρ G t) := by
    constructor
    change P'.map f univ=1
    rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,measure_univ]
  letI := hP'
  letI := fe_phase_probability g hg s β Cρ hβ hCρ ρ heq
  haveI : IsProbabilityMeasure ((phaseLaw g β ρ).map (Sum.inl : Phase g → KilledPhase g)) :=
    ⟨by rw [Measure.map_apply measurable_inl MeasurableSet.univ,preimage_univ,measure_univ]⟩
  haveI : IsProbabilityMeasure (Q g β ρ k) := by unfold Q; infer_instance
  have h := tv_map_conditioned_le P G hGm hpos (p ∘ f) (hp.comp hf) (Q g β ρ k)
  have h₁ := PartitionProofs.block_marginal_tv_proof g hg s β Cρ hβ hCρ ρ heq N hN (conditionalF g s β ρ G t)
    ((PartitionProofs.laws_symmetric_proof g hg s β Cρ hβ hCρ ρ heq N hN t ht.1).2 G hGm hsym) C₁ hC₁ (hkl t ht) k hk1 hk
  have he : marginal g hk (F g s β ρ N t) = P.map (p ∘ f) := by
    unfold marginal F
    exact Measure.map_map hp hf
  have he' : marginal g hk (conditionalF g s β ρ G t) = P'.map (p ∘ f) := by
    unfold marginal conditionalF
    exact Measure.map_map hp hf
  rw [←he,←he'] at h
  exact h.trans (by linarith)

theorem marginal_tv_common_set_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) (ρ : Position g → ℝ)
    (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (C α : ℝ) (hC : 0 < C)
    (G : Set (Config g N)) (hG : CommonSet g s β T C α ρ N G) :
    ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, ∀ t ∈ Icc 0 T,
      tvDist (marginal g hk (F g s β ρ N t)) (Q g β ρ k) / 2 ≤
        C * (N:ℝ)^(-α) + Real.sqrt (C * k / N) := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hG
  intro k hk1 hk t ht
  have h := marginal_tv_general g hg s β Cρ T hβ hCρ ρ heq N hN G h1 h2 h4 C hC.le h6 k hk1 hk t ht
  have h7 : (initialLaw g β ρ N Gᶜ).toReal ≤ C * (N:ℝ)^(-α) :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) h5
  linarith

end ThermalChaos.ChaosProofs


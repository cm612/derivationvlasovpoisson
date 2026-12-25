module

public import RieszChaos.ProofsB.Dense.MarginalMeasureDomination
public import RieszChaos.ProofsB.Dense.MarginalAffinityBound

/-! # Quantitative affinity stability for the true fixed marginal laws -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter
open scoped ENNReal

private theorem dense_fixed_marginal_ac {M N k : ℕ} {T t : ℝ} {x : FixedDatumRaw}
    (hx : IsFiniteFixedDatum M T x) (ht : t∈fixedTimeInterval T) (hk : k ≤ N)
    (choice : FixedQChoice) :
    marginalLaw (fixedDatumFlows x N) (fixedDatumProfile x 0) t k hk ≪ (volume : Measure (Config k)) ∧
      fixedReferenceMarginalLaw choice (fixedDatumProfile x) N k t ≪ (volume : Measure (Config k)) := by
  let S := fixedDatumFlows x N
  let f := fixedDatumProfile x
  let D : ParameterizedLaw 0 := ⟨fun _=>f 0,fun n t _=>fixedQ choice f n t⟩
  have hf : Measurable (f 0) := by
    change Measurable (fixedDatumProfile x 0); rw [hx.initial_eq]
    exact hx.contDiff_initial.continuous.measurable
  have hf₀ : ∀ z, 0 ≤ f 0 z := fun z=>(hx.positive 0 ⟨le_rfl,hx.hT.le⟩ z).le
  have hft : Measurable (f t) := (hx.contDiff_time t ht).continuous.measurable
  change posteriorF hk S D t 0 ≪ _ ∧ posteriorQ D N k t 0 ≪ _
  rw [posteriorF_eq_withDensity (hx.flows N) hf₀ hf,
    posteriorQ_eq_withDensity (measurable_fixedQ choice hft)]
  exact ⟨withDensity_absolutelyContinuous _ _,withDensity_absolutelyContinuous _ _⟩

/-- Changing initial and evolved log densities by at most δ changes the
true first-k affinity by at most exp(N δ)−1. The unobserved particles
are included in the N factor, as they should be. -/
theorem dense_marginal_affinity_log_modulus {M N k : ℕ} {T t δ : ℝ}
    {x y : FixedDatumRaw} (hx : IsFiniteFixedDatum M T x) (hy : IsFiniteFixedDatum M T y)
    (hS : fixedDatumFlows x N=fixedDatumFlows y N)
    (hN : 1 ≤ N) (hk : k ≤ N) (ht : t∈fixedTimeInterval T) (hδ : 0 ≤ δ)
    (hlog : ∀ s ∈ ({0,t} : Set ℝ), ∀ z,
      |Real.log (fixedDatumProfile x s z)-Real.log (fixedDatumProfile y s z)| ≤ δ)
    (choice : FixedQChoice) :
    |denseActualMarginalAffinity choice N k (fixedDatumFlows x N) (fixedDatumProfile x) t -
      denseActualMarginalAffinity choice N k (fixedDatumFlows y N) (fixedDatumProfile y) t|  ≤ 
      Real.exp ((N:ℝ)*δ)-1 := by
  let C := Real.exp δ
  have hC : 1 ≤ C := by dsimp [C]; simpa using Real.exp_le_exp.mpr hδ
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hcN : C^N = Real.exp ((N:ℝ)*δ) := by dsimp [C]; rw [Real.exp_natCast_mul]
  have hC' : 1 ≤ C^N := one_le_pow₀ hC
  have h01 : (0:ℝ) ∈ fixedTimeInterval T := ⟨le_rfl,hx.hT.le⟩
  have dom {b d : ℝ} (hb : 0<b) (hd : 0<d) (hle : Real.log b-Real.log d ≤ δ) : b ≤ C*d := by
    rw [← Real.exp_log hb,← Real.exp_log hd,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have H {x y : FixedDatumRaw} (hx : IsFiniteFixedDatum M T x) (hy : IsFiniteFixedDatum M T y)
      (hS : fixedDatumFlows x N=fixedDatumFlows y N)
      (hlog : ∀ s ∈ ({0,t} : Set ℝ), ∀ z,
        Real.log (fixedDatumProfile x s z)-Real.log (fixedDatumProfile y s z) ≤ δ) :
      denseActualMarginalAffinity choice N k (fixedDatumFlows x N) (fixedDatumProfile x) t  ≤ 
        C^N*denseActualMarginalAffinity choice N k (fixedDatumFlows y N) (fixedDatumProfile y) t := by
    let S := fixedDatumFlows x N
    let f := fixedDatumProfile x
    let g := fixedDatumProfile y
    let F₁ := marginalLaw S (f 0) t k hk
    let F₂ := marginalLaw S (g 0) t k hk
    let Q₁ := fixedReferenceMarginalLaw choice f N k t
    let Q₂ := fixedReferenceMarginalLaw choice g N k t
    haveI : IsProbabilityMeasure (particleLaw S (f 0) t) := hx.particleLaw_isProbability_profile N t
    haveI : IsProbabilityMeasure (particleLaw S (g 0) t) := by
      change IsProbabilityMeasure (particleLaw (fixedDatumFlows x N) (fixedDatumProfile y 0) t)
      rw [hS]
      exact hy.particleLaw_isProbability_profile N t
    haveI : IsProbabilityMeasure F₁ := isProbabilityMeasure_marginalLaw hk S (f 0) t
    haveI : IsProbabilityMeasure F₂ := isProbabilityMeasure_marginalLaw hk S (g 0) t
    haveI : IsProbabilityMeasure Q₁ := hx.referenceMarginalLaw_isProbability choice N k ht
    haveI : IsProbabilityMeasure Q₂ := hy.referenceMarginalLaw_isProbability choice N k ht
    haveI : SigmaFinite (volume : Measure (Config k)) := sigmaFinite_volume_config k
    have ⟨hF₁,hQ₁⟩ := dense_fixed_marginal_ac hx ht hk choice
    have ⟨hF₂,hQ₂⟩ := dense_fixed_marginal_ac hy ht hk choice
    have hF₂' : F₂ ≪ (volume : Measure (Config k)) := by
      dsimp [F₂,S,g]; rw [hS]; exact hF₂
    have hb (s : ℝ) (hs : s∈fixedTimeInterval T) (h0t : s∈({0,t}:Set ℝ)) (z : Phase) :
        f s z ≤ C*g s z :=
      dom (hx.positive s hs z) (hy.positive s hs z) (hlog s h0t z)
    have hF := dense_marginal_law_dominated hk S t ((hx.flows N).measurable t)
      (hx.contDiff_time 0 h01).continuous.measurable (hy.contDiff_time 0 h01).continuous.measurable
      C hC₀ (hb 0 h01 (by simp))
    have hQ := dense_reference_marginal_dominated (k:=k) hN choice
      (hx.contDiff_time t ht).continuous.measurable (hy.contDiff_time t ht).continuous.measurable
      C hC (hb t ht (by simp))
    have hQ' : Q₁ ≤ ENNReal.ofReal (C^N) • Q₂ := hQ.trans (by
      intro s
      rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hC hk)) le_rfl)
    rw [denseActualMarginalAffinity,denseActualMarginalAffinity,dite_eq_left hk,dite_eq_left hk,← hS]
    exact dense_affinity_le_of_domination volume F₁ F₂ Q₁ Q₂ hF₁ hF₂' hQ₁ hQ₂ (C^N)
      (pow_nonneg hC₀ _) hF hQ'
  have h₁ := H hx hy hS (fun s hs z=>(abs_le.mp (hlog s hs z)).2)
  have h₂ := H hy hx hS.symm (fun s hs z=>by linarith [(abs_le.mp (hlog s hs z)).1])
  have hax := dense_marginal_affinity_le_one x hx ht hk choice
  have hay := dense_marginal_affinity_le_one y hy ht hk choice
  rw [← hcN]
  apply abs_le.mpr
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hax (sub_nonneg.mpr hC'),
    mul_le_mul_of_nonneg_left hay (sub_nonneg.mpr hC')]

end RieszChaos.ProofsB

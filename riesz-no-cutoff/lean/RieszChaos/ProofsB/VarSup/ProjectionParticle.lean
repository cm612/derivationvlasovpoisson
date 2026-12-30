module

public import RieszChaos.ProofsB.VarSup.ProjectionTwo
public import RieszChaos.ProofsB.VarSup.ProjectionFlow
public import RieszChaos.ProofsB.VarSup.FractionPair
public import RieszChaos.ProofsB.VarSup.FractionTransport

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- A bounded continuous function of the full empirical observation approximates
the shifted marginal TV distance with error bounded by the likelihood overlap. -/
theorem varSup_projection_particle {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (D : LinearisedData α T f)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    {s t : ℝ} (hs : s ∈ processTimeInterval T) (ht : t ∈ processTimeInterval T)
    (k : ℕ) (hk : k ≤ N)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (a : Phase → E) (ha : Measurable a) (H : BoundedContinuousFunction E ℝ) :
    let W (l : ℕ) (z : Config l) := (Real.sqrt N)⁻¹ • ∑ i, a (z i)
    let M (l : ℕ) := (initialProductLaw (f 0) l).map (W l)
    let X (z : Config N) := W N (fun i => backwardCharacteristic D.Φ t (S t z i))
    let L (u : ℝ) (z : Config N) := Real.exp (-pathLogRatio S f (f 0) u z)
    |tvDistPaper (marginalLaw S (f s) (t-s) k hk) (productLaw f t k) -
      ∫ u, max ((∫ v, H (u+v) ∂M (N-k)) - 1) 0 ∂M k| ≤
      1 + (∫ z, H z ∂M N) -
        2 * ∫ z, min (L s z) (L t z * H (X z)) ∂initialProductLaw (f 0) N := by
  intro W M X L
  let μ := initialProductLaw (f 0) N
  let F := μ.withDensity (fun z => ENNReal.ofReal (L s z))
  let G := μ.withDensity (fun z => ENNReal.ofReal (L t z))
  let ν := productLaw f t k
  let U (l : ℕ) (z : Config l) := W l (fun i => backwardCharacteristic D.Φ t (z i))
  let O (z : Config N) (i : Fin k) := S t z (Fin.castLE hk i)
  let V (z : Config N) := U (N-k) ((configSplitEquiv hk (S t z)).2)
  have hs' := mem_profileTimeInterval_of_mem_processTimeInterval hs
  have ht' := mem_profileTimeInterval_of_mem_processTimeInterval ht
  have hF := varSup_projection_flow hf D hS hs' t k hk
  have hG := varSup_projection_flow hf D hS ht' t k hk
  let _ : IsProbabilityMeasure F := hF.1
  let _ : IsProbabilityMeasure G := hG.1
  let _ : IsProbabilityMeasure (vlasovMeasure f t) :=
    hf.isProbabilityMeasure_vlasovMeasure D.frame ht'
  let _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_productLaw (hf.isProbabilityMeasure_vlasovMeasure D.frame ht')
  have hW (l : ℕ) : Measurable (W l) := by dsimp [W]; fun_prop
  let _ : IsProbabilityMeasure (M (N-k)) := by
    let _ : IsProbabilityMeasure (initialProductLaw (f 0) (N-k)) :=
      isProbabilityMeasure_initialProductLaw_of_base hf (N-k)
    constructor
    change ((initialProductLaw (f 0) (N-k)).map (W (N-k))) Set.univ = 1
    rw [Measure.map_apply (hW (N-k)) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hU (l : ℕ) : Measurable (U l) :=
    (hW l).comp (varSup_fraction_transport hf D ht l).measurable
  have hO : Measurable O :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply _).comp (hS.measurable t)
  have hV : Measurable V :=
    (hU (N-k)).comp ((configSplitEquiv hk).measurable.comp (hS.measurable t)).snd
  have hX : Measurable X := (hU N).comp (hS.measurable t)
  have hL (u : ℝ) (hu : u ∈ profileTimeInterval T) : Measurable (L u) :=
    Real.measurable_exp.comp (varSup_projection_log hf hS hu).neg
  have hsplit (z : Config N) : X z = U k (O z) + V z := by
    have hsum := varSup_fraction_sum hk (fun q => a (backwardCharacteristic D.Φ t q)) (S t z)
    change (Real.sqrt N)⁻¹ • (∑ i, a (backwardCharacteristic D.Φ t (S t z i))) = _
    rw [hsum, smul_add, configSplitEquiv_fst]
  have hpush : MeasurePreserving (S t) G (productLaw f t N) :=
    ⟨hS.measurable t, varSup_likelihood_law hf hS ht'⟩
  have hback (l : ℕ) : (productLaw f t l).map (U l) = M l :=
    varSup_fraction_pullback hf D ht l N a ha
  have hpair : G.map (fun z => (O z, V z)) = ν.prod (M (N-k)) := by
    rw [← hback (N-k)]
    exact varSup_fraction_pair_comp hk (vlasovMeasure f t) (U (N-k)) (hU (N-k)) hpush
  have hfull : G.map X = M N := by
    change G.map (U N ∘ S t) = M N
    rw [← Measure.map_map (hU N) hpush.measurable, hpush.map_eq, hback]
  have hInt : (∫ z, H (X z) ∂G) = ∫ z, H z ∂M N := by
    rw [← hfull, integral_map hX.aemeasurable H.continuous.aestronglyMeasurable]
  have h := varSup_projection_two (L s) (L t) (hL s hs').aemeasurable (hL t ht').aemeasurable
    (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _) F G rfl rfl O hO V hV (U k)
    (hU k) X hX (ae_of_all _ hsplit) hpair H
  rw [hF.2, hback k, hInt] at h
  exact h

end RieszChaos.ProofsB

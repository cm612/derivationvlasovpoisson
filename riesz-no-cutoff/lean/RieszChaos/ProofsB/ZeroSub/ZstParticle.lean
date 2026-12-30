module

public import RieszChaos.ProofsB.VarSup.ProjectionTwo
public import RieszChaos.ProofsB.ZeroSub.ZstFlow
public import RieszChaos.ProofsB.VarSup.FractionPair
public import RieszChaos.ProofsB.VarSup.ProjectionCut

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- A bounded continuous function of the full empirical observation approximates
the shifted marginal TV distance with error bounded by the likelihood overlap. -/
theorem zst_projection_particle {α T : ℝ} {f : ℝ → Phase → ℝ}
    {N : ℕ} (hf : ZsbRow T f N) {b : Phase → Phase} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    {s t : ℝ} (hs : s ∈ processTimeInterval T) (ht : t ∈ processTimeInterval T)
    (hb : MeasurePreserving b (vlasovMeasure f t) (vlasovMeasure f 0))
    (k : ℕ) (hk : k ≤ N)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (a : Phase → E) (ha : Measurable a) (H : BoundedContinuousFunction E ℝ) :
    let W (l : ℕ) (z : Config l) := (Real.sqrt N)⁻¹ • ∑ i, a (z i)
    let M (l : ℕ) := (initialProductLaw (f 0) l).map (W l)
    let X (z : Config N) := W N (fun i => b (S t z i))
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
  let U (l : ℕ) (z : Config l) := W l (fun i => b (z i))
  let O (z : Config N) (i : Fin k) := S t z (Fin.castLE hk i)
  let V (z : Config N) := U (N-k) ((configSplitEquiv hk (S t z)).2)
  have hs' := mem_profileTimeInterval_of_mem_processTimeInterval hs
  have ht' := mem_profileTimeInterval_of_mem_processTimeInterval ht
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hF := zst_projection_flow hf hS hs' t k hk
  have hG := zst_projection_flow hf hS ht' t k hk
  let _ : IsProbabilityMeasure F := hF.1
  let _ : IsProbabilityMeasure G := hG.1
  let _ : IsProbabilityMeasure (vlasovMeasure f t) :=
    zer_oneParticle_isProb _ (hf.prob t ht')
  let _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_productLaw (zer_oneParticle_isProb _ (hf.prob t ht'))
  have hW (l : ℕ) : Measurable (W l) := by dsimp [W]; fun_prop
  let _ : IsProbabilityMeasure (M (N-k)) := by
    let _ : IsProbabilityMeasure (initialProductLaw (f 0) (N-k)) :=
      isProbabilityMeasure_initialProductLaw (zer_oneParticle_isProb _ (hf.prob 0 h0))
    constructor
    change ((initialProductLaw (f 0) (N-k)).map (W (N-k))) Set.univ = 1
    rw [Measure.map_apply (hW (N-k)) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hU (l : ℕ) : Measurable (U l) :=
    (hW l).comp (measurable_pi_iff.mpr fun i => hb.measurable.comp (measurable_pi_apply i))
  have hO : Measurable O :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply _).comp (hS.measurable t)
  have hV : Measurable V :=
    (hU (N-k)).comp ((configSplitEquiv hk).measurable.comp (hS.measurable t)).snd
  have hX : Measurable X := (hU N).comp (hS.measurable t)
  have hL (u : ℝ) (hu : u ∈ profileTimeInterval T) : Measurable (L u) :=
    Real.measurable_exp.comp (zst_projection_log hf hS hu).neg
  have hsplit (z : Config N) : X z = U k (O z) + V z := by
    have hsum := varSup_fraction_sum hk (fun q => a (b q)) (S t z)
    change (Real.sqrt N)⁻¹ • (∑ i, a (b (S t z i))) = _
    rw [hsum, smul_add, configSplitEquiv_fst]
  have hpush : MeasurePreserving (S t) G (productLaw f t N) :=
    ⟨hS.measurable t, zsb_likelihood_law hf hS ht'⟩
  have hback (l : ℕ) : (productLaw f t l).map (U l) = M l := by
    haveI := zer_oneParticle_isProb _ (hf.prob 0 h0)
    have h : MeasurePreserving (fun (z : Config l) i => b (z i))
        (productLaw f t l) (initialProductLaw (f 0) l) := measurePreserving_pi (fun _ : Fin l => vlasovMeasure f t)
      (fun _ : Fin l => vlasovMeasure f 0) (fun _ => hb)
    change (productLaw f t l).map ((W l) ∘ (fun z i => b (z i))) = M l
    rw [← Measure.map_map (hW l) h.measurable, h.map_eq]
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

/-- The shifted marginal TV error is bounded using the clipped cylinder overlap. -/
theorem zst_projection_particle_cut {α T : ℝ} {f : ℝ → Phase → ℝ}
    {n : ℕ} (hf : ZsbRow T f n) {S : ℝ → Config n → Config n}
    (hS : IsRieszParticleFlow α S) {b : Phase → Phase}
    (s t : processTimeInterval T)
    (hb : MeasurePreserving b (vlasovMeasure f t) (vlasovMeasure f 0))
    (k : ℕ) (hk : k ≤ n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (a : Phase → E) (ha : Measurable a) (H : BoundedContinuousFunction E ℝ)
    (hH : ∀ x, 0 ≤ H x) {K : ℝ} (hK : 0 < K) :
    let M (l : ℕ) := (initialProductLaw (f 0) l).map
      (fun z => (Real.sqrt n)⁻¹ • ∑ i, a (z i))
    let X (z : Config n) := (Real.sqrt n)⁻¹ • ∑ i, a (b (S t z i))
    |tvDistPaper (marginalLaw S (f s) (t-s) k hk) (productLaw f t k) -
      ∫ u, max ((∫ v, H (u+v) ∂M (n-k)) - 1) 0 ∂M k| ≤
      1 + (∫ z, H z ∂M n) -
        2 * ∫ z : Config n,
          min (min (Real.exp (-pathLogRatio S f (f 0) s z))
            (Real.exp (-pathLogRatio S f (f 0) t z) * H (X z))) K
          ∂initialProductLaw (f 0) n := by
  intro M X
  let μ := initialProductLaw (f 0) n
  let L (u : processTimeInterval T) (z : Config n) :=
    Real.exp (-pathLogRatio S f (f 0) u z)
  let R (z : Config n) := L t z * H (X z)
  have hL (u : processTimeInterval T) : Measurable (L u) :=
    Real.measurable_exp.comp (zst_projection_log hf hS
      (mem_profileTimeInterval_of_mem_processTimeInterval u.2)).neg
  have hprob : IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (L s z))) :=
    (zst_projection_flow hf hS
      (mem_profileTimeInterval_of_mem_processTimeInterval s.2) t k hk).1
  have hmass := hprob.measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hmass
  have hLi : Integrable (L s) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hL s).aestronglyMeasurable
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mp (by rw [hmass]; exact ENNReal.one_ne_top)
  have hsamp : Measurable X := by
    have hsum : Measurable (fun z : Config n => ∑ i : Fin n, a (b (S t z i))) :=
      Finset.measurable_sum _ fun i _ =>
        ha.comp (hb.measurable.comp ((measurable_pi_apply i).comp (hS.measurable t)))
    exact hsum.const_smul (Real.sqrt n)⁻¹
  have hR : Measurable R := (hL t).mul (H.continuous.measurable.comp hsamp)
  have hclip := varSup_projection_overlap hLi hR.aemeasurable
    (fun _ => (Real.exp_pos _).le) (fun z => mul_nonneg (Real.exp_pos _).le (hH _)) hK
  have hmain := zst_projection_particle hf hS s.2 t.2 hb k hk a ha H
  change
    |tvDistPaper (marginalLaw S (f s) (t-s) k hk) (productLaw f t k) -
      ∫ u, max ((∫ v, H (u+v) ∂M (n-k)) - 1) 0 ∂M k| ≤
      1 + (∫ z, H z ∂M n) - 2 * ∫ z, min (L s z) (R z) ∂μ at hmain
  exact hmain.trans (by linarith [hclip])

#print axioms zst_projection_particle
#print axioms zst_projection_particle_cut

end RieszChaos.ProofsB

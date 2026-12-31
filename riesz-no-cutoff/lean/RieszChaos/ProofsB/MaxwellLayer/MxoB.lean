module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.MaxwellLayer.MxoA
public import RieszChaos.ProofsB.VarSup.OverlapDensity
public import RieszChaos.ProofsB.VarSup.OverlapTV

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

variable {N : ℕ}

/-- The initial product law of a polynomial profile is a probability measure. -/
theorem mxo_isProb_init {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f) (N : ℕ) :
    IsProbabilityMeasure (initialProductLaw (f 0) N) := by
  apply isProbabilityMeasure_initialProductLaw
  apply isProbabilityMeasure_oneParticleMeasure
  · have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
    exact hf.classical.integrable 0 h0
  · exact fun z => (hf.positive 0 ⟨le_rfl, by linarith [hf.hT]⟩ z).le
  · exact hf.initial_mass_one

/-- The path log-likelihood is measurable in the initial configuration. -/
theorem mxo_projection_log {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) :
    Measurable (pathLogRatio S f (f 0) s) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hm₀ := (hf.schwartz.contDiff 0 h0).continuous.measurable
  have hmₛ := (hf.schwartz.contDiff s hs).continuous.measurable
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (Real.measurable_log.comp (hm₀.comp (measurable_pi_apply i))).sub
    (Real.measurable_log.comp (hmₛ.comp ((measurable_pi_apply i).comp (hS.measurable s))))

/-- The reference likelihood along the particle flow is measurable. -/
theorem mxo_weight_measurable {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) {r : ℝ}
    (hr : r ∈ profileTimeInterval T) : Measurable (varSupOverlapWeight f S r) :=
  Real.measurable_exp.comp (mxo_projection_log hf hS hr).neg

/-- The corrected likelihood is measurable when the correction is jointly measurable. -/
theorem mxo_corrected_measurable {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {P : ℝ → Config N → ℝ} (hP : Measurable (Function.uncurry P))
    {r : ℝ} (hr : r ∈ profileTimeInterval T) : Measurable (varSupCorrected f S P r) := by
  have hm : Measurable (fun z => P r (S r z)) :=
    hP.comp (measurable_const.prodMk (hS.measurable r))
  exact Real.measurable_exp.comp (hm.sub (mxo_projection_log hf hS hr))


theorem mxo_likelihood_law {T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : PolyProfile T f) {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ((initialProductLaw (f 0) N).withDensity
      (fun z => ENNReal.ofReal (Real.exp (-pathLogRatio S f (f 0) t z)))).map
      (S t) = productLaw f t N := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hm0 := (hf.schwartz.contDiff 0 h0).continuous.measurable
  have hmt := (hf.schwartz.contDiff t ht).continuous.measurable
  let d₀ : Config N → ℝ := productDensity (f 0)
  let dₜ : Config N → ℝ := productDensity (f t)
  let w (Z : Config N) := ENNReal.ofReal (Real.exp (-pathLogRatio S f (f 0) t Z))
  have hd₀ : Measurable d₀ :=
    Finset.measurable_prod _ fun i _ => hm0.comp (measurable_pi_apply i)
  have hdₜ : Measurable dₜ :=
    Finset.measurable_prod _ fun i _ => hmt.comp (measurable_pi_apply i)
  have hd₀pos (Z : Config N) : 0 < d₀ Z :=
    Finset.prod_pos fun i _ => hf.positive 0 h0 (Z i)
  have hratio (Z : Config N) :
      Real.exp (-pathLogRatio S f (f 0) t Z) = dₜ (S t Z) / d₀ Z := by
    rw [pathLogRatio, Finset.sum_sub_distrib, neg_sub, Real.exp_sub, Real.exp_sum, Real.exp_sum]
    simp only [Real.exp_log (hf.positive t ht _), Real.exp_log (hf.positive 0 h0 _), d₀, dₜ,
      productDensity]
  have hw : Measurable w := by
    have he : w = fun Z => ENNReal.ofReal (dₜ (S t Z) / d₀ Z) := by
      funext Z
      exact congrArg ENNReal.ofReal (hratio Z)
    rw [he]
    exact ENNReal.measurable_ofReal.comp ((hdₜ.comp (hS.measurable t)).div hd₀)
  have hmul : (fun Z => ENNReal.ofReal (d₀ Z)) * w =
      fun Z => ENNReal.ofReal (dₜ (S t Z)) := by
    funext Z
    change ENNReal.ofReal (d₀ Z) * ENNReal.ofReal (Real.exp (-pathLogRatio S f (f 0) t Z)) = _
    rw [← ENNReal.ofReal_mul (hd₀pos Z).le, hratio, mul_comm (d₀ Z), div_mul_cancel₀ _ (hd₀pos Z).ne']
  change (((initialProductLaw (f 0) N).withDensity w).map (S t)) = productLaw f t N
  have hmeas : Measurable (fun Z => ENNReal.ofReal (d₀ Z)) :=
    ENNReal.measurable_ofReal.comp hd₀
  rw [initialProductLaw_eq_withDensity_productDensity hm0 (fun z => (hf.positive 0 h0 z).le),
    ← withDensity_mul _ hmeas hw, hmul,
    productLaw_eq_withDensity_productDensity hmt (fun z => (hf.positive t ht z).le)]
  have hvol := hS.volume_preserving_global t
  ext1 A hA
  rw [Measure.map_apply hvol.measurable hA, withDensity_apply _ (hvol.measurable hA),
    withDensity_apply _ hA]
  exact hvol.setLIntegral_comp_preimage hA (ENNReal.measurable_ofReal.comp hdₜ)

theorem mxo_projection_flow_map {T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : PolyProfile T f) {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (t : ℝ) (k : ℕ) (hk : k ≤ N) :
    let F := (initialProductLaw (f 0) N).withDensity
      (fun z => ENNReal.ofReal (Real.exp (-pathLogRatio S f (f 0) s z)))
    F.map (fun z i => S t z (Fin.castLE hk i)) = marginalLaw S (f s) (t - s) k hk := by
  intro F
  let p (z : Config N) (i : Fin k) := z (Fin.castLE hk i)
  have hp : Measurable p := measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.castLE hk i)
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hfin := (hf.schwartz.contDiff 0 h0).continuous.measurable
  have hfree₀ : ∀ᵐ z ∂initialProductLaw (f 0) N, IsCollisionFree z := by
    rw [ae_iff]
    refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero hfin)
    intro z hz
    by_contra hn
    exact hz ((isCollisionFree_iff_not_mem_collisionSet z).mpr hn)
  have hfree : ∀ᵐ z ∂F, IsCollisionFree z :=
    (withDensity_absolutelyContinuous _ _).ae_le hfree₀
  have hcompose : (S (t-s) ∘ S s) =ᵐ[F] S t := by
    filter_upwards [hfree] with z hz
    simpa only [Function.comp_apply, sub_add_cancel] using (hS.flow_add (t-s) s z hz).symm
  have hmap : F.map (S s) = productLaw f s N := mxo_likelihood_law hf hS hs
  have hflow : F.map (S t) = (productLaw f s N).map (S (t - s)) := by
    rw [← hmap, Measure.map_map (hS.measurable _) (hS.measurable _)]
    exact Measure.map_congr hcompose.symm
  change F.map (p ∘ S t) = ((productLaw f s N).map (S (t - s))).map p
  rw [← Measure.map_map hp (hS.measurable t), hflow]

theorem mxo_overlap_weighted {T : ℝ} {f : ℝ → Phase → ℝ} (hf : PolyProfile T f)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {r : ℝ} (hr : r ∈ profileTimeInterval T) [IsProbabilityMeasure (productLaw f r N)]
    {g : Config N → ℝ} (hg : Integrable g (productLaw f r N)) :
    let μ := initialProductLaw (f 0) N
    Integrable (fun z => varSupOverlapWeight f S r z * g (S r z)) μ ∧
      (∫ z, varSupOverlapWeight f S r z * g (S r z) ∂μ) = ∫ y, g y ∂productLaw f r N := by
  let _ : IsProbabilityMeasure (initialProductLaw (f 0) N) := mxo_isProb_init hf N
  exact varSup_overlap_density (mxo_weight_measurable hf hS hr) (fun _ => Real.exp_pos _)
    (hS.measurable r) (mxo_likelihood_law hf hS hr) hg

theorem mxo_overlap_tv {T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : PolyProfile T f) {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    [IsProbabilityMeasure (productLaw f s N)] [IsProbabilityMeasure (productLaw f t N)] :
    tvDistPaper (particleLaw S (f s) (t - s)) (productLaw f t N) ≤
      ∫ z, |varSupOverlapWeight f S t z - varSupOverlapWeight f S s z| ∂initialProductLaw (f 0) N := by
  let μ := initialProductLaw (f 0) N
  let L := varSupOverlapWeight f S
  let F (r : ℝ) := μ.withDensity (fun z => ENNReal.ofReal (L r z))
  have hL (r : ℝ) (hr : r ∈ profileTimeInterval T) : Measurable (L r) :=
    mxo_weight_measurable hf hS hr
  have hpos (r : ℝ) (z : Config N) : 0 ≤ L r z := (Real.exp_pos _).le
  have hmap (r : ℝ) (hr : r ∈ profileTimeInterval T) :
      (F r).map (S r) = productLaw f r N :=
    mxo_likelihood_law hf hS hr
  have hmass (r : ℝ) (hr : r ∈ profileTimeInterval T)
      (hp : IsProbabilityMeasure (productLaw f r N)) :
      Integrable (L r) μ := by
    have hu := congrArg (fun M : Measure (Config N) => M univ) (hmap r hr)
    rw [Measure.map_apply (hS.measurable r) MeasurableSet.univ, preimage_univ, hp.measure_univ] at hu
    change (μ.withDensity (fun z => ENNReal.ofReal (L r z))) univ = 1 at hu
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hu
    exact (lintegral_ofReal_ne_top_iff_integrable (hL r hr).aestronglyMeasurable
      (Eventually.of_forall (hpos r))).mp (by rw [hu]; exact ENNReal.one_ne_top)
  have hpush : (F s).map (S t) = particleLaw S (f s) (t - s) := by
    have h := mxo_projection_flow_map hf hS hs t N (le_refl N)
    have hproj : (fun Z : Config N => fun i : Fin N => Z (Fin.castLE (le_refl N) i)) = id := by
      funext Z i
      simp
    have he : (fun z : Config N => fun i : Fin N => S t z (Fin.castLE (le_refl N) i)) =
        S t := by
      funext z i
      simp
    simpa only [marginalLaw, firstKMarginal, he, hproj, Measure.map_id, F, L, μ, varSupOverlapWeight] using h
  let _ : IsProbabilityMeasure (particleLaw S (f s) (t-s)) := by
    constructor
    change ((productLaw f s N).map (S (t-s))) univ = 1
    rw [Measure.map_apply (hS.measurable (t-s)) MeasurableSet.univ, preimage_univ, measure_univ]
  obtain ⟨A, hA, hTV⟩ := exists_measurableSet_abs_measureReal_sub_eq_tvDistPaper
    (particleLaw S (f s) (t - s)) (productLaw f t N)
  let B := S t ⁻¹' A
  have hB : MeasurableSet B := hS.measurable t hA
  have hreal (r : ℝ) (hr : r ∈ profileTimeInterval T) :
      (F r).real B = ∫ z in B, L r z ∂μ := by
    change (μ.withDensity (fun z => ENNReal.ofReal (L r z))).real B = _
    rw [measureReal_def, withDensity_apply _ hB,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hpos r)) (hL r hr).aestronglyMeasurable]
  have his := hmass s hs inferInstance
  have hit := hmass t ht inferInstance
  have hdiff := hit.sub his
  rw [← hTV, ← hpush, ← hmap t ht,
    map_measureReal_apply (hS.measurable t) hA, map_measureReal_apply (hS.measurable t) hA]
  change |(F s).real B - (F t).real B| ≤ ∫ z, |L t z - L s z| ∂μ
  rw [hreal s hs, hreal t ht, abs_sub_comm, ← integral_sub hit.integrableOn his.integrableOn]
  exact abs_integral_le_integral_abs.trans
    (setIntegral_le_integral hdiff.abs (Eventually.of_forall fun _ => abs_nonneg _))

end RieszChaos.ProofsB.Mxw

module

public import RieszChaos.ProofsB.Zero.ZovSelf
public import RieszChaos.ProofsB.VarSup.OverlapDensity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace RieszChaos.ProofsB

theorem zov_zero_mem {T : ℝ} (hT : 0 < T) : (0 : ℝ) ∈ profileTimeInterval T :=
  ⟨le_rfl, by linarith⟩

/-- Likelihood change of variables for a level density `F` with field `E`. -/
theorem zov_likelihood_law {T : ℝ} {F : ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    (hF : ZovLevel T F E) {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ((initialProductLaw (F 0) N).withDensity
      (fun z => ENNReal.ofReal (Real.exp (-pathLogRatio S F (F 0) t z)))).map
      (S t) = productLaw F t N := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := zov_zero_mem hF.hT
  have hm0 := (zov_cont_slice hF h0).measurable
  have hmt := (zov_cont_slice hF ht).measurable
  let d₀ : Config N → ℝ := productDensity (F 0)
  let dₜ : Config N → ℝ := productDensity (F t)
  let w (Z : Config N) := ENNReal.ofReal (Real.exp (-pathLogRatio S F (F 0) t Z))
  have hd₀ : Measurable d₀ :=
    Finset.measurable_prod _ fun i _ => hm0.comp (measurable_pi_apply i)
  have hdₜ : Measurable dₜ :=
    Finset.measurable_prod _ fun i _ => hmt.comp (measurable_pi_apply i)
  have hd₀pos (Z : Config N) : 0 < d₀ Z :=
    Finset.prod_pos fun i _ => zov_pos hF h0 (Z i)
  have hratio (Z : Config N) :
      Real.exp (-pathLogRatio S F (F 0) t Z) = dₜ (S t Z) / d₀ Z := by
    rw [pathLogRatio, Finset.sum_sub_distrib, neg_sub, Real.exp_sub, Real.exp_sum, Real.exp_sum]
    simp only [Real.exp_log (zov_pos hF ht _), Real.exp_log (zov_pos hF h0 _), d₀, dₜ,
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
    change ENNReal.ofReal (d₀ Z) * ENNReal.ofReal (Real.exp (-pathLogRatio S F (F 0) t Z)) = _
    rw [← ENNReal.ofReal_mul (hd₀pos Z).le, hratio, mul_comm (d₀ Z), div_mul_cancel₀ _ (hd₀pos Z).ne']
  change (((initialProductLaw (F 0) N).withDensity w).map (S t)) = productLaw F t N
  have hmeas : Measurable (fun Z => ENNReal.ofReal (d₀ Z)) :=
    ENNReal.measurable_ofReal.comp hd₀
  rw [initialProductLaw_eq_withDensity_productDensity hm0 (fun z => (zov_pos hF h0 z).le),
    ← withDensity_mul _ hmeas hw, hmul,
    productLaw_eq_withDensity_productDensity hmt (fun z => (zov_pos hF ht z).le)]
  have hvol := hS.volume_preserving_global t
  ext1 A hA
  rw [Measure.map_apply hvol.measurable hA, withDensity_apply _ (hvol.measurable hA),
    withDensity_apply _ hA]
  exact hvol.setLIntegral_comp_preimage hA (ENNReal.measurable_ofReal.comp hdₜ)

theorem zov_projection_log {T : ℝ} {F : ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    (hF : ZovLevel T F E) {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Measurable (pathLogRatio S F (F 0) s) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := zov_zero_mem hF.hT
  have hm₀ := (zov_cont_slice hF h0).measurable
  have hmₛ := (zov_cont_slice hF hs).measurable
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (Real.measurable_log.comp (hm₀.comp (measurable_pi_apply i))).sub
    (Real.measurable_log.comp (hmₛ.comp ((measurable_pi_apply i).comp (hS.measurable s))))

theorem zov_projection_flow_map {T : ℝ} {F : ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    (hF : ZovLevel T F E) {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (t : ℝ) (k : ℕ) (hk : k ≤ N) :
    let G := (initialProductLaw (F 0) N).withDensity
      (fun z => ENNReal.ofReal (Real.exp (-pathLogRatio S F (F 0) s z)))
    G.map (fun z i => S t z (Fin.castLE hk i)) = marginalLaw S (F s) (t - s) k hk := by
  intro G
  let p (z : Config N) (i : Fin k) := z (Fin.castLE hk i)
  have hp : Measurable p := measurable_pi_iff.mpr fun i => measurable_pi_apply (Fin.castLE hk i)
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := zov_zero_mem hF.hT
  have hfin := (zov_cont_slice hF h0).measurable
  have hfree₀ : ∀ᵐ z ∂initialProductLaw (F 0) N, IsCollisionFree z := by
    rw [ae_iff]
    refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero hfin)
    intro z hz
    by_contra hn
    exact hz ((isCollisionFree_iff_not_mem_collisionSet z).mpr hn)
  have hfree : ∀ᵐ z ∂G, IsCollisionFree z :=
    (withDensity_absolutelyContinuous _ _).ae_le hfree₀
  have hcompose : (S (t-s) ∘ S s) =ᵐ[G] S t := by
    filter_upwards [hfree] with z hz
    simpa only [Function.comp_apply, sub_add_cancel] using (hS.flow_add (t-s) s z hz).symm
  have hmap : G.map (S s) = productLaw F s N := zov_likelihood_law hF hS hs
  have hflow : G.map (S t) = (productLaw F s N).map (S (t - s)) := by
    rw [← hmap, Measure.map_map (hS.measurable _) (hS.measurable _)]
    exact Measure.map_congr hcompose.symm
  change G.map (p ∘ S t) = ((productLaw F s N).map (S (t - s))).map p
  rw [← Measure.map_map hp (hS.measurable t), hflow]

theorem zov_weight_measurable {T : ℝ} {F : ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    (hF : ZovLevel T F E) {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {r : ℝ} (hr : r ∈ profileTimeInterval T) : Measurable (varSupOverlapWeight F S r) :=
  Real.measurable_exp.comp (zov_projection_log hF hS hr).neg

theorem zov_corrected_measurable {T : ℝ} {F : ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    (hF : ZovLevel T F E) {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {P : ℝ → Config N → ℝ} (hP : Measurable (Function.uncurry P))
    {r : ℝ} (hr : r ∈ profileTimeInterval T) : Measurable (varSupCorrected F S P r) := by
  have hm : Measurable (fun z => P r (S r z)) :=
    hP.comp (measurable_const.prodMk (hS.measurable r))
  exact Real.measurable_exp.comp (hm.sub (zov_projection_log hF hS hr))

theorem zov_overlap_weighted {T : ℝ} {F : ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    (hF : ZovLevel T F E) {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {r : ℝ} (hr : r ∈ profileTimeInterval T) [IsProbabilityMeasure (productLaw F r N)]
    {g : Config N → ℝ} (hg : Integrable g (productLaw F r N)) :
    let μ := initialProductLaw (F 0) N
    Integrable (fun z => varSupOverlapWeight F S r z * g (S r z)) μ ∧
      (∫ z, varSupOverlapWeight F S r z * g (S r z) ∂μ) = ∫ y, g y ∂productLaw F r N := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := zov_zero_mem hF.hT
  let _ : IsProbabilityMeasure (initialProductLaw (F 0) N) :=
    isProbabilityMeasure_initialProductLaw (zov_isProb_oneParticle hF h0)
  exact varSup_overlap_density (zov_weight_measurable hF hS hr) (fun _ => Real.exp_pos _)
    (hS.measurable r) (zov_likelihood_law hF hS hr) hg

end RieszChaos.ProofsB

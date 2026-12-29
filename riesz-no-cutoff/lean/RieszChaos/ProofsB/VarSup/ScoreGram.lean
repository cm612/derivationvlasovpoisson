module

public import RieszChaos.ProofsB.VarSup.LocalGap
public import RieszChaos.ProofsB.VarSup.LocalPropagator

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory

private theorem score_vlasov_integral {f : ℝ → Phase → ℝ} {t : ℝ}
    (hm : Measurable (f t)) (hp : ∀ z, 0 < f t z) (q : Phase → ℝ) :
    ∫ z, q z ∂(vlasovMeasure f t) = ∫ z, q z * f t z := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) q]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    dsimp only
    rw [ENNReal.toReal_ofReal (hp z).le, smul_eq_mul, mul_comm]

private theorem score_gram_entry {μ : Measure Phase} {ell : ℕ}
    (v : Fin ell → Lp ℝ 2 μ) (p : Phase → Fin ell → ℝ)
    (hv : ∀ i, (v i : Phase → ℝ) =ᵐ[μ] fun z => p z i) (i j : Fin ell) :
    varSupGram v i j = ∫ z, p z i * p z j ∂μ := by
  rw [varSupGram, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv i, hv j] with z hi hj
  rw [hi, hj, Real.inner_apply]

/-- The Fisher matrix at physical time agrees with the Gram matrix in the initial frame. -/
theorem varSup_time_gram {α T : ℝ} {f : ℝ → Phase → ℝ}
    [IsProbabilityMeasure (vlasovMeasure f 0)] (D : LinearisedPropagatorData α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (hm : Measurable (f t))
    (hp : ∀ z, 0 < f t z) {ell : ℕ} (g : ParameterSpace ell → Phase → ℝ)
    (a : ℝ) (η : ParameterSpace ell) (he : g η = f t)
    (hs : ∀ i, Measurable (fun z => fisherScore g a η z i))
    (v : Fin ell → Lp ℝ 2 (vlasovMeasure f 0))
    (hv : ∀ i, (v i : Phase → ℝ) =ᵐ[vlasovMeasure f 0]
      fun z => fisherScore g a η (D.Φ t 0 z) i) :
    fisherMatrix g a η = varSupGram v := by
  ext i j
  rw [score_gram_entry v (fun z => fisherScore g a η (D.Φ t 0 z)) hv]
  have hf := D.frame.pushes_measure t ht
  let q (z : Phase) := fisherScore g a η z i * fisherScore g a η z j
  have hq : Measurable q := (hs i).mul (hs j)
  change (∫ z, q z * g η z) = ∫ z, q (D.Φ t 0 z) ∂(vlasovMeasure f 0)
  rw [← integral_map_of_stronglyMeasurable hf.measurable hq.stronglyMeasurable,
    hf.map_eq, score_vlasov_integral hm hp, he]

/-- The initial Fisher matrix is the Gram matrix of the centred grid bumps. -/
theorem varSup_initial_gram {f : ℝ → Phase → ℝ} [IsProbabilityMeasure (vlasovMeasure f 0)]
    {m : ℕ} (g : ParameterSpace (varSupDim m) → Phase → ℝ)
    (a : ℝ) (η : ParameterSpace (varSupDim m))
    (hm : Measurable (f 0)) (hp : ∀ z, 0 < f 0 z) (he : g η = f 0)
    (hs : ∀ i z, fisherScore g a η z i = varSupBumpAt m (varSupSite m i) z -
      ∫ w, varSupBumpAt m (varSupSite m i) w ∂(vlasovMeasure f 0)) :
    fisherMatrix g a η = varSupGram (varSupGridLp (vlasovMeasure f 0) m) := by
  have hv (i : Fin (varSupDim m)) :
      (varSupGridLp (vlasovMeasure f 0) m i : Phase → ℝ) =ᵐ[vlasovMeasure f 0]
        fun z => fisherScore g a η z i := by
    filter_upwards [varSup_bump_coe (vlasovMeasure f 0) m (varSupSite m i)] with z hz
    exact hz.trans (hs i z).symm
  ext i j
  rw [score_gram_entry _ (fisherScore g a η) hv]
  change (∫ z, fisherScore g a η z i * fisherScore g a η z j * g η z) = _
  rw [score_vlasov_integral hm hp, he]

/-- The initial Gram identity when the bump means are supplied as integrals against the density. -/
theorem varSup_initial_gram_density {f : ℝ → Phase → ℝ}
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {m : ℕ} (g : ParameterSpace (varSupDim m) → Phase → ℝ)
    (a : ℝ) (η : ParameterSpace (varSupDim m))
    (hm : Measurable (f 0)) (hp : ∀ z, 0 < f 0 z) (he : g η = f 0)
    (hs : ∀ i z, fisherScore g a η z i = varSupBumpAt m (varSupSite m i) z -
      ∫ w, varSupBumpAt m (varSupSite m i) w * g η w) :
    fisherMatrix g a η = varSupGram (varSupGridLp (vlasovMeasure f 0) m) := by
  refine varSup_initial_gram g a η hm hp he (fun i z => ?_)
  rw [hs i z, score_vlasov_integral hm hp, he]

end RieszChaos.ProofsB

module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrExtMean
public import ChaosF.Section7.Proofs.ArrExtChange
public import ChaosF.Section7.Proofs.ArrExtConfidence
public import ChaosF.Section7.Proofs.ArrWeightedMainTail

/-! # Concentration of the exterior impulse averaged over receivers -/

@[expose] public section
namespace ChaosF.Proofs

open MeasureTheory Set

private lemma arr_ext_average_prob {N : ℕ} {E : Env} {I : Step N} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (b : Bool) :
    IsProbabilityMeasure (RepulsiveChaos.markLaw E.f (I.from' b)) :=
  (dns_markLaw_facts hE.data.toDensData _ (miss_padded hE ht (miss_from_mem ht b))).1

private lemma arr_ext_average_properties {N : ℕ} {E : Env} {I : Step N} {pad Cf cf : ℝ}
    (hn : 2 ≤ N) (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hh : 0 < I.h)
    (b : Bool) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (J : Finset (Fin N)) :
    let μ := RepulsiveChaos.markLaw E.f (I.from' b)
    let F (Z : Config N) := ∫ x, arr_ext_A E I b χ J Z x ∂μ
    Measurable F ∧ (∃ M, ∀ Z, |F Z| ≤ M) ∧
      (∫ Z, F Z ∂productLaw E.f (I.from' b) N) =
        ∫ x, (∫ Z, arr_ext_A E I b χ J Z x ∂productLaw E.f (I.from' b) N) ∂μ := by
  intro μ F
  have : IsProbabilityMeasure μ := arr_ext_average_prob hE ht b
  have : IsProbabilityMeasure (productLaw E.f (I.from' b) N) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin N => μ))
  obtain ⟨hm, ⟨M, hM⟩, hnonneg⟩ := arr_ext_meas hn hE ht hh b χ hχ J
  have hint : Integrable (fun p : Config N × Phase => arr_ext_A E I b χ J p.1 p.2)
      ((productLaw E.f (I.from' b) N).prod μ) :=
    Integrable.mono' (integrable_const M) hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hM p.1 p.2)
  refine ⟨(hm.stronglyMeasurable.integral_prod_right (ν := μ)).measurable, ⟨M, ?_⟩,
    integral_integral_swap hint⟩
  intro Z
  rw [abs_of_nonneg (integral_nonneg (hnonneg Z))]
  simpa using integral_mono_of_nonneg (Filter.Eventually.of_forall (hnonneg Z))
    (integrable_const (μ := μ) M)
    (Filter.Eventually.of_forall fun x => (le_abs_self _).trans (hM Z x))

theorem arr_ext_average_mean (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {N : ℕ}, 2 ≤ N → ∀ (E : Env) (I : Step N),
      E.Good pad Cf cf → E.T = T → I.InTime E.T →
      charge N ≤ I.h → I.h ≤ 1 → charge N ≤ dPlus I.h N → dPlus I.h N ≤ 1 →
      ∀ (b : Bool) (J : Finset (Fin N)),
        (∫ Z, (∫ x, arr_ext_A E I b χ J Z x ∂RepulsiveChaos.markLaw E.f (I.from' b))
          ∂productLaw E.f (I.from' b) N) ≤ D * logScale N ^ 3 * Real.sqrt (charge N * I.h) := by
  obtain ⟨D,hD,hmean⟩ := arr_ext_mean χ hχ T pad Cf cf
  refine ⟨D,hD,?_⟩
  intro N hn E I hE hT ht hq hh hqd hd b J
  have hnp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hp : 0 < I.h := (inv_pos.mpr hnp).trans_le hq
  let μ := RepulsiveChaos.markLaw E.f (I.from' b)
  have : IsProbabilityMeasure μ := arr_ext_average_prob hE ht b
  have hswap := (arr_ext_average_properties hn hE ht hp b χ hχ J).2.2
  rw [hswap]
  obtain ⟨_, _, hnonneg⟩ := arr_ext_meas hn hE ht hp b χ hχ J
  simpa using integral_mono_of_nonneg
    (μ := μ) (Filter.Eventually.of_forall fun x => integral_nonneg fun Z => hnonneg Z x)
    (integrable_const (D * logScale N ^ 3 * Real.sqrt (charge N * I.h)))
    (Filter.Eventually.of_forall (hmean hn E I hE hT ht hq hh hqd hd b J))

theorem arr_ext_average (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ {N : ℕ}, n ≤ N → 2 ≤ N → ∀ (E : Env) (I : Step N),
      E.Good pad Cf cf → E.T = T → I.InTime E.T → charge N ≤ I.h →
      I.h ≤ sch1 N → I.h ≤ 1 → charge N ≤ dPlus I.h N → dPlus I.h N ≤ 1 →
      ∀ (b : Bool) (J : Finset (Fin N)), SampleGood a 1 (productLaw E.f (I.from' b) N)
        {Z | (∫ x, arr_ext_A E I b χ J Z x ∂RepulsiveChaos.markLaw E.f (I.from' b)) ≤
          C * logScale N ^ 3 * Real.sqrt (charge N * I.h)} := by
  obtain ⟨C,hC,hchange⟩ := arr_ext_change χ hχ T pad Cf cf
  obtain ⟨D,hD,hmean⟩ := arr_ext_average_mean χ hχ T pad Cf cf
  obtain ⟨K,hK,n,hconf⟩ := arr_ext_confidence a C D ha hC hD
  refine ⟨K,hK,n,?_⟩
  intro N hN hn E I hE hT ht hq hsch hh hqd hd b J
  have hnp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hp : 0 < I.h := (inv_pos.mpr hnp).trans_le hq
  let μ := RepulsiveChaos.markLaw E.f (I.from' b)
  let ν := productLaw E.f (I.from' b) N
  let F (Z : Config N) := ∫ x, arr_ext_A E I b χ J Z x ∂μ
  have : IsProbabilityMeasure μ := arr_ext_average_prob hE ht b
  let t := (a+2)*likelihoodScale N
  let B := C * charge N * I.h
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hC.le (inv_pos.mpr hnp).le) hp.le
  obtain ⟨ht₁,hexp,hsize⟩ := hconf N hN I.h hq hsch
  obtain ⟨hFm,hFb,_⟩ := arr_ext_average_properties hn hE ht hp b χ hχ J
  have htail := arr_weighted_main_tail μ (fun _ => B) hB (sq_nonneg B) ht₁
    (fun _ => ⟨hB,le_rfl⟩) (integrable_const (B ^ 2)) (by simp) N F hFm hFb
    (hchange hn E I hE hT ht hp b J)
  have hlevel : (∫ Z, F Z ∂ν) + 16*(Real.sqrt (t*((N:ℝ)*B^2))+t*B) ≤
      K * logScale N ^ 3 * Real.sqrt (charge N * I.h) :=
    (add_le_add (hmean hn E I hE hT ht hq hh hqd hd b J) le_rfl).trans hsize
  refine ⟨measurableSet_le hFm measurable_const, ?_⟩
  rw [one_mul]
  refine (measure_mono (t := {Z | (∫ Y, F Y ∂ν) + 16*(Real.sqrt (t*((N:ℝ)*B^2))+t*B) < F Z})
    (fun Z hZ => hlevel.trans_lt (lt_of_not_ge hZ))).trans ?_
  exact htail.trans (ENNReal.ofReal_le_ofReal (by simpa [neg_mul] using hexp))

end ChaosF.Proofs

module

public import RieszChaos.ProofsB.VariantSub.TVFromAverages

/-! # Quadratically summable posterior means select one smooth short-time datum -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Topology ENNReal

theorem fixed_short_upper_selection {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {T c : ℝ} {χ : ℝ → ℝ}
    (hT : 0<T) (hc : 0<c) (t : ℕ→ℝ) (s : ℕ→ℕ) (hs : StrictMono s)
    (ht : ∀ j,t (s j) ∈ fixedTimeInterval T) (hN : ∀ j,2≤s j)
    (x : Ω→FixedDatumRaw) (hx : ∀ᵐ p ∂μ,IsSmoothFixedDatum T (x p))
    (hm : ∀ j choice,Measurable (fun p=>ENNReal.ofReal
      (fixedAffinity (s j) choice (fixedDatumFlows (x p) (s j)) (fixedDatumProfile (x p)) (t (s j)))))
    (hb : ∀ᶠ j in atTop,∀ choice,
      (∫⁻ p,ENNReal.ofReal
        (fixedAffinity (s j) choice (fixedDatumFlows (x p) (s j)) (fixedDatumProfile (x p)) (t (s j))) ∂μ) ≤
      ENNReal.ofReal (2*Real.exp (-(c*((j:ℝ)+1)^2)))) :
    ∃ d : FixedDatumRaw,∃ s' : ℕ→ℕ, IsSmoothFixedDatum T d ∧ StrictMono s' ∧
      ∀ choice : FixedQChoice,ShortTVLimitOneAlong t s' choice d := by
  have hC : ∀ᶠ j : ℕ in atTop,Real.log 2 ≤ c*((j:ℝ)+1) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.log 2/c)] with j hj
    have H := (div_le_iff₀ hc).mp hj
    nlinarith
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hb.and hC)
  let s' (j : ℕ) := s (n+j)
  have hs' : StrictMono s' := fun _ _ h=>hs (Nat.add_lt_add_left h n)
  let A (j : ℕ) (i : FixedQChoice) (p : Ω) :=
    ENNReal.ofReal (fixedAffinity (s' j) i (fixedDatumFlows (x p) (s' j)) (fixedDatumProfile (x p)) (t (s' j)))
  have hAvg (j : ℕ) (i : FixedQChoice) : (∫⁻ p,A j i p ∂μ) ≤ ENNReal.ofReal (((1:ℝ)/2)^j) := by
    obtain ⟨h,hc'⟩ := hn (n+j) (by omega)
    refine (h i).trans (ENNReal.ofReal_le_ofReal ?_)
    have hx : (j:ℝ)+1≤((n+j:ℕ):ℝ)+1 := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hy := mul_le_mul hx hc' (Real.log_pos (by norm_num : (1:ℝ)<2)).le
      (show 0≤((n+j:ℕ):ℝ)+1 by positivity)
    have he : Real.exp (-(c*(((n+j:ℕ):ℝ)+1)^2)) ≤ Real.exp (-(((j:ℝ)+1)*Real.log 2)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hy])
    refine (mul_le_mul_of_nonneg_left he (by norm_num)).trans_eq ?_
    rw [Real.exp_neg,mul_comm ((j:ℝ)+1),Real.exp_mul,Real.exp_log (by norm_num : (0:ℝ)<2),
      Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_natCast,Real.rpow_one,one_div,inv_pow]
    field_simp
  have hae (i : FixedQChoice) : ∀ᵐ p ∂μ,Tendsto (fun j=>A j i p) atTop (𝓝 0) :=
    dense_ae_tendsto_of_dyadic_budget μ (fun j=>A j i) id strictMono_id
      (fun j=>hm (n+j) i) (fun j=>hAvg j i)
  obtain ⟨p,hp,hlim⟩ := (hx.and (ae_all_iff.mpr hae)).exists
  refine ⟨x p,s',hp,hs',fun choice=>?_⟩
  have hv := smoothFixedDatum_to_variant hp χ
  have hAff : Tendsto (fun j=>variantDatumAffinity (variantDatumOfFixed (x p)) (s' j) choice (t (s' j)))
      atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hlim choice)
    simpa [A,Function.comp_def,variantDatumAffinity,fixedAffinity,rnAffinityReal,ENNReal.toReal_ofReal,
      ENNReal.toReal_nonneg] using h
  unfold ShortTVLimitOneAlong
  have heq : (fun j=>fixedTVLaw (s' j) choice (x p) (t (s' j))) =
      (fun j=>variantDatumTV (variantDatumOfFixed (x p)) (s' j) choice (t (s' j))) := by
    funext j
    unfold fixedTVLaw fixedTVLawOf variantDatumTV variantDatumParticleLaw variantDatumReferenceLaw
    simp only [variantDatumInitial_ofFixed,variantDatumProfile_ofFixed,variantDatumFlows_ofFixed,hp.initial_eq]
  rw [heq]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g:=fun j=>1-variantDatumAffinity (variantDatumOfFixed (x p)) (s' j) choice (t (s' j))) (h:=fun _=>1)
  · simpa using tendsto_const_nhds.sub hAff
  · exact tendsto_const_nhds
  · exact Eventually.of_forall fun j=>variant_one_sub_affinity_le_tv (hv.toFinite 6) (hN (n+j)) (ht (n+j)) choice
  · exact Eventually.of_forall fun j=>by
      rw [←congrFun heq j]
      exact fixedTVLaw_le_one _ hp.toFixedDatumCore choice _ (ht (n+j))

end RieszChaos.ProofsB

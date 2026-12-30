module

public import RieszChaos.ProofsB.Dense.SummableTimes

/-! # Category-to-probability transfer for the dense perturbation theorem -/

@[expose] public section
namespace RieszChaos
open Filter Set MeasureTheory
open scoped ENNReal Topology

/-- Monotonicity in the actual likelihood-ratio threshold for probability
laws. No sign condition on the normalizing scale is needed here. -/
theorem dense_ratio_threshold_mono {N k : ℕ} (hk : k≤N)
    (choice : FixedQChoice) (S : ℝ→Config N→Config N) (f : ℝ→Phase→ℝ)
    (r t x y : ℝ) (hxy : x≤y) [IsProbabilityMeasure (marginalLaw S (f 0) t k hk)] :
    denseMarginalRatioEventProbability choice N k S f r t x ≤
      denseMarginalRatioEventProbability choice N k S f r t y := by
  rw [denseMarginalRatioEventProbability_of_le hk,denseMarginalRatioEventProbability_of_le hk]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact measure_mono (fun z hz => hz.trans hxy)

noncomputable def dense_selected_bad (k : ℕ → ℕ) (r : ℕ → ℝ)
    (X : CbSmoothProfile → FixedDatumRaw) (u : CbSmoothProfile)
    (choice : FixedQChoice) (N j : ℕ) (t : ℝ) : ℝ :=
  denseMarginalRatioEventProbability choice N (k N) (fixedDatumFlows (X u) N)
    (fixedDatumProfile (X u)) (r N) t j

/-- Once the closed finite conditions are achieved, the same selected
counts work for both reference laws, all listed times and almost every
time. Openness applies to the sufficient good sets, not to the events
with a likelihood threshold. -/
theorem dense_category_from_good_sets [BaireSpace CbSmoothProfile]
    (A T : ℝ) (k : ℕ → ℕ) (r : ℕ → ℝ) (D : Set ℝ)
    (X : CbSmoothProfile → FixedDatumRaw) (τ : ℕ → ℝ)
    (hk : ∀ N, k N≤N)
    (hData : ∀ u ∈ profileOA A, IsSmoothFixedDatum T (X u))
    (hτ : D⊆range τ)
    (Good : ℕ → ℕ → Set CbSmoothProfile)
    (ho : ∀ j N, IsOpen (Good j N))
    (hSub : ∀ j N, Good j N⊆profileOA A)
    (hd : ∀ j, IsDenseSubset (⋃ N > j, Good j N) (profileOA A))
    (hPoint : ∀ j N u, u∈Good j N → ∀ i≤j, ∀ choice : FixedQChoice,
      dense_selected_bad k r X u choice N j (τ i) ≤ ((1:ℝ)/2)^j)
    (hMeas : ∀ j N u, u∈Good j N → ∀ choice : FixedQChoice,
      Measurable (fun t=> ENNReal.ofReal (dense_selected_bad k r X u choice N j t)))
    (hInt : ∀ j N u, u∈Good j N → ∀ choice : FixedQChoice,
      (∫⁻ t, ENNReal.ofReal (dense_selected_bad k r X u choice N j t)
        ∂(volume.restrict (Ioc (0:ℝ) T))) ≤ ENNReal.ofReal (((1:ℝ)/2)^j)) :
    CorDenseDenseGdelta T k r D X A := by
  obtain ⟨G,hG,hDense,hSel⟩ :=
    dense_baire_selection (isOpen_profileOA A) Good ho hSub hd
  refine ⟨G,hG,hDense,?_⟩
  intro u hu
  obtain ⟨j,s,hj,hs,hGood⟩ := hSel u hu
  have hDatum := hData u (hDense.1 hu)
  let μ := volume.restrict (Ioc (0:ℝ) T)
  have hAll (choice : FixedQChoice) :
      ∀ᵐ t ∂μ, Tendsto (fun q=>dense_selected_bad k r X u choice (s q) (j q) t) atTop (𝓝 0) := by
    let g := fun q t=>ENNReal.ofReal (dense_selected_bad k r X u choice (s q) (j q) t)
    have H := dense_ae_tendsto_of_dyadic_budget μ g j hj
      (fun q=>hMeas (j q) (s q) u (hGood q).2 choice)
      (fun q=>hInt (j q) (s q) u (hGood q).2 choice)
    filter_upwards [H] with t ht
    have H := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    have he (q : ℕ) : (g q t).toReal = dense_selected_bad k r X u choice (s q) (j q) t :=
      ENNReal.toReal_ofReal (denseMarginalRatioEventProbability_nonneg choice _ _ _ _ _ _ _)
    simpa only [Function.comp_def,he,ENNReal.toReal_zero] using H
  have hstep (choice : FixedQChoice) (t : ℝ) (x : ℝ)
      (h : Tendsto (fun q=>dense_selected_bad k r X u choice (s q) (j q) t) atTop (𝓝 0)) :
      Tendsto (fun q=>denseMarginalRatioEventProbability choice (s q) (k (s q))
        (fixedDatumFlows (X u) (s q)) (fixedDatumProfile (X u)) (r (s q)) t x) atTop (𝓝 0) := by
    have hJ : Tendsto (fun q=>(j q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hj.tendsto_atTop
    refine squeeze_zero' (Eventually.of_forall (fun q=>denseMarginalRatioEventProbability_nonneg
      choice _ _ _ _ _ _ _)) ?_ h
    filter_upwards [hJ.eventually_ge_atTop x] with q hx
    letI : IsProbabilityMeasure
      (particleLaw (fixedDatumFlows (X u) (s q)) ((fixedDatumProfile (X u)) 0) t) :=
      hDatum.toFixedDatumCore.particleLaw_isProbability_profile (s q) t
    letI := isProbabilityMeasure_marginalLaw (hk (s q)) (fixedDatumFlows (X u) (s q))
      ((fixedDatumProfile (X u)) 0) t
    exact dense_ratio_threshold_mono (hk (s q)) choice _ _ _ _ _ _ hx
  refine ⟨s,hs,?_ ,?_⟩
  · intro t ht choice x
    obtain ⟨i,rfl⟩ := hτ ht
    apply hstep
    have hgeom : Tendsto (fun q : ℕ=>((1:ℝ)/2)^(j q)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hj.tendsto_atTop
    refine squeeze_zero' (Eventually.of_forall (fun q=>denseMarginalRatioEventProbability_nonneg
      choice _ _ _ _ _ _ _)) ?_ hgeom
    filter_upwards [hj.tendsto_atTop.eventually_ge_atTop i] with q hq
    exact hPoint (j q) (s q) u (hGood q).2 i hq choice
  · have ha := ae_all_iff.mpr hAll
    filter_upwards [ha] with t ht choice x
    exact hstep choice t x (ht choice)

end RieszChaos

module

public import RieszChaos.ProofsB.Dense.LocalAffinitySelection
public import RieszChaos.ProofsB.Dense.GoodSetsFromDecay

/-! # The residual-set step uses only affinity continuity and local decay -/

@[expose] public section
namespace RieszChaos
open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- Both continuity assumptions are on affinities, not threshold events.
In particular the moving threshold does not need a no-atom argument. -/
theorem dense_category_from_affinity_decay_on_times_ae {A T : ℝ} {k : ℕ→ℕ} {r : ℕ→ℝ}
    {D : Set ℝ} {X : CbSmoothProfile → FixedDatumRaw} (τ : ℕ→ℝ)
    (hτ : range τ = D) (hD : D ⊆ Ioc (0:ℝ) T) (hk : ∀ N, k N≤N)
    (hr₁ : ∀ᶠ N in atTop, 1 ≤ r N)
    (hdata : ∀ u ∈ profileOA (A+1), IsSmoothFixedDatum T (X u))
    (hpoint : ∀ N choice i, ContinuousOn (fun u=>denseProfileAffinity k X u N choice (τ i))
      (profileOA A))
    (htime : ∀ j N choice, ContinuousOn (fun u=>
      ∫ t in Ioc (0:ℝ) T, min 1 (Real.exp (j*r N)*denseProfileAffinity k X u N choice t))
      (profileOA A))
    (hmeas : ∀ u ∈ profileOA A, ∀ N choice,
      AEMeasurable (denseProfileAffinity k X u N choice) (volume.restrict (Ioc (0:ℝ) T)))
    (h : DenseLocalScaledDecay A T k r D X) : CorDenseDenseGdelta T k r D X A := by
  have hr : ∀ᶠ N in atTop, 0 < r N := hr₁.mono fun _ h => lt_of_lt_of_le zero_lt_one h
  let a := denseProfileAffinity k X
  let G := dense_affinity_good A T r τ a
  letI : BaireSpace CbSmoothProfile := dense_profile_baire
  have hp (j N : ℕ) : IsOpen (G j N) :=
    dense_affinity_good_open A T r τ a j N (fun i c=>hpoint N c i) (htime j N)
  have hSub (j N : ℕ) : G j N ⊆ profileOA A :=
    dense_affinity_good_subset A T r τ a j N
  have hDens : ∀ j, IsDenseSubset (⋃ N > j, G j N) (profileOA A) := by
    apply dense_affinity_good_density
    intro u hu V hV huV
    let W := (fun q : CbSmoothProfile => u+q) ⁻¹' (V∩profileOA A)
    have hW : IsOpen W := (hV.inter (isOpen_profileOA A)).preimage (continuous_const.add continuous_id)
    have hW0 : (0:CbSmoothProfile)∈W := by simpa [W] using And.intro huV hu
    obtain ⟨W',ν,s,_,_,hWW,_,hν,hνW,hs,hde⟩ := h u hu W hW hW0
    letI : IsProbabilityMeasure ν := hν
    obtain ⟨v,hv,hvdec⟩ := (hνW.and hde).exists
    have hmem : u+v ∈ V∩profileOA A := hWW hv
    refine ⟨u+v,hmem.1,s,hs,?_⟩
    apply dense_good_sets_from_scaled_decay_ae A T r τ a (u+v) hmem.2 s
      ((hs.tendsto_atTop.eventually hr).mono fun _ hh=>hh.le)
      (dense_profile_affinity_nonneg _ _ _) (fun j c=>hmeas (u+v) hmem.2 (s j) c)
      (fun i c=>hvdec.1 (τ i) (hτ ▸ mem_range_self i) c)
    intro c
    exact hvdec.2.mono fun _ hh=>hh c
  obtain ⟨Residual,hRes,hResD,hchoose⟩ := dense_baire_selection (isOpen_profileOA A) G hp hSub hDens
  refine ⟨Residual,hRes,hResD,?_⟩
  intro u hu
  have hU := hResD.1 hu
  have hx := hdata u (show cbNorm16 u < A+1 from (show cbNorm16 u < A from hU).trans (by linarith))
  obtain ⟨j,s,hj,hs,hG⟩ := hchoose u hu
  let clip (c : FixedQChoice) (q : ℕ) (t : ℝ) := min 1
    (Real.exp ((j q:ℝ)*r (s q))*a u (s q) c t)
  have hn (c q t) : 0 ≤ clip c q t :=
    le_min zero_le_one (mul_nonneg (Real.exp_nonneg _) (dense_profile_affinity_nonneg _ _ _ _ _ _))
  have hClm (c q) : AEMeasurable (clip c q) (volume.restrict (Ioc (0:ℝ) T)) :=
    aemeasurable_const.min ((hmeas u hU (s q) c).const_mul _)
  have hGeo : Tendsto (fun q : ℕ => ((1:ℝ)/2)^(j q)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hj.tendsto_atTop
  have hAt (i : ℕ) (c : FixedQChoice) : Tendsto (fun q=>clip c q (τ i)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun q=>hn c q (τ i)) ?_ hGeo
    filter_upwards [hj.tendsto_atTop.eventually_ge_atTop i,hs.tendsto_atTop.eventually hr₁] with q hi hR
    have hg := (Set.mem_iInter.mp (Set.mem_iInter.mp (hG q).2.1 ⟨i,by omega⟩) c).2
    have hx' : a u (s q) c (τ i) < Real.exp (-(2*j q*r (s q))) := hg
    have he : clip c q (τ i) ≤ Real.exp (-((j q:ℝ)*r (s q))) := by
      refine (min_le_right _ _).trans ?_
      calc
        _ ≤ Real.exp ((j q:ℝ)*r (s q)) * Real.exp (-(2*j q*r (s q))) :=
          mul_le_mul_of_nonneg_left hx'.le (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    refine he.trans ?_
    rw [← Real.exp_log (show (0:ℝ)<1/2 by norm_num), ← Real.exp_nat_mul, Real.exp_le_exp]
    have hlog : -1 ≤ Real.log ((1:ℝ)/2) := by
      rw [Real.le_log_iff_exp_le (by norm_num),Real.exp_neg]
      have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
      simpa [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<2) h2
    have hJ : (0:ℝ) ≤ j q := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left hlog hJ,
      mul_nonneg (show 0≤(j q:ℝ) by positivity) (by linarith : 0≤r (s q)-1)]
  have hAE (c : FixedQChoice) :
      ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) T)), Tendsto (fun q=>clip c q t) atTop (𝓝 0) := by
    let μ := volume.restrict (Ioc (0:ℝ) T)
    have hh := dense_ae_tendsto_of_dyadic_budget_ae μ (fun q t=>ENNReal.ofReal (clip c q t)) j hj
      (fun q=>(hClm c q).ennreal_ofReal) (fun q=>by
        have H := (Set.mem_iInter.mp (hG q).2.2 c).2
        have hI : Integrable (clip c q) μ := (integrable_const (1:ℝ)).mono' (hClm c q).aestronglyMeasurable
          (ae_of_all _ fun t=>by rw [Real.norm_eq_abs,abs_of_nonneg (hn c q t)]; exact min_le_left _ _)
        rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (hn c q))]
        exact ENNReal.ofReal_le_ofReal H.le)
    filter_upwards [hh] with t ht
    have H := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    simpa [Function.comp_def,ENNReal.toReal_ofReal (hn c _ _)] using H
  refine ⟨s,hs,?_ ,?_⟩
  · intro t ht c b
    obtain ⟨i,rfl⟩ := hτ.symm ▸ ht
    have htt := hD (hτ ▸ mem_range_self i)
    exact dense_events_tendsto_from_clips k r X u hx s j hs hj hk hr c ⟨htt.1.le,htt.2⟩ (hAt i c) b
  · filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_all_iff.mpr hAE] with t ht ha c b
    exact dense_events_tendsto_from_clips k r X u hx s j hs hj hk hr c ⟨ht.1.le,ht.2⟩ (ha c) b

theorem dense_category_from_affinity_decay_on_times {A T : ℝ} {k : ℕ→ℕ} {r : ℕ→ℝ}
    {D : Set ℝ} {X : CbSmoothProfile → FixedDatumRaw} (τ : ℕ→ℝ)
    (hτ : range τ = D) (hD : D ⊆ Ioc (0:ℝ) T) (hk : ∀ N, k N≤N)
    (hr₁ : ∀ᶠ N in atTop, 1 ≤ r N)
    (hdata : ∀ u ∈ profileOA (A+1), IsSmoothFixedDatum T (X u))
    (hpoint : ∀ N choice i, ContinuousOn (fun u=>denseProfileAffinity k X u N choice (τ i))
      (profileOA A))
    (htime : ∀ j N choice, ContinuousOn (fun u=>
      ∫ t in Ioc (0:ℝ) T, min 1 (Real.exp (j*r N)*denseProfileAffinity k X u N choice t))
      (profileOA A))
    (hmeas : ∀ u ∈ profileOA A, ∀ N choice,
      Measurable (denseProfileAffinity k X u N choice))
    (h : DenseLocalScaledDecay A T k r D X) : CorDenseDenseGdelta T k r D X A :=
  dense_category_from_affinity_decay_on_times_ae τ hτ hD hk hr₁ hdata hpoint htime
    (fun u hu N c=>(hmeas u hu N c).aemeasurable) h

theorem dense_category_from_affinity_decay {A T : ℝ} {k : ℕ→ℕ} {r : ℕ→ℝ}
    {D : Set ℝ} {X : CbSmoothProfile → FixedDatumRaw} (τ : ℕ→ℝ)
    (hτ : range τ = D) (hD : D ⊆ Ioc (0:ℝ) T) (hk : ∀ N, k N≤N)
    (hr₁ : ∀ᶠ N in atTop, 1 ≤ r N)
    (hdata : ∀ u ∈ profileOA (A+1), IsSmoothFixedDatum T (X u))
    (hpoint : ∀ N choice t, ContinuousOn (fun u=>denseProfileAffinity k X u N choice t)
      (profileOA A))
    (htime : ∀ j N choice, ContinuousOn (fun u=>
      ∫ t in Ioc (0:ℝ) T, min 1 (Real.exp (j*r N)*denseProfileAffinity k X u N choice t))
      (profileOA A))
    (hmeas : ∀ u ∈ profileOA A, ∀ N choice,
      Measurable (denseProfileAffinity k X u N choice))
    (h : DenseLocalScaledDecay A T k r D X) : CorDenseDenseGdelta T k r D X A :=
  dense_category_from_affinity_decay_on_times τ hτ hD hk hr₁ hdata
    (fun N c i=>hpoint N c (τ i)) htime hmeas h

end RieszChaos

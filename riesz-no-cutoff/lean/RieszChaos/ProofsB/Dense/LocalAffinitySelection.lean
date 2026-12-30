module

public import RieszChaos.ProofsB.Dense.RandomSelection
public import RieszChaos.ProofsB.Dense.ClipAffinity

/-! # One measurable family of affinities supplies the local random perturbations -/

@[expose] public section
namespace RieszChaos
open Filter MeasureTheory Set
open scoped ENNReal Topology

def DenseLocalAffinityInput (A T : ℝ) (k : ℕ→ℕ) (r : ℕ→ℝ) (D : Set ℝ)
    (X : CbSmoothProfile → FixedDatumRaw) : Prop :=
  ∀ u ∈ profileOA A, ∀ V₀ : Set CbSmoothProfile,
    IsOpen V₀ → (0:CbSmoothProfile)∈V₀ →
    ∃ (V : Set CbSmoothProfile) (ν : Measure CbSmoothProfile) (s : ℕ → ℕ),
      IsOpen V ∧ (0:CbSmoothProfile)∈V ∧ V⊆V₀ ∧
      (∀ v ∈ V, u+v∈profileOA (A+1)) ∧ IsProbabilityMeasure ν ∧
      (∀ᵐ v ∂ν, v∈V) ∧ StrictMono s ∧
      (∀ (j : ℕ) choice, Measurable (fun p : CbSmoothProfile × ℝ =>
        ENNReal.ofReal (Real.exp ((j:ℝ)*r (s j)) *
          denseProfileAffinity k X (u+p.1) (s j) choice p.2))) ∧
      (∀ t ∈ D ∪ Ioc (0:ℝ) T, ∀ choice : FixedQChoice,
        (∑' j : ℕ, ∫⁻ v, ENNReal.ofReal (Real.exp ((j:ℝ)*r (s j)) *
          denseProfileAffinity k X (u+v) (s j) choice t) ∂ν) ≠ ⊤)

def DenseLocalScaledDecay (A T : ℝ) (k : ℕ→ℕ) (r : ℕ→ℝ) (D : Set ℝ)
    (X : CbSmoothProfile → FixedDatumRaw) : Prop :=
  ∀ u ∈ profileOA A, ∀ V₀ : Set CbSmoothProfile,
    IsOpen V₀ → (0:CbSmoothProfile)∈V₀ →
    ∃ (V : Set CbSmoothProfile) (ν : Measure CbSmoothProfile) (s : ℕ → ℕ),
      IsOpen V ∧ (0:CbSmoothProfile)∈V ∧ V⊆V₀ ∧
      (∀ v ∈ V, u+v∈profileOA (A+1)) ∧ IsProbabilityMeasure ν ∧
      (∀ᵐ v ∂ν, v∈V) ∧ StrictMono s ∧
      ∀ᵐ v ∂ν, (∀ t ∈ D, ∀ choice : FixedQChoice,
        Tendsto (fun j : ℕ => Real.exp ((j:ℝ)*r (s j)) *
          denseProfileAffinity k X (u+v) (s j) choice t) atTop (𝓝 0)) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) T)), ∀ choice : FixedQChoice,
        Tendsto (fun j : ℕ => Real.exp ((j:ℝ)*r (s j)) *
          denseProfileAffinity k X (u+v) (s j) choice t) atTop (𝓝 0))

theorem dense_scaled_decay_from_affinity_averages {A T : ℝ} {k : ℕ→ℕ} {r : ℕ→ℝ}
    {D : Set ℝ} {X : CbSmoothProfile → FixedDatumRaw} (hD : D.Countable)
    (h : DenseLocalAffinityInput A T k r D X) : DenseLocalScaledDecay A T k r D X := by
  intro u hu V₀ hO h0
  obtain ⟨V,ν,s,hVO,hV0,hVS,hU,hν,hνV,hs,hm,havg⟩ := h u hu V₀ hO h0
  letI : IsProbabilityMeasure ν := hν
  letI : Countable D := hD.to_subtype
  let g (choice : FixedQChoice) (j : ℕ) (p : CbSmoothProfile × ℝ) :=
    ENNReal.ofReal (Real.exp ((j:ℝ)*r (s j)) * denseProfileAffinity k X (u+p.1) (s j) choice p.2)
  have hPoint (t : D) (choice : FixedQChoice) :
      ∀ᵐ v ∂ν, Tendsto (fun j=>g choice j (v,t.1)) atTop (𝓝 0) :=
    dense_ae_tendsto_of_lintegral_series ν (fun j v=>g choice j (v,t.1))
      (fun j=>(hm j choice).comp (measurable_id.prodMk measurable_const))
      (havg t.1 (Or.inl t.2) choice)
  have hAE (choice : FixedQChoice) :
      ∀ᵐ v ∂ν, ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) T)),
        Tendsto (fun j=>g choice j (v,t)) atTop (𝓝 0) :=
    dense_fubini_fixed_time_summability ν T (g choice) (fun j=>hm j choice)
      (fun t ht=>havg t (Or.inr ht) choice)
  have realify (v : CbSmoothProfile) (t : ℝ) (choice : FixedQChoice)
      (H : Tendsto (fun j=>g choice j (v,t)) atTop (𝓝 0)) :
      Tendsto (fun j : ℕ => Real.exp ((j:ℝ)*r (s j)) *
        denseProfileAffinity k X (u+v) (s j) choice t) atTop (𝓝 0) := by
    have H' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp H
    simpa [Function.comp_def,g,ENNReal.toReal_ofReal,
      mul_nonneg (Real.exp_nonneg _) (dense_profile_affinity_nonneg _ _ _ _ _ _)] using H'
  refine ⟨V,ν,s,hVO,hV0,hVS,hU,hν,hνV,hs,?_⟩
  filter_upwards [ae_all_iff.mpr (fun t : D => ae_all_iff.mpr (hPoint t)),
    ae_all_iff.mpr hAE] with v hp ha
  refine ⟨fun t ht c => realify v t c (hp ⟨t,ht⟩ c),?_⟩
  have hh := ae_all_iff.mpr (ha)
  filter_upwards [hh] with t ht c
  exact realify v t c (ht c)

theorem dense_random_from_affinity_decay {A T : ℝ} {k : ℕ→ℕ} {r : ℕ→ℝ}
    {D : Set ℝ} {X : CbSmoothProfile → FixedDatumRaw} (hD : D ⊆ Ioc (0:ℝ) T)
    (hk : ∀ N, k N≤N) (hr : ∀ᶠ N in atTop, 0 < r N)
    (hdata : ∀ u ∈ profileOA (A+1), IsSmoothFixedDatum T (X u))
    (h : DenseLocalScaledDecay A T k r D X) : CorDenseRandomPerturbation T k r D X A := by
  intro u hu V₀ hO h0
  obtain ⟨V,ν,s,hVO,hV0,hVS,hU,hν,hνV,hs,hdecay⟩ := h u hu V₀ hO h0
  refine ⟨V,hVO,hV0,hVS,hU,ν,hν,hνV,?_⟩
  filter_upwards [hνV,hdecay] with v hv hdec
  have run (t : ℝ) (ht : t ∈ Ioc (0:ℝ) T) (c : FixedQChoice)
      (hc : Tendsto (fun j : ℕ => Real.exp ((j:ℝ)*r (s j)) *
        denseProfileAffinity k X (u+v) (s j) c t) atTop (𝓝 0)) (b : ℝ) := by
    refine dense_events_tendsto_from_clips k r X (u+v) (hdata (u+v) (hU v hv))
      s id hs strictMono_id hk hr c ⟨ht.1.le,ht.2⟩ ?_ b
    exact squeeze_zero' (Eventually.of_forall fun j => le_min zero_le_one
      (mul_nonneg (Real.exp_nonneg _) (dense_profile_affinity_nonneg _ _ _ _ _ _)))
      (Eventually.of_forall fun _ => min_le_right _ _) hc
  refine ⟨s,hs,fun t ht c b => run t (hD ht) c (hdec.1 t ht c) b,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hdec.2] with t ht h c b
  exact run t ht c (h c) b

end RieszChaos

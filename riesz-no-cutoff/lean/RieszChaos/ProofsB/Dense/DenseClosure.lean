module

public import RieszChaos.ProofsB.Dense.ProfileClosed
public import RieszChaos.ProofsB.Dense.RandomSelection

/-! # Exact cor:dense conclusion once the analytic good-set inputs hold -/

@[expose] public section
namespace RieszChaos
open Filter Set MeasureTheory
open scoped ENNReal Topology

structure DenseCategoryInput (A T : ℝ) (k : ℕ→ℕ) (r : ℕ→ℝ) (D : Set ℝ)
    (X : CbSmoothProfile → FixedDatumRaw) where
  τ : ℕ→ℝ
  covers : D⊆range τ
  Good : ℕ→ℕ→Set CbSmoothProfile
  hsOpen : ∀ j N, IsOpen (Good j N)
  hsSub : ∀ j N, Good j N ⊆ profileOA A
  hsDense : ∀ j, IsDenseSubset (⋃ N > j, Good j N) (profileOA A)
  point : ∀ j N u, u∈Good j N → ∀ i≤j, ∀ choice : FixedQChoice,
    dense_selected_bad k r X u choice N j (τ i) ≤ ((1:ℝ)/2)^j
  meas : ∀ j N u, u∈Good j N → ∀ choice : FixedQChoice,
    Measurable (fun t=> ENNReal.ofReal (dense_selected_bad k r X u choice N j t))
  time : ∀ j N u, u∈Good j N → ∀ choice : FixedQChoice,
    (∫⁻ t, ENNReal.ofReal (dense_selected_bad k r X u choice N j t)
      ∂(volume.restrict (Ioc (0:ℝ) T))) ≤ ENNReal.ofReal (((1:ℝ)/2)^j)

def DenseRandomInput (A T : ℝ) (k : ℕ→ℕ) (r : ℕ→ℝ) (D : Set ℝ)
    (X : CbSmoothProfile → FixedDatumRaw) : Prop :=
  ∀ u ∈ profileOA A, ∀ V₀ : Set CbSmoothProfile,
    IsOpen V₀ → (0:CbSmoothProfile)∈V₀ →
    ∃ (V : Set CbSmoothProfile) (ν : Measure CbSmoothProfile) (s : ℕ → ℕ),
      IsOpen V ∧ (0:CbSmoothProfile)∈V ∧ V⊆V₀ ∧
      (∀ v ∈ V, u+v∈profileOA (A+1)) ∧
      IsProbabilityMeasure ν ∧ (∀ᵐ v ∂ν, v∈V) ∧ StrictMono s ∧
      (∀ j choice, Measurable (fun p : CbSmoothProfile × ℝ=>
        ENNReal.ofReal (dense_selected_bad k r X (u+p.1) choice (s j) j p.2))) ∧
      (∀ t ∈ D ∪ Ioc (0:ℝ) T, ∀ choice : FixedQChoice,
        (∑' j, ∫⁻ v, ENNReal.ofReal (dense_selected_bad k r X (u+v) choice (s j) j t) ∂ν) ≠ ⊤)

def DenseAnalyticInput (A T : ℝ) : Prop :=
  ∀ (k : ℕ → ℕ) (r : ℕ → ℝ),
    (∀ N : ℕ, k N ≤ N) →
    Tendsto (fun N : ℕ => (k N : ℝ) / (N : ℝ)) atTop (𝓝 1) →
    (∀ᶠ N : ℕ in atTop, 1 ≤ r N) →
    Tendsto (fun N : ℕ => r N / denseRN k N) atTop (𝓝 0) →
    ∀ (D : Set ℝ), IsDenseSubset D (Ioc (0:ℝ) T) → D.Countable →
      ∀ (X : CbSmoothProfile → FixedDatumRaw),
        (∀ u ∈ profileOA (A+1), fixedDatumInitial (X u) = normalizedExpDensity u) →
        (∀ u ∈ profileOA (A+1), IsSmoothFixedDatum T (X u)) →
          Nonempty (DenseCategoryInput A T k r D X) ∧ DenseRandomInput A T k r D X

/-- The frozen statement follows from its explicit analytic input:
relatively dense open finite good sets and fixed-time summability for
the local perturbation law. Completeness and the category/Fubini
arguments are proved, not hypothesised. -/
theorem dense_corollary_of_inputs
    (inputs : ∀ A : ℝ, 0<A → ∃ T : ℝ, 0<T ∧ DenseAnalyticInput A T) :
    ∀ A : ℝ, 0 < A →
      ∃ T_A : ℝ, 0 < T_A ∧
        ∀ (k : ℕ → ℕ) (r : ℕ → ℝ),
          (∀ N : ℕ, k N ≤ N) →
          Tendsto (fun N : ℕ => (k N : ℝ) / (N : ℝ)) atTop (𝓝 1) →
          (∀ᶠ N : ℕ in atTop, 1 ≤ r N) →
          Tendsto (fun N : ℕ => r N / denseRN k N) atTop (𝓝 0) →
          ∀ (D : Set ℝ),
            IsDenseSubset D (Set.Ioc (0 : ℝ) T_A) →
            D.Countable →
            ∀ (X : CbSmoothProfile → FixedDatumRaw),
              (∀ u ∈ profileOA (A + 1),
                fixedDatumInitial (X u) = normalizedExpDensity u) →
              (∀ u ∈ profileOA (A + 1), IsSmoothFixedDatum T_A (X u)) →
                CorDenseDenseGdelta T_A k r D X A ∧
                CorDenseRandomPerturbation T_A k r D X A := by
  intro A hA
  obtain ⟨T,hT,h⟩ := inputs A hA
  refine ⟨T,hT,?_⟩
  intro k r hk hkn hr hRN D hD hcD X hX hsX
  obtain ⟨⟨C⟩,J⟩ := h k r hk hkn hr hRN D hD hcD X hX hsX
  have hData (u : CbSmoothProfile) (hu : u ∈ profileOA A) : IsSmoothFixedDatum T (X u) := by
    apply hsX u
    change cbNorm16 u < A+1
    exact (show cbNorm16 u < A from hu).trans (by linarith)
  letI : BaireSpace CbSmoothProfile := dense_profile_baire
  exact ⟨dense_category_from_good_sets A T k r D X C.τ hk hData C.covers C.Good
    C.hsOpen C.hsSub C.hsDense C.point C.meas C.time,
    dense_random_from_marginal_bounds T A k r D X hcD hk hsX J⟩

end RieszChaos

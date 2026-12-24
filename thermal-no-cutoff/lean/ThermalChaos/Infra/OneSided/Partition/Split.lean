module
public import ThermalChaos.Infra.OneSided.Partition.Lower
public import ThermalChaos.Infra.OneSided.Centered
public import ThermalChaos.Setting.GeometryProofs

@[expose] public section
namespace ThermalChaos.OneSidedProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- C helper. Singletons are null for the position measure. -/
theorem oj_pos_singleton (g : Geometry) (x : Position g) : positionMeasure g {x} = 0 := by
  rw [positionMeasure, (GreenProofs.ga_measurable g).2.2.comap_apply _ _]
  simp

/-- C helper. Singletons are `mu`-null (`mu ≪ positionMeasure`). -/
theorem oj_mu_singleton (g : Geometry) (ρ : Position g → ℝ) (x : Position g) : mu g ρ {x} = 0 :=
  (withDensity_absolutelyContinuous _ _) (oj_pos_singleton g x)

/-- C helper. Distinct points of `Position g` have nonsingular difference. -/
theorem oj_sub_ne_singular (g : Geometry) (x y : Position g) (hxy : x ≠ y) :
    x.val - y.val ∉ singularSet g := by
  intro hs
  apply hxy
  exact Subtype.ext (sub_eq_zero.mp (oj_sub_zero g x y hs))

/-- C helper. For fixed `x`, `mu`-almost every `y` differs from `x`. -/
theorem oj_ae_ne (g : Geometry) (ρ : Position g → ℝ) (x : Position g) : ∀ᵐ y ∂(mu g ρ), y ≠ x := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (oj_mu_singleton g ρ x)] with y hy
  exact fun h => hy (Set.mem_singleton_iff.2 h)

/-- C helper. The diagonal is null for `mu ⊗ mu`. -/
theorem oj_pair_diag_null (g : Geometry) (ρ : Position g → ℝ) [IsProbabilityMeasure (mu g ρ)] :
    (mu g ρ).prod (mu g ρ) {p : Position g × Position g | p.1 = p.2} = 0 := by
  have hm : MeasurableSet {p : Position g × Position g | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.prod_apply hm]
  have h0 : ∀ x : Position g, mu g ρ (Prod.mk x ⁻¹' {p : Position g × Position g | p.1 = p.2}) = 0 := by
    intro x
    have e : Prod.mk x ⁻¹' {p : Position g × Position g | p.1 = p.2} = {x} := by
      ext y
      simp [eq_comm]
    rw [e]
    exact oj_mu_singleton g ρ x
  simp only [h0, lintegral_zero]

/-- C helper. `P(X i = X j) = 0` under the product measure, `i ≠ j`. -/
theorem oj_pi_pair_null (g : Geometry) (ρ : Position g → ℝ) [IsProbabilityMeasure (mu g ρ)]
    {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    Measure.pi (fun _ : Fin N => mu g ρ) {X | X i = X j} = 0 := by
  have hm : MeasurableSet {p : Position g × Position g | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hmeas : Measurable (fun W : Fin N → Position g => (W i, W j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hset : {X : Fin N → Position g | X i = X j} =
      (fun W : Fin N → Position g => (W i, W j)) ⁻¹' {p : Position g × Position g | p.1 = p.2} := rfl
  rw [hset, ← Measure.map_apply hmeas hm, oj_pair_map (mu g ρ) hij]
  exact oj_pair_diag_null g ρ

/-- C helper. Almost surely all coordinates are pairwise distinct. -/
theorem oj_ae_distinct (g : Geometry) (ρ : Position g → ℝ) [IsProbabilityMeasure (mu g ρ)] (N : ℕ) :
    ∀ᵐ X ∂(Measure.pi fun _ : Fin N => mu g ρ), ∀ i j : Fin N, i ≠ j → X i ≠ X j := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun X h => absurd hij h
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (oj_pi_pair_null g ρ hij)] with X hX
    exact fun _ => hX

/-- C1. Short part: `KernelData` for `shortGreen` from the splitting hypothesis `hsplit`
(the statement of `green_split`, for the given `g`, `Cρ`). -/
theorem oj_kernelData_short_of (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ)
    (hsplit : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 →
      ContDiff ℝ (⊤ : ℕ∞) (smoothGreen g a) ∧
      (∀ x, |smoothGreen g a x| ≤ C/a) ∧
      (∀ x, smoothGreen g a (-x) = smoothGreen g a x ∧
        shortGreen g a (-x) = shortGreen g a x) ∧
      Measurable (shortGreen g a) ∧
      (∀ x, 0 ≤ shortGreen g a x ∧
        shortGreen g a x ≤ (distance g x 0)⁻¹ ∧
        (2*a ≤ distance g x 0 → shortGreen g a x=0)) ∧
      (∃ c : ℝ, ∀ x ∉ singularSet g,
        green g x = smoothGreen g a x + shortGreen g a x + c) ∧
      ∀ ρ, probabilityDensity g Cρ ρ → ∀ x : Position g,
        Integrable (fun y => shortGreen g a (x.val-y.val)) (mu g ρ) ∧
        Integrable (fun y => (shortGreen g a (x.val-y.val))^2) (mu g ρ) ∧
        (∫ y, shortGreen g a (x.val-y.val) ∂mu g ρ) ≤ C*a^2 ∧
        (∫ y, (shortGreen g a (x.val-y.val))^2 ∂mu g ρ) ≤ C*a) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1 / 16 → ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      KernelData (mu g ρ) (fun x y => shortGreen g a (x.val - y.val)) (C * a ^ 2) (C * a) := by
  obtain ⟨C, hC0, hall⟩ := hsplit
  refine ⟨C, hC0, fun a ha ha' ρ hρ => ?_⟩
  obtain ⟨-, -, hsym, hmeasS, hnn, -, hint⟩ := hall a ha ha'
  have hm : Measurable (Function.uncurry fun x y : Position g => shortGreen g a (x.val - y.val)) := by
    show Measurable (fun p : Position g × Position g => shortGreen g a (p.1.val - p.2.val))
    exact hmeasS.comp ((measurable_subtypeVal.comp measurable_fst).sub (measurable_subtypeVal.comp measurable_snd))
  refine ⟨mul_nonneg hC0.le (sq_nonneg a), (mul_pos hC0 ha).le, hm, ?_, ?_,
    fun x => (hint ρ hρ x).1, fun x => (hint ρ hρ x).2.1, fun x => (hint ρ hρ x).2.2.1,
    fun x => (hint ρ hρ x).2.2.2⟩
  · intro x y
    show shortGreen g a (x.val - y.val) = shortGreen g a (y.val - x.val)
    rw [← neg_sub x.val y.val]
    exact ((hsym _).2).symm
  · intro x y
    exact (hnn (x.val - y.val)).1

/-- C3 helper. The centred kernel splits additively off a null diagonal: if `G = S + T + c` for
`ν`-a.e. `y` in each row, and the pair identity holds at `(x, y)`, then `centered G = centered S + centered T`. -/
theorem oj_centered_split {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (G S T : α → α → ℝ) (cc : ℝ)
    (hS : ∀ x, Integrable (S x) ν) (hT : ∀ x, Integrable (T x) ν)
    (hrS : Integrable (rowMean ν S) ν) (hrT : Integrable (rowMean ν T) ν)
    (hGrow : ∀ x, ∀ᵐ y ∂ν, G x y = S x y + T x y + cc) (x y : α)
    (hpair : G x y = S x y + T x y + cc) :
    centered ν G x y = centered ν S x y + centered ν T x y := by
  have hrow : ∀ z, rowMean ν G z = rowMean ν S z + rowMean ν T z + cc := fun z => by
    unfold rowMean
    have hi : Integrable (fun y => S z y + T z y) ν := (hS z).add (hT z)
    rw [integral_congr_ae (hGrow z), integral_add hi (integrable_const cc),
      integral_add (hS z) (hT z)]
    simp [integral_const]
  have hR : ∫ z, rowMean ν G z ∂ν = ∫ z, rowMean ν S z ∂ν + ∫ z, rowMean ν T z ∂ν + cc := by
    have e : (fun z => rowMean ν G z) = fun z => rowMean ν S z + rowMean ν T z + cc := funext hrow
    have hi : Integrable (fun z => rowMean ν S z + rowMean ν T z) ν := hrS.add hrT
    rw [e, integral_add hi (integrable_const cc), integral_add hrS hrT]
    simp [integral_const]
  unfold centered
  rw [hpair, hrow x, hrow y, hR]
  ring

/-- C. Splitting `BG = Bkernel smooth + Bkernel short` almost surely (pairwise distinct coordinates). -/
theorem oj_split_ae_of (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (a : ℝ) (ha : 0 < a) (ha' : a < 1 / 16) (N : ℕ)
    (hsplit : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 →
      ContDiff ℝ (⊤ : ℕ∞) (smoothGreen g a) ∧
      (∀ x, |smoothGreen g a x| ≤ C/a) ∧
      (∀ x, smoothGreen g a (-x) = smoothGreen g a x ∧
        shortGreen g a (-x) = shortGreen g a x) ∧
      Measurable (shortGreen g a) ∧
      (∀ x, 0 ≤ shortGreen g a x ∧
        shortGreen g a x ≤ (distance g x 0)⁻¹ ∧
        (2*a ≤ distance g x 0 → shortGreen g a x=0)) ∧
      (∃ c : ℝ, ∀ x ∉ singularSet g,
        green g x = smoothGreen g a x + shortGreen g a x + c) ∧
      ∀ ρ, probabilityDensity g Cρ ρ → ∀ x : Position g,
        Integrable (fun y => shortGreen g a (x.val-y.val)) (mu g ρ) ∧
        Integrable (fun y => (shortGreen g a (x.val-y.val))^2) (mu g ρ) ∧
        (∫ y, shortGreen g a (x.val-y.val) ∂mu g ρ) ≤ C*a^2 ∧
        (∫ y, (shortGreen g a (x.val-y.val))^2 ∂mu g ρ) ≤ C*a) :
    ∀ᵐ X ∂(Measure.pi fun _ : Fin N => mu g ρ), BG g ρ X =
      Bkernel (mu g ρ) (fun x y => smoothGreen g a (x.val - y.val)) N X +
        Bkernel (mu g ρ) (fun x y => shortGreen g a (x.val - y.val)) N X := by
  have hsplit' := hsplit
  obtain ⟨C, hC0, hall⟩ := hsplit
  obtain ⟨hcd, hsmooth, -, -, -, ⟨c, hc⟩, -⟩ := hall a ha ha'
  haveI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  obtain ⟨C', hC', hKD⟩ := oj_kernelData_short_of g hg Cρ hC hsplit'
  have hkT := hKD a ha ha' ρ hρ
  have hSm : Measurable (Function.uncurry fun x y : Position g => smoothGreen g a (x.val - y.val)) := by
    show Measurable (fun p : Position g × Position g => smoothGreen g a (p.1.val - p.2.val))
    exact hcd.continuous.measurable.comp
      ((measurable_subtypeVal.comp measurable_fst).sub (measurable_subtypeVal.comp measurable_snd))
  have hSint : ∀ x : Position g, Integrable (fun y : Position g => smoothGreen g a (x.val - y.val)) (mu g ρ) := by
    intro x
    refine Integrable.of_bound ?_ (C / a) (Filter.Eventually.of_forall fun y => ?_)
    · exact (hcd.continuous.measurable.comp (measurable_const.sub measurable_subtypeVal)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact hsmooth _
  have hrS : Integrable (rowMean (mu g ρ) fun x y : Position g => smoothGreen g a (x.val - y.val)) (mu g ρ) := by
    have hmeas := oa_rowMean_meas (mu g ρ) _ hSm
    refine Integrable.of_bound hmeas.aestronglyMeasurable (C / a) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    have := norm_integral_le_of_norm_le_const (μ := mu g ρ)
      (f := fun y : Position g => smoothGreen g a (z.val - y.val)) (C := C / a)
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hsmooth _)
    simpa [rowMean] using this
  have hrT : Integrable (rowMean (mu g ρ) fun x y : Position g => shortGreen g a (x.val - y.val)) (mu g ρ) :=
    oa_rowMean_int (mu g ρ) _ _ _ hkT
  have hTrow : ∀ x : Position g, Integrable (fun y : Position g => shortGreen g a (x.val - y.val)) (mu g ρ) :=
    fun x => hkT.rowInt x
  have hGrow : ∀ x : Position g, ∀ᵐ y ∂(mu g ρ),
      green g (x.val - y.val) = smoothGreen g a (x.val - y.val) + shortGreen g a (x.val - y.val) + c := by
    intro x
    filter_upwards [oj_ae_ne g ρ x] with y hy
    exact hc _ (oj_sub_ne_singular g x y hy.symm)
  filter_upwards [oj_ae_distinct g ρ N] with X hX
  unfold BG Bkernel
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact oj_centered_split (mu g ρ) (fun x y : Position g => green g (x.val - y.val))
    (fun x y : Position g => smoothGreen g a (x.val - y.val))
    (fun x y : Position g => shortGreen g a (x.val - y.val)) c hSint hTrow hrS hrT hGrow (X i) (X j)
    (hc _ (oj_sub_ne_singular g (X i) (X j) (hX i j (Finset.mem_Ioi.mp hj).ne)))

end ThermalChaos.OneSidedProofs

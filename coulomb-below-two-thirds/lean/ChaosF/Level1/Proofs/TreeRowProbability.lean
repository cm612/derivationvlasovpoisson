module

public import ChaosF.MathlibImports
public import ChaosF.Level1.Proofs.TreeMean
public import RepulsiveChaos.Infra.Product

@[expose] public section

/-! Helpers for `tree_row_probability` (Part F, Level 1, 1.8). Frozen statement: `ChaosF/Level1/Weights.lean`. -/

namespace ChaosF.Proofs

universe u

open MeasureTheory Set Metric
open scoped ENNReal

/-- Projection onto the distinct labels of an injective tuple pushes the product law forward to the
product law on the tuple's index set. -/
theorem pi_map_injective {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N m : ℕ} (a : Fin (m + 1) → Fin N) (ha : Function.Injective a) :
    (Measure.pi fun _ : Fin N => μ).map (fun Z : Fin N → α => fun j : Fin (m + 1) => Z (a j)) =
      Measure.pi fun _ : Fin (m + 1) => μ := by
  have hΦ : Measurable (fun Z : Fin N → α => fun j : Fin (m + 1) => Z (a j)) :=
    measurable_pi_iff.2 (fun j => measurable_pi_apply (a j))
  refine (Measure.pi_eq fun s hs => ?_).symm
  let S : Fin N → Set α := fun i => {x | ∀ j, a j = i → x ∈ s j}
  have hSm : ∀ i, MeasurableSet (S i) := by
    intro i
    have : S i = ⋂ j, {x | a j = i → x ∈ s j} := by
      ext x; simp [S]
    rw [this]
    refine MeasurableSet.iInter (fun j => ?_)
    by_cases h : a j = i
    · simp only [h, true_implies]; exact hs j
    · simp only [h, false_implies, setOf_true]; exact MeasurableSet.univ
  have hpre : (fun Z : Fin N → α => fun j : Fin (m + 1) => Z (a j)) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi S := by
    ext Z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, S, Set.mem_setOf_eq]
    constructor
    · intro h i j hj
      rw [← hj]; exact h j
    · intro h j
      exact h (a j) j rfl
  rw [Measure.map_apply hΦ (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  have hSa : ∀ j, S (a j) = s j := by
    intro j
    ext x
    simp only [S, Set.mem_setOf_eq]
    constructor
    · intro h; exact h j rfl
    · intro h j' hj'
      rw [ha hj']
      exact h
  have hone : ∀ i ∉ Finset.univ.image a, μ (S i) = 1 := by
    intro i hi
    have : S i = univ := by
      ext x
      simp only [S, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro j hj
      exact absurd (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩) hi
    rw [this, measure_univ]
  rw [← Finset.prod_subset (Finset.subset_univ _) (fun i _ hi => hone i hi)]
  rw [Finset.prod_image (fun x _ y _ h => ha h)]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [hSa j]

/-- **1.8 `tree_row_probability`** (proof; frozen statement in `ChaosF/Level1/Weights.lean`). -/
theorem tree_row_probability_proof {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N m n : ℕ}
    (hn : 1 ≤ n) (parent : Fin m → Fin (m + 1)) (hparent : ∀ u : Fin m, (parent u).val < u.val + 1)
    (θ : Fin m → α → α → ℝ) (hθ0 : ∀ u z z', 0 ≤ θ u z z') (hθ : ∀ u, Measurable (Function.uncurry (θ u)))
    (ϑ : Fin m → ℝ) (hint : ∀ u z, Integrable (θ u z) μ) (hmean : ∀ u z, ∫ z', θ u z z' ∂μ ≤ ϑ u) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) ∧
      ∀ Z ∈ G, ∀ (w : {a : Fin (m + 1) → Fin N // Function.Injective a} → ℝ), (∀ a, 0 ≤ w a ∧ w a ≤ 1) →
        ∀ J : ℝ, 0 ≤ J →
          (∀ i : Fin N, ∑ a with i ∈ Finset.univ.image a.1,
            w a * ∏ u : Fin m, θ u (Z (a.1 (parent u))) (Z (a.1 u.succ)) ≤ J) →
          ∑ a, w a * ∏ u : Fin m, θ u (Z (a.1 (parent u))) (Z (a.1 u.succ)) ≤
            2 * Real.exp 1 * ((N : ℝ) ^ (m + 1) * ∏ u, ϑ u) + 2 * n * (m + 1) * J := by
  haveI : Nonempty α := Measure.nonempty_of_neZero μ
  have hϑ0 : ∀ u, 0 ≤ ϑ u := by
    intro u
    obtain ⟨z⟩ := (inferInstance : Nonempty α)
    exact (integral_nonneg (fun z' => hθ0 u z z')).trans (hmean u z)
  have hϑprod : 0 ≤ ∏ u, ϑ u := Finset.prod_nonneg (fun u _ => hϑ0 u)
  set θE : Fin m → α → α → ℝ≥0∞ := fun u z z' => ENNReal.ofReal (θ u z z') with hθEdef
  have hθEm : ∀ u, Measurable (Function.uncurry (θE u)) :=
    fun u => ENNReal.measurable_ofReal.comp (hθ u)
  have hmeanE : ∀ u z, ∫⁻ z', θE u z z' ∂μ ≤ ENNReal.ofReal (ϑ u) := by
    intro u z
    rw [← ofReal_integral_eq_lintegral_ofReal (hint u z)
      (Filter.Eventually.of_forall (fun z' => hθ0 u z z'))]
    exact ENNReal.ofReal_le_ofReal (hmean u z)
  have htree := ChaosF.Proofs.tree_mean_bound_proof μ parent hparent θE hθEm
    (fun u => ENNReal.ofReal (ϑ u)) hmeanE
  have hprodE : ∏ u, ENNReal.ofReal (ϑ u) = ENNReal.ofReal (∏ u, ϑ u) :=
    (ENNReal.ofReal_prod_of_nonneg (fun u _ => hϑ0 u)).symm
  have hpair : ∀ (u : Fin m) (a : {a : Fin (m + 1) → Fin N // Function.Injective a}),
      Measurable (fun Z : Fin N → α => (Z (a.1 (parent u)), Z (a.1 u.succ))) := fun u a =>
    (measurable_pi_apply (a.1 (parent u))).prodMk (measurable_pi_apply (a.1 u.succ))
  have hpairζ : ∀ u : Fin m, Measurable (fun ζ : Fin (m + 1) → α => (ζ (parent u), ζ u.succ)) :=
    fun u => (measurable_pi_apply (parent u)).prodMk (measurable_pi_apply u.succ)
  have hTnn : ∀ (a : {a : Fin (m + 1) → Fin N // Function.Injective a}) (Z : Fin N → α),
      0 ≤ ∏ u : Fin m, θ u (Z (a.1 (parent u))) (Z (a.1 u.succ)) :=
    fun a Z => Finset.prod_nonneg (fun u _ => hθ0 _ _ _)
  have hTm : ∀ a : {a : Fin (m + 1) → Fin N // Function.Injective a}, Measurable
      (fun Z : Fin N → α => ∏ u : Fin m, θ u (Z (a.1 (parent u))) (Z (a.1 u.succ))) := by
    intro a
    exact Finset.measurable_prod _ (fun u _ => (hθ u).comp (hpair u a))
  have hEq : ∀ a : {a : Fin (m + 1) → Fin N // Function.Injective a},
      ∫⁻ Z, ENNReal.ofReal (∏ u : Fin m, θ u (Z (a.1 (parent u))) (Z (a.1 u.succ)))
        ∂(Measure.pi fun _ : Fin N => μ) ≤ ∏ u, ENNReal.ofReal (ϑ u) := by
    intro a
    have hF : Measurable (fun ζ : Fin (m + 1) → α => ∏ u : Fin m, θE u (ζ (parent u)) (ζ u.succ)) :=
      Finset.measurable_prod _ (fun u _ => (hθEm u).comp (hpairζ u))
    have hΦ : Measurable (fun Z : Fin N → α => fun j : Fin (m + 1) => Z (a.1 j)) :=
      measurable_pi_iff.2 (fun j => measurable_pi_apply (a.1 j))
    have hmap : ∫⁻ Z, ∏ u : Fin m, θE u (Z (a.1 (parent u))) (Z (a.1 u.succ))
        ∂(Measure.pi fun _ : Fin N => μ) =
        ∫⁻ ζ, ∏ u : Fin m, θE u (ζ (parent u)) (ζ u.succ) ∂(Measure.pi fun _ : Fin (m + 1) => μ) := by
      rw [← pi_map_injective μ a.1 a.2, lintegral_map hF hΦ]
    have hofR : ∀ Z : Fin N → α, ENNReal.ofReal (∏ u : Fin m, θ u (Z (a.1 (parent u))) (Z (a.1 u.succ))) =
        ∏ u : Fin m, θE u (Z (a.1 (parent u))) (Z (a.1 u.succ)) := fun Z =>
      ENNReal.ofReal_prod_of_nonneg (fun u _ => hθ0 _ _ _)
    simp_rw [hofR]
    rw [hmap]
    exact htree.trans (le_of_eq rfl)
  have hintE : ∀ a : {a : Fin (m + 1) → Fin N // Function.Injective a},
      Integrable (fun Z : Fin N → α => ∏ u : Fin m, θ u (Z (a.1 (parent u))) (Z (a.1 u.succ)))
        (Measure.pi fun _ : Fin N => μ) := by
    intro a
    refine ⟨(hTm a).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (hTnn a))]
    exact lt_of_le_of_lt (hEq a) (by rw [hprodE]; exact ENNReal.ofReal_lt_top)
  have hmeanR : ∀ a : {a : Fin (m + 1) → Fin N // Function.Injective a},
      ∫ Z, ∏ u : Fin m, θ u (Z (a.1 (parent u))) (Z (a.1 u.succ)) ∂(Measure.pi fun _ : Fin N => μ)
        ≤ ∏ u, ϑ u := by
    intro a
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (hTnn a)) (hTm a).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hϑprod ((hEq a).trans hprodE.le)
  have hcardι : Fintype.card {a : Fin (m + 1) → Fin N // Function.Injective a} ≤ N ^ (m + 1) :=
    (Fintype.card_subtype_le _).trans (by simp)
  have hm_bound : ∑ a : {a : Fin (m + 1) → Fin N // Function.Injective a},
      ∫ Z, ∏ u : Fin m, θ u (Z (a.1 (parent u))) (Z (a.1 u.succ)) ∂(Measure.pi fun _ : Fin N => μ)
        ≤ (N : ℝ) ^ (m + 1) * ∏ u, ϑ u := by
    refine (Finset.sum_le_sum (fun a _ => hmeanR a)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : ((Fintype.card {a : Fin (m + 1) → Fin N // Function.Injective a} : ℕ) : ℝ) ≤ (N : ℝ) ^ (m + 1) := by
      exact_mod_cast hcardι
    exact mul_le_mul_of_nonneg_right this hϑprod
  have hcard : ∀ a : {a : Fin (m + 1) → Fin N // Function.Injective a},
      (Finset.univ.image a.1).card ≤ m + 1 := fun a =>
    (Finset.card_image_le).trans (by simp)
  have hdep : ∀ (a : {a : Fin (m + 1) → Fin N // Function.Injective a}) (Z Z' : Fin N → α),
      (∀ i ∈ Finset.univ.image a.1, Z i = Z' i) →
      (∏ u : Fin m, θ u (Z (a.1 (parent u))) (Z (a.1 u.succ))) =
        ∏ u : Fin m, θ u (Z' (a.1 (parent u))) (Z' (a.1 u.succ)) := by
    intro a Z Z' h
    refine Finset.prod_congr rfl (fun u _ => ?_)
    rw [h _ (Finset.mem_image_of_mem a.1 (Finset.mem_univ _)),
      h _ (Finset.mem_image_of_mem a.1 (Finset.mem_univ _))]
  obtain ⟨G, hG, hPG, hGw⟩ := RepulsiveChaos.disjoint_tuple_test (α := α) μ
    (N := N) (d := m + 1) (n := n) (ι := {a : Fin (m + 1) → Fin N // Function.Injective a})
    (by omega) hn (fun a => Finset.univ.image a.1) hcard
    (fun a Z => ∏ u : Fin m, θ u (Z (a.1 (parent u))) (Z (a.1 u.succ)))
    hTm (fun a Z => hTnn a Z) hintE hdep
  refine ⟨G, hG, ?_, ?_⟩
  · exact hPG
  · intro Z hZ w hw J hJ hJi
    have hres := hGw Z hZ w hw J hJ hJi
    have hexp : 0 ≤ 2 * Real.exp 1 := by positivity
    have h2 := mul_le_mul_of_nonneg_left hm_bound hexp
    push_cast at hres ⊢
    linarith

end ChaosF.Proofs

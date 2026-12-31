module

public import RieszChaos.Proofs.BeMomentsPair
public import RieszChaos.Proofs.BeTriple

/-!
# zsp_11: L¹ bounds for the index sums of the static error

For a probability `μ` on `X` and the product `Measure.pi` on `Fin N → X`, the pair sum
`Σ_{i≠j} m(ω i, ω j)` and the triple sum `Σ_{i,j,k distinct} g(ω i, (ω j, ω k))` have L¹ norm
at most `N²·∫|m|` and `N³·∫|g|`.
-/

@[expose] public section

open MeasureTheory Filter

namespace RieszChaos.ProofsB

variable {X : Type*} [MeasurableSpace X]

theorem zsp11_map_triple {μ : Measure X} [IsProbabilityMeasure μ] {N : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Measure.map (fun ω : Fin N → X => (ω i, (ω j, ω k))) (Measure.pi fun _ : Fin N => μ)
      = μ.prod (μ.prod μ) := by
  have hinj : Function.Injective (![i, j, k] : Fin 3 → Fin N) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  have h1 := RieszChaos.Proofs.be_map_tuple (μ := μ) (p := ![i, j, k]) hinj
  have h2 := RieszChaos.Proofs.be_map_triple (μ := μ)
  have hR : Measurable (fun ω : Fin N → X => fun a : Fin 3 => ω (![i, j, k] a)) :=
    measurable_pi_iff.mpr fun a => measurable_pi_apply _
  have hT : Measurable (fun x : Fin 3 → X => (x 0, x 1, x 2)) :=
    ((measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2)))
  have hcomp : (fun ω : Fin N → X => (ω i, (ω j, ω k))) =
      (fun x : Fin 3 → X => (x 0, x 1, x 2)) ∘ (fun ω : Fin N → X => fun a : Fin 3 => ω (![i, j, k] a)) := by
    funext ω
    rfl
  rw [hcomp, ← Measure.map_map hT hR, h1, h2]

/-- Pair L¹ bound: `∫ |Σ_{i≠j} m(ω i, ω j)| dπ ≤ N² ∫ |m| d(μ⊗μ)`. -/
theorem zsp11_pair_L1 {μ : Measure X} [IsProbabilityMeasure μ] {N : ℕ}
    (m : X → X → ℝ) (hm : Measurable (fun p : X × X => m p.1 p.2))
    (hmI : Integrable (fun p : X × X => |m p.1 p.2|) (μ.prod μ)) :
    ∫ ω, |∑ i : Fin N, ∑ j : Fin N, if i ≠ j then m (ω i) (ω j) else 0|
        ∂(Measure.pi fun _ : Fin N => μ)
      ≤ (N : ℝ) ^ 2 * ∫ p, |m p.1 p.2| ∂(μ.prod μ) := by
  set π := Measure.pi fun _ : Fin N => μ with hπ
  set I : ℝ := ∫ p, |m p.1 p.2| ∂(μ.prod μ) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun p => abs_nonneg _
  have hgm : Measurable (fun p : X × X => |m p.1 p.2|) := continuous_abs.measurable.comp hm
  -- the single distinct-pair summand
  have hone : ∀ i j : Fin N, i ≠ j →
      Integrable (fun ω : Fin N → X => |m (ω i) (ω j)|) π ∧
      ∫ ω, |m (ω i) (ω j)| ∂π = I := by
    intro i j hij
    have hfm : Measurable (fun ω : Fin N → X => (ω i, ω j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have hmap := RieszChaos.Proofs.be_map_pair (μ := μ) (N := N) hij
    have hint : Integrable (fun p : X × X => |m p.1 p.2|)
        (Measure.map (fun ω : Fin N → X => (ω i, ω j)) π) := by
      rw [hmap]; exact hmI
    have hI' := (integrable_map_measure hgm.aestronglyMeasurable hfm.aemeasurable).1 hint
    refine ⟨hI', ?_⟩
    have hint2 := integral_map (μ := π) hfm.aemeasurable hgm.aestronglyMeasurable
    rw [hmap] at hint2
    exact hint2.symm
  have hterm : ∀ i j : Fin N, Integrable (fun ω : Fin N → X =>
      if i ≠ j then |m (ω i) (ω j)| else 0) π := by
    intro i j
    by_cases hij : i ≠ j
    · simp only [if_pos hij]; exact (hone i j hij).1
    · simp only [if_neg hij]; exact integrable_zero _ _ _
  have hpt : ∀ ω : Fin N → X, |∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then m (ω i) (ω j) else 0)| ≤
      ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then |m (ω i) (ω j)| else 0) := by
    intro ω
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs <;> simp
  have hbound : ∀ i j : Fin N, ∫ ω, (if i ≠ j then |m (ω i) (ω j)| else 0) ∂π ≤ I := by
    intro i j
    by_cases hij : i ≠ j
    · simp only [if_pos hij]; exact (hone i j hij).2.le
    · simp only [if_neg hij, integral_zero]; exact hI0
  calc ∫ ω, |∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then m (ω i) (ω j) else 0)| ∂π
      ≤ ∫ ω, ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then |m (ω i) (ω j)| else 0) ∂π :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _)
          (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j)
          (Filter.Eventually.of_forall hpt)
    _ = ∑ i : Fin N, ∑ j : Fin N, ∫ ω, (if i ≠ j then |m (ω i) (ω j)| else 0) ∂π := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hterm i j)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ (fun j _ => hterm i j)]
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, I :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hbound i j
    _ = (N : ℝ) ^ 2 * I := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

/-- Triple L¹ bound: `∫ |Σ_{i,j,k distinct} g(ω i, (ω j, ω k))| dπ ≤ N³ ∫ |g| d(μ⊗(μ⊗μ))`. -/
theorem zsp11_triple_L1 {μ : Measure X} [IsProbabilityMeasure μ] {N : ℕ}
    (g : X → X × X → ℝ) (hg : Measurable (fun q : X × (X × X) => g q.1 q.2))
    (hgI : Integrable (fun q : X × (X × X) => |g q.1 q.2|) (μ.prod (μ.prod μ))) :
    ∫ ω, |∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        (if i ≠ j ∧ i ≠ k ∧ j ≠ k then g (ω i) (ω j, ω k) else 0)|
        ∂(Measure.pi fun _ : Fin N => μ)
      ≤ (N : ℝ) ^ 3 * ∫ q, |g q.1 q.2| ∂(μ.prod (μ.prod μ)) := by
  set π := Measure.pi fun _ : Fin N => μ with hπ
  set I : ℝ := ∫ q, |g q.1 q.2| ∂(μ.prod (μ.prod μ)) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun q => abs_nonneg _
  have hgm : Measurable (fun q : X × (X × X) => |g q.1 q.2|) := continuous_abs.measurable.comp hg
  have hone : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      Integrable (fun ω : Fin N → X => |g (ω i) (ω j, ω k)|) π ∧
      ∫ ω, |g (ω i) (ω j, ω k)| ∂π = I := by
    intro i j k hij hik hjk
    have hfm : Measurable (fun ω : Fin N → X => (ω i, (ω j, ω k))) :=
      (measurable_pi_apply i).prodMk ((measurable_pi_apply j).prodMk (measurable_pi_apply k))
    have hmap := zsp11_map_triple (μ := μ) (N := N) hij hik hjk
    have hint : Integrable (fun q : X × (X × X) => |g q.1 q.2|)
        (Measure.map (fun ω : Fin N → X => (ω i, (ω j, ω k))) π) := by
      rw [hmap]; exact hgI
    have hI' := (integrable_map_measure hgm.aestronglyMeasurable hfm.aemeasurable).1 hint
    refine ⟨hI', ?_⟩
    have hint2 := integral_map (μ := π) hfm.aemeasurable hgm.aestronglyMeasurable
    rw [hmap] at hint2
    exact hint2.symm
  have hterm : ∀ i j k : Fin N, Integrable (fun ω : Fin N → X =>
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then |g (ω i) (ω j, ω k)| else 0) π := by
    intro i j k
    by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · simp only [if_pos h]; exact (hone i j k h.1 h.2.1 h.2.2).1
    · simp only [if_neg h]; exact integrable_zero _ _ _
  have hpt : ∀ ω : Fin N → X, |∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      (if i ≠ j ∧ i ≠ k ∧ j ≠ k then g (ω i) (ω j, ω k) else 0)| ≤
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      (if i ≠ j ∧ i ≠ k ∧ j ≠ k then |g (ω i) (ω j, ω k)| else 0) := by
    intro ω
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    split_ifs <;> simp
  have hbound : ∀ i j k : Fin N, ∫ ω, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then |g (ω i) (ω j, ω k)| else 0) ∂π
      ≤ I := by
    intro i j k
    by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · simp only [if_pos h]; exact (hone i j k h.1 h.2.1 h.2.2).2.le
    · simp only [if_neg h, integral_zero]; exact hI0
  calc ∫ ω, |∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        (if i ≠ j ∧ i ≠ k ∧ j ≠ k then g (ω i) (ω j, ω k) else 0)| ∂π
      ≤ ∫ ω, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        (if i ≠ j ∧ i ≠ k ∧ j ≠ k then |g (ω i) (ω j, ω k)| else 0) ∂π :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _)
          (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
            integrable_finsetSum _ fun k _ => hterm i j k)
          (Filter.Eventually.of_forall hpt)
    _ = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        ∫ ω, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then |g (ω i) (ω j, ω k)| else 0) ∂π := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
          integrable_finsetSum _ fun k _ => hterm i j k)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hterm i j k)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum _ (fun k _ => hterm i j k)]
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, I :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
          hbound i j k
    _ = (N : ℝ) ^ 3 * I := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

end RieszChaos.ProofsB

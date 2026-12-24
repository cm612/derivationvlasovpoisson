module

public import RieszChaos.Proofs.BeStaticSum
public import RieszChaos.Proofs.BeCross
public import RieszChaos.Proofs.BeTriple

/-!
# L¹ and L² estimates for the static error (FILE 3)

Generic bounds used in `BeStatic`: the crude `L¹` bound for an ordered pair sum, and the
centred-sum bounds obtained from FILE 1 (`be_*`).
-/

@[expose] public section

open MeasureTheory Finset

namespace RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X]

/-- Crude `L¹` bound for an ordered pair sum: no cancellation is used. -/
theorem bs_pair_L1 {μ : Measure X} [IsProbabilityMeasure μ] {N : ℕ} {m : X → X → ℝ}
    (hm : Measurable (fun p : X × X => m p.1 p.2))
    (hI : Integrable (fun p : X × X => m p.1 p.2) (μ.prod μ)) (M : ℝ) :
    ∫ ω, |∑ i : Fin N, ∑ j : Fin N, if i ≠ j then m (ω i) (ω j) - M else 0|
        ∂(Measure.pi fun _ : Fin N => μ)
      ≤ (N : ℝ) ^ 2 * (∫ q, |m q.1 q.2| ∂(μ.prod μ) + |M|) := by
  have habs : Integrable (fun p : X × X => |m p.1 p.2|) (μ.prod μ) := hI.abs
  have hmeasabs : Measurable (fun p : X × X => |m p.1 p.2|) :=
    continuous_abs.measurable.comp hm
  -- pointwise bound by the sum of absolute values
  have hpt : ∀ ω : Fin N → X,
      |∑ i : Fin N, ∑ j : Fin N, if i ≠ j then m (ω i) (ω j) - M else 0|
        ≤ ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then |m (ω i) (ω j) - M| else 0 := by
    intro ω
    refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    split_ifs
    · rfl
    · simp
  -- each off-diagonal term
  have hterm : ∀ i j : Fin N, i ≠ j →
      ∫ ω, |m (ω i) (ω j) - M| ∂(Measure.pi fun _ : Fin N => μ)
        ≤ ∫ q, |m q.1 q.2| ∂(μ.prod μ) + |M| := by
    intro i j hij
    have hG : Measurable (fun q : X × X => |m q.1 q.2|) := hmeasabs
    have hbd : ∫ ω, |m (ω i) (ω j)| ∂(Measure.pi fun _ : Fin N => μ)
        = ∫ q, |m q.1 q.2| ∂(μ.prod μ) :=
      be_integral_pair (μ := μ) hij hG
    have hI1 : Integrable (fun ω : Fin N → X => |m (ω i) (ω j)|)
        (Measure.pi fun _ : Fin N => μ) := by
      have := be_integrable_pair (μ := μ) hij hG habs
      exact this
    have hI2 : Integrable (fun ω : Fin N → X => |m (ω i) (ω j)| + |M|)
        (Measure.pi fun _ : Fin N => μ) := hI1.add (integrable_const _)
    calc ∫ ω, |m (ω i) (ω j) - M| ∂(Measure.pi fun _ : Fin N => μ)
        ≤ ∫ ω, (|m (ω i) (ω j)| + |M|) ∂(Measure.pi fun _ : Fin N => μ) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _)
            hI2 (Filter.Eventually.of_forall fun ω => ?_)
          have := abs_sub (m (ω i) (ω j)) M
          linarith
      _ = ∫ q, |m q.1 q.2| ∂(μ.prod μ) + |M| := by
          rw [integral_add hI1 (integrable_const _), hbd, integral_const]
          simp
  -- integrate the pointwise bound
  have hint_term : ∀ i j : Fin N, Integrable
      (fun ω : Fin N → X => if i ≠ j then |m (ω i) (ω j) - M| else 0)
      (Measure.pi fun _ : Fin N => μ) := by
    intro i j
    split_ifs with hij
    · have hG : Measurable (fun q : X × X => |m q.1 q.2|) := hmeasabs
      have hI1 : Integrable (fun ω : Fin N → X => |m (ω i) (ω j)|)
          (Measure.pi fun _ : Fin N => μ) := be_integrable_pair (μ := μ) hij hG habs
      have hI2 : Integrable (fun ω : Fin N → X => |m (ω i) (ω j)| + |M|)
          (Measure.pi fun _ : Fin N => μ) := hI1.add (integrable_const _)
      refine Integrable.mono' hI2 ?_ (Filter.Eventually.of_forall fun ω => ?_)
      · have hpair : Measurable (fun ω : Fin N → X => (ω i, ω j)) :=
          (measurable_pi_apply i).prodMk (measurable_pi_apply j)
        have hm' : Measurable (fun ω : Fin N → X => m (ω i) (ω j)) := hm.comp hpair
        exact ((continuous_abs.measurable.comp (hm'.sub measurable_const))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_abs]
        have := abs_sub (m (ω i) (ω j)) M
        have := abs_nonneg M
        have := abs_nonneg (m (ω i) (ω j))
        linarith [abs_sub (m (ω i) (ω j)) M]
    · exact integrable_const _
  calc ∫ ω, |∑ i : Fin N, ∑ j : Fin N, if i ≠ j then m (ω i) (ω j) - M else 0|
        ∂(Measure.pi fun _ : Fin N => μ)
      ≤ ∫ ω, ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then |m (ω i) (ω j) - M| else 0
          ∂(Measure.pi fun _ : Fin N => μ) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => abs_nonneg _) ?_
          (Filter.Eventually.of_forall hpt)
        exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_term i j
    _ = ∑ i : Fin N, ∑ j : Fin N, ∫ ω, (if i ≠ j then |m (ω i) (ω j) - M| else 0)
          ∂(Measure.pi fun _ : Fin N => μ) := by
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_term i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => hint_term i j]
    _ ≤ ∑ i : Fin N, ∑ j : Fin N, (∫ q, |m q.1 q.2| ∂(μ.prod μ) + |M|) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        split_ifs with hij
        · exact hterm i j hij
        · simp only [integral_zero]
          exact add_nonneg (integral_nonneg fun q => abs_nonneg _) (abs_nonneg M)
    _ = (N : ℝ) ^ 2 * (∫ q, |m q.1 q.2| ∂(μ.prod μ) + |M|) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end RieszChaos.Proofs

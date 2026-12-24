module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

@[expose] public section

namespace ChaosF.S6

open MeasureTheory

private theorem geom_sum_le_two (S : Finset ℕ) : ∑ k ∈ S, (1/2:ℝ)^k ≤ 2 := by
  have h : Summable (fun k : ℕ => (1/2:ℝ)^k) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine (h.sum_le_tsum S (fun k _ => by positivity)).trans_eq ?_
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private theorem geom_row (S : Finset ℕ) (i : ℕ) :
    ∑ j ∈ S, (1/2:ℝ)^((i-j)+(j-i)) ≤ 4 := by
  classical
  let P := S.filter fun j => i ≤ j
  let Q := S.filter fun j => ¬ i ≤ j
  have hP : ∑ j ∈ P, (1/2:ℝ)^((i-j)+(j-i)) ≤ 2 := by
    have he : ∑ j ∈ P, (1/2:ℝ)^((i-j)+(j-i)) = ∑ k ∈ P.image (·-i), (1/2:ℝ)^k := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro j hj
        have hi : i ≤ j := (Finset.mem_filter.mp hj).2
        rw [Nat.sub_eq_zero_of_le hi,zero_add]
      · intro k hk l hl hkl
        have hk' : i ≤ k := (Finset.mem_filter.mp hk).2
        have hl' : i ≤ l := (Finset.mem_filter.mp hl).2
        change k-i=l-i at hkl
        omega
    rw [he]
    exact geom_sum_le_two _
  have hQ : ∑ j ∈ Q, (1/2:ℝ)^((i-j)+(j-i)) ≤ 2 := by
    have he : ∑ j ∈ Q, (1/2:ℝ)^((i-j)+(j-i)) = ∑ k ∈ Q.image (i-·), (1/2:ℝ)^k := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro j hj
        have hj' : j ≤ i := le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hj).2)
        rw [Nat.sub_eq_zero_of_le hj',add_zero]
      · intro k hk l hl hkl
        have hk' : ¬ i ≤ k := (Finset.mem_filter.mp hk).2
        have hl' : ¬ i ≤ l := (Finset.mem_filter.mp hl).2
        change i-k=i-l at hkl
        omega
    rw [he]
    exact geom_sum_le_two _
  rw [← Finset.sum_filter_add_sum_filter_not S (fun j => i ≤ j)]
  linarith

private theorem pow_ratio (i j : ℕ) (h : i ≤ j) :
    (1/2:ℝ)^j * (2:ℝ)^i = (1/2:ℝ)^(j-i) := by
  nth_rw 1 [show j = (j-i)+i by omega]
  rw [pow_add,mul_assoc,←mul_pow]
  norm_num

/-- A dyadic family whose shell cap decays like (2^{-j}), while its mean
grows like (2^j), has a second-moment loss linear in the number of shells.
Bounding the two off-diagonal products in both orders yields the summable
geometric factor, rather than a quadratic loss in the number of shells. -/
theorem dyadic_second_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (S : Finset ℕ) (f : ℕ → Ω → ℝ) (A B : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : ∀ i ∈ S, Measurable (f i))
    (hpos : ∀ i ∈ S, ∀ ω, 0 ≤ f i ω)
    (hcap : ∀ i ∈ S, ∀ ω, f i ω ≤ B*(1/2:ℝ)^i)
    (hmean : ∀ i ∈ S, ∫ ω, f i ω ∂μ ≤ A*(2:ℝ)^i) :
    (∫ ω, (∑ i ∈ S, f i ω)^2 ∂μ) ≤ 4*(S.card:ℝ)*(A*B) := by
  classical
  have integrable_f (i : ℕ) (hi : i ∈ S) : Integrable (f i) μ := by
    refine Integrable.mono' (integrable_const (B*(1/2:ℝ)^i)) (hf i hi).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (hpos i hi ω)]
      exact hcap i hi ω
  have integrable_ff (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) : Integrable (fun ω => f i ω*f j ω) μ := by
    refine Integrable.mono' (integrable_const ((B*(1/2:ℝ)^i)*(B*(1/2:ℝ)^j)))
      ((hf i hi).mul (hf j hj)).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (mul_nonneg (hpos i hi ω) (hpos j hj ω))]
      exact mul_le_mul (hcap i hi ω) (hcap j hj ω) (hpos _ hj _) (by positivity)
  have hp (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) :
      ∫ ω, f i ω*f j ω ∂μ ≤ (A*B)*(1/2:ℝ)^((i-j)+(j-i)) := by
    have hle (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) :
        ∫ ω, f i ω*f j ω ∂μ ≤ (B*(1/2:ℝ)^i)*(A*(2:ℝ)^j) := calc
      _ ≤ ∫ ω, (B*(1/2:ℝ)^i)*f j ω ∂μ :=
        integral_mono (integrable_ff i hi j hj) ((integrable_f j hj).const_mul _)
          (fun ω => mul_le_mul_of_nonneg_right (hcap i hi ω) (hpos _ hj _))
      _ = (B*(1/2:ℝ)^i)*(∫ ω, f j ω ∂μ) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmean j hj) (by positivity)
    rcases le_total i j with hij|hji
    · have hcomm : (∫ ω, f i ω*f j ω ∂μ) = ∫ ω, f j ω*f i ω ∂μ := by simp only [mul_comm]
      rw [hcomm,Nat.sub_eq_zero_of_le hij,zero_add]
      exact (hle j hj i hi).trans_eq (by rw [←pow_ratio i j hij]; ring)
    · rw [Nat.sub_eq_zero_of_le hji,add_zero]
      exact (hle i hi j hj).trans_eq (by rw [←pow_ratio j i hji]; ring)
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ (fun j hj => integrable_ff i hi j hj))]
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ∫ ω, f i ω*f j ω ∂μ :=
      Finset.sum_congr rfl fun i hi => integral_finsetSum _ (fun j hj => integrable_ff i hi j hj)
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (A*B)*(1/2:ℝ)^((i-j)+(j-i)) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hp i hi j hj
    _ ≤ ∑ i ∈ S, (A*B)*4 := by
      apply Finset.sum_le_sum
      intro i _
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_row S i) (mul_nonneg hA hB)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

end ChaosF.S6

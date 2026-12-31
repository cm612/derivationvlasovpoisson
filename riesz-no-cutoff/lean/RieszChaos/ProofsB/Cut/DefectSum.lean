module

public import RieszChaos.ProofsB.Cut.DefectMarginal
public import RieszChaos.ProofsB.Mid.MidSumMultiplicity

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

/-- Summing an integrable family of first-norm estimates costs one copy
of the finite index set. -/
theorem cut_defect_sum {ι : Type} {N : ℕ} {f : ℝ → Phase → ℝ} {s : ℝ}
    (S : Finset ι) (V : ι → Config N → ℝ) {B : ℝ}
    (h : ∀ i ∈ S, Integrable (V i) (productLaw f s N) ∧ configL1Norm f s (V i) ≤ B) :
    Integrable (fun Z => ∑ i ∈ S, V i Z) (productLaw f s N) ∧
      configL1Norm f s (fun Z => ∑ i ∈ S, V i Z) ≤ (S.card:ℝ)*B := by
  have hi := integrable_finsetSum S (fun i hi => (h i hi).1)
  refine ⟨hi,?_⟩
  unfold configL1Norm
  calc
    _ ≤ ∫ Z, (∑ i ∈ S, |V i Z|) ∂productLaw f s N := integral_mono hi.abs
      (integrable_finsetSum S fun i hi => (h i hi).1.abs)
      (fun Z => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i ∈ S, configL1Norm f s (V i) := integral_finsetSum S fun i hi => (h i hi).1.abs
    _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum fun i hi => (h i hi).2
    _ = _ := by simp [nsmul_eq_mul]

/-- Two distinct labels with the usual normalization pay one power
of the particle number in first norm. -/
theorem cut_defect_pair_sum {N : ℕ} (hN : 1 ≤ N) {f : ℝ → Phase → ℝ} {s : ℝ}
    (V : Fin N → Fin N → Config N → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i j, i ≠ j → Integrable (V i j) (productLaw f s N) ∧
      configL1Norm f s (V i j) ≤ B) :
    let P := fun Z => (N:ℝ)⁻¹ * midPairSum (fun i j => V i j Z)
    Integrable P (productLaw f s N) ∧ configL1Norm f s P ≤ (N:ℝ)*B := by
  intro P
  have hi := cut_defect_sum Finset.univ
    (fun i Z => ∑ j : Fin N, if i ≠ j then V i j Z else 0) (B := (N:ℝ)*B) (fun i _ => by
      simpa only [Finset.card_univ,Fintype.card_fin] using
        (cut_defect_sum Finset.univ (fun j Z => if i ≠ j then V i j Z else 0) (B := B)
          (fun j _ => by
            by_cases e : i ≠ j
            · simpa only [ite_eq_left e] using h i j e
            · simpa only [ite_eq_right e,configL1Norm,abs_zero,integral_zero] using
                And.intro (show Integrable (fun _ : Config N => (0:ℝ)) (productLaw f s N) from integrable_zero _ _ _) hB)))
  have hp : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  refine ⟨hi.1.const_mul _,?_⟩
  unfold P configL1Norm
  simp_rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hp.le),integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hi.2 (inv_nonneg.mpr hp.le)).trans_eq ?_
  rw [Finset.card_univ,Fintype.card_fin]
  field_simp

/-- Three distinct labels with the usual normalization pay two powers
of the particle number in first norm. -/
theorem cut_defect_triple_sum {N : ℕ} (hN : 1 ≤ N) {f : ℝ → Phase → ℝ} {s : ℝ}
    (V : Fin N → Fin N → Fin N → Config N → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Integrable (V i j k) (productLaw f s N) ∧
      configL1Norm f s (V i j k) ≤ B) :
    let P := fun Z => (N:ℝ)⁻¹ * midTripleSum (fun i j k => V i j k Z)
    Integrable P (productLaw f s N) ∧ configL1Norm f s P ≤ (N:ℝ)^2*B := by
  intro P
  let W (i j k : Fin N) (Z : Config N) := if i ≠ j ∧ i ≠ k ∧ j ≠ k then V i j k Z else 0
  have hW (i j k : Fin N) :
      Integrable (W i j k) (productLaw f s N) ∧ configL1Norm f s (W i j k) ≤ B := by
    by_cases e : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · simpa only [W,ite_eq_left e] using h i j k e.1 e.2.1 e.2.2
    · simpa only [W,ite_eq_right e,configL1Norm,abs_zero,integral_zero] using
        And.intro (show Integrable (fun _ : Config N => (0:ℝ)) (productLaw f s N) from integrable_zero _ _ _) hB
  have hi₁ (i j : Fin N) := cut_defect_sum Finset.univ (W i j) (fun k _ => hW i j k)
  have hi₂ (i : Fin N) := cut_defect_sum Finset.univ (fun j Z => ∑ k : Fin N, W i j k Z)
    (fun j _ => hi₁ i j)
  have hi := cut_defect_sum Finset.univ (fun i Z => ∑ j : Fin N, ∑ k : Fin N, W i j k Z)
    (fun i _ => hi₂ i)
  have hp : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  refine ⟨hi.1.const_mul _,?_⟩
  unfold P configL1Norm
  simp_rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hp.le),integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hi.2 (inv_nonneg.mpr hp.le)).trans_eq ?_
  rw [Finset.card_univ,Fintype.card_fin]
  field_simp
  <;> ring

end RieszChaos.ProofsB

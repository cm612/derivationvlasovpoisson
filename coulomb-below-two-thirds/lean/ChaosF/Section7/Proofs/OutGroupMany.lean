module

public import ChaosF.Section7.Proofs.OutGroupOne

/-! # One tube family for many impulse-controlled groups -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7
open scoped Classical

private lemma out_group_many_union {ι : Type} (J : Finset ι) (𝒰 : ι → Finset Seg) :
    (∑ σ ∈ J.biUnion 𝒰, (1 + ‖σ.v‖)) ≤ ∑ j ∈ J, ∑ σ ∈ 𝒰 j, (1 + ‖σ.v‖) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hj]
    calc
      _ ≤ (∑ σ ∈ 𝒰 j ∪ J.biUnion 𝒰, (1 + ‖σ.v‖)) +
          ∑ σ ∈ 𝒰 j ∩ J.biUnion 𝒰, (1 + ‖σ.v‖) :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun σ _ => by positivity)
      _ = (∑ σ ∈ 𝒰 j, (1 + ‖σ.v‖)) + ∑ σ ∈ J.biUnion 𝒰, (1 + ‖σ.v‖) :=
        Finset.sum_union_inter
      _ ≤ _ := add_le_add le_rfl ih

/-- The cost of covering the selected paths is controlled by the number
of their groups and the sum of their group impulses. -/
theorem out_group_many (n : ℕ) :
    ∃ m : ℕ, ∀ CK : ℝ, 0 < CK →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (K : Pos → Pos), Continuous K →
        (∃ g : ℝ → ℝ, (∀ r, 0 ≤ g r) ∧ ∀ x, K x = g ‖x‖ • x) →
        (∀ x, x ≠ 0 → ‖K x‖ ≤ CK / ‖x‖ ^ 2) →
        ∀ (q d h M a b : ℝ), 0 < q → 0 < d → 0 < h →
          a ≤ b → b - a ≤ h → q * h ^ 2 ≤ c * d ^ 3 → 3 ≤ M →
          ∀ {N : ℕ} (J : Finset (Fin N)) (S : Fin N → Finset (Fin N)),
          (∀ j ∈ J, (S j).card ≤ n ∧ j ∈ S j) →
          ∀ (X V : ℝ → Fin N → Pos) (F : Fin N → ℝ → Fin N → Pos),
            (∀ j ∈ J, ∀ i ∈ S j, ∀ u ∈ Icc a b,
              HasDerivWithinAt (fun u => X u i) (V u i) (Icc a b) u ∧
              HasDerivWithinAt (fun u => V u i)
                (q • ∑ l ∈ (S j).erase i, K (X u i - X u l) + F j u i) (Icc a b) u) →
            (∀ j ∈ J, ∀ i ∈ S j, ContinuousOn (fun u => F j u i) (Icc a b)) →
            (∀ j ∈ J, ∀ u ∈ Icc a b, ∀ i ∈ S j, ∀ l ∈ S j, ‖X u i - X u l‖ ≤ M * d) →
            ∀ V₀ : ℝ, 0 ≤ V₀ → (∀ j ∈ J, ∀ i ∈ S j, ∀ u ∈ Icc a b, ‖V u i‖ ≤ V₀) →
            ∃ 𝒮 : Finset Seg, (∑ σ ∈ 𝒮, (1 + ‖σ.v‖)) ≤
              ((J.card : ℝ) + h * (∑ j ∈ J, ∫ u in a..b, ∑ i ∈ S j, ‖F j u i‖) / d) *
                (C * Real.log M ^ m * (1 + C * d / h) * ((n : ℝ) * (1 + V₀))) ∧
              ∀ j ∈ J, ∀ u ∈ Icc a b, ∃ σ ∈ 𝒮, σ.Near (C * d) u (X u j) := by
  classical
  obtain ⟨m, hone⟩ := out_group_one n
  refine ⟨m, fun CK hCK => ?_⟩
  obtain ⟨C, c, hC, hc, hone⟩ := hone CK hCK
  refine ⟨C, c, hC, hc, ?_⟩
  intro K hK hrad hforce q d h M a b hq hd hh hab hlen hsmall hM N J S hS X V F hdv hF hdiam V₀ hV₀ hV
  choose! 𝒰 hbudget hcov using fun j (hj : j ∈ J) =>
    hone K hK hrad hforce q d h M a b hq hd hh hab hlen hsmall hM
      (S j) (hS j hj).1 X V (F j) (hdv j hj) (hF j hj) (hdiam j hj) V₀ hV₀ (hV j hj)
  refine ⟨J.biUnion 𝒰, ?_, ?_⟩
  · refine (out_group_many_union J 𝒰).trans ((Finset.sum_le_sum hbudget).trans_eq ?_)
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    simp
  · intro j hj u hu
    obtain ⟨σ, hσ, hnear⟩ := hcov j hj j (hS j hj).2 u hu
    exact ⟨σ, Finset.mem_biUnion.mpr ⟨j, hj, hσ⟩, hnear⟩

end ChaosF.Proofs

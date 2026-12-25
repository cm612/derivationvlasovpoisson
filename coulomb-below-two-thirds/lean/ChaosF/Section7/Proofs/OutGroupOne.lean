module

public import ChaosF.Section7.Proofs.OutGroupUniform
public import ChaosF.Section7.Proofs.OutGroupPartition
public import ChaosF.Section7.Proofs.OutGroupMerge

/-! # An impulse-controlled affine tube family for a single group -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7
open scoped Classical

private lemma out_group_union_budget (J : Finset ℕ) (𝒰 : ℕ → Finset Seg)
    {B : ℝ} (hB : ∀ j ∈ J, (∑ σ ∈ 𝒰 j, (1 + ‖σ.v‖)) ≤ B) :
    (∑ σ ∈ J.biUnion 𝒰, (1 + ‖σ.v‖)) ≤ (J.card : ℝ) * B := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm ((J.card : ℝ) * B)]
    calc
      _ ≤ (∑ σ ∈ 𝒰 j ∪ J.biUnion 𝒰, (1 + ‖σ.v‖)) +
          ∑ σ ∈ 𝒰 j ∩ J.biUnion 𝒰, (1 + ‖σ.v‖) :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun σ _ => by positivity)
      _ = (∑ σ ∈ 𝒰 j, (1 + ‖σ.v‖)) + ∑ σ ∈ J.biUnion 𝒰, (1 + ‖σ.v‖) :=
        Finset.sum_union_inter
      _ ≤ _ := add_le_add (hB j (Finset.mem_insert_self _ _))
        (ih fun k hk => hB k (Finset.mem_insert_of_mem hk))

/-- Partition the exterior impulse and merge the affine covers of the pieces. -/
theorem out_group_one (n : ℕ) :
    ∃ m : ℕ, ∀ CK : ℝ, 0 < CK →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (K : Pos → Pos), Continuous K →
        (∃ g : ℝ → ℝ, (∀ r, 0 ≤ g r) ∧ ∀ x, K x = g ‖x‖ • x) →
        (∀ x, x ≠ 0 → ‖K x‖ ≤ CK / ‖x‖ ^ 2) →
        ∀ (q d h M a b : ℝ), 0 < q → 0 < d → 0 < h →
          a ≤ b → b - a ≤ h → q * h ^ 2 ≤ c * d ^ 3 → 3 ≤ M →
          ∀ {N : ℕ} (S : Finset (Fin N)), S.card ≤ n →
          ∀ (X V F : ℝ → Fin N → Pos),
            (∀ i ∈ S, ∀ u ∈ Icc a b,
              HasDerivWithinAt (fun u => X u i) (V u i) (Icc a b) u ∧
              HasDerivWithinAt (fun u => V u i)
                (q • ∑ j ∈ S.erase i, K (X u i - X u j) + F u i) (Icc a b) u) →
            (∀ i ∈ S, ContinuousOn (fun u => F u i) (Icc a b)) →
            (∀ u ∈ Icc a b, ∀ i ∈ S, ∀ j ∈ S, ‖X u i - X u j‖ ≤ M * d) →
            ∀ V₀ : ℝ, 0 ≤ V₀ → (∀ i ∈ S, ∀ u ∈ Icc a b, ‖V u i‖ ≤ V₀) →
            ∃ 𝒮 : Finset Seg, (∑ σ ∈ 𝒮, (1 + ‖σ.v‖)) ≤
              (1 + h * (∫ u in a..b, ∑ i ∈ S, ‖F u i‖) / d) *
                (C * Real.log M ^ m * (1 + C * d / h) * ((n : ℝ) * (1 + V₀))) ∧
              ∀ i ∈ S, ∀ u ∈ Icc a b, ∃ σ ∈ 𝒮, σ.Near (C * d) u (X u i) := by
  classical
  obtain ⟨m, hcover⟩ := out_group_uniform n
  refine ⟨m, fun CK hCK => ?_⟩
  obtain ⟨C, c, hC, hc, hcover⟩ := hcover CK 1 hCK one_pos
  refine ⟨C, c, hC, hc, ?_⟩
  intro K hK hrad hforce q d h M a b hq hd hh hab hlen hsmall hM N S hS X V F hdv hF hdiam V₀ hV₀ hV
  let g := fun u => ∑ i ∈ S, ‖F u i‖
  have hg : ContinuousOn g (Icc a b) :=
    continuousOn_finsetSum _ fun i hi => (hF i hi).norm
  obtain ⟨p, s, _, _, hp, hpiece, htime⟩ :=
    out_group_partition hab hd hh g hg (fun u _ => Finset.sum_nonneg fun j _ => norm_nonneg _)
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  let B := C * Real.log M ^ m * (1 + C * d / h) * ((n : ℝ) * (1 + V₀))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsum : (∑ _i ∈ S, (1 + V₀)) ≤ (n : ℝ) * (1 + V₀) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)
  have hlocal (j : ℕ) (hj : j ∈ Finset.range p) : ∃ U : Finset Seg,
      (∑ σ ∈ U, (1 + ‖σ.v‖)) ≤ B ∧
      ∀ i ∈ S, ∀ u ∈ Icc (s j) (s (j + 1)), ∃ σ ∈ U, σ.Near (C * d) u (X u i) := by
    obtain ⟨hl, hm, hr, hg⟩ := hpiece j (Finset.mem_range.mp hj)
    have hsub := Icc_subset_Icc hl hr
    obtain ⟨𝒯, h𝒯⟩ := hcover K hK hrad hforce q d h M (s j) (s (j + 1))
      hq hd hh hm (by linarith) hsmall hM S hS X V F
      (fun i hi u hu => ⟨(hdv i hi u (hsub hu)).1.mono hsub, (hdv i hi u (hsub hu)).2.mono hsub⟩)
      (fun i hi => (hF i hi).mono hsub) (by simpa [g] using hg)
      (fun u hu => hdiam u (hsub hu))
    exact out_group_cover S 𝒯 (fun _ => V₀) (by positivity) (by positivity)
      (fun i hi => (h𝒯 i hi).1)
      (fun i hi σ hσ => by
        obtain ⟨_, _, u, hu, hv⟩ := (h𝒯 i hi).2.2 σ hσ
        exact hv.trans (add_le_add (hV i hi u (hsub hu)) le_rfl))
      (fun _ _ => hV₀) hsum (fun i u => X u i) (s j) (s (j + 1)) (C * d)
      (fun i hi => (h𝒯 i hi).2.1)
  choose! 𝒰 hbudget hcov using hlocal
  refine ⟨(Finset.range p).biUnion 𝒰, ?_, ?_⟩
  · have hbudget' := out_group_union_budget (Finset.range p) 𝒰 hbudget
    rw [Finset.card_range] at hbudget'
    exact hbudget'.trans (mul_le_mul_of_nonneg_right hp hB)
  · intro i hi u hu
    obtain ⟨j, hj, hju⟩ := htime u hu
    have hj' := Finset.mem_range.mpr hj
    obtain ⟨σ, hσ, hnear⟩ := hcov j hj' i hi u hju
    exact ⟨σ, Finset.mem_biUnion.mpr ⟨j, hj', hσ⟩, hnear⟩

end ChaosF.Proofs

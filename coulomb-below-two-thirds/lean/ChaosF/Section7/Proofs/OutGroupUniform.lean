module

public import ChaosF.Section7.Proofs.OutGroupCover
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Uniform affine cover constants for groups of bounded size -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7

private lemma out_group_cover_mono {N m m' : ℕ} {a b C C' M d h : ℝ}
    (hd : 0 < d) (hh : 0 < h) (hM : 3 ≤ M) (hC : 0 ≤ C)
    (hCC : C ≤ C') (hm : m ≤ m') (S : Finset (Fin N)) (X V : ℝ → Fin N → Pos)
    (𝒮 : Fin N → Finset Seg)
    (h𝒮 : ∀ i ∈ S, ((𝒮 i).card : ℝ) ≤ C * Real.log M ^ m ∧
      (∀ u ∈ Icc a b, ∃ σ ∈ 𝒮 i, σ.Near (C * d) u (X u i)) ∧
      ∀ σ ∈ 𝒮 i, σ.lo ∈ Icc a b ∧ σ.hi ∈ Icc a b ∧
        ∃ u ∈ Icc a b, ‖σ.v‖ ≤ ‖V u i‖ + C * d / h) :
    ∀ i ∈ S, ((𝒮 i).card : ℝ) ≤ C' * Real.log M ^ m' ∧
      (∀ u ∈ Icc a b, ∃ σ ∈ 𝒮 i, σ.Near (C' * d) u (X u i)) ∧
      ∀ σ ∈ 𝒮 i, σ.lo ∈ Icc a b ∧ σ.hi ∈ Icc a b ∧
        ∃ u ∈ Icc a b, ‖σ.v‖ ≤ ‖V u i‖ + C' * d / h := by
  have hlog : 1 ≤ Real.log M :=
    (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hpow := pow_le_pow_right₀ hlog hm
  have hcd := mul_le_mul_of_nonneg_right hCC hd.le
  intro i hi
  obtain ⟨hcount, hcover, hseg⟩ := h𝒮 i hi
  refine ⟨hcount.trans (mul_le_mul hCC hpow (pow_nonneg (by linarith) _) (hC.trans hCC)),
    ?_, ?_⟩
  · intro u hu
    obtain ⟨σ, hσ, hn⟩ := hcover u hu
    exact ⟨σ, hσ, hn.1, hn.2.trans hcd⟩
  · intro σ hσ
    obtain ⟨hl, hr, u, hu, hv⟩ := hseg σ hσ
    exact ⟨hl, hr, u, hu, hv.trans (add_le_add (le_refl _) (div_le_div_of_nonneg_right hcd hh.le))⟩

/-- A common choice of constants covers all groups up to the given size. -/
theorem out_group_uniform (n : ℕ) :
    ∃ m : ℕ, ∀ CK C₀ : ℝ, 0 < CK → 0 < C₀ →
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
            (∫ u in a..b, ∑ i ∈ S, ‖F u i‖) ≤ C₀ * d / h →
            (∀ u ∈ Icc a b, ∀ i ∈ S, ∀ j ∈ S, ‖X u i - X u j‖ ≤ M * d) →
            ∃ 𝒮 : Fin N → Finset Seg, ∀ i ∈ S,
              ((𝒮 i).card : ℝ) ≤ C * Real.log M ^ m ∧
              (∀ u ∈ Icc a b, ∃ σ ∈ 𝒮 i, σ.Near (C * d) u (X u i)) ∧
              ∀ σ ∈ 𝒮 i, σ.lo ∈ Icc a b ∧ σ.hi ∈ Icc a b ∧
                ∃ u ∈ Icc a b, ‖σ.v‖ ≤ ‖V u i‖ + C * d / h := by
  induction n with
  | zero =>
    obtain ⟨m, hcover⟩ := out_group_affine_cover 0
    refine ⟨m, fun CK C₀ hCK hC₀ => ?_⟩
    obtain ⟨C, c, hC, hc, hcover⟩ := hcover CK C₀ hCK hC₀
    refine ⟨C, c, hC, hc, ?_⟩
    intro K hK hrad hforce q d h M a b hq hd hh hab hlen hsmall hM N S hS
    exact hcover K hK hrad hforce q d h M a b hq hd hh hab hlen hsmall hM S (by omega)
  | succ n ih =>
    obtain ⟨m₁, hind⟩ := ih
    obtain ⟨m₂, hcover⟩ := out_group_affine_cover (n + 1)
    refine ⟨max m₁ m₂, fun CK C₀ hCK hC₀ => ?_⟩
    obtain ⟨C₁, c₁, hC₁, hc₁, hind⟩ := hind CK C₀ hCK hC₀
    obtain ⟨C₂, c₂, hC₂, hc₂, hcover⟩ := hcover CK C₀ hCK hC₀
    refine ⟨max C₁ C₂, min c₁ c₂, hC₁.trans_le (le_max_left _ _), lt_min hc₁ hc₂, ?_⟩
    intro K hK hrad hforce q d h M a b hq hd hh hab hlen hsmall hM N S hS X V F hdv hF hcost hdiam
    have hsmall' {c : ℝ} (hc : min c₁ c₂ ≤ c) : q * h ^ 2 ≤ c * d ^ 3 :=
      hsmall.trans (mul_le_mul_of_nonneg_right hc (by positivity))
    by_cases hn : S.card ≤ n
    · obtain ⟨𝒮, h𝒮⟩ := hind K hK hrad hforce q d h M a b hq hd hh hab hlen
        (hsmall' (min_le_left _ _)) hM S hn X V F hdv hF hcost hdiam
      exact ⟨𝒮, out_group_cover_mono hd hh hM hC₁.le (le_max_left _ _) (le_max_left _ _) S X V 𝒮 h𝒮⟩
    · obtain ⟨𝒮, h𝒮⟩ := hcover K hK hrad hforce q d h M a b hq hd hh hab hlen
        (hsmall' (min_le_right _ _)) hM S (by omega) X V F hdv hF hcost hdiam
      exact ⟨𝒮, out_group_cover_mono hd hh hM hC₂.le (le_max_right _ _) (le_max_right _ _) S X V 𝒮 h𝒮⟩

end ChaosF.Proofs

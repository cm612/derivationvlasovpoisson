module

public import RieszChaos.Variants.ZeroDensityObjects
public import RieszChaos.Infra.Asymptotics

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace RieszChaos.ProofsB

/-! # Conditional closure of the overlap estimate (plan section Z6)

If the particle law of the true profile is TV-close to that of a regularised
profile `g N`, up to `2/N`, and the regularised overlap bound holds with any
loss `N^ε`, then the overlap estimate `ZeroOverlapEstimate` holds for `f`.
The factor `2/N` is absorbed into `2 N^{-ω} ≤ 2 N^ε overlapError N τ`
(`ω = coulombOmega ∈ (0,1]`), and `N = 0` is handled by `overlapError 0 = 0`. -/

theorem corollary_zero_overlap_of_regularised {T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile 2 T f) (g : ℕ → ℝ → Phase → ℝ)
    (hcpl : ∀ (N : ℕ) (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        tvDistPaper (particleLaw S (f s) (t - s)) (productLaw f t N) ≤
          tvDistPaper (particleLaw S (g N s) (t - s)) (productLaw (g N) t N) + 2 / (N : ℝ))
    (hest : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
          tvDistPaper (particleLaw S (g N s) (t - s)) (productLaw (g N) t N) ≤
            C * (N : ℝ) ^ ε * overlapError N (t - s)) :
    ZeroOverlapEstimate T f := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hest ε hε
  refine ⟨C + 2, by linarith, ?_⟩
  intro N S hS s t hs hst htT
  have h1 := hcpl N S hS s t hs hst htT
  have h2 := hbound N S hS s t hs hst htT
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have hov : overlapError 0 (t - s) = 0 := overlapError_zero _
    simp only [Nat.cast_zero, div_zero, add_zero, Real.zero_rpow hε.ne', mul_zero,
      hov] at h1 h2 ⊢
    linarith
  · have hN1 : 1 ≤ N := hN
    have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
    have hpow : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow hNr hε.le
    have hω1 : coulombOmega ≤ 1 := by unfold coulombOmega; norm_num
    have hω0 : 0 ≤ coulombOmega := coulombOmega_pos.le
    have hinv : (2 : ℝ) / (N : ℝ) ≤ 2 * (N : ℝ) ^ (-coulombOmega) := by
      have h := Real.rpow_le_rpow_of_exponent_le hNr
        (show (-1 : ℝ) ≤ -coulombOmega by linarith)
      rw [Real.rpow_neg_one] at h
      have e : (2 : ℝ) / (N : ℝ) = 2 * ((N : ℝ))⁻¹ := by ring
      rw [e]
      linarith
    have hovge : (N : ℝ) ^ (-coulombOmega) ≤ overlapError N (t - s) := by
      unfold overlapError
      have hτ : 0 ≤ (t - s) * (N : ℝ) ^ coulombOmega :=
        mul_nonneg (by linarith) (Real.rpow_nonneg hNpos.le _)
      linarith
    have hovnn : 0 ≤ (N : ℝ) ^ (-coulombOmega) := Real.rpow_nonneg hNpos.le _
    have hov0 : 0 ≤ overlapError N (t - s) := le_trans hovnn hovge
    have hup : overlapError N (t - s) ≤ (N : ℝ) ^ ε * overlapError N (t - s) :=
      le_mul_of_one_le_left hov0 hpow
    have e : (C + 2) * (N : ℝ) ^ ε * overlapError N (t - s)
        = C * (N : ℝ) ^ ε * overlapError N (t - s)
          + 2 * ((N : ℝ) ^ ε * overlapError N (t - s)) := by ring
    rw [e]
    linarith

end RieszChaos.ProofsB

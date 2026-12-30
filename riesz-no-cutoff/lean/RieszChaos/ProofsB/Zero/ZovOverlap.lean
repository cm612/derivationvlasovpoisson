module

public import RieszChaos.ProofsB.Zero.ZovMain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- Overlap estimate for a family `F N` of densities solving the transport equation of a
common field `E` (replacement of `varSup_overlap`, with the one-particle supremum replaced
by the moment bound `zov_self_L1`). -/
theorem zov_overlap {T : ℝ} {F : ℕ → ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    (h : ZovFamily T F E)
    (hmicro : ∀ S : (N : ℕ) → ℝ → Config N → Config N,
      (∀ N, IsRieszParticleFlow 2 (S N)) →
      ∃ P : (N : ℕ) → ℝ → Config N → ℝ,
        (∀ N, Measurable (Function.uncurry (P N))) ∧
        (∀ N, VarSupTransport T (S N) (P N)) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ N r, r ∈ Icc (0 : ℝ) T → ∀ z, |P N r z| ≤ C) ∧
        (∀ N r, r ∈ Icc (0 : ℝ) T →
          Integrable (P N r) (productLaw (F N) r N) ∧
          Integrable (varSupResidualAt T (F N) (S N) (P N) r) (productLaw (F N) r N)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
          sSup (range fun r : Icc (0 : ℝ) T =>
            ENNReal.ofReal ((N : ℝ) ^ coulombOmega * (∫ z, |P N r z| ∂productLaw (F N) r N) +
              (N : ℝ) ^ (-coulombOmega) *
                (∫ z, |varSupResidualAt T (F N) (S N) (P N) r z| ∂productLaw (F N) r N)))
            ≤ ENNReal.ofReal (K * (N : ℝ) ^ ε)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S → ∀ s t : ℝ,
        0 ≤ s → s ≤ t → t ≤ T →
          tvDistPaper (particleLaw S (F N s) (t - s)) (productLaw (F N) t N) ≤
            C * (N : ℝ) ^ ε * overlapError N (t - s) := by
  intro ε hε
  obtain ⟨B, hB0, hBL⟩ := zov_self_L1 h
  have hT := h.hT
  have hI : ∀ r ∈ Icc (0 : ℝ) T, r ∈ profileTimeInterval T :=
    fun r hr => ⟨hr.1, by linarith [hr.2]⟩
  have hpr : ∀ n : ℕ, 0 < n → ∀ s ∈ Icc (0 : ℝ) T,
      IsProbabilityMeasure (productLaw (F n) s n) :=
    fun n hn s hs => zov_isProb_productLaw (h.level n hn) (hI s hs) n
  have hfam : ∀ S : (n : ℕ) → ℝ → Config n → Config n,
      (∀ n, IsRieszParticleFlow 2 (S n)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        tvDistPaper (particleLaw (S n) (F n s) (t - s)) (productLaw (F n) t n) ≤
          C * (n : ℝ) ^ ε * varSupOverlapRate n (t - s) := by
    intro S hS
    obtain ⟨P, hm, hP, ⟨Cb, hCb, hcb⟩, hi, hp⟩ := hmicro S hS
    obtain ⟨K, hK, hk⟩ := hp ε hε
    refine ⟨Real.exp Cb * (2 * K + B), by positivity, ?_⟩
    filter_upwards [hk, eventually_gt_atTop 0] with N hN hn
    have hn1 : 1 ≤ N := hn
    intro s t hs hst ht
    have bounds (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) :
        (∫ z, |P N r z| ∂productLaw (F N) r N) ≤ K * (N : ℝ) ^ ε * (N : ℝ) ^ (-coulombOmega) ∧
        (∫ z, |varSupResidualAt T (F N) (S N) (P N) r z| ∂productLaw (F N) r N) ≤
          K * (N : ℝ) ^ ε * (N : ℝ) ^ coulombOmega := by
      apply varSup_overlap_split hn (integral_nonneg fun z => abs_nonneg _)
        (integral_nonneg fun z => abs_nonneg _) (by positivity)
      refine le_trans ?_ hN
      exact le_sSup ⟨⟨r, hr⟩, rfl⟩
    apply varSup_overlap_rate hn hε hCb hK hB0 hst le_rfl le_rfl
    exact zov_overlap_bound (h.level N hn1) (hS N) hn (hP N) (hm N) hs hst ht hB0
      (by positivity)
      (fun r hr => zov_isProb_productLaw (h.level N hn1) (hI r hr) N)
      (fun r hr => ⟨(hBL N hn1 r (hI r hr)).2.1, (hBL N hn1 r (hI r hr)).2.2⟩)
      (fun r hr z => hcb N r hr z) (fun r hr => hi N r hr)
      (fun r hr => (bounds r hr).1) (fun r hr => (bounds r hr).2)
  obtain ⟨C, hC0, hchoice⟩ := zov_overlap_choices hT hpr hε hfam
  refine ⟨C, hC0, ?_⟩
  intro N S hS s t hs hst ht
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp only [overlapError_zero, mul_zero, zov_tv_config_zero hS (F 0 s) (F 0) (t - s) t,
      le_refl]
  · exact hchoice N hN S hS s t hs hst ht

end RieszChaos.ProofsB

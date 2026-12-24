module

public import ChaosF.Section9.Proofs.LngAForcePoint
public import ChaosF.Section3.Proofs.SparseCells

/-! # Restriction of the sharp force estimates to long intervals -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Classical S3 S9

theorem lngA_force_tests (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ mc : ℕ, ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ P : Pm, mc ≤ P.mc → C₁ ≤ P.C → ∀ g < nSteps (longLen T N) te, ∀ (k : ℝ) (O : Finset (Fin N)), ForceTests P (longBlock E Z te g k O) E.f := by
  obtain ⟨C, hC, N₀, h⟩ := lngA_force_point T pad Cf cf a ha
  refine ⟨0, C, hC, 11, N₀, ?_⟩
  intro E hE hT N hlarge hN
  obtain ⟨S, G, hS, hG, hgood⟩ := h E hE hT N hlarge hN
  refine ⟨S, G, hS, hG, ?_⟩
  intro te hte Z hZ hz P _ hPC g _ k O
  have hpass := hgood te hte Z hZ hz
  let D := longBlock E Z te g k O
  have hL : C ≤ P.Lc N :=
    hPC.trans (le_mul_of_one_le_right (hC.le.trans hPC) (one_le_pow₀ (st_logScale_one hN)))
  have hlen : 0 ≤ longLen E.T N := by
    have hT' := hE.data.T_pos
    unfold longLen blockLen
    positivity
  have hstart : 0 ≤ D.t₀ := mul_nonneg (Nat.cast_nonneg _) hlen
  have hend : D.tf ≤ te - D.t₀ := by
    change min (((g : ℝ) + 1) * longLen E.T N) te - D.t₀ ≤ _
    linarith [min_le_right (((g : ℝ) + 1) * longLen E.T N) te]
  have htime (t₁ t₂ : ℝ) (h₁ : t₁ ∈ Icc 0 D.tf) (h₂ : t₂ ∈ Icc t₁ D.tf)
      (u : ℝ) (hu : u ∈ Icc t₁ t₂) : D.t₀ + u ∈ Icc 0 te :=
    ⟨add_nonneg hstart (h₁.1.trans hu.1), by linarith [hu.2, h₂.2]⟩
  have hδ : 0 ≤ (N : ℝ) ^ (-10 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hd : 0 < sc xb N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hM : 0 ≤ sc xb N + Real.sqrt (likelihoodScale N * charge N / sc xb N) +
      likelihoodScale N * charge N / sc xb N ^ 2 := by
    unfold likelihoodScale charge
    positivity
  constructor
  · intro j t₁ h₁ t₂ h₂
    refine omi_integral h₂.1 (hC.le.trans hL) hM hδ _ ?_
    intro u hu
    exact (hpass _ (htime _ _ h₁ h₂ u hu) j).1.trans (mul_le_mul_of_nonneg_right hL hM)
  · intro j t₁ h₁ t₂ h₂
    rw [← mul_one (P.Lc N * _)]
    refine omi_integral h₂.1 (hC.le.trans hL) zero_le_one hδ _ ?_
    intro u hu
    rw [mul_one]
    exact (hpass _ (htime _ _ h₁ h₂ u hu) j).2.trans hL

end ChaosF.Proofs

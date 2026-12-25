module

public import ChaosF.Section7.Proofs.HatTestsVisitGeometry

/-! # Transfer the untouched third-label encounter to the hatted marks -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7

theorem hat_tests_sparse_transfer {F : Pred} {N : ℕ} (s : ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) (hτ : 0 < scTau N) (hτ₁ : scTau N ≤ 1)
    (y u : ℝ) (hy : scRf N ≤ y) (hyu : y/scTau N ≤ u) (Zh : Config N) (ξ : Fin N → Pos)
    (hξ : ∀ k, ‖ξ k‖ ≤ 1) (i j : Fin N)
    (hhit : ∃ t ∈ Icc F.α F.θ, ‖(F.rel s (shift Zh ξ) i j t).1‖ ≤ y ∧
      ‖(F.rel s (shift Zh ξ) i j t).2‖ ≤ u) :
    ∃ t ∈ Icc F.α F.θ, ‖(F.rel s Zh i j t).1‖ ≤ 5*y ∧
      ‖(F.rel s Zh i j t).2‖ ≤ 5*u := by
  obtain ⟨t,ht,hd,hv⟩ := hhit
  have hR : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hu : scRf N ≤ u :=
    ((le_div_iff₀ hτ).mpr ((mul_le_of_le_one_right hR hτ₁).trans hy)).trans hyu
  have H := nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i j t ht
  have H₁ := (norm_fst_le _).trans H
  have H₂ := (norm_snd_le _).trans H
  rw [Prod.fst_sub] at H₁
  rw [Prod.snd_sub] at H₂
  refine ⟨t,ht,?_ ,?_⟩
  · have HH := norm_sub_le (F.rel s (shift Zh ξ) i j t).1
      ((F.rel s (shift Zh ξ) i j t).1-(F.rel s Zh i j t).1)
    rw [sub_sub_cancel] at HH
    linarith
  · have HH := norm_sub_le (F.rel s (shift Zh ξ) i j t).2
      ((F.rel s (shift Zh ξ) i j t).2-(F.rel s Zh i j t).2)
    rw [sub_sub_cancel] at HH
    linarith

end ChaosF.Proofs

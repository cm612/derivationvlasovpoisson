module

public import ChaosF.Section6.Proofs.GuardIntegrals

/-! # Integrating a regular kernel comparison over a restart interval -/

@[expose] public section

namespace ChaosF.Proofs

open S6 Set MeasureTheory

private lemma pth_regular_integral_scalar {a b K : ℝ} (hab : a ≤ b)
    (f g : ℝ → ℝ) (hg : IntegrableOn g (Icc a b))
    (hf : ∀ u ∈ Icc a b, 0 ≤ f u) (hfg : ∀ u ∈ Icc a b, f u ≤ K * g u) :
    (∫ u in a..b, f u) ≤ K * ∫ u in Icc a b, g u := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc, ← integral_const_mul]
  exact integral_mono_of_nonneg
    ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hf)) (hg.const_mul K)
    ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hfg))

theorem pth_regular_integral {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof)
    (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (hN : 2 ≤ N) (h : F.Setup s P Bs T pad Cf cf N)
    (i k : Fin N) {a b ℓ C E : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ Icc F.α F.θ)
    (hℓ : 0 ≤ ℓ) (f : ℝ → Pos)
    (hf : ∀ u ∈ Icc a b, ‖f u‖ ≤ C * (ℓ * E) * ((scRf N + ‖(F.rel s Z i k u).1‖) ^ 3)⁻¹) :
    ℓ * (charge N * ∫ u in a..b, ‖f u‖) ≤
      C * (ℓ ^ 2 / scTau N * (F.Bw s Z (Icc a b) i k * E)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have htau : 0 < scTau N := Real.rpow_pos_of_pos hn _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  let g := fun u => ((scRf N + ‖(F.rel s Z i k u).1‖) ^ 3)⁻¹
  have hi : IntegrableOn g (Icc a b) := (guard_B_int s Z P Bs T pad Cf cf h i k hR).mono_set hJ
  have hh := pth_regular_integral_scalar hab (fun u => ‖f u‖) g hi (fun _ _ => norm_nonneg _) hf
  calc
    _ ≤ ℓ * (charge N * (C * (ℓ * E) * ∫ u in Icc a b, g u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hq) hℓ
    _ = _ := by
      change _ = C * (ℓ ^ 2 / scTau N * ((charge N * scTau N * ∫ u in Icc a b, g u) * E))
      field_simp [htau.ne']

end ChaosF.Proofs

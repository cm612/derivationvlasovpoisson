module

public import ChaosF.Section9.Proofs.LngCPartNum
public import ChaosF.Section9.Proofs.LongParams

/-! A uniform power bound on the sum over partner speed bins. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9

theorem lngC_part_sum (G : Finset ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ D : Block N, BetaRange D.β →
      ∀ M y : ℝ, M ≤ 261/1000+y+lngC_part_δ → ∀ F : ℝ → Finset (Fin N),
        (∀ x ∈ G, ((F x).card:ℝ) ≤ 3*sc (M-x-100*lngC_part_δ) N) →
        (∑ x ∈ G, ((F x).card:ℝ)*(32*Real.pi*(charge N/D.ε)/sc (-x-2*lngC_part_δ) N)) ≤
          (N:ℝ)^(-lngC_part_δ)*sc y N := by
  let d := lngC_part_δ
  obtain ⟨N₀, hAbs⟩ := lp_absorb ((G.card:ℝ)*(96*Real.pi)) d lngC_part_δ_pos
  refine ⟨N₀, ?_⟩
  intro N hlarge hN D hβ M y hM F hF
  have hcharge : charge N = sc (-1) N := by simp [charge, sc, Real.rpow_neg_one]
  have hε : D.ε = sc (-D.β) N := rfl
  have hq : charge N / D.ε ≤ sc (-261/1000) N := by
    rw [hcharge, hε, lngC_part_div hN]
    exact dps_sc_mono (by omega) (by linarith [hβ.2])
  have hq₀ : 0 ≤ charge N / D.ε := by
    rw [hcharge, hε]
    exact div_nonneg (dps_sc_pos hN _).le (dps_sc_pos hN _).le
  let r := M-261/1000-98*d
  have hterm (x : ℝ) (hx : x ∈ G) :
      ((F x).card:ℝ)*(32*Real.pi*(charge N/D.ε)/sc (-x-2*d) N) ≤ 96*Real.pi*sc r N := by
    have hp := dps_sc_pos hN (-x-2*d)
    calc
      _ ≤ (3*sc (M-x-100*d) N) * (32*Real.pi*sc (-261/1000) N / sc (-x-2*d) N) :=
        mul_le_mul (hF x hx) (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hq (by positivity [Real.pi_pos])) hp.le)
          (by positivity [Real.pi_pos]) (by positivity [dps_sc_pos hN (M-x-100*d)])
      _ = (96*Real.pi) * (sc (M-x-100*d) N * sc (-261/1000) N / sc (-x-2*d) N) := by ring
      _ = _ := by
        rw [lngC_part_mul hN, lngC_part_div hN]
        congr 2
        dsimp only [r]
        ring
  calc
    _ ≤ ∑ _x ∈ G, 96*Real.pi*sc r N := Finset.sum_le_sum hterm
    _ = ((G.card:ℝ)*(96*Real.pi))*sc r N := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ sc (-d+y) N := lngC_part_absorb hN (hAbs N hlarge) (by
      dsimp only [r, d]
      linarith [lngC_part_δ_pos])
    _ = _ := (lngC_part_mul hN (-d) y).symm

end ChaosF.Proofs

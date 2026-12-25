module

public import ChaosF.Section9.Proofs.LngBInhData

/-! # The time and velocity units in the signed score bound -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eW Block)
open S9 Set

theorem lngB_score_time (pad : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ {T : ℝ} {f : ℝ → Phase → ℝ}
      (D : Block N), Physical D T pad f → 0 < pad →
      (lngB_inh_par D).U ≤ 1 ∧
      (lngB_inh_par D).Th * ((lngB_inh_par D).ε / (lngB_inh_par D).U) ≤ 1 ∧
      D.t₀ + D.tf < T + pad := by
  obtain ⟨N₀,h₀⟩ := lp_absorb (4 / pad) (-xT) (by norm_num [xT,eta])
  refine ⟨N₀,?_⟩
  intro N hn hN T f D hD hp
  have h₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hnpos := zero_lt_one.trans_le h₁
  refine ⟨Real.rpow_le_one_of_one_le_of_nonpos h₁ (by norm_num [eW,eta]),?_,?_⟩
  · change (N:ℝ)^(1/2:ℝ) * ((N:ℝ)^(-D.β) / (N:ℝ)^eW) ≤ 1
    rw [← Real.rpow_sub hnpos,← Real.rpow_add hnpos]
    exact Real.rpow_le_one_of_one_le_of_nonpos h₁ (by norm_num [eW,eta]; linarith [hD.beta.1])
  · have h := h₀ N hn
    rw [Real.rpow_neg hnpos.le, ← one_div, div_le_div_iff₀ hp (Real.rpow_pos_of_pos hnpos xT)] at h
    change 4 * sc xT N ≤ 1 * pad at h
    linarith [hD.range.2,hD.start.2]

end ChaosF.Proofs

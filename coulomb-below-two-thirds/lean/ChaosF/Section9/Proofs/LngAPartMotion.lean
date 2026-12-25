module

public import ChaosF.Section9.Proofs.LngBMotion
public import ChaosF.Section9.Proofs.LngCPartNum
public import ChaosF.Section9.Proofs.LongParams
public import ChaosF.Section3.Proofs.RfQC

/-! # Velocity bounds for the selection of encounter partners -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set

theorem lngA_part_motion (P : Pm) (pad Cf : ℝ) (hp : 0<pad) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2≤N → ∀ {T cf : ℝ} {f : ℝ → Phase → ℝ} (D : Block N),
    Ready P D T pad Cf cf f → ∀ H : Entries N,
    (∀ u ∈ Icc 0 D.tf, ∀ i, u ≤ entry D H i → ‖(D.γ u i).2-(D.bar u i).2‖ ≤ guard D i) →
    (∀ u ∈ Icc 0 D.tf, ∀ i, u ≤ entry D H i →
      ‖(D.γ u i).2-(D.γ 0 i).2‖ ≤ sc (xr-2*lngC_part_δ) N / 8) ∧
    (∀ u ∈ Icc 0 D.tf, ∀ i j, i∉D.O → j∉D.O → u ≤ entry D H i → u ≤ entry D H j →
      D.w u i j ≤ sc lngC_part_δ N) := by
  classical
  obtain ⟨N₁, h₁⟩ := lp_absorb (3 / pad) (-xT) (by norm_num [xT, eta])
  obtain ⟨N₂, h₂⟩ := lp_absorb (32 + 32 * |Cf|) (1/100) (by norm_num)
  obtain ⟨N₃, h₃⟩ := rf_polylog 4 lngC_part_δ 2 lngC_part_δ_pos
  refine ⟨N₁+N₂+N₃, ?_⟩
  intro N hn hN T cf f D hR H hg
  have hN₁ : 1 ≤ N := by omega
  have hX := dps_sc_pos hN xT
  have htf : D.tf ≤ 2 * sc xT N := hR.physical.range.2
  have hpad₃ : 3/pad * sc xT N ≤ 1 := by
    have hh : 3/pad ≤ sc (-xT) N := h₁ N (by omega)
    calc
      _ ≤ sc (-xT) N * sc xT N := mul_le_mul_of_nonneg_right hh hX.le
      _ = 1 := by rw [lngC_part_mul hN, neg_add_cancel, sc, Real.rpow_zero]
  rw [div_mul_eq_mul_div, div_le_iff₀ hp, one_mul] at hpad₃
  have hpad : D.tf < pad := htf.trans_lt (by linarith)
  have hscale : 32 + 32 * |Cf| ≤ sc (1/100) N := h₂ N (by omega)
  have hga : 32 * sc xf N ≤ sc (xr-2*lngC_part_δ) N :=
    lngC_part_absorb hN ((show 32 ≤ 32 + 32 * |Cf| by linarith [abs_nonneg Cf]).trans hscale)
      (by norm_num [xf, xr, lngC_part_δ, eta])
  have hca : (32 * |Cf|) * sc xT N ≤ sc (xr-2*lngC_part_δ) N :=
    lngC_part_absorb hN ((show 32 * |Cf| ≤ 32 + 32 * |Cf| by linarith).trans hscale)
      (by norm_num [xT, xr, lngC_part_δ, eta])
  have hmove (u : ℝ) (hu : u ∈ Icc 0 D.tf) (i : Fin N) (hi : u ≤ entry D H i) :
      ‖(D.γ u i).2-(D.γ 0 i).2‖ ≤ sc (xr-2*lngC_part_δ) N / 8 := by
    have hbar := lngB_bar_vel_change D hR.physical hpad hR.data i hu
    rw [lngB_bar_zero D hR.physical hpad i] at hbar
    have hguard : S9.guard D i ≤ 2 * sc xf N := by
      unfold S9.guard
      split_ifs
      · exact le_mul_of_one_le_left (dps_sc_pos hN _).le (by norm_num)
      · exact mul_le_mul_of_nonneg_left (dps_sc_mono hN₁ (by norm_num [xD, xf, eta])) (by norm_num)
    have hCu : Cf*u ≤ |Cf| * (2*sc xT N) :=
      mul_le_mul (le_abs_self _) (hu.2.trans htf) hu.1 (abs_nonneg _)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (D.bar u i).2 _).trans
      (by linarith only [hg u hu i hi, hbar, hguard, hCu, hga, hca])
  refine ⟨hmove, ?_⟩
  intro u hu i j hiO hjO hi hj
  have hsmall : sc (xr-2*lngC_part_δ) N ≤ sc lngC_part_δ N :=
    dps_sc_mono hN₁ (by norm_num [xr, lngC_part_δ, eta])
  have hlog : 4 * logScale N ^ 2 ≤ sc lngC_part_δ N := h₃ N (by omega)
  have hpδ := dps_sc_pos hN lngC_part_δ
  have hiV := (hR.launch.speed i hiO).1
  have hjV := (hR.launch.speed j hjO).1
  change ‖(D.γ u i).2 - (D.γ u j).2‖ ≤ _
  have hiU := norm_sub_norm_le (D.γ u i).2 (D.γ 0 i).2
  have hjU := norm_sub_norm_le (D.γ u j).2 (D.γ 0 j).2
  linarith only [hiV, hjV, hiU, hjU, hmove u hu i hi, hmove u hu j hj, hsmall, hlog, hpδ, norm_sub_le (D.γ u i).2 (D.γ u j).2]

end ChaosF.Proofs

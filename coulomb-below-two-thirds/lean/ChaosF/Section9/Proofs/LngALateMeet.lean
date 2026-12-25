module

public import ChaosF.Section9.Proofs.LngCPartRegular
public import ChaosF.Section3.Proofs.RfQC

/-! # Reference distances and speeds for contacts before entry -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set

structure lngA_LateMeet (P : Pm) {N : ℕ} (D : Block N) (H : Entries N) : Prop where
  contact : ∀ u ∈ Icc 0 D.tf, ∀ i j, i∉D.O → j∉D.O → u≤entry D H i → u≤entry D H j →
    D.r u i j ≤ sc xb N → ∀ a ∈ Icc xDd xf,
    (∀ l ∈ ({i,j} : Set (Fin N)), a=xf ∨ (¬Sec D l ∧ (xD≤a ∨ u≤att D H (sc a N) l))) →
    ‖(D.bar u i).1 - (D.bar u j).1‖ ≤ P.Lv N * sc (xT+a) N ∧
    ‖(D.bar u i).2 - (D.bar u j).2‖ ≤ P.Lv N ∧ ∀ U : ℝ, sc xVd N ≤ U → D.w u i j ≤ 2*U →
    ‖(D.bar u i).2 - (D.bar u j).2‖ ≤ P.Lv N * U

private lemma lngA_late_triangle (a b c d : Pos) :
    ‖a-b‖ ≤ ‖c-a‖ + ‖c-d‖ + ‖d-b‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub a c b
  rw [norm_sub_rev a c] at h
  linarith only [h, norm_sub_le_norm_sub_add_norm_sub c d b]

theorem lngA_late_meet (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0<κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ →
      ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
        ∀ D : Block N, D.ζ = ζ → Ready P D T pad Cf cf f →
          ∀ H : Entries N, IsHistory D H → lngA_LateMeet P D H := by
  obtain ⟨m₁, κ₀, hκ₀, hregular⟩ := lngB_regular (lngB_strong sv_projected_virial) ζ hζ T pad Cf cf
  refine ⟨m₁, κ₀, hκ₀, ?_⟩
  intro P hP
  by_cases hp : 0 < pad
  · obtain ⟨C, _, N₁, h₁⟩ := hregular P hP
    let K := max 6 C
    have hK : 0 ≤ K := (by norm_num : (0:ℝ) ≤ 6).trans (le_max_left _ _)
    obtain ⟨N₂, h₂⟩ := lp_absorb (max (3/pad) (2*|Cf|)) (-xT) (by norm_num [xT, eta])
    obtain ⟨N₃, h₃⟩ := rf_polylog (max (2+2*K) 4) (P.κ/20) 2 (by positivity [hP.κ.1])
    refine ⟨N₁+N₂+N₃, ?_⟩
    intro f N hn hN D hζ' hR H hH
    have hreg := h₁ f N (by omega) hN D hζ' hR H hH
    have hN₁ : 1 ≤ N := by omega
    have htime : max (3/pad) (2*|Cf|) * sc xT N ≤ 1 := by
      have hh : max (3/pad) (2*|Cf|) ≤ sc (-xT) N := h₂ N (by omega)
      calc
        _ ≤ sc (-xT) N * sc xT N := mul_le_mul_of_nonneg_right hh (dps_sc_pos hN _).le
        _ = 1 := by rw [lngC_part_mul hN, neg_add_cancel, sc, Real.rpow_zero]
    have hpad' := (mul_le_mul_of_nonneg_right (le_max_left (3/pad) (2*|Cf|)) (dps_sc_pos hN _).le).trans htime
    rw [div_mul_eq_mul_div, div_le_iff₀ hp, one_mul] at hpad'
    have hpad : D.tf < pad := hR.physical.range.2.trans_lt (by linarith [dps_sc_pos hN xT])
    have hCf := (mul_le_mul_of_nonneg_right (le_max_right (3/pad) (2*|Cf|)) (dps_sc_pos hN _).le).trans htime
    have hl := rf_one_le_log hN
    have hLv : max (2+2*K) 4 * logScale N ^ 2 ≤ P.Lv N := h₃ N (by omega)
    have hLv' : 2+2*K ≤ P.Lv N :=
      (le_max_left _ _).trans ((le_mul_of_one_le_right
        ((by norm_num : (0:ℝ) ≤ 4).trans (le_max_right (2+2*K) 4)) (one_le_pow₀ hl)).trans hLv)
    have hlarge (u : ℝ) (hu : u ∈ Icc 0 D.tf) (i : Fin N) (hi : i ∉ D.O) :
        ‖(D.bar u i).2‖ ≤ 2 * logScale N ^ 2 := by
      have hdiff := lngB_bar_vel_change D hR.physical hpad hR.data i hu
      rw [lngB_bar_zero D hR.physical hpad i] at hdiff
      have hv : Cf * u ≤ |Cf| * (2*sc xT N) :=
        mul_le_mul (le_abs_self _) (hu.2.trans hR.physical.range.2) hu.1 (abs_nonneg _)
      linarith only [hdiff, hv, hCf, (hR.launch.speed i hi).1,
        norm_sub_norm_le (D.bar u i).2 (D.γ 0 i).2, one_le_pow₀ (n := 2) hl]
    refine ⟨?_⟩
    intro u hu i j hi hj hei hej hr a ha hadd
    have hbound (l : Fin N) (hel : u ≤ entry D H l)
        (hd : a=xf ∨ (¬Sec D l ∧ (xD≤a ∨ u≤att D H (sc a N) l))) :
        ‖(D.γ u l).1-(D.bar u l).1‖ ≤ K * sc (xT+a) N ∧
        ‖(D.γ u l).2-(D.bar u l).2‖ ≤ K * sc a N := by
      have hs := hreg u hu l hel
      have hb (hg : guard D l ≤ 2 * sc a N) :
          ‖(D.γ u l).1-(D.bar u l).1‖ ≤ K * sc (xT+a) N ∧
          ‖(D.γ u l).2-(D.bar u l).2‖ ≤ K * sc a N := by
        refine ⟨hs.2.1.trans ?_, hs.1.trans (hg.trans ?_)⟩
        · calc
            _ ≤ 3 * sc xT N * (2 * sc a N) := mul_le_mul_of_nonneg_left hg (by
              exact mul_nonneg (by norm_num) (dps_sc_pos hN _).le)
            _ = 6 * sc (xT+a) N := by rw [← lngC_part_mul hN]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (dps_sc_pos hN _).le
        · exact mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ) ≤ 6).trans (le_max_left _ _))
            (dps_sc_pos hN _).le
      rcases hd with rfl | ⟨hsec, haD | hat⟩
      · apply hb
        unfold S9.guard
        split_ifs
        · exact le_mul_of_one_le_left (dps_sc_pos hN _).le (by norm_num)
        · exact mul_le_mul_of_nonneg_left (dps_sc_mono hN₁ (by norm_num [xD, xf, eta])) (by norm_num)
      · apply hb
        rw [S9.guard, ite_eq_right hsec]
        exact mul_le_mul_of_nonneg_left (dps_sc_mono hN₁ haD) (by norm_num)
      · by_cases haD : xD ≤ a
        · apply hb
          rw [S9.guard, ite_eq_right hsec]
          exact mul_le_mul_of_nonneg_left (dps_sc_mono hN₁ haD) (by norm_num)
        · have hae : xe ≤ a := (by norm_num [xe, xDd, eta] : xe ≤ xDd).trans ha.1
          obtain ⟨hv, hh⟩ := hs.2.2.2 hsec a ⟨hae, le_of_not_ge haD⟩ hat
          exact ⟨hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (dps_sc_pos hN _).le),
            hv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (dps_sc_pos hN _).le)⟩
    obtain ⟨hix,hiv⟩ := hbound i hei (hadd i (by simp))
    obtain ⟨hjx,hjv⟩ := hbound j hej (hadd j (by simp))
    have hcore : D.r u i j ≤ sc (xT+a) N := hr.trans (dps_sc_mono hN₁
      (by linarith [ha.1, (by norm_num [xb,xT,xDd,eta] : xb ≤ xT+xDd)]))
    refine ⟨?_, ?_, ?_⟩
    · have ht := lngA_late_triangle (D.bar u i).1 (D.bar u j).1 (D.γ u i).1 (D.γ u j).1
      change _ ≤ _ + D.r u i j + _ at ht
      calc
        _ ≤ (1+2*K) * sc (xT+a) N := by linarith only [ht, hix, hjx, hcore]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (dps_sc_pos hN _).le
    · exact (norm_sub_le _ _).trans (by
        have hh := mul_le_mul_of_nonneg_right (le_max_right (2+2*K) 4) (sq_nonneg (logScale N))
        linarith only [hlarge u hu i hi, hlarge u hu j hj, hh.trans hLv])
    · intro U hU hw
      have haU : sc a N ≤ U :=
        (dps_sc_mono hN₁ (ha.2.trans (by norm_num [xf, xVd, eta]))).trans hU
      have hh := mul_le_mul_of_nonneg_left haU hK
      have hv := lngA_late_triangle (D.bar u i).2 (D.bar u j).2 (D.γ u i).2 (D.γ u j).2
      change _ ≤ _ + D.w u i j + _ at hv
      calc
        _ ≤ (2+2*K)*U := by linarith only [hv, hiv, hjv, hw, hh]
        _ ≤ _ := mul_le_mul_of_nonneg_right hLv' ((dps_sc_pos hN _).le.trans hU)
  · refine ⟨0, ?_⟩
    intro f N _ _ D _ hR
    exact (hp hR.data.pad_pos).elim

end ChaosF.Proofs

module

public import ChaosF.Section9.Proofs.LngBMotion
public import ChaosF.Section9.Proofs.LngBProjection

/-! # Part F, Section 9: the impulse of a separated pair (L10020–10082) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block)
open S9 (Meets)
open MeasureTheory Set

private lemma lngB_rel_sub_le (a b c d : Pos) : ‖(a - b) - (c - d)‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  rw [show (a - b) - (c - d) = (a - c) - (b - d) by abel]
  exact norm_sub_le _ _

private lemma lngB_norm_compare (x y : Pos) : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
  calc
    ‖x‖ = ‖y + (x - y)‖ := by rw [show y + (x - y) = x by abel]
    _ ≤ _ := norm_add_le _ _

theorem lngB_separated {N : ℕ} (hN : 2 ≤ N) {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad Cf cf f) (D : Block N) (hD : S9.Physical D T pad f) (hpad : D.tf < pad)
    {a b U : ℝ} (hU : 0 < U) (hscale : a + Cf * D.tf ≤ U) (i j : Fin N) {t : ℝ}
    (ht : t ∈ Icc 0 D.tf)
    (hi : ∀ u ∈ Icc 0 t, ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ a)
    (hj : ∀ u ∈ Icc 0 t, ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ a)
    (hmiss : ¬ Meets D (b + 2 * D.tf * a) (10 * U) i j)
    (hit : ∃ u ∈ Icc 0 t, D.r u i j ≤ b) :
    (∫ u in (0 : ℝ)..t, D.F u i j) ≤ 16 * Real.pi * (charge N / D.ε) / U := by
  have hsub : Icc 0 t ⊆ Icc 0 D.tf := Icc_subset_Icc_right ht.2
  have ha : 0 ≤ a := (norm_nonneg _).trans (hi 0 ⟨le_rfl, ht.1⟩)
  obtain ⟨s, hs, hb⟩ := hit
  have hsD := hsub hs
  have hpi := lngB_pos_le D hD hpad hsD i (fun u hu => hi u (Icc_subset_Icc_right hs.2 hu))
  have hpj := lngB_pos_le D hD hpad hsD j (fun u hu => hj u (Icc_subset_Icc_right hs.2 hu))
  have hdist : ‖(D.bar s i).1 - (D.bar s j).1‖ ≤ b + 2 * D.tf * a := by
    have hclose := lngB_rel_sub_le (D.bar s i).1 (D.bar s j).1 (D.γ s i).1 (D.γ s j).1
    rw [norm_sub_rev (D.bar s i).1, norm_sub_rev (D.bar s j).1] at hclose
    have hnear : ‖(D.γ s i).1 - (D.γ s j).1‖ ≤ b := hb
    have hsa := mul_le_mul_of_nonneg_right hsD.2 ha
    have htri := lngB_norm_compare ((D.bar s i).1 - (D.bar s j).1) ((D.γ s i).1 - (D.γ s j).1)
    linarith
  have hspeed : 10 * U < ‖(D.bar s i).2 - (D.bar s j).2‖ :=
    lt_of_not_ge fun h => hmiss ⟨s, ⟨hs.1, hsD.2.trans hD.range.2⟩, hdist, h⟩
  let W := (D.γ 0 i).2 - (D.γ 0 j).2
  have href (k : Fin N) {u : ℝ} (hu : u ∈ Icc 0 t) :
      ‖(D.bar u k).2 - (D.γ 0 k).2‖ ≤ Cf * u := by
    simpa only [lngB_bar_zero D hD hpad k] using lngB_bar_vel_change D hD hpad hf k (hsub hu)
  have hCf : Cf * s ≤ Cf * D.tf := mul_le_mul_of_nonneg_left hsD.2 hf.C_pos.le
  have hW : 8 * U < ‖W‖ := by
    have hnear := lngB_rel_sub_le (D.bar s i).2 (D.bar s j).2 (D.γ 0 i).2 (D.γ 0 j).2
    have htri := lngB_norm_compare ((D.bar s i).2 - (D.bar s j).2) W
    change ‖(D.bar s i).2 - (D.bar s j).2‖ ≤ ‖W‖ +
      ‖((D.bar s i).2 - (D.bar s j).2) - ((D.γ 0 i).2 - (D.γ 0 j).2)‖ at htri
    linarith [href i hs, href j hs]
  have hlaunch (k : Fin N) (hk : ∀ u ∈ Icc 0 t, ‖(D.γ u k).2 - (D.bar u k).2‖ ≤ a)
      {u : ℝ} (hu : u ∈ Icc 0 t) : ‖(D.γ u k).2 - (D.γ 0 k).2‖ ≤ U := by
    calc
      _ ≤ ‖(D.γ u k).2 - (D.bar u k).2‖ + ‖(D.bar u k).2 - (D.γ 0 k).2‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ a + Cf * u := add_le_add (hk u hu) (href k hu)
      _ ≤ a + Cf * D.tf := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsub hu).2 hf.C_pos.le)
      _ ≤ _ := hscale
  have hu0 : 0 < ‖W‖ := by linarith
  have hvar (u : ℝ) (hu : u ∈ Icc 0 t) :
      ‖((D.γ u i).2 - (D.γ u j).2) - W‖ ≤ ‖W‖ / 2 := by
    refine (lngB_rel_sub_le _ _ _ _).trans ?_
    linarith [hlaunch i hi hu, hlaunch j hj hu]
  have hN₁ : 1 ≤ N := by omega
  have hiF := lngB_integral_F hN₁ D hD i j hu0 le_rfl ht.1 ht.2 rfl hvar
  have hε : 0 < D.ε := lngB_eps_pos D.β hN₁
  have hq : 0 ≤ charge N := by unfold charge; positivity
  refine hiF.trans (div_le_div_of_nonneg_left ?_ hU (by linarith))
  exact mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (div_nonneg hq hε.le)

#print axioms lngB_separated

end ChaosF.Proofs

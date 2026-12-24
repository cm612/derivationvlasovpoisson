module

public import ChaosF.Section3.Proofs.OneList

/-! # Part F, Section 9: polynomial catalogue of phase-space centres -/

@[expose] public section

namespace ChaosF.Proofs

open Set Classical

noncomputable def lngA_centre_grid (N m : ℕ) : Finset Phase :=
  (vc_vgrid (vc_eps N m) (vc_nn N m)) ×ˢ (vc_vgrid (vc_eps N m) (vc_nn N m))

lemma lngA_centre_card (N m : ℕ) (hN : 2 ≤ N) :
    (lngA_centre_grid N m).card ≤ (2 * N) ^ (40 * m + 62) := by
  let n := vc_nn N m
  have hgrid : (vc_vgrid (vc_eps N m) n).card ≤ (2 * n + 2) ^ 3 :=
    (vc_vgrid_card _ _).trans (Nat.pow_le_pow_left (by omega) 3)
  have hsize : (lngA_centre_grid N m).card ≤ (2 * n + 2) ^ 6 := by
    unfold lngA_centre_grid
    rw [Finset.card_product]
    change (vc_vgrid (vc_eps N m) n).card * (vc_vgrid (vc_eps N m) n).card ≤ _
    simpa only [← pow_add] using Nat.mul_le_mul hgrid hgrid
  have hpow : (2 * n + 2) ^ 6 ≤ (2 * n + 2) ^ 10 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hn := ol_numeric N m hN
  rw [← vc_nn_eq N m hN] at hn
  exact hsize.trans (hpow.trans ((show (2 * n + 2) ^ 10 ≤ 2 * (2 * n + 2) ^ 10 + 1 by omega).trans hn))

lemma lngA_centre_round {N m : ℕ} (hN : 2 ≤ N) {K V : ℝ} (hK : 1 ≤ K)
    (hV : V ∈ Icc ((N : ℝ) ^ (-(m : ℝ))) 1) (Cen : Finset Phase)
    (hC : ∀ c ∈ Cen, ‖c‖ ≤ (N : ℝ) ^ m) :
    ∃ W ⊆ lngA_centre_grid N m, W.card ≤ Cen.card ∧
      ∃ R ∈ vc_rgrid (vc_eps N m) 1 (vc_nn N m), V ≤ R ∧ R ≤ 2 * V ∧
        ∀ c ∈ Cen, ∃ w ∈ W, ∀ x : Phase, ‖x - c‖ ≤ K * V → ‖x - w‖ ≤ (K + 1) * R := by
  have he := vc_eps_pos hN m
  have hpow := (vc_pow_facts hN m).2.2
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hVpos : 0 < V := (Real.rpow_pos_of_pos hN0 _).trans_le hV.1
  have hεV : vc_eps N m ≤ V := by
    have hε := (vc_eps_facts hN m).1
    have hlow := hV.1
    rw [vc_rpow_neg, ← one_div] at hlow
    linarith
  have hbound : |V| ≤ (N : ℝ) ^ (m + 2) := by
    rw [abs_of_pos hVpos]
    linarith [hV.2, (vc_pow_facts hN m).1]
  obtain ⟨j, hj, hVR, hR⟩ := vc_round_up he hbound
  let R := vc_eps N m * (j : ℝ)
  have hRg : R ∈ vc_rgrid (vc_eps N m) 1 (vc_nn N m) := vc_rgrid_mem_int j hj
  have hround (c : Phase) (hc : c ∈ Cen) :
      ∃ w ∈ lngA_centre_grid N m, ‖c - w‖ ≤ vc_eps N m := by
    obtain ⟨w, hw, hd, _⟩ := vc_approx_phase (R := (N : ℝ) ^ (m + 2)) he ((hC c hc).trans (by linarith [hpow]))
    exact ⟨w, hw, hd⟩
  choose w hw using hround
  let round (c : Phase) := if h : c ∈ Cen then w c h else c
  have hroundEq (c : Phase) (hc : c ∈ Cen) : round c = w c hc := dite_eq_left hc
  refine ⟨Cen.image round, ?_, Finset.card_image_le, R, hRg, hVR, ?_, ?_⟩
  · intro y hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
    rw [hroundEq c hc]
    exact (hw c hc).1
  · dsimp only [R]
    linarith
  · intro c hc
    refine ⟨round c, Finset.mem_image.mpr ⟨c, hc, rfl⟩, ?_⟩
    intro x hx
    rw [hroundEq c hc]
    calc
      ‖x - w c hc‖ = ‖(x - c) + (c - w c hc)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x - c‖ + ‖c - w c hc‖ := norm_add_le _ _
      _ ≤ K * V + vc_eps N m := add_le_add hx (hw c hc).2
      _ ≤ (K + 1) * R := by
        have hR' : V ≤ R := hVR
        have hmul := mul_le_mul_of_nonneg_left hR' (zero_le_one.trans hK)
        linarith

end ChaosF.Proofs

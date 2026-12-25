module

public import ChaosF.Section9.Proofs.LongParams
public import ChaosF.Section9.Proofs.OmiProjection

/-! # Part F, Section 9: the polynomial box on a long interval (L10058–10272, L11152–11178) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 (Pm Ready xT lp_absorb)
open Set

private lemma lngB_inh_acceleration {N : ℕ} (hn : (0 : ℝ) < N) (ζ : ℝ → ℝ)
    (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (Z : Config N) (i : Fin N) :
    ‖charge N • ∑ j ∈ Finset.univ.erase i, coreForce ζ ε ((Z i).1 - (Z j).1)‖ ≤ 8 / ε ^ 2 := by
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hqn : charge N * (N : ℝ) = 1 := by
    unfold charge
    exact inv_mul_cancel₀ hn.ne'
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
    have h : (Finset.univ.erase i).card ≤ N := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.erase i)
    exact_mod_cast h
  rw [norm_smul, Real.norm_of_nonneg hq]
  calc
    _ ≤ charge N * (∑ j ∈ Finset.univ.erase i, ‖coreForce ζ ε ((Z i).1 - (Z j).1)‖) :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hq
    _ ≤ charge N * (∑ _j ∈ Finset.univ.erase i, 4 / ε ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => omi_core_bound hζ hε _) hq
    _ ≤ charge N * ((N : ℝ) * (4 / ε ^ 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard (by positivity)) hq
    _ = 4 / ε ^ 2 := by rw [← mul_assoc, hqn, one_mul]
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε)

theorem lngB_inh_box :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
      (D : Block N) (P : Pm), Ready P D T pad Cf cf f →
      ∀ i, ∀ t ∈ Icc 0 D.tf, ‖D.γ t i‖ ≤ (N : ℝ) ^ (3 : ℝ) := by
  obtain ⟨N₁, h₁⟩ := lp_absorb 2 (-xT) (by norm_num [xT, eta])
  obtain ⟨N₂, h₂⟩ := lp_absorb 8 (522 / 1000) (by norm_num)
  refine ⟨max 3 (max N₁ N₂), ?_⟩
  intro N hN' hN T pad Cf cf f D P hR i t ht
  have hn3 : (3 : ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
  have hn1 : (1 : ℝ) ≤ N := by linarith
  have hn : (0 : ℝ) < N := by linarith
  have hD := hR.physical
  have hε : 0 < D.ε := Real.rpow_pos_of_pos hn _
  have hT : D.tf ≤ 1 := by
    refine hD.range.2.trans ?_
    calc
      _ ≤ (N : ℝ) ^ (-xT) * sc xT N :=
        mul_le_mul_of_nonneg_right (h₁ N (by omega)) (Real.rpow_nonneg hn.le _)
      _ = _ := by unfold sc; rw [← Real.rpow_add hn, neg_add_cancel, Real.rpow_zero]
  have hcap : 8 / D.ε ^ 2 ≤ (N : ℝ) ^ 2 := by
    have hεsq : D.ε ^ 2 = (N : ℝ) ^ (-D.β * 2) := (Real.rpow_mul_natCast hn.le _ 2).symm
    rw [hεsq, div_eq_mul_inv, ← Real.rpow_neg hn.le]
    calc
      _ ≤ (N : ℝ) ^ (522 / 1000 : ℝ) * (N : ℝ) ^ (-(-D.β * 2)) :=
        mul_le_mul_of_nonneg_right (h₂ N (by omega)) (Real.rpow_nonneg hn.le _)
      _ ≤ _ := by
        rw [← Real.rpow_add hn, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith [hD.beta.2])
  let A := fun u => charge N • ∑ j ∈ Finset.univ.erase i,
    coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u j).1)
  have hder (u : ℝ) (hu : u ∈ Icc 0 D.tf) :
      HasDerivWithinAt (fun v => (D.γ v i).2) (A u) (Icc 0 D.tf) u := by
    simpa only [A, add_zero] using hD.system.velocity i (Finset.mem_univ _) u hu
  have hbound (u : ℝ) (_hu : u ∈ Icc 0 D.tf) : ‖A u‖ ≤ (N : ℝ) ^ 2 :=
    (lngB_inh_acceleration hn D.ζ hD.cut hε (D.γ u) i).trans hcap
  have h0 : (0 : ℝ) ∈ Icc 0 D.tf := ⟨le_rfl, hD.range.1⟩
  have hv (u : ℝ) (hu : u ∈ Icc 0 D.tf) : ‖(D.γ u i).2‖ ≤ 2 * (N : ℝ) ^ 2 := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound (convex_Icc 0 D.tf) h0 hu
    rw [sub_zero, Real.norm_of_nonneg hu.1] at h
    have hd : ‖(D.γ u i).2 - (D.γ 0 i).2‖ ≤ (N : ℝ) ^ 2 :=
      h.trans (mul_le_of_le_one_right (sq_nonneg _) (hu.2.trans hT))
    have hi := (norm_snd_le (D.γ 0 i)).trans (hR.box i)
    linarith [norm_le_insert' (D.γ u i).2 (D.γ 0 i).2]
  have hpos : ‖(D.γ t i).1‖ ≤ 3 * (N : ℝ) ^ 2 := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => hD.system.position i (Finset.mem_univ _) u hu) hv (convex_Icc 0 D.tf) h0 ht
    rw [sub_zero, Real.norm_of_nonneg ht.1] at h
    have hd : ‖(D.γ t i).1 - (D.γ 0 i).1‖ ≤ 2 * (N : ℝ) ^ 2 :=
      h.trans (mul_le_of_le_one_right (by positivity) (ht.2.trans hT))
    have hi := (norm_fst_le (D.γ 0 i)).trans (hR.box i)
    linarith [norm_le_insert' (D.γ t i).1 (D.γ 0 i).1]
  have hpow : 3 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (3 : ℝ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    change 3 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (3 : ℕ)
    calc
      _ ≤ (N : ℝ) * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hn3 (sq_nonneg _)
      _ = _ := by ring
  rw [Prod.norm_def]
  exact max_le (hpos.trans hpow) ((hv t ht).trans (by linarith [sq_nonneg (N : ℝ)]))

#print axioms lngB_inh_box

end ChaosF.Proofs

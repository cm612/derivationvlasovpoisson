module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section3.Proofs.RegOccupation
public import ChaosF.Section3.Proofs.SparseCells

/-! # Part F, Section 9: density of the regular physical labels (L10086–10132) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc live ballCount)
open S9 (Pm LaunchTests Sec guard xD xf xT)
open Set Classical

private lemma lngB_ball_cover {N : ℕ} (hn : (0 : ℝ) < N) (S : Finset (Fin N))
    (X : Fin N → Pos) {ℓ B : ℝ} (hℓ : scD N ≤ ℓ) (hB : 0 ≤ B)
    (hbase : ∀ x : Pos, ((S.filter fun j => ‖X j - x‖ ≤ 10 * ℓ).card : ℝ) ≤ B)
    (x : Pos) {R y : ℝ} (hR : 0 ≤ R) (hy : scD N ≤ y) (hRy : R ≤ 7 * y) :
    ((S.filter fun j => ‖X j - x‖ ≤ R).card : ℝ) ≤ 4096 * B * (N * y ^ 3) := by
  have hδ : 0 < scD N := Real.rpow_pos_of_pos hn _
  have hℓ₀ := hδ.trans_le hℓ
  have hpow : scD N ^ 3 = (N : ℝ)⁻¹ := by
    unfold scD
    rw [← Real.rpow_mul_natCast hn.le, show -(1 / 3 : ℝ) * (3 : ℕ) = -1 by norm_num,
      Real.rpow_neg_one]
  have ho : 1 ≤ y / scD N := (le_div_iff₀ hδ).2 (by simpa using hy)
  have hratio : 2 * R / ℓ + 2 ≤ 16 * (y / scD N) := by
    have h1 := div_le_div_of_nonneg_left (show 0 ≤ 2 * R by positivity) hδ hℓ
    have h2 := div_le_div_of_nonneg_right (show 2 * R ≤ 14 * y by linarith) hδ.le
    simp only [mul_div_assoc] at h1 h2 ⊢
    linarith
  calc
    _ ≤ B * (2 * R / ℓ + 2) ^ 3 := ro_count S X hℓ₀ hB hbase x hR
    _ ≤ B * (16 * (y / scD N)) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio 3) hB
    _ = 4096 * B * (N * y ^ 3) := by rw [mul_pow, div_pow, hpow, div_inv_eq_mul]; ring

theorem lngB_ball {N : ℕ} (hN : 2 ≤ N) (D : Block N) (P : Pm) (hp : 0 < P.C)
    (hL : LaunchTests P D) {u : ℝ} (hu : u ∈ Icc 0 (3 * sc xT N)) (S : Finset (Fin N))
    (hs : ∀ j ∈ S, j ∉ D.O) (hd : ∀ j ∈ S, ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 3 * sc xT N * guard D j)
    (x : Pos) {y : ℝ} (hy : sc (xT + xD) N ≤ y) :
    ((S.filter fun j => ‖(D.γ u j).1 - x‖ ≤ y).card : ℝ) ≤ 10000 * P.Lc N * (N * y ^ 3) := by
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hTD : scD N ≤ sc (xT + xD) N :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [xT, xD, eta])
  have hTf : scD N ≤ sc (xT + xf) N :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [xT, xf, eta])
  have hδ : 0 < scD N := Real.rpow_pos_of_pos hn _
  have hy₀ := hδ.le.trans (hTD.trans hy)
  have hlog := st_logScale_one hN
  have hB : 0 ≤ P.Lc N := mul_nonneg hp.le (pow_nonneg (zero_le_one.trans hlog) _)
  let X := fun j => (D.γ u j).1
  let Z := fun j => (D.bar u j).1
  let O := S.filter (fun j => ¬ Sec D j)
  let Q := S.filter (Sec D)
  have ordinary_base (p : Pos) : ((O.filter fun j => ‖Z j - p‖ ≤ 10 * scD N).card : ℝ) ≤ P.Lc N := by
    refine (Nat.cast_le.2 (Finset.card_le_card ?_)).trans (hL.ball u hu p)
    intro j hj
    obtain ⟨hjO, hjr⟩ := Finset.mem_filter.1 hj
    have hjS := (Finset.mem_filter.1 hjO).1
    have hr : 10 * scD N ≤ 10 * logScale N * scD N := by
      have hh := mul_le_mul_of_nonneg_right hlog hδ.le
      linarith
    simp only [ballCount, live, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact ⟨hs j hjS, hjr.trans hr⟩
  have ordinary : ((O.filter fun j => ‖X j - x‖ ≤ y).card : ℝ) ≤ 4096 * P.Lc N * (N * y ^ 3) := by
    refine (Nat.cast_le.2 (Finset.card_le_card ?_)).trans
      (lngB_ball_cover hn O Z le_rfl hB ordinary_base x (by positivity : 0 ≤ 7 * y) (hTD.trans hy) le_rfl)
    intro j hj
    obtain ⟨hjO, hjr⟩ := Finset.mem_filter.1 hj
    obtain ⟨hjS, hjOrd⟩ := Finset.mem_filter.1 hjO
    have hshift := hd j hjS
    rw [S9.guard, ite_eq_right hjOrd, show 3 * sc xT N * (2 * sc xD N) = 6 * sc (xT + xD) N by
      unfold sc; rw [Real.rpow_add hn]; ring] at hshift
    have htri := norm_sub_le_norm_sub_add_norm_sub (Z j) (X j) x
    rw [norm_sub_rev (Z j) (X j)] at htri
    exact Finset.mem_filter.2 ⟨hjO, by change ‖X j - Z j‖ ≤ _ at hshift; linarith⟩
  let ℓ := sc (xT + xf) N
  have hℓ : 0 < ℓ := Real.rpow_pos_of_pos hn _
  have secondary_base (p : Pos) : ((Q.filter fun j => ‖X j - p‖ ≤ 10 * ℓ).card : ℝ) ≤ P.Lc N := by
    refine (Nat.cast_le.2 (Finset.card_le_card ?_)).trans (hL.ball_sec u hu p)
    intro j hj
    obtain ⟨hjQ, hjr⟩ := Finset.mem_filter.1 hj
    obtain ⟨hjS, hjSec⟩ := Finset.mem_filter.1 hjQ
    have hshift := hd j hjS
    rw [S9.guard, ite_eq_left hjSec, show 3 * sc xT N * sc xf N = 3 * ℓ by
      unfold ℓ sc; rw [Real.rpow_add hn]; ring] at hshift
    have htri := norm_sub_le_norm_sub_add_norm_sub (Z j) (X j) p
    rw [norm_sub_rev (Z j) (X j)] at htri
    simp only [ballCount, live, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨hs j hjS, hjSec⟩, ?_⟩
    change ‖Z j - p‖ ≤ 100 * ℓ
    change ‖X j - Z j‖ ≤ _ at hshift
    linarith
  have secondary : ((Q.filter fun j => ‖X j - x‖ ≤ y).card : ℝ) ≤ 4096 * P.Lc N * (N * y ^ 3) :=
    lngB_ball_cover hn Q X hTf hB secondary_base x hy₀ (hTD.trans hy) (by linarith)
  let A := S.filter fun j => ‖X j - x‖ ≤ y
  have heQ : A.filter (Sec D) = Q.filter (fun j => ‖X j - x‖ ≤ y) := by
    ext j
    simp only [A, Q, Finset.mem_filter, and_assoc, and_comm] <;> tauto
  have heO : (A.filter fun j => ¬ Sec D j) = O.filter (fun j => ‖X j - x‖ ≤ y) := by
    ext j
    simp only [A, O, Finset.mem_filter, and_assoc, and_comm] <;> tauto
  have hcard := Finset.card_filter_add_card_filter_not (s := A) (Sec D)
  rw [heQ, heO] at hcard
  have hsum : ((Q.filter fun j => ‖X j - x‖ ≤ y).card : ℝ) +
      ((O.filter fun j => ‖X j - x‖ ≤ y).card : ℝ) = (A.card : ℝ) := by exact_mod_cast hcard
  have hnon : 0 ≤ P.Lc N * ((N : ℝ) * y ^ 3) := mul_nonneg hB (by positivity)
  change (A.card : ℝ) ≤ _
  linarith

#print axioms lngB_ball

end ChaosF.Proofs

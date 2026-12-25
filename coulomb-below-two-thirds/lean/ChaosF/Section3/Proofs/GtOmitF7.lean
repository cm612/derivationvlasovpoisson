module

public import ChaosF.Section3.Proofs.GtOmitF6

/-! # The omitted ball fields (`GtOmitF7`)

The fields `ball_medium` and `ball_secondary` of `RefTests` for one configuration `Z` and one omitted
set `O'`. If a ball is not empty, a member `i` is the centre of the test `⟨Z i, u, 0, 2·20 sc y, N²⟩`
(`gf_ball_sub`); the labels of the ball lie in the filters of the counting lemmas, with the masses
`gf_mq_ball` and the velocity bound `gf_vel_ball`. -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 RepulsiveChaos

/-- `N · sc(y)^3 = N^{1 + 3y}`. -/
lemma gf_N_cube {N : ℕ} (hN : 1 ≤ N) (y : ℝ) : (N : ℝ) * sc y N ^ 3 = (N : ℝ) ^ (1 + 3 * y) := by
  have h1 : sc 1 N = (N : ℝ) := by unfold sc; rw [Real.rpow_one]
  rw [gf_sc_pow N y 3, ← h1, gf_sc_mul hN]
  unfold sc
  congr 1
  norm_num

/-- The test of a ball: `N · (2·(20 sc y))³ = 64000 N^{1+3y}`. -/
lemma gf_ball_cube {N : ℕ} (hN : 1 ≤ N) (y : ℝ) :
    (N : ℝ) * (2 * (20 * sc y N)) ^ 3 = 64000 * (N : ℝ) ^ (1 + 3 * y) := by
  have e : (N : ℝ) * (2 * (20 * sc y N)) ^ 3 = 64000 * ((N : ℝ) * sc y N ^ 3) := by ring
  rw [e, gf_N_cube hN y]

lemma gf_ball_exp1 : 1 + 3 * eB aStar ≤ 1 + eh0 + 2 * eB lStar := by
  simp only [eB, eb, aStar, lStar, eP, eh0, eta]; norm_num

lemma gf_ball_exp2 : 1 + 3 * eB aStar ≤ 1 + eh0 + 2 * eb := by
  simp only [eB, eb, aStar, eP, eh0, eta]; norm_num

lemma gf_ball_exp3 : 1 + 3 * ebs ≤ 1 + eh0 + 2 * ebs := by
  simp only [ebs, eh0, eta]; norm_num

lemma gf_ball_le_sq {N : ℕ} (hN : 7 ≤ N) (y : ℝ) (hy : y ≤ 0) : 2 * (20 * sc y N) ≤ (N : ℝ) ^ 2 := by
  have hN1 : 1 ≤ N := by omega
  have h1 := gf_sc_le_one hN1 hy
  have h2 : (49 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (7 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  nlinarith

/-- The centre test of a ball: GtBox and the bounds of `gf_count_*`. -/
lemma gf_ball_box {N : ℕ} (hN : 7 ≤ N) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N)
    (O' : Finset (Fin N)) (u y : ℝ) (hu : u ∈ Icc 0 (3 * sc eH N)) (hy : y ≤ 0)
    (hlb : 1 / (N : ℝ) ^ 8 ≤ 40 * sc y N) (i : Fin N)
    (hsi : ‖(Z i).2‖ ≤ logScale N ^ 2 ∧ ‖Z i‖ ≤ N) :
    GtBox N ⟨Z i, u, 0, 2 * (20 * sc y N), (N : ℝ) ^ 2⟩ := by
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hsc := gf_sc_pos hN1 y
  have hN8 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 8 := pow_le_pow_right₀ (by exact_mod_cast hN1) (by norm_num)
  refine ⟨?_, ?_, ⟨hu.1, le_refl _, by simpa using hu.2, by positivity, gf_ball_le_sq hN y hy⟩, ?_, hN8⟩
  · show ‖(Z i).1‖ ≤ (N : ℝ) ^ 8
    have h1 : ‖(Z i).1‖ ≤ ‖Z i‖ := norm_fst_le (Z i)
    have h2 : (N : ℝ) ≤ (N : ℝ) ^ 8 := le_self_pow₀ (by exact_mod_cast hN1) (by norm_num)
    linarith [hsi.2]
  · show ‖(Z i).2‖ ≤ (N : ℝ) ^ 8
    exact hsi.1.trans (gf_logScale_sq hN2)
  · show 1 / (N : ℝ) ^ 8 ≤ 2 * (20 * sc y N)
    linarith

/-- The ball of the medium labels is bounded by `bm + bp·bc`. -/
lemma gf_ball_med {N : ℕ} (hN : 7 ≤ N) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N)
    (O' : Finset (Fin N)) (m₀ : ℕ) (c C₀ : ℝ) (bm bp bc : ℕ) (hc : 1 ≤ c)
    (hC : (64000 : ℝ) ≤ C₀)
    (hO : ∀ i, i ∉ O' → (group φ t₀ Z i).card ≤ m₀)
    (hsp : ∀ i, i ∉ O' → ‖(Z i).2‖ ≤ logScale N ^ 2 ∧ ‖Z i‖ ≤ N)
    (hM : gf_ChainH φ t₀ Z O' m₀ (gt_RDm φ N t₀) C₀ (1 + eh0 + 2 * eB lStar) bm)
    (hP : gf_PairH φ t₀ Z O' m₀ (gt_RC φ N t₀) (gt_RDs φ N t₀) C₀ (1 + eh0 + 2 * eB lStar) bp)
    (hV : gf_VelH φ t₀ Z O' C₀ (1 + eh0 + 2 * eb) bc)
    (hgv : ∀ i j k : Fin N, j ∈ group φ t₀ Z i → (group φ t₀ Z i).card ≤ m₀ →
      (Z j, Z k) ∈ gt_RC φ N t₀ → ‖(Z i).2 - (Z k).2‖ ≤ c * sc eU N)
    (hc8 : c ≤ (N : ℝ) ^ 8) (hB40 : 40 * sc (eB aStar) N ≤ c * sc eU N)
    (hlb : 1 / (N : ℝ) ^ 8 ≤ 40 * sc (eB aStar) N)
    (hlip : ∀ u ∈ Icc 0 (3 * sc eH N), ∀ z z' : Phase,
      ‖ref φ t₀ u z - ref φ t₀ u z'‖ ≤ 2 * ‖z - z'‖) :
    ∀ u ∈ Icc 0 (3 * sc eH N), ∀ x : Pos,
      (ballCount φ t₀ Z (live O' fun j => cls φ t₀ Z m₀ O' j = .medium) u (20 * sc (eB aStar) N) x).card
        ≤ bm + bp * bc := by
  intro u hu x
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hc0 : 0 ≤ c := by linarith
  have hR0 : c * sc eU N ≤ (N : ℝ) ^ 8 :=
    (mul_le_of_le_one_right hc0 (gf_sc_le_one hN1 gf_nf5)).trans hc8
  have hyle : eB aStar ≤ 0 := by simp only [eB, eb, aStar, eP, eta]; norm_num
  rcases (ballCount φ t₀ Z (live O' fun j => cls φ t₀ Z m₀ O' j = .medium) u
      (20 * sc (eB aStar) N) x).eq_empty_or_nonempty with hE | ⟨i, hi⟩
  · rw [hE]; simp
  have hr : (0 : ℝ) ≤ 20 * sc (eB aStar) N := by have := gf_sc_pos hN1 (eB aStar); linarith
  have hsub := gf_ball_sub φ t₀ Z O' m₀ hO (fun j => cls φ t₀ Z m₀ O' j = .medium) hsp hN1 u hu.1
    (hlip u hu) x (20 * sc (eB aStar) N) hr i hi
  have hiO : i ∉ O' := ((gf_live_mem O' _ i).1 (Finset.mem_filter.1 hi).1).1
  have hg := gf_ball_box hN φ t₀ Z O' u (eB aStar) hu hyle hlb i (hsp i hiO)
  have hB0 : 0 < 2 * (20 * sc (eB aStar) N) := by have := gf_sc_pos hN1 (eB aStar); linarith
  have hmq0 := gf_mq_ball hN1 (Z i) u (eB aStar)
  have hmq : (N : ℝ) * gt_mq ⟨Z i, u, 0, 2 * (20 * sc (eB aStar) N), (N : ℝ) ^ 2⟩ ≤
      C₀ * (N : ℝ) ^ (1 + eh0 + 2 * eB lStar) := by
    refine hmq0.trans ?_
    calc 64000 * (N : ℝ) ^ (1 + 3 * eB aStar) ≤ C₀ * (N : ℝ) ^ (1 + 3 * eB aStar) :=
          mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by positivity) _)
      _ ≤ C₀ * (N : ℝ) ^ (1 + eh0 + 2 * eB lStar) :=
          mul_le_mul_of_nonneg_left (gf_pow_mono hN1 gf_ball_exp1) (by linarith)
  have hvel : (N : ℝ) * ((( ⟨Z i, u, 0, 2 * (20 * sc (eB aStar) N), (N : ℝ) ^ 2⟩ : GTest).l *
      (⟨Z i, u, 0, 2 * (20 * sc (eB aStar) N), (N : ℝ) ^ 2⟩ : GTest).U /
      (⟨Z i, u, 0, 2 * (20 * sc (eB aStar) N), (N : ℝ) ^ 2⟩ : GTest).B + 1) *
      (⟨Z i, u, 0, 2 * (20 * sc (eB aStar) N), (N : ℝ) ^ 2⟩ : GTest).B ^ 3 *
      (min (min 1 (⟨Z i, u, 0, 2 * (20 * sc (eB aStar) N), (N : ℝ) ^ 2⟩ : GTest).U)
        (c * sc eU N)) ^ 3) ≤ C₀ * (N : ℝ) ^ (1 + eh0 + 2 * eb) := by
    have h := gf_vel_ball hN1 (2 * (20 * sc (eB aStar) N)) (c * sc eU N) hB0.le
      (mul_nonneg hc0 (gf_sc_pos hN1 _).le)
    refine h.trans ?_
    rw [gf_ball_cube hN1 (eB aStar)]
    calc 64000 * (N : ℝ) ^ (1 + 3 * eB aStar) ≤ C₀ * (N : ℝ) ^ (1 + 3 * eB aStar) :=
          mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by positivity) _)
      _ ≤ C₀ * (N : ℝ) ^ (1 + eh0 + 2 * eb) :=
          mul_le_mul_of_nonneg_left (gf_pow_mono hN1 gf_ball_exp2) (by linarith)
  have hBR : 2 * (20 * sc (eB aStar) N) ≤ c * sc eU N := by linarith
  have hsp8 : ∀ k, k ∉ O' → ‖(Z k).2‖ ≤ (N : ℝ) ^ 8 := fun k hk =>
    ((hsp k hk).1).trans (gf_logScale_sq hN2)
  have hdir := gf_count_dir φ t₀ Z O' m₀ C₀ (1 + eh0 + 2 * eB lStar) bm hM _ hg hmq
  have hadd := gf_count_add φ t₀ Z O' m₀ C₀ (1 + eh0 + 2 * eB lStar) (1 + eh0 + 2 * eb) bp bc
    (c * sc eU N) hP hV hgv hsp8 hR0 _ hg hmq hBR hvel
  refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_le_card ?_)
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hdir hadd)))
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
  rcases gf_cls_med φ t₀ Z m₀ O' j hj.2.2.1 with h | h
  · exact Or.inl ⟨hj.1, hj.2.1, h, hj.2.2.2⟩
  · exact Or.inr ⟨hj.1, hj.2.1, h, hj.2.2.2⟩

/-- The ball of the secondary labels is bounded by the chain count `bs`. -/
lemma gf_ball_sec {N : ℕ} (hN : 7 ≤ N) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N)
    (O' : Finset (Fin N)) (m₀ : ℕ) (C₀ : ℝ) (bs : ℕ)
    (hC : (64000 : ℝ) ≤ C₀)
    (hO : ∀ i, i ∉ O' → (group φ t₀ Z i).card ≤ m₀)
    (hsp : ∀ i, i ∉ O' → ‖(Z i).2‖ ≤ logScale N ^ 2 ∧ ‖Z i‖ ≤ N)
    (hS : gf_ChainH φ t₀ Z O' m₀ (gt_RDs φ N t₀) C₀ (1 + eh0 + 2 * ebs) bs)
    (hlb : 1 / (N : ℝ) ^ 8 ≤ 40 * sc ebs N)
    (hlip : ∀ u ∈ Icc 0 (3 * sc eH N), ∀ z z' : Phase,
      ‖ref φ t₀ u z - ref φ t₀ u z'‖ ≤ 2 * ‖z - z'‖) :
    ∀ u ∈ Icc 0 (3 * sc eH N), ∀ x : Pos,
      (ballCount φ t₀ Z (live O' fun j => cls φ t₀ Z m₀ O' j = .secondary) u (20 * sc ebs N) x).card
        ≤ bs := by
  intro u hu x
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hyle : ebs ≤ 0 := by simp only [ebs, eta]; norm_num
  rcases (ballCount φ t₀ Z (live O' fun j => cls φ t₀ Z m₀ O' j = .secondary) u
      (20 * sc ebs N) x).eq_empty_or_nonempty with hE | ⟨i, hi⟩
  · rw [hE]; simp
  have hr : (0 : ℝ) ≤ 20 * sc ebs N := by have := gf_sc_pos hN1 ebs; linarith
  have hsub := gf_ball_sub φ t₀ Z O' m₀ hO (fun j => cls φ t₀ Z m₀ O' j = .secondary) hsp hN1 u hu.1
    (hlip u hu) x (20 * sc ebs N) hr i hi
  have hiO : i ∉ O' := ((gf_live_mem O' _ i).1 (Finset.mem_filter.1 hi).1).1
  have hg := gf_ball_box hN φ t₀ Z O' u ebs hu hyle hlb i (hsp i hiO)
  have hB0 : 0 < 2 * (20 * sc ebs N) := by have := gf_sc_pos hN1 ebs; linarith
  have hmq0 := gf_mq_ball hN1 (Z i) u ebs
  have hmq : (N : ℝ) * gt_mq ⟨Z i, u, 0, 2 * (20 * sc ebs N), (N : ℝ) ^ 2⟩ ≤
      C₀ * (N : ℝ) ^ (1 + eh0 + 2 * ebs) := by
    refine hmq0.trans ?_
    calc 64000 * (N : ℝ) ^ (1 + 3 * ebs) ≤ C₀ * (N : ℝ) ^ (1 + 3 * ebs) :=
          mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by positivity) _)
      _ ≤ C₀ * (N : ℝ) ^ (1 + eh0 + 2 * ebs) :=
          mul_le_mul_of_nonneg_left (gf_pow_mono hN1 gf_ball_exp3) (by linarith)
  have hcount := gf_count_sec φ t₀ Z O' m₀ C₀ (1 + eh0 + 2 * ebs) bs hS _ hg hmq
  refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_le_card ?_) hcount)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, hj.2.1, (gf_cls_sec_iff φ t₀ Z m₀ O' j).1 hj.2.2.1, hj.2.2.2⟩

end ChaosF.Proofs

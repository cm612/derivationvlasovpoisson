module

public import ChaosF.Section3.Proofs.GroupVisitMean

/-! # Part F, Section 3: finite cover of the group links (step of `group_visit_mean`)

For a fixed mark `z'`, the link `Linked φ N t₀ z z'` is covered by finitely many boxes of the form
`ref φ t₀ (s k) z - ref φ t₀ (s k) z' ∈ closedBall ρ₁ k ×ˢ closedBall ρ₂ k`, with `∑ k, ρ₁ k ^ 3 * ρ₂ k ^ 3 ≤ C N^{-1-2c}`.
The box criterion is covered at time `0`; each meeting criterion is covered by a mesh of step `δ ~ r/(21V)` of `[0, 2H]`
(the mesh argument of `meet_probability_proof`, `sp_meet_main`), using `sp_mesh_step` at the first mesh time after the meeting. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

/-- The mesh cover of one meeting criterion: finitely many mesh times `σ k ∈ [0, 3H]` (`k ≤ n`), at each of which the
difference of the two reference paths lies in the box of radii `11 r`, `21 V`, and the number of mesh times is `O(H V/r + 1)`. -/
lemma gl_mesh_cover (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (N : ℕ) (hN : 1 ≤ N)
    (hs : sc eH N ≤ pad / 6) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (r V : ℝ) (hr : 0 < r) (hVpos : 0 < V) (hV1 : V ≤ 1)
    (hrs : r ≤ V * sc eH N) :
    ∃ n : ℕ, ∃ σ : ℕ → ℝ, (∀ k ≤ n, σ k ∈ Icc 0 (3 * sc eH N)) ∧
      (∀ z z' : Phase, Meet φ N t₀ r V z z' → ∃ k ≤ n,
        ‖(ref φ t₀ (σ k) z).1 - (ref φ t₀ (σ k) z').1‖ ≤ 11 * r ∧
        ‖(ref φ t₀ (σ k) z).2 - (ref φ t₀ (σ k) z').2‖ ≤ 21 * V) ∧
      ((n : ℝ) + 1) * ((11 * r) ^ 3 * (21 * V) ^ 3) ≤
        (11 ^ 3 * 21 ^ 3) * (44 + 42 * max 1 Cf) * (sc eH N * (r ^ 2 * V ^ 4)) := by
  have hpad : 0 < pad := hf.pad_pos
  have hT : 0 < T := hf.T_pos
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hK1 : 1 ≤ max 1 Cf := le_max_left _ _
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le one_pos hN)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs0 : 0 < sc eH N := Real.rpow_pos_of_pos hN0 _
  have hs1 : sc eH N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eH, eta])
  have ht₀p : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  set s := sc eH N with hsdef
  set K := max 1 Cf with hKdef
  have hrV : r ≤ V := by nlinarith
  set δ := min (r / (21 * V)) (1 / (21 * K)) with hδdef
  have hδpos : 0 < δ := lt_min (div_pos hr (by linarith)) (div_pos one_pos (by linarith))
  have hδ1 : δ * (21 * V) ≤ r := (le_div_iff₀ (by linarith)).1 (min_le_left _ _)
  have hδ2 : δ * (21 * K) ≤ 1 := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  have hδs : δ ≤ s := (min_le_left _ _).trans ((div_le_iff₀ (by linarith)).2 (by nlinarith))
  have hwinP : ∀ w : ℝ, 0 ≤ w → w ≤ 3 * s → t₀ + w ∈ paddedWindow T pad :=
    fun w hw0 hw1 => ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  set n := ⌈2 * s / δ⌉₊ with hndef
  have hnδ : (n : ℝ) * δ ≤ 2 * s + δ := by
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * s / δ from div_nonneg (by linarith) hδpos.le)
    have h := mul_le_mul_of_nonneg_right (le_of_lt hc) hδpos.le
    rw [add_mul, div_mul_cancel₀ _ hδpos.ne', one_mul] at h
    linarith
  have hn : (n : ℝ) + 1 ≤ 2 * s / δ + 2 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * s / δ from div_nonneg (by linarith) hδpos.le)
    linarith
  set σ : ℕ → ℝ := fun k => (k : ℝ) * δ with hσdef
  have hcover : ∀ z z' : Phase, Meet φ N t₀ r V z z' → ∃ k ≤ n,
      ‖(ref φ t₀ (σ k) z).1 - (ref φ t₀ (σ k) z').1‖ ≤ 11 * r ∧
      ‖(ref φ t₀ (σ k) z).2 - (ref φ t₀ (σ k) z').2‖ ≤ 21 * V := by
    intro z z' hz
    obtain ⟨u, ⟨hu0, hu2s⟩, hu1, hu2⟩ := hz
    have hk1 : u ≤ (⌈u / δ⌉₊ : ℝ) * δ := (div_le_iff₀ hδpos).1 (Nat.le_ceil _)
    have hk2 : (⌈u / δ⌉₊ : ℝ) * δ < u + δ := by
      have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hu0 hδpos.le)) hδpos
      rwa [add_mul, div_mul_cancel₀ _ hδpos.ne', one_mul] at h
    have hkn : ⌈u / δ⌉₊ ≤ n :=
      Nat.ceil_mono (div_le_div_of_nonneg_right hu2s hδpos.le)
    refine ⟨⌈u / δ⌉₊, hkn, ?_⟩
    have hv : (⌈u / δ⌉₊ : ℝ) * δ ∈ Icc u (u + δ) := ⟨hk1, hk2.le⟩
    have hW : ∀ w ∈ Icc u (u + δ), t₀ + w ∈ paddedWindow T pad :=
      fun w hw => hwinP w (le_trans hu0 hw.1) (by linarith [hw.2])
    obtain ⟨b1, b2⟩ := sp_mesh_step T pad Cf cf f hf φ hφ t₀ ht₀p z z' u δ r V hr hVpos hrV
      hδpos.le hδ1 hδ2 hW hu1 hu2 _ hv
    exact ⟨b1, b2⟩
  refine ⟨n, σ, ?_, hcover, ?_⟩
  · intro k hk
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hkd : (k : ℝ) * δ ≤ 3 * s := by
      have := mul_le_mul_of_nonneg_right hk' hδpos.le
      linarith
    exact ⟨mul_nonneg hk0 hδpos.le, hkd⟩
  · have key := sp_final_real s r V δ K (11 ^ 3 * 21 ^ 3) n hs0 hs1 hr hVpos hrs hK1
      (by norm_num) hδpos hδdef hn
    have e : (11 * r) ^ 3 * (21 * V) ^ 3 = 11 ^ 3 * 21 ^ 3 * (r ^ 3 * V ^ 3) := by ring
    rw [e]
    exact key

/-- `(N^x)(N^a)^2(N^b)^4 = N^(x + 2a + 4b)`, in the form used for the meeting criteria. -/
lemma gl_pow4 (N : ℕ) (hN0 : (0 : ℝ) < N) (a b : ℝ) :
    sc eH N * ((sc a N) ^ 2 * (sc b N) ^ 4) = (N : ℝ) ^ (eH + 2 * a + 4 * b) := by
  have h := gv_sc_pow_mul N hN0 a b 2 4
  unfold sc at h ⊢
  rw [h, ← Real.rpow_add hN0]
  congr 1
  push_cast
  ring

/-- A pair of reference paths whose difference at time `t` lies in the product of closed balls. -/
lemma gl_mem_box (a b : Phase) (ρ₁ ρ₂ : ℝ) (h1 : ‖a.1 - b.1‖ ≤ ρ₁) (h2 : ‖a.2 - b.2‖ ≤ ρ₂) :
    a - b ∈ Metric.closedBall (0 : Pos) ρ₁ ×ˢ Metric.closedBall (0 : Pos) ρ₂ := by
  refine Set.mem_prod.2 ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, Prod.fst_sub]
    exact h1
  · rw [Metric.mem_closedBall, dist_zero_right, Prod.snd_sub]
    exact h2

/-- **Finite cover of the group links.** For a fixed mark `z'` at time `t₀`, every link `Linked φ N t₀ z z'` lies in one of
finitely many boxes `closedBall ρ₁ k ×ˢ closedBall ρ₂ k` of the reference differences at mesh times `s k ∈ [0, 3H]`, and the
sum of the `ρ₁³ ρ₂³` is `O(N^{-1-2c})`, `c = 1/50`. -/
theorem gl_cover (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → ∀ t₀ ∈ Icc 0 T, ∃ (ι : Type) (_ : Fintype ι) (s ρ₁ ρ₂ : ι → ℝ),
        (∀ k, s k ∈ Icc 0 (3 * sc eH N)) ∧ (∀ k, 0 ≤ ρ₁ k) ∧ (∀ k, 0 ≤ ρ₂ k) ∧
        (∀ z z' : Phase, Linked φ N t₀ z z' → ∃ k, ref φ t₀ (s k) z - ref φ t₀ (s k) z' ∈
          Metric.closedBall (0 : Pos) (ρ₁ k) ×ˢ Metric.closedBall (0 : Pos) (ρ₂ k)) ∧
        ∑ k, ρ₁ k ^ 3 * ρ₂ k ^ 3 ≤ C * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ)) := by
  have hK0 : (0 : ℝ) ≤ 44 + 42 * max 1 Cf := by
    have := le_max_left (1 : ℝ) Cf
    linarith
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨1, one_pos, 1, fun f hf => absurd hf.pad_pos (not_lt.2 hp)⟩
  · have hneg : 0 < -eH := by norm_num [eH, eta]
    obtain ⟨N₁, hN₁⟩ := sp_absorb (6 / pad) (-eH) hneg
    refine ⟨200 ^ 3 * 100 ^ 3 + 2 * (11 ^ 3 * 21 ^ 3) * (44 + 42 * max 1 Cf),
      by have h := mul_nonneg (show (0 : ℝ) ≤ 2 * (11 ^ 3 * 21 ^ 3) by norm_num) hK0
         linarith [show (0 : ℝ) < 200 ^ 3 * 100 ^ 3 by norm_num], max N₁ 1, ?_⟩
    intro f hf φ hφ N hN t₀ ht₀
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNN : N₁ ≤ N := le_trans (le_max_left _ _) hN
    have hs : sc eH N ≤ pad / 6 := sp_small_sc pad hp N hN1 (hN₁ N hNN)
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le one_pos hN1)
    have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hwin : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
    have hsc : ∀ e : ℝ, 0 ≤ sc e N := fun e => Real.rpow_nonneg hN0.le _
    -- the two meeting families
    have hV1 : sc eUm N ≤ 1 := (gv_meet1_side N hN1r).1
    have hrs1 : sc ebs N ≤ sc eUm N * sc eH N := (gv_meet1_side N hN1r).2
    have hr1 : 0 < sc ebs N := Real.rpow_pos_of_pos hN0 _
    have hV1pos : 0 < sc eUm N := Real.rpow_pos_of_pos hN0 _
    have hr2 : 0 < sc (eB EStar) N := Real.rpow_pos_of_pos hN0 _
    have hV2pos : 0 < sc eU N := Real.rpow_pos_of_pos hN0 _
    obtain ⟨n₁, σ₁, hσ₁, hcov₁, hsum₁⟩ := gl_mesh_cover T pad Cf cf f hf φ hφ N hN1 hs t₀ ht₀ (sc ebs N)
      (sc eUm N) hr1 hV1pos hV1 hrs1
    obtain ⟨n₂, σ₂, hσ₂, hcov₂, hsum₂⟩ := gl_mesh_cover T pad Cf cf f hf φ hφ N hN1 hs t₀ ht₀
      (sc (eB EStar) N) (sc eU N) hr2 hV2pos (gv_meet2_side N hN1r).1 (gv_meet2_side N hN1r).2
    -- the index type: the box, then the two mesh families
    refine ⟨Fin 1 ⊕ (Fin (n₁ + 1) ⊕ Fin (n₂ + 1)), inferInstance,
      Sum.elim (fun _ => 0) (Sum.elim (fun k : Fin (n₁ + 1) => σ₁ k) (fun k : Fin (n₂ + 1) => σ₂ k)),
      Sum.elim (fun _ => 200 * sc (eH + eWr) N) (Sum.elim (fun _ => 11 * sc ebs N) (fun _ => 11 * sc (eB EStar) N)),
      Sum.elim (fun _ => 100 * sc eWr N) (Sum.elim (fun _ => 21 * sc eUm N) (fun _ => 21 * sc eU N)), ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      rcases k with k | k | k
      · exact ⟨by simp, by unfold sc; positivity⟩
      · exact hσ₁ k.1 (Nat.lt_succ_iff.1 k.2)
      · exact hσ₂ k.1 (Nat.lt_succ_iff.1 k.2)
    · intro k
      rcases k with k | k | k
      · exact mul_nonneg (by norm_num) (hsc _)
      · exact mul_nonneg (by norm_num) (hsc _)
      · exact mul_nonneg (by norm_num) (hsc _)
    · intro k
      rcases k with k | k | k
      · exact mul_nonneg (by norm_num) (hsc _)
      · exact mul_nonneg (by norm_num) (hsc _)
      · exact mul_nonneg (by norm_num) (hsc _)
    · intro z z' hz
      unfold Linked at hz
      rcases hz with ⟨h1, h2⟩ | h1 | h1
      · refine ⟨Sum.inl 0, ?_⟩
        simp only [Sum.elim_inl]
        rw [vc_ref_zero T pad f φ hφ t₀ hwin z, vc_ref_zero T pad f φ hφ t₀ hwin z']
        exact gl_mem_box z z' _ _ h1 h2
      · obtain ⟨k, hk, hk1, hk2⟩ := hcov₁ z z' h1
        refine ⟨Sum.inr (Sum.inl ⟨k, Nat.lt_succ_of_le hk⟩), ?_⟩
        simp only [Sum.elim_inr, Sum.elim_inl]
        exact gl_mem_box _ _ _ _ hk1 hk2
      · obtain ⟨k, hk, hk1, hk2⟩ := hcov₂ z z' h1
        refine ⟨Sum.inr (Sum.inr ⟨k, Nat.lt_succ_of_le hk⟩), ?_⟩
        simp only [Sum.elim_inr]
        exact gl_mem_box _ _ _ _ hk1 hk2
    · -- the sum: the box term, then the two mesh families
      have hpow : (sc (eH + eWr) N) ^ 3 * (sc eWr N) ^ 3 = (N : ℝ) ^ ((3 : ℝ) * (eH + eWr) + (3 : ℝ) * eWr) := by
        have := gv_sc_pow_mul N hN0 (eH + eWr) eWr 3 3
        push_cast at this
        exact this
      have hbox : (200 * sc (eH + eWr) N) ^ 3 * (100 * sc eWr N) ^ 3 ≤
          200 ^ 3 * 100 ^ 3 * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ)) := by
        have e : (200 * sc (eH + eWr) N) ^ 3 * (100 * sc eWr N) ^ 3 =
            200 ^ 3 * 100 ^ 3 * ((sc (eH + eWr) N) ^ 3 * (sc eWr N) ^ 3) := by ring
        rw [e, hpow]
        exact mul_le_mul_of_nonneg_left (gv_pow_le _ hN1r _ gv_exp_box) (by norm_num)
      have hm1 : ((n₁ : ℝ) + 1) * ((11 * sc ebs N) ^ 3 * (21 * sc eUm N) ^ 3) ≤
          11 ^ 3 * 21 ^ 3 * (44 + 42 * max 1 Cf) * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ)) := by
        refine hsum₁.trans ?_
        rw [gl_pow4 N hN0 ebs eUm]
        exact mul_le_mul_of_nonneg_left (gv_pow_le _ hN1r _ gv_exp_meet1) (by positivity)
      have hm2 : ((n₂ : ℝ) + 1) * ((11 * sc (eB EStar) N) ^ 3 * (21 * sc eU N) ^ 3) ≤
          11 ^ 3 * 21 ^ 3 * (44 + 42 * max 1 Cf) * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ)) := by
        refine hsum₂.trans ?_
        rw [gl_pow4 N hN0 (eB EStar) eU]
        exact mul_le_mul_of_nonneg_left (gv_pow_le _ hN1r _ gv_exp_meet2) (by positivity)
      simp only [Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Sum.elim_inl, Sum.elim_inr, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, one_mul]
      have hE : (0 : ℝ) ≤ (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ)) := Real.rpow_nonneg hN0.le _
      have hC : (200 ^ 3 * 100 ^ 3 + 2 * (11 ^ 3 * 21 ^ 3) * (44 + 42 * max 1 Cf)) *
          (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ)) =
          200 ^ 3 * 100 ^ 3 * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ)) +
          11 ^ 3 * 21 ^ 3 * (44 + 42 * max 1 Cf) * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ)) +
          11 ^ 3 * 21 ^ 3 * (44 + 42 * max 1 Cf) * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ)) := by ring
      rw [hC]
      linarith [hbox, hm1, hm2]

end ChaosF.Proofs

end

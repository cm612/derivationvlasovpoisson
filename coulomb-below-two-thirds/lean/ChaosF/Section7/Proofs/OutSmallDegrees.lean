module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutSmallDegreeGrid
public import ChaosF.Section7.Proofs.OutSmallClean
public import ChaosF.Section7.Proofs.OutSmallRow
public import ChaosF.Section4.Proofs.CappedKernelRows

/-! # A simultaneous degree bound for the retained marks -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Finset S7
open scoped ENNReal

private lemma out_degree_card {N : ℕ} (hN : 2 ≤ N) (R : Finset ℝ)
    (hR : (R.card : ℝ) ≤ 12 * logScale N) : (R.card : ℝ) ≤ (N : ℝ) ^ 5 := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn₀ : (0 : ℝ) < N := by linarith
  have hlog : logScale N ≤ N := by
    unfold logScale RepulsiveChaos.logScale
    rw [Real.log_mul (by norm_num) hn₀.ne']
    linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos hn₀]
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn 4
  calc
    _ ≤ 12 * (N : ℝ) := hR.trans (by linarith)
    _ ≤ (N : ℝ) ^ 4 * N := mul_le_mul_of_nonneg_right (by linarith) hn₀.le
    _ = _ := by ring

private lemma out_degree_weight {N : ℕ} (A S : Finset (Fin N)) (hAS : A ⊆ S)
    (B : ℝ) (hB : 0 ≤ B) (W : Fin N → ℝ) (hW : ∀ k, 0 ≤ W k)
    (hA : ∀ k ∈ A, 1 ≤ B * W k) :
    (A.card : ℝ) ≤ B * ∑ k ∈ S, W k := by
  calc
    _ = ∑ _k ∈ A, (1 : ℝ) := by simp
    _ ≤ ∑ k ∈ A, B * W k := sum_le_sum hA
    _ ≤ ∑ k ∈ S, B * W k :=
      sum_le_sum_of_subset_of_nonneg hAS (fun k _ _ => mul_nonneg hB (hW k))
    _ = _ := (mul_sum ..).symm

theorem out_small_degrees (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, I.Scales → I.d = scd1 N → I.InTime T → ∀ b,
        ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' b) N) G ∧
        ∀ Z ∈ G, ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
          out_SmallDegrees E I b (C * logScale N ^ m) Dᶜ Z := by
  classical
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1, one_pos, 0, 0, fun E hE => (hCf hE.data.C_pos).elim⟩
  by_cases hcf : 0 < cf
  swap
  · exact ⟨1, one_pos, 0, 0, fun E hE => (hcf hE.data.c_pos).elim⟩
  obtain ⟨K, hK, Ng, hgrid⟩ := out_small_degree_grid T pad Cf cf
  obtain ⟨Nt, htail⟩ := capped_phase_tail T pad Cf cf a hCf hcf ha
  let g₀ : (ℝ × ℝ) × TubeIndex := ((0, 0), ((fun _ => 0, fun _ => 0), 0))
  obtain ⟨Ns, hselect⟩ := capped_grid_selection g₀ (a + 1) (by linarith) 108
  let C := 1024 * (1 + 5 * (110 + 2 * Real.exp (a + 4) * K))
  have hC : 5 ≤ C := by unfold C; nlinarith [mul_nonneg (Real.exp_pos (a + 4)).le hK.le]
  refine ⟨C, by linarith, 2, Ng + Nt + Ns, ?_⟩
  intro E hE hET N hN hN2 I hI hd ht b
  have htE : I.InTime E.T := hET.symm ▸ ht
  let s := I.from' b
  have hs : s ∈ Icc 0 T := ⟨ht.start.trans (miss_from_mem ht b).1, (miss_from_mem ht b).2.trans ht.stop⟩
  let μ := RepulsiveChaos.markLaw E.f s
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData s
    (miss_padded hE htE (miss_from_mem htE b))).1
  obtain ⟨hh, hh1, hd₀, hdh, _⟩ := miss_step_scales I hN2 hI
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hn₀ : (0 : ℝ) < N := by linarith
  have hinv : (N : ℝ)⁻¹ ≤ I.d := by simpa only [Real.rpow_neg_one] using capped_d_ge_inv I hN2 hI
  have hNpow : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  obtain ⟨R, hR, hRm, hRc⟩ := out_small_row_grid hN2 hinv hdh (by linarith : I.h ≤ 4 * (N : ℝ) ^ 2)
  obtain ⟨U, hU, hUm, hUc⟩ := out_small_row_grid hN2 (le_rfl : (N : ℝ)⁻¹ ≤ (N : ℝ)⁻¹)
    ((inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ N)).trans hNpow) (by linarith)
  let Q := (R ×ˢ U).filter (fun p => p.1 / I.h ≤ 2 * p.2)
  have hQ (p : ℝ × ℝ) (hp : p ∈ Q) : p.1 ∈ Icc I.d I.h ∧ p.1 / I.h ≤ 2 * p.2 :=
    ⟨hRm _ (mem_product.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
  choose w hw hc using fun p : ↥Q => hgrid E hE hET N (by omega) hN2 I hI hd ht b
    p.val.1 (hQ p.val p.property).1 (2 * p.val.2) (hQ p.val p.property).2
  let W (p : (ℝ × ℝ) × TubeIndex) : Phase → ℝ := if h : p.1 ∈ Q then w ⟨p.1, h⟩ p.2 else 0
  have hW (p : (ℝ × ℝ) × TubeIndex) : Measurable (W p) ∧
      (∀ z, 0 ≤ W p z ∧ W p z ≤ 1) ∧
      (∫⁻ z, ENNReal.ofReal (W p z) ∂μ) ≤ ENNReal.ofReal (K / (N : ℝ)) := by
    by_cases hp : p.1 ∈ Q
    · simpa only [W, dif_pos hp] using ⟨(hw ⟨p.1, hp⟩ p.2).1, (hw ⟨p.1, hp⟩ p.2).2.1,
        (hw ⟨p.1, hp⟩ p.2).2.2.2⟩
    · simp [W, hp]
      exact measurable_const
  let P := Q ×ˢ tubeGrid N
  have hP : (P.card : ℝ) ≤ (N : ℝ) ^ 108 := by
    have hq : (Q.card : ℝ) ≤ (R.card : ℝ) * (U.card : ℝ) := by
      unfold Q
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (card_product _ _)
    rw [show P.card = Q.card * (tubeGrid N).card from card_product _ _, Nat.cast_mul]
    calc
      _ ≤ ((N : ℝ) ^ 5 * (N : ℝ) ^ 5) * (N : ℝ) ^ 98 :=
        mul_le_mul (hq.trans (mul_le_mul (out_degree_card hN2 R hR) (out_degree_card hN2 U hU)
          (Nat.cast_nonneg _) (by positivity))) (tube_grid_card N hN2) (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨G, hG, hsel⟩ := hselect N (by omega) hN2 μ P hP W
    (fun p => (hW p).1) (fun p => (hW p).2.1) (K / (N : ℝ)) (by positivity) (fun p => (hW p).2.2)
  let H := {Z : Config N | ∀ i, ‖Z i‖ ≤ (N : ℝ) ^ 3}
  have hH := htail E.f (hET ▸ hE.data) N (by omega) hN2 s hs
  have hG' : SampleGood (a+1) 1 (productLaw E.f s N) G := hG
  have hp : 1 ≤ likelihoodScale N := Real.one_le_rpow (by linarith) (by norm_num [eta])
  refine ⟨G ∩ H, ⟨hG'.1.inter hH.1, ?_⟩, ?_⟩
  · rw [Set.compl_inter, one_mul]
    refine (measure_union_le _ _).trans ?_
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N)) +
          ENNReal.ofReal (Real.exp (-(a+1)*likelihoodScale N)) := by
        exact add_le_add (by simpa only [one_mul] using hG'.2) (by simpa only [one_mul] using hH.2)
      _ = ENNReal.ofReal (2 * Real.exp (-(a+1)*likelihoodScale N)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have h₂ : (2 : ℝ) ≤ Real.exp (likelihoodScale N) := by linarith [Real.add_one_le_exp (likelihoodScale N)]
        have h := mul_le_mul_of_nonneg_right h₂ (Real.exp_pos (-(a+1)*likelihoodScale N)).le
        rw [← Real.exp_add] at h
        convert h using 1 <;> ring)
  intro Z hZ
  obtain ⟨D, hD, hrow⟩ := hsel Z hZ.1
  let L := logScale N
  have hL : 1 ≤ L := mid_logScale_one_le N hN2
  have hL₂ : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hLK : L ≤ L ^ 2 := by nlinarith
  refine ⟨D, hD.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul hC hLK (by linarith) (by linarith)]) (by linarith)), ?_⟩
  intro i hi y hy u hu
  let A := (Dᶜ.erase i).filter (fun k => I.pr E b (Z i) (Z k) ≤ y ∧ ‖(Z i).2 - (Z k).2‖ ≤ u)
  let B := 1 + (N : ℝ) * I.h * y ^ 2 * u ^ 4
  have hy₀ := hd₀.trans_le hy.1
  have hyu : y ≤ u := ((le_div_iff₀ hh).mpr (mul_le_of_le_one_right hy₀.le hh1)).trans hu
  have hB : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  by_cases huN : u ≤ (N : ℝ) ^ 2
  swap
  · have hlarge : (1 : ℝ) ≤ I.h * y ^ 2 * u ^ 4 := by
      have hinv₀ := inv_nonneg.mpr hn₀.le
      have hx := (hinv.trans hy.1).trans hy.2
      have hv : (N : ℝ)^2 ≤ u := le_of_not_ge huN
      calc
        _ ≤ (N : ℝ) ^ 5 := one_le_pow₀ (by linarith)
        _ = (N : ℝ)⁻¹ * ((N : ℝ)⁻¹)^2 * ((N : ℝ)^2)^4 := by field_simp
        _ ≤ _ := by gcongr; exact hinv.trans hy.1
    have hcard : (A.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.card_le_univ A).trans_eq (Fintype.card_fin N)
    change (A.card : ℝ) ≤ C * L ^ 2 * B
    exact hcard.trans ((show (N : ℝ) ≤ B by
      unfold B; nlinarith [mul_le_mul_of_nonneg_left hlarge hn₀.le]).trans
        (le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le (by linarith) hL₂)))
  obtain ⟨r, hr, hyr, hry⟩ := hRc y hy
  obtain ⟨v, hv, huv, hvu⟩ := hUc u ⟨(hinv.trans hy.1).trans hyu, huN⟩
  let p : ℝ × ℝ := (r, v)
  have hpQ : p ∈ Q := mem_filter.mpr ⟨mem_product.mpr ⟨hr, hv⟩, by
    change r / I.h ≤ 2 * v
    calc
      _ ≤ (2 * y) / I.h := div_le_div_of_nonneg_right hry hh.le
      _ = 2 * (y / I.h) := by ring
      _ ≤ _ := by linarith⟩
  obtain ⟨g, hg, hdom⟩ := hc ⟨p, hpQ⟩ (Z i) (hZ.2 i)
  let B' := 1 + (N : ℝ) * I.h * r ^ 2 * (2 * v) ^ 4
  have hB' : 0 ≤ B' := by unfold B'; positivity
  have hBB : B' ≤ 1024 * B := by
    have hr₀ := (hd₀.trans_le (hRm r hr).1).le
    have hv₀ := (inv_pos.mpr hn₀).trans_le (hUm v hv).1
    have h₁ : r ^ 2 ≤ (2 * y) ^ 2 := pow_le_pow_left₀ hr₀ hry _
    have h₂ : (2 * v) ^ 4 ≤ (4 * u) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h : (N : ℝ) * I.h * r ^ 2 * (2 * v)^4 ≤ (N : ℝ) * I.h * (2*y)^2 * (4*u)^4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂ (by positivity) (by positivity)
    unfold B' B
    linarith only [h, show (N : ℝ) * I.h * (2*y)^2 * (4*u)^4 =
      1024 * ((N : ℝ) * I.h * y^2 * u^4) by ring]
  have hrow' := hrow (p, g) (mem_product.mpr ⟨hpQ, hg⟩)
  have hbnd : ∑ k ∈ Dᶜ, W (p, g) (Z k) ≤ (C / 1024) * L^2 := by
    have hM : (N : ℝ) * (K / (N : ℝ)) = K := by field_simp
    have hx : 2 * Real.exp (a + 4) * K ≥ 0 := by positivity
    change ∑ k ∈ Dᶜ, W (p,g) (Z k) ≤ _
    refine hrow'.trans ?_
    rw [show a + 1 + 3 = a + 4 by ring,
      show 2 * Real.exp (a+4) * (N:ℝ) * (K/(N:ℝ)) = 2 * Real.exp (a+4) * K by rw [mul_assoc, hM]]
    unfold C
    nlinarith only [hL₂, hLK, mul_le_mul_of_nonneg_left hLK hx]
  have hA : ∀ k ∈ A, 1 ≤ B' * W (p, g) (Z k) := by
    intro k hk
    obtain ⟨_, hk₁, hk₂⟩ := mem_filter.mp hk
    simpa only [B', W, dif_pos hpQ] using hdom (Z k) (hk₁.trans hyr) (hk₂.trans (by linarith))
  change (A.card : ℝ) ≤ C * L ^ 2 * B
  calc
    _ ≤ B' * ∑ k ∈ Dᶜ, W (p,g) (Z k) :=
      out_degree_weight A Dᶜ (fun k hk => mem_erase.mp (mem_filter.mp hk).1 |>.2) B' hB'
        (fun k => W (p,g) (Z k)) (fun k => ((hW (p,g)).2.1 (Z k)).1) hA
    _ ≤ (1024 * B) * ((C / 1024) * L ^ 2) :=
      mul_le_mul hBB hbnd (sum_nonneg fun k _ => ((hW (p,g)).2.1 (Z k)).1) (by linarith)
    _ = _ := by ring

end ChaosF.Proofs

module
public import RepulsiveChaos.Blocks.Regular.Displacement
public import RepulsiveChaos.Blocks.Regular.Scale

/-! Fast regular groups (RC1). Upstream of `Blocks/Impulse.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical Filter
open scoped ENNReal

/-- `log(2N) ≤ 48 N^{1/24}` for `N ≥ 2`. -/
lemma log_le_rpow24 {N : ℕ} (hN : 2 ≤ N) : logScale N ≤ 48 * (N:ℝ)^(1/24:ℝ) := by
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hpos : (0:ℝ) < 2*(N:ℝ) := by linarith
  have hy : 0 < (2*(N:ℝ))^(1/24:ℝ) := Real.rpow_pos_of_pos hpos _
  have hlog : Real.log ((2*(N:ℝ))^(1/24:ℝ)) = (1/24) * Real.log (2*(N:ℝ)) :=
    Real.log_rpow hpos _
  have hle := Real.log_le_sub_one_of_pos hy
  have hmul : (2*(N:ℝ))^(1/24:ℝ) = (2:ℝ)^(1/24:ℝ) * (N:ℝ)^(1/24:ℝ) :=
    Real.mul_rpow (by norm_num) hN0.le
  have h2 : (2:ℝ)^(1/24:ℝ) ≤ 2 := by
    calc (2:ℝ)^(1/24:ℝ) ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hNr : 0 ≤ (N:ℝ)^(1/24:ℝ) := Real.rpow_nonneg hN0.le _
  have h3 : (2*(N:ℝ))^(1/24:ℝ) ≤ 2 * (N:ℝ)^(1/24:ℝ) := by
    rw [hmul]; exact mul_le_mul_of_nonneg_right h2 hNr
  unfold logScale
  linarith

/-- The group radius is below `50 H W` (`H = blockH N`, `W = bumpW δ N`) for `N ≥ 2`. -/
lemma groupRadius_le_fast {N : ℕ} (δ : ℝ) (hδ' : δ ≤ 1/100) (hN : 2 ≤ N) :
    groupRadius N ≤ 50 * blockH N * bumpW δ N := by
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hN1 : (1:ℝ) ≤ N := by linarith
  have hH : blockH N * bumpW δ N = (N:ℝ)^(-1/4 - δ/100) := by
    unfold blockH bumpW spacingD
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
    congr 1
    ring
  have hL := log_le_rpow24 hN
  have hA : (N:ℝ)^(1/24:ℝ) * (N:ℝ)^(-1/3:ℝ) =
      (N:ℝ)^(-1/4 - δ/100) * (N:ℝ)^(-1/24 + δ/100) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    congr 1
    ring
  have hB : (N:ℝ)^(-1/24 + δ/100) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hP : 0 ≤ (N:ℝ)^(-1/4 - δ/100) := Real.rpow_nonneg hN0.le _
  have hs0 : 0 ≤ (N:ℝ)^(-1/3:ℝ) := Real.rpow_nonneg hN0.le _
  calc groupRadius N = logScale N * (N:ℝ)^(-1/3:ℝ) := rfl
    _ ≤ 48 * (N:ℝ)^(1/24:ℝ) * (N:ℝ)^(-1/3:ℝ) := mul_le_mul_of_nonneg_right hL hs0
    _ = 48 * ((N:ℝ)^(-1/4 - δ/100) * (N:ℝ)^(-1/24 + δ/100)) := by rw [mul_assoc, hA]
    _ ≤ 48 * ((N:ℝ)^(-1/4 - δ/100) * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB hP) (by norm_num)
    _ ≤ 50 * (N:ℝ)^(-1/4 - δ/100) := by nlinarith [hP]
    _ = 50 * (blockH N * bumpW δ N) := by rw [hH]
    _ = 50 * blockH N * bumpW δ N := by ring

/-- (RC1) Distinct regular groups that meet have large initial relative speed. -/
theorem regular_groups_fast (δ C₀ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ N' : ℕ, N₀ ≤ N' → ∀ (b : PhysicalBlock N'), b.δ = δ → b.C₀ = C₀ →
      b.initial ∈ goodInitial b.δ b.σ → b.len ≤ blockH N' →
      ∀ es, EntryTraceValid b es → ∀ u ∈ Icc 0 b.len, ∀ i j, i ∉ blockActive b es u →
        j ∉ blockActive b es u →
        ¬ sameLaunchGroup b.δ (blockInitial b) i j → pairDist (blockPath b u) i j ≤ groupRadius N' →
        bumpW δ N' < pairSpeed (blockInitial b) i j ∧
        ∀ s ∈ Icc 0 u, pairSpeed (blockInitial b) i j/2 ≤ pairSpeed (blockPath b s) i j := by
  obtain ⟨N₀₁, hN₀₁⟩ := block_scale_facts δ hδ hδ' |C₀| 1 1 one_pos
  refine ⟨max N₀₁ 2, fun N hN b hbδ hbC₀ hg hlen es hes u hu i j hi hj hnot hdist => ?_⟩
  have hN1 : N₀₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have h2 := (hN₀₁ N hN1).2.1
  subst hbδ hbC₀
  have hH0 : 0 ≤ blockH N := Real.sqrt_nonneg _
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hW0 : 0 < bumpW b.δ N := by
    unfold bumpW
    exact Real.rpow_pos_of_pos hN0 _
  have hC := abs_nonneg b.C₀
  have hu0 : 0 ≤ u := hu.1
  have huH : u ≤ blockH N := le_trans hu.2 hlen
  have hCH : |b.C₀| * blockH N ≤ bumpW b.δ N / 8 := by linarith [h2]
  have hu_len : u ∈ Icc 0 b.len := hu
  -- position deviation of a label inactive at time `s`
  have hdev : ∀ s ∈ Icc 0 b.len, ∀ k, k ∉ blockActive b es s →
      ‖(blockPath b s k).1 - ((blockInitial b k).1 + s • (blockInitial b k).2)‖ ≤
        |b.C₀| * blockH N * s := by
    intro s hs k hk
    have h := regular_displacement b hg es hes s hs k hk
    have hs0 : 0 ≤ s := hs.1
    refine le_trans h ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)) hs0
  -- inactivity is inherited by earlier times
  have hinact : ∀ s ∈ Icc 0 u, ∀ k, k ∉ blockActive b es u → k ∉ blockActive b es s := by
    intro s hs k hk hks
    exact hk (blockActive_mono b es hs.2 hks)
  have hdI : ‖(blockPath b u i).1 - ((blockInitial b i).1 + u • (blockInitial b i).2)‖ ≤
      |b.C₀| * blockH N * u := hdev u hu i hi
  have hdJ : ‖(blockPath b u j).1 - ((blockInitial b j).1 + u • (blockInitial b j).2)‖ ≤
      |b.C₀| * blockH N * u := hdev u hu j hj
  -- Claim A: initial distance versus the distance at time `u`
  have hA : ‖(blockInitial b i).1 - (blockInitial b j).1‖ ≤
      ‖(blockPath b u i).1 - (blockPath b u j).1‖ + u * ‖(blockInitial b i).2 - (blockInitial b j).2‖
        + 2 * (|b.C₀| * blockH N * u) := by
    have key : (blockInitial b i).1 - (blockInitial b j).1 =
        (((blockPath b u i).1 - (blockPath b u j).1) - u • ((blockInitial b i).2 - (blockInitial b j).2))
        - (((blockPath b u i).1 - ((blockInitial b i).1 + u • (blockInitial b i).2)) -
            ((blockPath b u j).1 - ((blockInitial b j).1 + u • (blockInitial b j).2))) := by
      module
    calc ‖(blockInitial b i).1 - (blockInitial b j).1‖
        = ‖(((blockPath b u i).1 - (blockPath b u j).1) - u • ((blockInitial b i).2 - (blockInitial b j).2))
          - (((blockPath b u i).1 - ((blockInitial b i).1 + u • (blockInitial b i).2)) -
            ((blockPath b u j).1 - ((blockInitial b j).1 + u • (blockInitial b j).2)))‖ := by
          rw [key]
      _ ≤ ‖((blockPath b u i).1 - (blockPath b u j).1) - u • ((blockInitial b i).2 - (blockInitial b j).2)‖
          + ‖((blockPath b u i).1 - ((blockInitial b i).1 + u • (blockInitial b i).2)) -
            ((blockPath b u j).1 - ((blockInitial b j).1 + u • (blockInitial b j).2))‖ := norm_sub_le _ _
      _ ≤ (‖(blockPath b u i).1 - (blockPath b u j).1‖ +
            ‖u • ((blockInitial b i).2 - (blockInitial b j).2)‖) +
          (‖(blockPath b u i).1 - ((blockInitial b i).1 + u • (blockInitial b i).2)‖ +
            ‖(blockPath b u j).1 - ((blockInitial b j).1 + u • (blockInitial b j).2)‖) :=
          add_le_add (norm_sub_le _ _)
            (norm_sub_le _ _)
      _ = ‖(blockPath b u i).1 - (blockPath b u j).1‖ +
            u * ‖(blockInitial b i).2 - (blockInitial b j).2‖ +
          (‖(blockPath b u i).1 - ((blockInitial b i).1 + u • (blockInitial b i).2)‖ +
            ‖(blockPath b u j).1 - ((blockInitial b j).1 + u • (blockInitial b j).2)‖) := by
          rw [norm_smul, Real.norm_of_nonneg hu0]
      _ ≤ ‖(blockPath b u i).1 - (blockPath b u j).1‖ + u * ‖(blockInitial b i).2 - (blockInitial b j).2‖
          + 2 * (|b.C₀| * blockH N * u) := by linarith [hdI, hdJ]
  -- Claim B: the initial relative speed exceeds `W`
  have hWv : bumpW b.δ N < pairSpeed (blockInitial b) i j := by
    by_contra hcon
    push Not at hcon
    have hgR := groupRadius_le_fast b.δ hδ' hN2
    have hv0 : 0 ≤ pairSpeed (blockInitial b) i j := norm_nonneg _
    have huv : u * pairSpeed (blockInitial b) i j ≤ blockH N * bumpW b.δ N :=
      mul_le_mul huH hcon hv0 hH0
    have hdev2 : 2 * (|b.C₀| * blockH N * u) ≤ bumpW b.δ N * blockH N / 4 := by
      have h1 : |b.C₀| * blockH N * u ≤ |b.C₀| * blockH N * blockH N :=
        mul_le_mul_of_nonneg_left huH (mul_nonneg hC hH0)
      have h2' : |b.C₀| * blockH N * blockH N ≤ bumpW b.δ N / 8 * blockH N :=
        mul_le_mul_of_nonneg_right hCH hH0
      nlinarith
    have hpd : ‖(blockInitial b i).1 - (blockInitial b j).1‖ ≤ 100 * blockH N * bumpW b.δ N := by
      have h1 := hA
      have h2 : ‖(blockInitial b i).2 - (blockInitial b j).2‖ = pairSpeed (blockInitial b) i j := rfl
      rw [h2] at h1
      have hdist' : ‖(blockPath b u i).1 - (blockPath b u j).1‖ ≤ groupRadius N := hdist
      have hHW : 0 ≤ blockH N * bumpW b.δ N := mul_nonneg hH0 hW0.le
      linarith [hdist', hgR, huv, hdev2, hHW]
    have hedge : launchGroupEdge b.δ (blockInitial b) i j := by
      refine ⟨hpd, ?_⟩
      have : pairSpeed (blockInitial b) i j ≤ bumpW b.δ N := hcon
      nlinarith [hW0]
    exact hnot (Relation.ReflTransGen.single hedge)
  refine ⟨hWv, fun s hs => ?_⟩
  have hs_len : s ∈ Icc 0 b.len := ⟨hs.1, le_trans hs.2 hu_len.2⟩
  have hi_s : i ∉ blockActive b es s := hinact s hs i hi
  have hj_s : j ∉ blockActive b es s := hinact s hs j hj
  have vI := hes.2.1 s hs_len i hi_s
  have vJ := hes.2.1 s hs_len j hj_s
  have e1 : ‖(blockInitial b i).2 - (blockPath b s i).2‖ ≤ |b.C₀| * blockH N := by
    rw [norm_sub_rev]
    exact le_trans vI (mul_le_mul_of_nonneg_right (le_abs_self _) hH0)
  have e2 : ‖(blockInitial b j).2 - (blockPath b s j).2‖ ≤ |b.C₀| * blockH N := by
    rw [norm_sub_rev]
    exact le_trans vJ (mul_le_mul_of_nonneg_right (le_abs_self _) hH0)
  have hq := norm_sub_norm_le ((blockInitial b i).2 - (blockInitial b j).2)
    ((blockPath b s i).2 - (blockPath b s j).2)
  have hqp : ((blockInitial b i).2 - (blockInitial b j).2) - ((blockPath b s i).2 - (blockPath b s j).2)
      = ((blockInitial b i).2 - (blockPath b s i).2) - ((blockInitial b j).2 - (blockPath b s j).2) := by
    abel
  have hn := norm_sub_le ((blockInitial b i).2 - (blockPath b s i).2)
    ((blockInitial b j).2 - (blockPath b s j).2)
  rw [hqp] at hq
  unfold pairSpeed at hWv ⊢
  have hsmall : |b.C₀| * blockH N ≤ bumpW b.δ N / 8 := hCH
  linarith [hq, hn, e1, e2, hWv, hsmall, norm_nonneg ((blockInitial b i).2 - (blockInitial b j).2)]

end RepulsiveChaos

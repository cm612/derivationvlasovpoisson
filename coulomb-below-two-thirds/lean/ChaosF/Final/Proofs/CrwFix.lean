module

public import ChaosF.Section4.Proofs.ContactWorkData
public import ChaosF.Section3.Proofs.WkFixedUnif
public import ChaosF.Section2.Virial
public import ChaosF.Section3.Proofs.HistoryCont

/-! # Part F, `main_core_work`, K5 (prefix `crw`): the fixed set, `crw_fixed`.

On one block `l` the pairs `i < i'` of the fixed set `𝓤` (`R.U`) satisfy, with `F = q K_ε`,
`F min(1, r + |w|) <= 2q/eps + F |w|`; the first part costs `|𝓤|² (2q/eps) h`, the second is the work
bound `Work.FixedBounds.work` (`fixed_unif`) with `P.k = k`, `P.U = W`, `s = (q/eps)^{1/2}`.
The exponents: `k <= CR p`, `p = N^{100315η}`, `W = N^{-80276η}`, `h = N^{-173979η}`, `eps = N^{-β}`,
`β <= 739/1000`; both costs are `<= N^{-1/20} N eps h / 2` for `N` large. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset Filter Topology
open ChaosF S3

/-- The pointwise kernel bound: `‖K_ε x‖ min(1, ‖x‖ + w) <= 2/ε + ‖K_ε x‖ w` for `w >= 0`. -/
theorem crw_kernel_min (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) (w : ℝ) (hw : 0 ≤ w) :
    ‖coreForce ζ ε x‖ * min 1 (‖x‖ + w) ≤ 2 / ε + ‖coreForce ζ ε x‖ * w := by
  have hK := coreForce_le_softened ζ hζ hε x
  have hK0 : 0 ≤ ‖coreForce ζ ε x‖ := norm_nonneg _
  have hr : 0 ≤ ‖x‖ := norm_nonneg _
  have h1 : min 1 (‖x‖ + w) ≤ min 1 ‖x‖ + w := by
    rcases le_total ‖x‖ 1 with h | h
    · rw [min_eq_right h]; linarith [min_le_right 1 (‖x‖ + w)]
    · rw [min_eq_left h]; linarith [min_le_left 1 (‖x‖ + w)]
  have h2 : ‖coreForce ζ ε x‖ * min 1 ‖x‖ ≤ 2 / ε := by
    have h3 : ‖coreForce ζ ε x‖ * min 1 ‖x‖ ≤ 8 / (ε + ‖x‖) ^ 2 * ‖x‖ :=
      mul_le_mul hK (min_le_right _ _) (le_min zero_le_one hr) (by positivity)
    refine h3.trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hε]
    nlinarith [sq_nonneg (ε - ‖x‖)]
  calc ‖coreForce ζ ε x‖ * min 1 (‖x‖ + w) ≤ ‖coreForce ζ ε x‖ * (min 1 ‖x‖ + w) :=
        mul_le_mul_of_nonneg_left h1 hK0
    _ = ‖coreForce ζ ε x‖ * min 1 ‖x‖ + ‖coreForce ζ ε x‖ * w := by ring
    _ ≤ _ := by linarith

/-- The coordinates of a continuous path of configurations are continuous. -/
theorem crw_fst_cont {N : ℕ} {Y : ℝ → Config N} (hY : Continuous Y) (i : Fin N) :
    Continuous fun u => (Y u i).1 :=
  continuous_fst.comp ((continuous_apply i).comp hY)

theorem crw_snd_cont {N : ℕ} {Y : ℝ → Config N} (hY : Continuous Y) (i : Fin N) :
    Continuous fun u => (Y u i).2 :=
  continuous_snd.comp ((continuous_apply i).comp hY)

/-- The kernel between two labels is continuous in time when the positions stay distinct. -/
theorem crw_pair_cont (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {N : ℕ} {Y : ℝ → Config N}
    (hY : Continuous Y) (hd : ∀ t, DistinctPositions (Y t)) (i j : Fin N) (hij : i ≠ j) :
    Continuous fun u => ‖coreForce ζ ε ((Y u i).1 - (Y u j).1)‖ := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  have hne : (Y u i).1 - (Y u j).1 ≠ 0 := sub_ne_zero.2 (hd u i j hij)
  have hf : Continuous fun u => (Y u i).1 - (Y u j).1 := (crw_fst_cont hY i).sub (crw_fst_cont hY j)
  have hc : ContinuousAt (coreForce ζ ε) ((Y u i).1 - (Y u j).1) :=
    coreForce_contAt hζ.smooth.continuousOn hε hne
  exact (ContinuousAt.comp (f := fun u => (Y u i).1 - (Y u j).1) (g := coreForce ζ ε) hc hf.continuousAt).norm

/-- The pointwise bound of one pair, with the constant `2 q / eps`. -/
theorem crw_pair_pt (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {N : ℕ} (x w : Pos) (hq : 0 ≤ charge N) :
    charge N * ‖coreForce ζ ε x‖ * min 1 (‖x‖ + ‖w‖) ≤
      2 * charge N / ε + charge N * ‖coreForce ζ ε x‖ * ‖w‖ := by
  have h := crw_kernel_min ζ hζ hε x ‖w‖ (norm_nonneg _)
  calc charge N * ‖coreForce ζ ε x‖ * min 1 (‖x‖ + ‖w‖)
      = charge N * (‖coreForce ζ ε x‖ * min 1 (‖x‖ + ‖w‖)) := by ring
    _ ≤ charge N * (2 / ε + ‖coreForce ζ ε x‖ * ‖w‖) := mul_le_mul_of_nonneg_left h hq
    _ = 2 * charge N / ε + charge N * ‖coreForce ζ ε x‖ * ‖w‖ := by ring

/-- The core of the fixed-set bound on a path: the pairs of `A` with the full kernel are bounded by
the constant part `|A|² (2q/eps) t` and the weighted work of `Work.pairs`. -/
theorem crw_core_bound (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {N : ℕ} (A : Finset (Fin N))
    (Y : ℝ → Config N) (hY : Continuous Y) (hd : ∀ t, DistinctPositions (Y t)) (tf : ℝ) (htf : 0 ≤ tf) :
    (∫ u in (0 : ℝ)..tf, ∑ i ∈ A, ∑ i' ∈ A.filter (fun i' => i < i'),
        charge N * ‖coreForce ζ ε ((Y u i).1 - (Y u i').1)‖ *
          min 1 (‖(Y u i).1 - (Y u i').1‖ + ‖(Y u i).2 - (Y u i').2‖)) ≤
      (A.card : ℝ) ^ 2 * (2 * charge N / ε) * tf +
        ∫ u in (0 : ℝ)..tf, ∑ i ∈ A, ∑ i' ∈ A.filter (fun i' => i < i'),
          Sparse.pairF ζ ε (Y u) i i' * ‖(Y u i).2 - (Y u i').2‖ := by
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hc0 : 0 ≤ 2 * charge N / ε := div_nonneg (by linarith) hε.le
  have hGc : Continuous fun u => ∑ i ∈ A, ∑ i' ∈ A.filter (fun i' => i < i'),
      charge N * ‖coreForce ζ ε ((Y u i).1 - (Y u i').1)‖ *
        min 1 (‖(Y u i).1 - (Y u i').1‖ + ‖(Y u i).2 - (Y u i').2‖) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun i' hi' => ?_
    have hne : i ≠ i' := ne_of_lt (Finset.mem_filter.1 hi').2
    exact (continuous_const.mul (crw_pair_cont ζ hζ hε hY hd i i' hne)).mul
      (continuous_const.min (((crw_fst_cont hY i).sub (crw_fst_cont hY i')).norm.add
        ((crw_snd_cont hY i).sub (crw_snd_cont hY i')).norm))
  have hWc : Continuous fun u => ∑ i ∈ A, ∑ i' ∈ A.filter (fun i' => i < i'),
      Sparse.pairF ζ ε (Y u) i i' * ‖(Y u i).2 - (Y u i').2‖ := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun i' hi' => ?_
    have hne : i ≠ i' := ne_of_lt (Finset.mem_filter.1 hi').2
    unfold Sparse.pairF
    exact (continuous_const.mul (crw_pair_cont ζ hζ hε hY hd i i' hne)).mul
      ((crw_snd_cont hY i).sub (crw_snd_cont hY i')).norm
  have hpt : ∀ u, ∑ i ∈ A, ∑ i' ∈ A.filter (fun i' => i < i'),
        charge N * ‖coreForce ζ ε ((Y u i).1 - (Y u i').1)‖ *
          min 1 (‖(Y u i).1 - (Y u i').1‖ + ‖(Y u i).2 - (Y u i').2‖) ≤
      (A.card : ℝ) ^ 2 * (2 * charge N / ε) + ∑ i ∈ A, ∑ i' ∈ A.filter (fun i' => i < i'),
        Sparse.pairF ζ ε (Y u) i i' * ‖(Y u i).2 - (Y u i').2‖ := by
    intro u
    have h1 : ∑ i ∈ A, ∑ i' ∈ A.filter (fun i' => i < i'),
        charge N * ‖coreForce ζ ε ((Y u i).1 - (Y u i').1)‖ *
          min 1 (‖(Y u i).1 - (Y u i').1‖ + ‖(Y u i).2 - (Y u i').2‖) ≤
        ∑ i ∈ A, ∑ i' ∈ A.filter (fun i' => i < i'),
          (2 * charge N / ε + Sparse.pairF ζ ε (Y u) i i' * ‖(Y u i).2 - (Y u i').2‖) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' _ => by
        unfold Sparse.pairF
        exact crw_pair_pt ζ hζ hε _ _ hq
    have h2 : ∑ i ∈ A, ∑ i' ∈ A.filter (fun i' => i < i'),
          (2 * charge N / ε + Sparse.pairF ζ ε (Y u) i i' * ‖(Y u i).2 - (Y u i').2‖) =
        ∑ i ∈ A, ∑ i' ∈ A.filter (fun i' => i < i'), 2 * charge N / ε +
          ∑ i ∈ A, ∑ i' ∈ A.filter (fun i' => i < i'),
            Sparse.pairF ζ ε (Y u) i i' * ‖(Y u i).2 - (Y u i').2‖ := by
      simp only [Finset.sum_add_distrib]
    have h3 : ∑ i ∈ A, ∑ i' ∈ A.filter (fun i' => i < i'), 2 * charge N / ε ≤
        (A.card : ℝ) ^ 2 * (2 * charge N / ε) := by
      calc ∑ i ∈ A, ∑ i' ∈ A.filter (fun i' => i < i'), 2 * charge N / ε
          ≤ ∑ i ∈ A, ∑ _i' ∈ A, 2 * charge N / ε := Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hc0
        _ = (A.card : ℝ) ^ 2 * (2 * charge N / ε) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  calc (∫ u in (0 : ℝ)..tf, ∑ i ∈ A, ∑ i' ∈ A.filter (fun i' => i < i'),
        charge N * ‖coreForce ζ ε ((Y u i).1 - (Y u i').1)‖ *
          min 1 (‖(Y u i).1 - (Y u i').1‖ + ‖(Y u i).2 - (Y u i').2‖))
      ≤ ∫ u in (0 : ℝ)..tf, ((A.card : ℝ) ^ 2 * (2 * charge N / ε) + ∑ i ∈ A, ∑ i' ∈ A.filter (fun i' => i < i'),
        Sparse.pairF ζ ε (Y u) i i' * ‖(Y u i).2 - (Y u i').2‖) :=
        intervalIntegral.integral_mono_on htf (hGc.intervalIntegrable _ _)
          ((continuous_const.add hWc).intervalIntegrable _ _) fun u _ => hpt u
    _ = (A.card : ℝ) ^ 2 * (2 * charge N / ε) * tf +
        ∫ u in (0 : ℝ)..tf, ∑ i ∈ A, ∑ i' ∈ A.filter (fun i' => i < i'),
          Sparse.pairF ζ ε (Y u) i i' * ‖(Y u i).2 - (Y u i').2‖ := by
        rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (hWc.intervalIntegrable _ _),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]

/-- A power of `N` absorbs any constant. -/
theorem crw_pow_absorb (y δ : ℝ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → y ≤ (N : ℝ) ^ δ := by
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  exact Filter.eventually_atTop.1 (ht.eventually_ge_atTop y)

/-- One absorption step: `C₁ x^a <= x^b` when `C₁ <= x^c` and `a + c <= b`, `x >= 1`. -/
theorem crw_absorb_step (x C₁ a b c : ℝ) (hx : 1 ≤ x) (hC : C₁ ≤ x ^ c) (hab : a + c ≤ b) :
    C₁ * x ^ a ≤ x ^ b := by
  have hx0 : 0 < x := by linarith
  calc C₁ * x ^ a ≤ x ^ c * x ^ a := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hx0.le _)
    _ = x ^ (c + a) := (Real.rpow_add hx0 c a).symm
    _ ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le hx (by linarith)

/-- The exponent budget: with `k <= CR p`, `W = N^{-80276η}`, `h = N^{-173979η}`, `q = 1/N`, `eps = N^{-β}`,
`s = (q/eps)^{1/2}`, the two costs are at most `N^{-1/20} N eps h`, for `N` large and `β <= 739/1000`. -/
theorem crw_budget (CR Kl C : ℝ) (hCR : 1 ≤ CR) (hKl : 0 ≤ Kl) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β : ℝ, 7 / 10 ≤ β → β ≤ 739 / 1000 →
      ∀ K tf Lg q ε s W H : ℝ, 0 ≤ K → K ≤ CR * (N : ℝ) ^ (100315 * eta) → 0 ≤ tf → tf ≤ H → 0 ≤ Lg →
        Lg ≤ Kl * (N : ℝ) ^ ((1 : ℝ) / 200) → q = (N : ℝ)⁻¹ → ε = (N : ℝ) ^ (-β) →
        s = Real.sqrt (q / ε) → W = (N : ℝ) ^ (-80276 * eta) → H = (N : ℝ) ^ (-173979 * eta) →
        K ^ 2 * (2 * q / ε) * tf + C * Lg * K ^ 2 * W * s ≤ (N : ℝ) ^ (-(1 / 20 : ℝ)) * ((N : ℝ) * ε * H) := by
  obtain ⟨N₁, hN₁⟩ := crw_pow_absorb (4 * CR ^ 2) (1 / 4) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := crw_pow_absorb (2 * (C * Kl * CR ^ 2)) (1 / 25) (by norm_num)
  refine ⟨max N₁ N₂, fun N hN hN2 β hβ1 hβ2 K tf Lg q ε s W H hK0 hKup htf0 htfH hLg0 hLg hq hε hs hW hH => ?_⟩
  have hA := hN₁ N ((le_max_left _ _).trans hN)
  have hB := hN₂ N ((le_max_right _ _).trans hN)
  have hx2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have heta : eta = 1 / 1000000 := by unfold eta; norm_num
  set x : ℝ := (N : ℝ) with hxdef
  have hx : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hpos : ∀ a : ℝ, 0 < x ^ a := fun a => Real.rpow_pos_of_pos hx a
  have hP2 : ((x : ℝ) ^ (100315 * eta)) ^ 2 = x ^ (200630 * eta) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring
  have hK2 : K ^ 2 ≤ CR ^ 2 * x ^ (200630 * eta) := by
    rw [← hP2]
    have h1 : K ^ 2 ≤ (CR * x ^ (100315 * eta)) ^ 2 := pow_le_pow_left₀ hK0 hKup 2
    simpa [mul_pow] using h1
  have hr : x⁻¹ / x ^ (-β) = x ^ (β - 1) := by
    rw [Real.rpow_neg hx.le, Real.rpow_sub hx, Real.rpow_one]
    have := hpos β
    field_simp
  have hqe : 2 * q / ε = 2 * x ^ (β - 1) := by rw [hq, hε, ← hr]; ring
  have hs' : s = x ^ ((β - 1) / 2) := by
    rw [hs, hq, hε, hr, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le]; congr 1; ring
  have hW0 : 0 ≤ W := by rw [hW]; exact (hpos _).le
  have hR : x ^ (-(1 / 20 : ℝ)) * (x * ε * H) = x ^ (-(1 / 20 : ℝ) + 1 - β) * H := by
    rw [hε, show (-(1 / 20 : ℝ) + 1 - β) = (-(1 / 20 : ℝ) + 1) + (-β) by ring,
      Real.rpow_add hx, Real.rpow_add hx, Real.rpow_one]
    ring
  rw [hR]
  -- the first cost
  have hA1 : 4 * CR ^ 2 * x ^ (200630 * eta + (β - 1)) ≤ x ^ (-(1 / 20 : ℝ) + 1 - β) :=
    crw_absorb_step x _ _ _ (1 / 4) hx1 hA (by linarith)
  have hH0 : 0 ≤ H := by rw [hH]; exact (hpos _).le
  have hs0 : 0 ≤ s := by rw [hs']; exact (hpos _).le
  have t1 : K ^ 2 * (2 * q / ε) * tf ≤ (CR ^ 2 * x ^ (200630 * eta)) * (2 * x ^ (β - 1)) * H := by
    rw [hqe]
    have hb : 0 ≤ 2 * x ^ (β - 1) := by have := hpos (β - 1); linarith
    have hc : 0 ≤ CR ^ 2 * x ^ (200630 * eta) := mul_nonneg (sq_nonneg _) (hpos _).le
    exact mul_le_mul (mul_le_mul_of_nonneg_right hK2 hb) htfH htf0 (mul_nonneg hc hb)
  have t1' : (CR ^ 2 * x ^ (200630 * eta)) * (2 * x ^ (β - 1)) * H =
      (1 / 2) * ((4 * CR ^ 2 * x ^ (200630 * eta + (β - 1))) * H) := by
    rw [Real.rpow_add hx]; ring
  have t1'' : (1 / 2) * ((4 * CR ^ 2 * x ^ (200630 * eta + (β - 1))) * H) ≤
      (1 / 2) * (x ^ (-(1 / 20 : ℝ) + 1 - β) * H) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA1 hH0) (by norm_num)
  -- the second cost
  have h1 : C * Lg * K ^ 2 ≤ C * (Kl * x ^ ((1 : ℝ) / 200)) * (CR ^ 2 * x ^ (200630 * eta)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hLg hC) hK2 (sq_nonneg K)
      (mul_nonneg hC (mul_nonneg hKl (hpos _).le))
  have h3 : C * Lg * K ^ 2 * W * s ≤ C * (Kl * x ^ ((1 : ℝ) / 200)) * (CR ^ 2 * x ^ (200630 * eta)) * W * s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hW0) hs0
  have hE : C * (Kl * x ^ ((1 : ℝ) / 200)) * (CR ^ 2 * x ^ (200630 * eta)) * W * s =
      (C * Kl * CR ^ 2) * x ^ (1 / 200 + 200630 * eta + (-80276 * eta) + (β - 1) / 2) := by
    rw [hW, hs']
    simp only [Real.rpow_add hx]
    ring
  have hexp : (1 / 200 + 200630 * eta + (-80276 * eta) + (β - 1) / 2) + 1 / 25 ≤
      (-(1 / 20 : ℝ) + 1 - β) + (-173979 * eta) := by linarith
  have hB' : 2 * (C * Kl * CR ^ 2) * x ^ (1 / 200 + 200630 * eta + (-80276 * eta) + (β - 1) / 2) ≤
      x ^ ((-(1 / 20 : ℝ) + 1 - β) + (-173979 * eta)) :=
    crw_absorb_step x _ _ _ (1 / 25) hx1 hB hexp
  rw [Real.rpow_add hx (-(1 / 20 : ℝ) + 1 - β), ← hH] at hB'
  have h4 : (C * Kl * CR ^ 2) * x ^ (1 / 200 + 200630 * eta + (-80276 * eta) + (β - 1) / 2) ≤
      (1 / 2) * (x ^ (-(1 / 20 : ℝ) + 1 - β) * H) := by
    linarith
  linarith [t1, t1', t1'', h3, hE, h4, hK0]

/-- `logScale N = log(2N) <= K N^e` for `N >= 1`. -/
theorem crw_logScale_bound (e : ℝ) (he : 0 < e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N → logScale N ≤ K * (N : ℝ) ^ e := by
  refine ⟨2 ^ e / e, div_nonneg (Real.rpow_nonneg (by norm_num) _) he.le, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h1 : logScale N ≤ (2 * (N : ℝ)) ^ e / e := by
    unfold logScale RepulsiveChaos.logScale
    exact Real.log_le_rpow_div (by positivity) he
  have h2 : (2 * (N : ℝ)) ^ e = 2 ^ e * (N : ℝ) ^ e := Real.mul_rpow (by norm_num) hN0.le
  rw [h2] at h1
  calc logScale N ≤ 2 ^ e * (N : ℝ) ^ e / e := h1
    _ = 2 ^ e / e * (N : ℝ) ^ e := by ring

/-- The logarithm power: `logScale^m <= K^m N^{1/200}` when `logScale <= K N^{δ/4}`, `δ m/4 <= 1/200`. -/
theorem crw_log_pow (Kl0 δ : ℝ) (hK : 0 ≤ Kl0) (m : ℕ) (hm : δ / 4 * m ≤ 1 / 200) (N : ℕ) (hN : 1 ≤ N)
    (hL : logScale N ≤ Kl0 * (N : ℝ) ^ (δ / 4)) : logScale N ^ m ≤ Kl0 ^ m * (N : ℝ) ^ ((1 : ℝ) / 200) := by
  have h0 : 0 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc logScale N ^ m ≤ (Kl0 * (N : ℝ) ^ (δ / 4)) ^ m := pow_le_pow_left₀ h0 hL m
    _ = Kl0 ^ m * ((N : ℝ) ^ (δ / 4)) ^ m := mul_pow _ _ _
    _ = Kl0 ^ m * (N : ℝ) ^ ((δ / 4) * m) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (δ / 4)) m, ← Real.rpow_mul (Nat.cast_nonneg N)]
    _ ≤ Kl0 ^ m * (N : ℝ) ^ ((1 : ℝ) / 200) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hm) (pow_nonneg hK m)

theorem crw_blockLen_pos (T : ℝ) (N : ℕ) (hT : 0 < T) (hN : 1 ≤ N) : 0 < blockLen T N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hH : 0 < scBigH N := by unfold scBigH powScale; exact Real.rpow_pos_of_pos hN' _
  unfold blockLen
  exact div_pos hT (Nat.cast_pos.2 (Nat.ceil_pos.2 (div_pos hT hH)))

theorem crw_blockLen_le (T : ℝ) (N : ℕ) (hT : 0 < T) (hN : 1 ≤ N) : blockLen T N ≤ scBigH N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hH : 0 < scBigH N := by unfold scBigH powScale; exact Real.rpow_pos_of_pos hN' _
  have hc : (0 : ℝ) < (⌈T / scBigH N⌉₊ : ℝ) := Nat.cast_pos.2 (Nat.ceil_pos.2 (div_pos hT hH))
  unfold blockLen
  rw [div_le_iff₀ hc]
  have h := Nat.le_ceil (T / scBigH N)
  rw [div_le_iff₀ hH] at h
  rw [mul_comm]
  exact h

/-- The inner blocks `[startOf l j, endOf l te j]` of `[0, te]` for the length `l = blockLen`. -/
theorem crw_block_ab (T : ℝ) (N : ℕ) (hT : 0 < T) (hN : 1 ≤ N) (te : ℝ) (j : ℕ)
    (hj : j < nSteps (blockLen T N) te) :
    0 ≤ startOf (blockLen T N) j ∧ startOf (blockLen T N) j ≤ endOf (blockLen T N) te j ∧
      endOf (blockLen T N) te j - startOf (blockLen T N) j ≤ blockLen T N := by
  have hl := crw_blockLen_pos T N hT hN
  have hj' : j < ⌈te / blockLen T N⌉₊ := hj
  have h1 : (j : ℝ) < te / blockLen T N := Nat.lt_ceil.1 hj'
  have h2 : (j : ℝ) * blockLen T N < te := (lt_div_iff₀ hl).1 h1
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  unfold startOf endOf
  refine ⟨mul_nonneg h0 hl.le, le_min ?_ h2.le, ?_⟩
  · nlinarith
  · linarith [min_le_left (((j : ℝ) + 1) * blockLen T N) te]

/-- K5 (`crw_fixed`): on one block `l` of the run, the pairs `i < i'` of the fixed set `𝓤 = R.U` with the
full kernel have time integral `<= N^{-1/20} N eps h`. -/
theorem crw_fixed (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ Z : ℝ → Config N, E.Solution Z → ∀ te ∈ Icc 0 T, ∀ R : Run N, R.Valid E Z te pad Cf cf r →
      ∀ l < nSteps (blockLen T N) te,
        (∫ u in (startOf (blockLen T N) l)..(endOf (blockLen T N) te l), ∑ i ∈ R.U E Z te l,
          ∑ i' ∈ (R.U E Z te l).filter (fun i' => i < i'),
            charge N * ‖E.K N ((Z u i).1 - (Z u i').1)‖ *
              min 1 (‖(Z u i).1 - (Z u i').1‖ + ‖(Z u i).2 - (Z u i').2‖)) ≤
          (N : ℝ) ^ (-(1 / 20 : ℝ)) * ((N : ℝ) * E.ε N * scBigH N) := by
  obtain ⟨N₁, hN₁⟩ := contact_run_data T pad Cf cf r hr
  obtain ⟨C, hC, m, N₂, hW⟩ := fixed_unif Cf (1 / 100000) (2 * r.C)
    (by norm_num [sigmaStar, eta]) (by linarith [hr.2.2.1]) 3
  obtain ⟨Kl0, hKl0, hLog⟩ := crw_logScale_bound (1 / (50 * ((m : ℝ) + 1)) / 4) (by positivity)
  have hm : 1 / (50 * ((m : ℝ) + 1)) / 4 * m ≤ 1 / 200 := by
    rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨N₃, hN₃⟩ := crw_budget r.CR (Kl0 ^ m) C hr.1 (pow_nonneg hKl0 m) hC.le
  refine ⟨1 / 20, by norm_num, max (max N₁ N₂) N₃, fun E hE hEζ hET N hN hN2 Z hZ te hte R hR l hl => ?_⟩
  subst hET
  have hNa : N₁ ≤ N := (le_trans (le_max_left N₁ N₂) (le_max_left _ N₃)).trans hN
  have hNb : N₂ ≤ N := (le_trans (le_max_right N₁ N₂) (le_max_left _ N₃)).trans hN
  have hNc : N₃ ≤ N := (le_max_right _ N₃).trans hN
  have hN1 : 1 ≤ N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hD := hN₁ E rfl N hNa hN2 Z te R hR l hl
  have hfix := hW E.ζ hE.cut hE.core N hNb hN2 _ _ _ _ _ hD
  obtain ⟨hReady, -, hcard, -, -⟩ := hR l hl
  have hT0 : 0 < E.T := hE.data.T_pos
  obtain ⟨hA0, hab, hbl⟩ := crw_block_ab E.T N hT0 hN1 te l hl
  have hZc : Continuous Z := continuous_iff_continuousAt.2 fun t => (hZ.2 t).continuousAt
  have hYc : Continuous fun u => Z (startOf (blockLen E.T N) l + u) :=
    hZc.comp (continuous_const.add continuous_id)
  have hYd : ∀ t, DistinctPositions (Z (startOf (blockLen E.T N) l + t)) := fun t => hZ.1 _
  have hεpos : 0 < E.ε N := Real.rpow_pos_of_pos hN' _
  have hcore := crw_core_bound E.ζ hE.cut hεpos (R.U E Z te l) (fun u => Z (startOf (blockLen E.T N) l + u))
    hYc hYd (endOf (blockLen E.T N) te l - startOf (blockLen E.T N) l) (by linarith)
  have hcore' : (∫ u in (0 : ℝ)..(endOf (blockLen E.T N) te l - startOf (blockLen E.T N) l), ∑ i ∈ R.U E Z te l,
        ∑ i' ∈ (R.U E Z te l).filter (fun i' => i < i'),
          charge N * ‖E.K N ((Z (startOf (blockLen E.T N) l + u) i).1 - (Z (startOf (blockLen E.T N) l + u) i').1)‖ *
            min 1 (‖(Z (startOf (blockLen E.T N) l + u) i).1 - (Z (startOf (blockLen E.T N) l + u) i').1‖ +
              ‖(Z (startOf (blockLen E.T N) l + u) i).2 - (Z (startOf (blockLen E.T N) l + u) i').2‖)) ≤
      ((R.U E Z te l).card : ℝ) ^ 2 * (2 * charge N / E.ε N) * (endOf (blockLen E.T N) te l - startOf (blockLen E.T N) l) +
        ∫ u in (0 : ℝ)..(endOf (blockLen E.T N) te l - startOf (blockLen E.T N) l), ∑ i ∈ R.U E Z te l,
          ∑ i' ∈ (R.U E Z te l).filter (fun i' => i < i'),
            Sparse.pairF E.ζ (E.ε N) (Z (startOf (blockLen E.T N) l + u)) i i' *
              ‖(Z (startOf (blockLen E.T N) l + u) i).2 - (Z (startOf (blockLen E.T N) l + u) i').2‖ := hcore
  have hwork : (∫ u in (0 : ℝ)..(endOf (blockLen E.T N) te l - startOf (blockLen E.T N) l), ∑ i ∈ R.U E Z te l,
          ∑ i' ∈ (R.U E Z te l).filter (fun i' => i < i'),
            Sparse.pairF E.ζ (E.ε N) (Z (startOf (blockLen E.T N) l + u)) i i' *
              ‖(Z (startOf (blockLen E.T N) l + u) i).2 - (Z (startOf (blockLen E.T N) l + u) i').2‖) ≤
      C * logScale N ^ m * (R.k) ^ 2 * sc eW N * Real.sqrt (charge N / E.ε N) := hfix.work
  have hs := intervalIntegral.integral_comp_add_left (a := (0 : ℝ))
    (b := endOf (blockLen E.T N) te l - startOf (blockLen E.T N) l)
    (fun u => ∑ i ∈ R.U E Z te l, ∑ i' ∈ (R.U E Z te l).filter (fun i' => i < i'),
      charge N * ‖E.K N ((Z u i).1 - (Z u i').1)‖ *
        min 1 (‖(Z u i).1 - (Z u i').1‖ + ‖(Z u i).2 - (Z u i').2‖)) (startOf (blockLen E.T N) l)
  rw [add_zero, add_sub_cancel] at hs
  rw [← hs]
  beta_reduce
  have hq2 : 0 ≤ 2 * charge N / E.ε N := div_nonneg (by unfold charge; positivity) hεpos.le
  have hcardsq : ((R.U E Z te l).card : ℝ) ^ 2 ≤ (R.k) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
  have htf0 : 0 ≤ endOf (blockLen E.T N) te l - startOf (blockLen E.T N) l := by linarith
  have hc1 : ((R.U E Z te l).card : ℝ) ^ 2 * (2 * charge N / E.ε N) *
      (endOf (blockLen E.T N) te l - startOf (blockLen E.T N) l) ≤
      (R.k) ^ 2 * (2 * charge N / E.ε N) * (endOf (blockLen E.T N) te l - startOf (blockLen E.T N) l) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcardsq hq2) htf0
  have hLS : (0 : ℝ) ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hK0 : 0 ≤ R.k := le_trans hLS hReady.k_low
  have hKup : R.k ≤ r.CR * (N : ℝ) ^ (100315 * eta) := hReady.k_up
  have hL0 : 0 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    linarith
  have hlog : logScale N ^ m ≤ Kl0 ^ m * (N : ℝ) ^ ((1 : ℝ) / 200) :=
    crw_log_pow Kl0 (1 / (50 * ((m : ℝ) + 1))) hKl0 m hm N hN1 (hLog N hN1)
  have htfH : endOf (blockLen E.T N) te l - startOf (blockLen E.T N) l ≤ scBigH N :=
    hbl.trans (crw_blockLen_le E.T N hT0 hN1)
  have hH : scBigH N = (N : ℝ) ^ (-173979 * eta) := by
    unfold scBigH powScale; norm_num
  have hbud := hN₃ N hNc hN2 E.β hE.beta.1 hE.beta.2 (R.k)
    (endOf (blockLen E.T N) te l - startOf (blockLen E.T N) l) (logScale N ^ m) (charge N) (E.ε N)
    (Real.sqrt (charge N / E.ε N)) (sc eW N) (scBigH N) hK0 hKup htf0 htfH (pow_nonneg hL0 m) hlog
    rfl rfl rfl rfl hH
  linarith [hcore', hwork, hc1, hbud]

end ChaosF.Proofs

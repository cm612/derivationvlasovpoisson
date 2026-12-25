module

public import ChaosF.Final.Proofs.TrjLgA
public import ChaosF.Final.Proofs.TrjLgC

/-! # Part F, `trj_large`: the large-scale pair count (brief items (3)-(5); prefix `lrg_`)

`trj_large`: from the grid events of `lga_time` (one event per grid time), the deterministic bounds
`lgb_count` and `lgc_pointwise`, and the dyadic scales `ρ_k = 2^k N^{-1/2}`, the pair count of
`[0, te]` at radius `r ∈ [N^{-1/2}, 2]` is at most `4 C₂ (4 + 2T) N² r²`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset

lemma trjPairCount_mono {N : ℕ} (Z : ℝ → Config N) (a b : ℝ) {r r' : ℝ} (h : r ≤ r') :
    trjPairCount Z a b r ≤ trjPairCount Z a b r' := by
  unfold trjPairCount
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  obtain ⟨h1, u, hu, hd⟩ := hp
  exact ⟨h1, u, hu, hd.trans h⟩

lemma lrg_inv_sqrt {N : ℕ} (hN : 1 ≤ N) : 1 / (N : ℝ) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h := Real.rpow_le_rpow_of_exponent_le hN1 (show (-1 : ℝ) ≤ -(1 / 2 : ℝ) by norm_num)
  rw [Real.rpow_neg_one] at h
  simpa [one_div] using h

lemma lrg_delta {N : ℕ} (hN : 1 ≤ N) : (N : ℝ) ^ (-(10 : ℝ)) = (((N : ℝ) ^ 10))⁻¹ := by
  have hN0 : (0 : ℝ) ≤ N := by positivity
  rw [Real.rpow_neg hN0, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Dyadic selection: for `r ∈ [N^{-1/2}, 2]` there is `k ≤ N` with `r ≤ 2^k N^{-1/2} < 2r`. -/
lemma lrg_dyadic {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr1 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ r) (hr2 : r ≤ 2) :
    ∃ k : ℕ, k ≤ N ∧ r ≤ (2 : ℝ) ^ k * (N : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      (2 : ℝ) ^ k * (N : ℝ) ^ (-(1 / 2 : ℝ)) < 2 * r := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hqpos : 0 < (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hN0 _
  have hrpos : 0 < r := lt_of_lt_of_le hqpos hr1
  have h2N : (2 : ℝ) * N ≤ 2 ^ N := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have hm : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    have hm' : ((m : ℝ) + 1) ≤ 2 ^ m := by exact_mod_cast hm
    push_cast
    rw [pow_succ]
    nlinarith
  have hPN : (2 : ℝ) ≤ 2 ^ N * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 : (2 : ℝ) ≤ 2 ^ N / N := by rw [le_div_iff₀ hN0]; linarith
    have h2 : (2 : ℝ) ^ N / N ≤ 2 ^ N * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (lrg_inv_sqrt hN) (by positivity)
    linarith
  have hex : ∃ k : ℕ, r ≤ (2 : ℝ) ^ k * (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
    ⟨N, by linarith⟩
  obtain ⟨k, hk, hmin⟩ : ∃ k : ℕ, r ≤ (2 : ℝ) ^ k * (N : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      ∀ j < k, ¬ r ≤ (2 : ℝ) ^ j * (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hkN : k ≤ N := by
    by_contra hc
    exact hmin N (by omega) (by linarith)
  refine ⟨k, hkN, hk, ?_⟩
  by_cases hk0 : k = 0
  · rw [hk0, pow_zero, one_mul]
    linarith
  · obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hnot := hmin j (by omega)
    push_neg at hnot
    rw [hj, pow_succ]
    nlinarith

/-- The grid spacing is small compared with the radius: `C δ p ≤ ρ / 2` for `ρ ≥ N^{-1/2}`. -/
lemma lrg_small {N : ℕ} (hN : 2 ≤ N) {C₁ ρ : ℝ} (hC₁ : 0 < C₁) (h2C : 2 * C₁ ≤ N)
    (hρ : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ρ) :
    C₁ * likelihoodScale N * (N : ℝ) ^ (-(10 : ℝ)) ≤ ρ / 2 := by
  have hN0 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hδ := lrg_delta (show 1 ≤ N by omega)
  have hp : likelihoodScale N ≤ N := by
    unfold likelihoodScale
    calc (N : ℝ) ^ (100315 * eta) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by unfold eta; norm_num)
      _ = N := Real.rpow_one _
  have hp0 : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  rw [hδ]
  have hq : 1 / (N : ℝ) ≤ ρ := (lrg_inv_sqrt (show 1 ≤ N by omega)).trans hρ
  have hNpos : (0 : ℝ) < N := by linarith
  have hN8 : (N : ℝ) ≤ (N : ℝ) ^ 8 := by
    calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (N : ℝ) ^ 8 := pow_le_pow_right₀ hN1 (by norm_num)
  have key : C₁ * (N : ℝ) / ((N : ℝ) ^ 10) ≤ 1 / (2 * N) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (N : ℝ) ^ 10 = (N : ℝ) ^ 8 * (N : ℝ) ^ 2 := by ring
    rw [this]
    nlinarith [mul_pos hNpos hNpos, pow_pos hNpos 8]
  have hmain : C₁ * likelihoodScale N * ((N : ℝ) ^ 10)⁻¹ ≤ C₁ * (N : ℝ) / ((N : ℝ) ^ 10) := by
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC₁.le) (by positivity)
  have h3 : 1 / (2 * (N : ℝ)) ≤ ρ / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := hq
    rw [div_le_iff₀ hNpos] at this
    nlinarith
  linarith

lemma lrg_ii_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  have := IntervalIntegrable.sum s h
  convert this using 1
  ext x
  simp [Finset.sum_apply]
lemma lrg_det {ζ : ℝ → ℝ} {β : ℝ} (hζ : ChaosF.Cutoff ζ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {N : ℕ}
    (hN : 1 ≤ N) (Z : ℝ → Config N) (hZ : ∀ t, HasDerivAt Z (ChaosF.newtonField ζ β (Z t)) t) {te ρ δ B F : ℝ}
    (hte0 : 0 ≤ te) (hρ : 0 < ρ) (hδ : 0 < δ) (hδ2 : 2 * (N : ℝ) ^ 2 * δ ≤ 1) (hBδ : B * δ ≤ ρ / 2)
    (hgrid : ∀ l : ℕ, (l : ℝ) * δ ≤ te → (∀ i : Fin N, 1 + ‖(Z ((l : ℝ) * δ) i).2‖ ≤ B) ∧
      (∑ i, ∑ j ∈ univ.erase i,
        (if ‖(Z ((l : ℝ) * δ) i).1 - (Z ((l : ℝ) * δ) j).1‖ ≤ 3 * ρ then (1 + ‖(Z ((l : ℝ) * δ) j).2‖) else 0)) ≤ F) :
    (trjPairCount Z 0 te ρ : ℝ) ≤ F + ρ⁻¹ * (te * (2 * F)) := by
  have hcount := lgb_count hζ Z hZ hte0 hρ
  have h0 : (∑ i, ∑ j ∈ univ.erase i,
      (if ‖(Z 0 i).1 - (Z 0 j).1‖ ≤ 3 * ρ then (1 + ‖(Z 0 j).2‖) else 0)) ≤ F := by
    have := (hgrid 0 (by simpa using hte0)).2
    simpa using this
  have hfirst : (∑ i, ∑ j ∈ univ.erase i, (if ‖(Z 0 i).1 - (Z 0 j).1‖ ≤ 2 * ρ then (1 : ℝ) else 0)) ≤ F := by
    refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) h0
    by_cases h1 : ‖(Z 0 i).1 - (Z 0 j).1‖ ≤ 2 * ρ
    · rw [if_pos h1, if_pos (h1.trans (by linarith))]
      linarith [norm_nonneg (Z 0 j).2]
    · rw [if_neg h1]
      split_ifs <;> positivity
  have hdc : ∀ i j : Fin N, Continuous (fun s => (Z s i).1 - (Z s j).1) := fun i j =>
    continuous_iff_continuousAt.2 fun t => ((lgb_fst_hasDeriv hZ i t).sub (lgb_fst_hasDeriv hZ j t)).continuousAt
  have hgi : ∀ i j : Fin N, IntervalIntegrable
      (fun s => if ‖(Z s i).1 - (Z s j).1‖ ≤ 2 * ρ then (1 + ‖(Z s j).2‖) else 0) volume 0 te :=
    fun i j => lgb_ind_int (hdc i j) (continuous_const.add (lgb_vel_cont hZ j).norm) (2 * ρ) te
  have hIi : ∀ i : Fin N, IntervalIntegrable
      (fun s => ∑ j ∈ univ.erase i, (if ‖(Z s i).1 - (Z s j).1‖ ≤ 2 * ρ then (1 + ‖(Z s j).2‖) else 0))
      volume 0 te := fun i => lrg_ii_sum _ (fun j _ => hgi i j)
  have hIs : IntervalIntegrable
      (fun s => ∑ i, ∑ j ∈ univ.erase i, (if ‖(Z s i).1 - (Z s j).1‖ ≤ 2 * ρ then (1 + ‖(Z s j).2‖) else 0))
      volume 0 te := lrg_ii_sum _ (fun i _ => hIi i)
  have hsum_int : ∑ i, ∑ j ∈ univ.erase i, (∫ s in (0 : ℝ)..te,
      (if ‖(Z s i).1 - (Z s j).1‖ ≤ 2 * ρ then (1 + ‖(Z s j).2‖) else 0)) =
      ∫ s in (0 : ℝ)..te, ∑ i, ∑ j ∈ univ.erase i,
        (if ‖(Z s i).1 - (Z s j).1‖ ≤ 2 * ρ then (1 + ‖(Z s j).2‖) else 0) := by
    rw [intervalIntegral.integral_finsetSum (s := Finset.univ) (fun i _ => hIi i)]
    exact Finset.sum_congr rfl fun i _ => (intervalIntegral.integral_finsetSum (s := Finset.univ.erase i) (fun j _ => hgi i j)).symm
  have hbound : ∫ s in (0 : ℝ)..te, ∑ i, ∑ j ∈ univ.erase i,
      (if ‖(Z s i).1 - (Z s j).1‖ ≤ 2 * ρ then (1 + ‖(Z s j).2‖) else 0) ≤ ∫ _ in (0 : ℝ)..te, (2 * F) := by
    apply intervalIntegral.integral_mono_on hte0 hIs intervalIntegrable_const
    intro s hs
    obtain ⟨l, hl1, hl2, -⟩ := lgc_floor δ hδ s te ⟨hs.1, hs.2⟩
    have hlte : (l : ℝ) * δ ≤ te := hl1.trans hs.2
    obtain ⟨hB', hF'⟩ := hgrid l hlte
    have hsδ : s - (l : ℝ) * δ ≤ δ := by
      have : ((l : ℝ) + 1) * δ = (l : ℝ) * δ + δ := by ring
      linarith
    have hp := lgc_pointwise hζ hβ0 hβ1 hN hZ hl1 hsδ hδ2 hB' hBδ
    have hp' : ∑ i, ∑ j ∈ univ.erase i,
        (if ‖(Z s i).1 - (Z s j).1‖ ≤ 2 * ρ then (1 + ‖(Z s j).2‖) else 0) ≤
        2 * ∑ i, ∑ j ∈ univ.erase i,
          (if ‖(Z ((l : ℝ) * δ) i).1 - (Z ((l : ℝ) * δ) j).1‖ ≤ 3 * ρ then (1 + ‖(Z ((l : ℝ) * δ) j).2‖) else 0) := hp
    show _ ≤ 2 * F
    linarith
  have hint_eq : ∑ i, ∑ j ∈ univ.erase i, lgbA Z ρ te i j =
      (∑ i, ∑ j ∈ univ.erase i, (if ‖(Z 0 i).1 - (Z 0 j).1‖ ≤ 2 * ρ then (1 : ℝ) else 0)) +
        ρ⁻¹ * ∑ i, ∑ j ∈ univ.erase i, (∫ s in (0 : ℝ)..te,
          (if ‖(Z s i).1 - (Z s j).1‖ ≤ 2 * ρ then (1 + ‖(Z s j).2‖) else 0)) := by
    unfold lgbA
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hc : ∫ _ in (0 : ℝ)..te, (2 * F) = te * (2 * F) := by simp; ring
  rw [hc] at hbound
  have hmul : ρ⁻¹ * ∑ i, ∑ j ∈ univ.erase i, (∫ s in (0 : ℝ)..te,
      (if ‖(Z s i).1 - (Z s j).1‖ ≤ 2 * ρ then (1 + ‖(Z s j).2‖) else 0)) ≤ ρ⁻¹ * (te * (2 * F)) := by
    rw [hsum_int]
    exact mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 hρ.le)
  calc (trjPairCount Z 0 te ρ : ℝ) ≤ ∑ i, ∑ j ∈ univ.erase i, lgbA Z ρ te i j := hcount
    _ = _ := hint_eq
    _ ≤ F + ρ⁻¹ * (te * (2 * F)) := by linarith

/-- **Large-scale pair counts** (`TrjLargeStmt`): with confidence `a`, for every observation time `te`
and every radius `r ∈ [N^{-1/2}, 2]`, `trjPairCount Z 0 te r ≤ C N² r²`. -/
theorem trj_large (T pad Cf cf a : ℝ) (ha : 0 < a) (hT : 0 < T) : TrjLargeStmt T pad Cf cf a := by
  obtain ⟨C₁, hC₁, C₂, hC₂, N₁, hlga⟩ := lga_time T pad Cf cf a ha hT
  refine ⟨4 * C₂ * (4 + 2 * T), by positivity, 12, max (max N₁ (⌈T⌉₊ + 2)) ⌈2 * C₁⌉₊, ?_⟩
  intro E hE hET N hN0 hN2
  subst hET
  have hN1 : 1 ≤ N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hNT : E.T + 2 ≤ (N : ℝ) := by
    have hA : ⌈E.T⌉₊ + 2 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN0)
    have h2 : E.T ≤ (⌈E.T⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ((⌈E.T⌉₊ + 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hA
    push_cast at h3
    linarith
  have hC2N : 2 * C₁ ≤ (N : ℝ) := by
    have h1 : 2 * C₁ ≤ (⌈2 * C₁⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 * C₁⌉₊ : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN0
    linarith
  have hNlga : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN0)
  choose G hG using fun t : ℝ => hlga E.f hE.data N hNlga hN2 t
  set δ : ℝ := (N : ℝ) ^ (-(10 : ℝ)) with hδdef
  have hδpos : 0 < δ := Real.rpow_pos_of_pos hNpos _
  have hδinv : δ = (((N : ℝ)) ^ 10)⁻¹ := lrg_delta hN1
  set M : ℕ := ⌈E.T / δ⌉₊ with hM
  set 𝒯 : Finset ℝ := (Finset.range (M + 1)).image (fun l : ℕ => min E.T ((l : ℝ) * δ)) with h𝒯
  have hlM : ∀ l : ℕ, (l : ℝ) * δ ≤ E.T → l ≤ M := by
    intro l hl
    have h1 : (l : ℝ) ≤ E.T / δ := (le_div_iff₀ hδpos).2 hl
    exact Nat.cast_le.1 (h1.trans (Nat.le_ceil _))
  refine ⟨𝒯, G, ?_, ?_, ?_⟩
  · have h1 : 𝒯.card ≤ M + 1 := by
      have := Finset.card_image_le (s := Finset.range (M + 1)) (f := fun l : ℕ => min E.T ((l : ℝ) * δ))
      simpa using this
    have hMr : (M : ℝ) ≤ E.T / δ + 1 := by
      have := Nat.ceil_lt_add_one (div_nonneg hT.le hδpos.le)
      linarith
    have hTd : E.T / δ = E.T * (N : ℝ) ^ 10 := by rw [hδinv, div_inv_eq_mul]
    have h2 : (𝒯.card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast h1
    have hN10 : (0 : ℝ) ≤ (N : ℝ) ^ 10 := by positivity
    have hsq : E.T + 2 ≤ (N : ℝ) ^ 2 := by nlinarith
    have hN10' : (1 : ℝ) ≤ (N : ℝ) ^ 10 := one_le_pow₀ (by linarith)
    have h3 : (𝒯.card : ℝ) ≤ E.T * (N : ℝ) ^ 10 + 2 := by rw [hTd] at hMr; linarith
    have : (N : ℝ) ^ (12 : ℕ) = (N : ℝ) ^ 10 * (N : ℝ) ^ 2 := by ring
    rw [this]
    nlinarith [mul_nonneg hN10 (sub_nonneg.2 hsq)]
  · intro s hs
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hs
    have hsI : min E.T ((l : ℝ) * δ) ∈ Icc 0 E.T :=
      ⟨le_min hT.le (mul_nonneg (Nat.cast_nonneg _) hδpos.le), min_le_left _ _⟩
    exact ⟨hsI, (hG _ hsI).1⟩
  · intro te hte Z hsol hpass r hr1 hr2
    obtain ⟨L, hL⟩ := hte
    rw [← hδdef] at hL
    have hte0 : 0 ≤ te := by
      rw [hL]; exact le_min hT.le (mul_nonneg (Nat.cast_nonneg _) hδpos.le)
    have hteT : te ≤ E.T := by rw [hL]; exact min_le_left _ _
    obtain ⟨k, hkN, hk1, hk2⟩ := lrg_dyadic hN1 hr1 hr2
    set ρ : ℝ := (2 : ℝ) ^ k * (N : ℝ) ^ (-(1 / 2 : ℝ)) with hρdef
    have hqpos : 0 < (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hNpos _
    have hρpos : 0 < ρ := mul_pos (by positivity) hqpos
    have hρge : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ρ := le_trans hr1 hk1
    have hgrid : ∀ l : ℕ, (l : ℝ) * δ ≤ te → (∀ i : Fin N, 1 + ‖(Z ((l : ℝ) * δ) i).2‖ ≤ C₁ * likelihoodScale N) ∧
        (∑ i, ∑ j ∈ univ.erase i,
          (if ‖(Z ((l : ℝ) * δ) i).1 - (Z ((l : ℝ) * δ) j).1‖ ≤ 3 * ρ then (1 + ‖(Z ((l : ℝ) * δ) j).2‖) else 0))
          ≤ C₂ * (N : ℝ) ^ 2 * ρ ^ 3 := by
      intro l hl
      have hlT : (l : ℝ) * δ ≤ E.T := hl.trans hteT
      have hmem : min E.T ((l : ℝ) * δ) ∈ 𝒯 :=
        Finset.mem_image.2 ⟨l, Finset.mem_range.2 (Nat.lt_succ_of_le (hlM l hlT)), rfl⟩
      have hpass' := hpass _ hmem (min_le_of_right_le hl)
      rw [min_eq_right hlT] at hpass'
      have hIcc : (l : ℝ) * δ ∈ Icc 0 E.T := ⟨mul_nonneg (Nat.cast_nonneg _) hδpos.le, hlT⟩
      have hZG := (hG _ hIcc).2 _ hpass'
      exact ⟨hZG.1, hZG.2 k hkN⟩
    obtain ⟨hb1, hb2⟩ := hE.beta
    have hδ2 : 2 * (N : ℝ) ^ 2 * δ ≤ 1 := by
      have hN8 : (2 : ℝ) ≤ (N : ℝ) ^ 8 := by
        calc (2 : ℝ) ≤ N := hNr
          _ ≤ (N : ℝ) ^ 8 := by
            calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (N : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h10 : (N : ℝ) ^ 10 = (N : ℝ) ^ 8 * (N : ℝ) ^ 2 := by ring
      have e : 2 * (N : ℝ) ^ 2 * δ = 2 / (N : ℝ) ^ 8 := by
        rw [hδinv, h10]; field_simp
      rw [e, div_le_one (by positivity)]
      exact hN8
    have hBδ : (C₁ * likelihoodScale N) * δ ≤ ρ / 2 :=
      lrg_small hN2 hC₁ hC2N hρge
    have key := lrg_det hE.cut (by linarith [hb1]) (by linarith [hb2]) hN1 Z hsol.2 hte0 hρpos hδpos
      hδ2 hBδ hgrid
    have hmono : (trjPairCount Z 0 te r : ℝ) ≤ trjPairCount Z 0 te ρ := by
      exact_mod_cast trjPairCount_mono Z 0 te hk1
    have hρ4 : ρ ≤ 4 := by linarith
    have hA : ρ ^ 2 ≤ 4 * r ^ 2 := by nlinarith
    have hB2 : ρ + 2 * te ≤ 4 + 2 * E.T := by linarith
    have hCN : 0 ≤ C₂ * (N : ℝ) ^ 2 := by positivity
    have halg : C₂ * (N : ℝ) ^ 2 * ρ ^ 3 + ρ⁻¹ * (te * (2 * (C₂ * (N : ℝ) ^ 2 * ρ ^ 3))) =
        C₂ * (N : ℝ) ^ 2 * ρ ^ 2 * (ρ + 2 * te) := by
      field_simp <;> ring
    calc (trjPairCount Z 0 te r : ℝ) ≤ trjPairCount Z 0 te ρ := hmono
      _ ≤ C₂ * (N : ℝ) ^ 2 * ρ ^ 3 + ρ⁻¹ * (te * (2 * (C₂ * (N : ℝ) ^ 2 * ρ ^ 3))) := key
      _ = C₂ * (N : ℝ) ^ 2 * ρ ^ 2 * (ρ + 2 * te) := halg
      _ ≤ C₂ * (N : ℝ) ^ 2 * (4 * r ^ 2) * (4 + 2 * E.T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA hCN) hB2 (by positivity) (by positivity)
      _ = 4 * C₂ * (4 + 2 * E.T) * (N : ℝ) ^ 2 * r ^ 2 := by ring

end ChaosF.Proofs

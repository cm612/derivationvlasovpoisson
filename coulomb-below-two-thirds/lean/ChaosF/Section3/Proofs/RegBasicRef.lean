module

public import ChaosF.Gen.Defs
public import ChaosF.Section3.Proofs.RegBasic

/-! # Part F, Section 3: the velocity changes of the regular labels (FILE 1, part d of the regular bounds)

The reference velocity moves by at most `C u` (the field is bounded by `C`); hence the velocity of a regular label
changes by at most its guard plus `C u`, and the relative velocity of a pair by a power of `N` which is much smaller
than the initial relative speed `sc (eU - E_* P) N` (non-secondary pairs) or `sc eUm N` (all pairs). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology
open scoped ENNReal

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

section Ref

lemma rg_E_bound {Cf cf : ℝ} (hC : BaseData T pad Cf cf f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ‖E f t z.1‖ ≤ Cf := by
  have h := hC.field_derivatives t ht z 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero] at h
  have : 0 ≤ ‖iteratedFDeriv ℝ 0 (score f t) z‖ := norm_nonneg _
  linarith

lemma rg_bar_snd_hasDeriv (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) (j : Fin N) {x : ℝ}
    (hx : x ∈ Icc 0 D.tf) : HasDerivAt (fun u => (D.bar u j).2) (E f (D.t₀ + x) (D.bar x j).1) x := by
  have h1 := hD.flow.deriv D.t₀ (rg_t0_mem D hD hpad) (D.t₀ + x) (rg_shift_mem D hD hpad hx) (D.γ 0 j)
  have h2 : HasDerivAt (fun u : ℝ => D.t₀ + u) 1 x := by
    simpa using (hasDerivAt_id x).const_add D.t₀
  have h3 := h1.scomp x h2
  have h4 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt x h3
  simpa [Function.comp_def, Block.bar, ref] using h4

lemma rg_bar_vel_change {Cf cf : ℝ} (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad)
    (hC : BaseData T pad Cf cf f) (j : Fin N) {u : ℝ} (hu : u ∈ Icc 0 D.tf) :
    ‖(D.bar u j).2 - (D.bar 0 j).2‖ ≤ Cf * u := by
  have hder : ∀ x ∈ Icc 0 u, HasDerivWithinAt (fun y => (D.bar y j).2) (E f (D.t₀ + x) (D.bar x j).1)
      (Icc 0 u) x := fun x hx =>
    (rg_bar_snd_hasDeriv D hD hpad j ⟨hx.1, hx.2.trans hu.2⟩).hasDerivWithinAt
  have hbound : ∀ x ∈ Icc 0 u, ‖E f (D.t₀ + x) (D.bar x j).1‖ ≤ Cf := fun x hx =>
    rg_E_bound hC (rg_shift_mem D hD hpad ⟨hx.1, hx.2.trans hu.2⟩) _
  have h0 : (0 : ℝ) ∈ Icc 0 u := ⟨le_rfl, hu.1⟩
  have hu' : u ∈ Icc 0 u := ⟨hu.1, le_rfl⟩
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound (convex_Icc 0 u) h0 hu'
  rw [sub_zero, Real.norm_of_nonneg hu.1] at key
  exact key

lemma rg_vel_change {Cf cf : ℝ} (D : Block N) (H : Entries N) (hH : H.IsHistory D) (hD : D.Physical T pad f)
    (hpad : D.tf < pad) (hC : BaseData T pad Cf cf f) {u : ℝ} (hu : u ∈ Icc 0 D.tf) {j : Fin N}
    (hj : u ≤ H.entry D j) : ‖(D.γ u j).2 - (D.γ 0 j).2‖ ≤ S3.guard N (D.kind j) + Cf * u := by
  have h0 : (D.γ 0 j).2 = (D.bar 0 j).2 := by rw [rg_bar_zero D hD hpad j]
  have hsplit : (D.γ u j).2 - (D.γ 0 j).2 =
      ((D.γ u j).2 - (D.bar u j).2) + ((D.bar u j).2 - (D.bar 0 j).2) := by
    rw [h0]
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add (rg_vel_le D H hH hD hpad hu hj) (rg_bar_vel_change D hD hpad hC j hu))

/-- A power of `N` with a smaller exponent is eventually negligible against a larger one. -/
lemma rg_pow_small (a c K δ : ℝ) (hac : a < c) (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → K * sc a n ≤ δ * sc c n := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (a - c)) atTop (𝓝 0) := by
    have hneg : a - c = -(c - a) := by ring
    rw [hneg]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < c - a)).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (a - c) < δ / (K + 1) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hx := hN₀ n (le_trans (le_max_left _ _) hn)
  set x : ℝ := (n : ℝ) ^ (a - c) with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hsplit : sc a n = sc c n * x := by
    unfold sc
    rw [hxdef, ← Real.rpow_add hnpos]
    congr 1
    ring
  rw [hsplit]
  have hKx : K * x ≤ δ := by
    rw [lt_div_iff₀ (by positivity)] at hx
    nlinarith
  have hsc : 0 ≤ sc c n := by unfold sc; positivity
  nlinarith

/-- For a non-secondary pair, the relative velocity changes by at most half of `sc (eU - E_* P) N`. -/
lemma rg_pair_nonsec_small {Cf : ℝ} (hCf : 0 ≤ Cf) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 8 * sc (eD EStar) n + 4 * Cf * sc eH n ≤ 1 / 2 * sc (eU - EStar * eP) n := by
  have hA : eD EStar < eU - EStar * eP := by
    simp only [eD, ed0, eP, EStar, eU, eta]
    norm_num
  have hB : eH < eU - EStar * eP := by
    simp only [eH, eU, eP, EStar, eta]
    norm_num
  obtain ⟨N₁, h1⟩ := rg_pow_small (eD EStar) (eU - EStar * eP) 8 (1 / 4) hA (by norm_num) (by norm_num)
  obtain ⟨N₂, h2⟩ := rg_pow_small eH (eU - EStar * eP) (4 * Cf) (1 / 4) hB (by positivity) (by norm_num)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have e1 := h1 n ((le_max_left _ _).trans hn)
  have e2 := h2 n ((le_max_right _ _).trans hn)
  linarith

/-- For any pair, the relative velocity changes by at most `sc eUm N / 100` (`eds < eUm`). -/
lemma rg_pair_gen_small {Cf : ℝ} (hCf : 0 ≤ Cf) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 8 * sc eds n + 4 * Cf * sc eH n ≤ 1 / 100 * sc eUm n := by
  have hA : eds < eUm := by
    simp only [eds, eUm, eU, lStar, eP, eta]
    norm_num
  have hB : eH < eUm := by
    simp only [eH, eUm, eU, lStar, eP, eta]
    norm_num
  obtain ⟨N₁, h1⟩ := rg_pow_small eds eUm 8 (1 / 200) hA (by norm_num) (by norm_num)
  obtain ⟨N₂, h2⟩ := rg_pow_small eH eUm (4 * Cf) (1 / 200) hB (by positivity) (by norm_num)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have e1 := h1 n ((le_max_left _ _).trans hn)
  have e2 := h2 n ((le_max_right _ _).trans hn)
  linarith

lemma rg_sc_le {a b : ℝ} (hab : a ≤ b) (n : ℕ) (hn : 1 ≤ n) : sc a n ≤ sc b n := by
  unfold sc
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hab

lemma rg_guard_nonsec_le (n : ℕ) (hn : 1 ≤ n) (k : Cls) (hk : k ≠ Cls.secondary) :
    S3.guard n k ≤ 4 * sc (eD EStar) n := by
  have hA : eD aStar ≤ eD EStar := by
    simp only [eD, ed0, eP, aStar, EStar, eta]
    norm_num
  cases k with
  | primary => simp [S3.guard]
  | medium =>
    simp only [S3.guard]
    exact mul_le_mul_of_nonneg_left (rg_sc_le hA n hn) (by norm_num)
  | secondary => exact absurd rfl hk

lemma rg_guard_le_eds (n : ℕ) (hn : 1 ≤ n) (k : Cls) : S3.guard n k ≤ 4 * sc eds n := by
  have hP : eD EStar ≤ eds := by
    simp only [eD, ed0, eP, EStar, eds, eta]
    norm_num
  have hM : eD aStar ≤ eds := by
    simp only [eD, ed0, eP, aStar, eds, eta]
    norm_num
  cases k with
  | primary =>
    simp only [S3.guard]
    exact mul_le_mul_of_nonneg_left (rg_sc_le hP n hn) (by norm_num)
  | medium =>
    simp only [S3.guard]
    exact mul_le_mul_of_nonneg_left (rg_sc_le hM n hn) (by norm_num)
  | secondary =>
    simp only [S3.guard]
    have : 0 ≤ sc eds n := by unfold sc; positivity
    linarith

/-- The relative velocity of two non-secondary regular labels changes by at most half of `sc (eU - E_* P) N`. -/
lemma rg_pair_nonsec {Cf cf : ℝ} (hC : BaseData T pad Cf cf f) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ (D : Block n) (H : Entries n), D.Physical T pad f → D.tf < pad → H.IsHistory D →
      ∀ {u : ℝ}, u ∈ Icc 0 D.tf → ∀ i j : Fin n, D.kind i ≠ .secondary → D.kind j ≠ .secondary →
        u ≤ H.entry D i → u ≤ H.entry D j →
        ‖((D.γ u i).2 - (D.γ u j).2) - ((D.γ 0 i).2 - (D.γ 0 j).2)‖ ≤ 1 / 2 * sc (eU - EStar * eP) n := by
  obtain ⟨N₀, hN₀⟩ := rg_pair_nonsec_small hC.C_pos.le
  refine ⟨max N₀ 1, fun n hn D H hD hpad hH u hu i j hki hkj hi hj => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hsum := hN₀ n (le_trans (le_max_left _ _) hn)
  have hvi := rg_vel_change D H hH hD hpad hC hu hi
  have hvj := rg_vel_change D H hH hD hpad hC hu hj
  have hsplit : ((D.γ u i).2 - (D.γ u j).2) - ((D.γ 0 i).2 - (D.γ 0 j).2) =
      ((D.γ u i).2 - (D.γ 0 i).2) - ((D.γ u j).2 - (D.γ 0 j).2) := by abel
  rw [hsplit]
  have hnorm := norm_sub_le ((D.γ u i).2 - (D.γ 0 i).2) ((D.γ u j).2 - (D.γ 0 j).2)
  have g1 := rg_guard_nonsec_le n hn1 _ hki
  have g2 := rg_guard_nonsec_le n hn1 _ hkj
  have hCu := mul_le_mul_of_nonneg_left (hu.2.trans hD.range.2) hC.C_pos.le
  linarith

/-- For any two regular labels the relative velocity changes by at most `sc eUm N / 100`. -/
lemma rg_pair_gen {Cf cf : ℝ} (hC : BaseData T pad Cf cf f) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ (D : Block n) (H : Entries n), D.Physical T pad f → D.tf < pad → H.IsHistory D →
      ∀ {u : ℝ}, u ∈ Icc 0 D.tf → ∀ i j : Fin n, u ≤ H.entry D i → u ≤ H.entry D j →
        ‖((D.γ u i).2 - (D.γ u j).2) - ((D.γ 0 i).2 - (D.γ 0 j).2)‖ ≤ 1 / 100 * sc eUm n := by
  obtain ⟨N₀, hN₀⟩ := rg_pair_gen_small hC.C_pos.le
  refine ⟨max N₀ 1, fun n hn D H hD hpad hH u hu i j hi hj => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hsum := hN₀ n (le_trans (le_max_left _ _) hn)
  have hvi := rg_vel_change D H hH hD hpad hC hu hi
  have hvj := rg_vel_change D H hH hD hpad hC hu hj
  have hsplit : ((D.γ u i).2 - (D.γ u j).2) - ((D.γ 0 i).2 - (D.γ 0 j).2) =
      ((D.γ u i).2 - (D.γ 0 i).2) - ((D.γ u j).2 - (D.γ 0 j).2) := by abel
  rw [hsplit]
  have hnorm := norm_sub_le ((D.γ u i).2 - (D.γ 0 i).2) ((D.γ u j).2 - (D.γ 0 j).2)
  have g1 := rg_guard_le_eds n hn1 (D.kind i)
  have g2 := rg_guard_le_eds n hn1 (D.kind j)
  have hCu := mul_le_mul_of_nonneg_left (hu.2.trans hD.range.2) hC.C_pos.le
  linarith

/-- The velocity clause of `RegularBounds`. -/
lemma rg_velocity_clause (D : Block N) (H : Entries N) (hH : H.IsHistory D) (hD : D.Physical T pad f)
    (hpad : D.tf < pad) : ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ H.entry D j →
      ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ S3.guard N (D.kind j) :=
  fun _ hu _ hj => rg_vel_le D H hH hD hpad hu hj

/-- The position clause of `RegularBounds`. -/
lemma rg_position_clause (D : Block N) (H : Entries N) (hH : H.IsHistory D) (hD : D.Physical T pad f)
    (hpad : D.tf < pad) : ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ H.entry D j →
      ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 2 * sc eH N * S3.guard N (D.kind j) := by
  intro u hu j hj
  refine (rg_pos_le D H hH hD hpad hu hj).trans ?_
  exact mul_le_mul_of_nonneg_right (hu.2.trans hD.range.2) (rg_guard_nonneg _)

end Ref

end ChaosF.Proofs

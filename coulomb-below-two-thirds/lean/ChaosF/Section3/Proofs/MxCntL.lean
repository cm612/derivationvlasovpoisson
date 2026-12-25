module

public import ChaosF.Section3.Proofs.MxCntL1
public import ChaosF.Section3.Proofs.MxDefs

/-! # Part F, Section 3: the count of the sources along a line (`mxd_line`, FILE MxCntL, prefix `mxl_`)

For `U = 2^l sc(eWr)` the sources `j` with `‖v_j‖ ∈ [U/4, 4U]`, `‖p_j‖ ≤ 200 width` and `σ_j ∈ [-2hh, 120 width]`
(`v_j = q.2 - V_j u`, `x_j = q.1 - X_j u`, `p_j = x_j - σ_j v̂_j`) are close to the backward reference `z` of `q`
at some time `s ∈ [u, u + 8 hh/U]`: at `s = u` if `σ_j ≥ -800 width`, else at the straight line time `s = u - σ_j/‖v_j‖`.
The window `[u, u + 8ℓ]`, `ℓ = hh/U`, is covered by `9` windows of length `ℓ`, and each window is counted by
`RefTests.tracks` (`mxl_win`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

lemma mxl_Cf_nonneg (D : Block N) (hD : D.Physical T pad f) (hC : ChaosData T pad Cf cf f) (hpad : 3 * sc eH N < pad) :
    0 ≤ Cf :=
  le_trans (norm_nonneg _) (rg_E_bound hC (mxl_shift_mem D hD (r := 0) ⟨le_rfl, by linarith [mx_sc_nonneg eH N]⟩ hpad)
    (ref D.φ D.t₀ 0 (0 : Phase)))

lemma mxl_line_id (x v : Pos) (hv : v ≠ 0) :
    x + (-(mx_sig x v) / ‖v‖) • v = mx_p x v := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  unfold mx_p mx_N
  rw [div_eq_mul_inv, neg_mul, neg_smul, smul_smul, ← sub_eq_add_neg]

/-- The closeness of a source of the line test to the reference of `q`, at one time of `[u, u + 8 hh/U]`. -/
lemma mxl_close (D : Block N) (hD : D.Physical T pad f) (hC : ChaosData T pad Cf cf f) (hpad : 3 * sc eH N < pad)
    {u : ℝ} (hu : u ∈ Icc 0 (3 * sc eH N)) (hu2 : u ≤ 2 * sc eH N) {q z : Phase} (hz : ref D.φ D.t₀ u z = q)
    (j : Fin N) {U hh w : ℝ} (hU : 0 < U) (hh0 : 0 ≤ hh) (hw : 0 ≤ w) (hCf : 0 ≤ Cf)
    (hf1 : U / 4 ≤ ‖q.2 - (D.bar u j).2‖) (hf2 : ‖q.2 - (D.bar u j).2‖ ≤ 4 * U)
    (hf3 : ‖mx_p (q.1 - (D.bar u j).1) (q.2 - (D.bar u j).2)‖ ≤ 200 * w)
    (hf4 : -2 * hh ≤ mx_sig (q.1 - (D.bar u j).1) (q.2 - (D.bar u j).2))
    (hf5 : mx_sig (q.1 - (D.bar u j).1) (q.2 - (D.bar u j).2) ≤ 120 * w)
    (hn1 : 16 * Cf * hh ≤ U ^ 2) (hn2 : 128 * Cf * (hh / U) ^ 2 ≤ w) (hn3 : 9 * (hh / U) ≤ sc eH N) :
    ∃ s ∈ Icc u (u + 8 * (hh / U)), ‖(ref D.φ D.t₀ s z).1 - (D.bar s j).1‖ ≤ 1000 * w ∧
      ‖(ref D.φ D.t₀ s z).2 - (D.bar s j).2‖ ≤ 5 * U := by
  have hℓ0 : 0 ≤ hh / U := div_nonneg hh0 hU.le
  have hℓU : hh / U * U = hh := div_mul_cancel₀ hh hU.ne'
  obtain ⟨x, hx⟩ : ∃ x : Pos, x = q.1 - (D.bar u j).1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Pos, v = q.2 - (D.bar u j).2 := ⟨_, rfl⟩
  rw [← hv] at hf1 hf2
  rw [← hx, ← hv] at hf3 hf4 hf5
  have hvpos : 0 < ‖v‖ := lt_of_lt_of_le (by linarith) hf1
  have hv0 : v ≠ 0 := norm_pos_iff.1 hvpos
  have hNv : ‖mx_N v‖ = 1 := by
    unfold mx_N; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvpos.ne']
  have hxdec : x = mx_p x v + mx_sig x v • mx_N v := by
    unfold mx_p; rw [sub_add_cancel]
  have hxn : ‖x‖ ≤ ‖mx_p x v‖ + |mx_sig x v| := by
    calc ‖x‖ = ‖mx_p x v + mx_sig x v • mx_N v‖ := congrArg norm hxdec
      _ ≤ ‖mx_p x v‖ + ‖mx_sig x v • mx_N v‖ := norm_add_le _ _
      _ = ‖mx_p x v‖ + |mx_sig x v| := by rw [norm_smul, hNv, mul_one, Real.norm_eq_abs]
  by_cases hc : -(800 * w) ≤ mx_sig x v
  · refine ⟨u, ⟨le_rfl, by linarith⟩, ?_, ?_⟩
    · rw [hz, ← hx]
      have habs : |mx_sig x v| ≤ 800 * w := abs_le.2 ⟨by linarith, by linarith [hf5]⟩
      linarith [hxn, hf3]
    · rw [hz, ← hv]
      linarith [hf2, hU]
  · have hc' : mx_sig x v < -(800 * w) := not_le.1 hc
    obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = -(mx_sig x v) / ‖v‖ := ⟨_, rfl⟩
    have hτ0 : 0 ≤ τ := by
      rw [hτ]; exact div_nonneg (by linarith) (norm_nonneg _)
    have hτℓ : τ ≤ 8 * (hh / U) := by
      rw [hτ, div_le_iff₀ hvpos]
      nlinarith [hf4, hℓU, mul_le_mul_of_nonneg_left hf1 hℓ0]
    obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = u + τ := ⟨_, rfl⟩
    have hsu : s - u = τ := by rw [hs_def]; ring
    have hsIcc : s ∈ Icc u (u + 8 * (hh / U)) :=
      ⟨by rw [hs_def]; linarith, by rw [hs_def]; linarith⟩
    have hsH : s ∈ Icc u (3 * sc eH N) := ⟨hsIcc.1, by linarith [hsIcc.2, hn3, hu2]⟩
    have hpos := mxl_ref_diff D hD hC hu hsH hpad z (D.γ 0 j)
    have hvel := mxl_vel_diff D hD hC hu hsH hpad z (D.γ 0 j)
    change ‖((ref D.φ D.t₀ s z).1 - (D.bar s j).1) - ((ref D.φ D.t₀ u z).1 - (D.bar u j).1)
        - (s - u) • ((ref D.φ D.t₀ u z).2 - (D.bar u j).2)‖ ≤ 2 * Cf * (s - u) * (s - u) at hpos
    change ‖((ref D.φ D.t₀ s z).2 - (D.bar s j).2) - ((ref D.φ D.t₀ u z).2 - (D.bar u j).2)‖ ≤ 2 * Cf * (s - u)
      at hvel
    rw [hz, hsu, ← hx, ← hv] at hpos
    rw [hz, hsu, ← hv] at hvel
    have hline := mxl_line_id x v hv0
    rw [← hτ] at hline
    have hdec : (ref D.φ D.t₀ s z).1 - (D.bar s j).1
        = ((ref D.φ D.t₀ s z).1 - (D.bar s j).1 - x - τ • v) + mx_p x v := by
      rw [← hline]; abel
    have hτ2 : 2 * Cf * τ * τ ≤ 128 * Cf * (hh / U) ^ 2 := by
      have h1 : 2 * Cf * τ ≤ 2 * Cf * (8 * (hh / U)) :=
        mul_le_mul_of_nonneg_left hτℓ (by linarith)
      have h2 : 2 * Cf * τ * τ ≤ 2 * Cf * (8 * (hh / U)) * (8 * (hh / U)) :=
        mul_le_mul h1 hτℓ hτ0 (mul_nonneg (by linarith) (by linarith))
      have e : 2 * Cf * (8 * (hh / U)) * (8 * (hh / U)) = 128 * Cf * (hh / U) ^ 2 := by ring
      linarith
    have hpbound : ‖(ref D.φ D.t₀ s z).1 - (D.bar s j).1‖ ≤ 1000 * w := by
      rw [hdec]
      calc _ ≤ ‖(ref D.φ D.t₀ s z).1 - (D.bar s j).1 - x - τ • v‖ + ‖mx_p x v‖ := norm_add_le _ _
        _ ≤ 2 * Cf * τ * τ + 200 * w := add_le_add hpos hf3
        _ ≤ 1000 * w := by linarith
    have hv1 : 16 * Cf * (hh / U) ≤ U := by
      rw [show 16 * Cf * (hh / U) = 16 * Cf * hh / U by ring, div_le_iff₀ hU]
      nlinarith [hn1]
    have hv2 : 2 * Cf * τ ≤ 2 * Cf * (8 * (hh / U)) :=
      mul_le_mul_of_nonneg_left hτℓ (by linarith)
    have hvelS : ‖(ref D.φ D.t₀ s z).2 - (D.bar s j).2‖ ≤ 5 * U := by
      have e : (ref D.φ D.t₀ s z).2 - (D.bar s j).2
          = ((ref D.φ D.t₀ s z).2 - (D.bar s j).2 - v) + v := by abel
      rw [e]
      calc _ ≤ ‖(ref D.φ D.t₀ s z).2 - (D.bar s j).2 - v‖ + ‖v‖ := norm_add_le _ _
        _ ≤ 5 * U := by linarith [hvel, hf2, hv1, hv2]
    exact ⟨s, hsIcc, hpbound, hvelS⟩

/-- Square of a ratio of two powers: `(sc e / sc g)^2 = sc (2e - 2g)`. -/
lemma mxl_sq (N : ℕ) (hN : 0 < N) (e g : ℝ) : (sc e N / sc g N) ^ 2 = sc (2 * e - 2 * g) N := by
  have h1 : sc (2 * e) N = sc e N ^ 2 := by rw [sq, mx_sc_add e e N (by exact_mod_cast hN)]; congr 1; ring
  have h2 : sc (2 * g) N = sc g N ^ 2 := by rw [sq, mx_sc_add g g N (by exact_mod_cast hN)]; congr 1; ring
  rw [mx_sc_sub (2 * e) (2 * g) N (by exact_mod_cast hN), h1, h2, div_pow]

/-- The window of the line test: the width dominates `C_f (hh/U)^2` (the position error of the straight line). -/
lemma mxl_werr (N : ℕ) (hN : 1 ≤ N) (κ : Cls) (K : ℝ) (hK : 0 ≤ K) (U : ℝ) (hUr : sc eWr N ≤ U) (hU : 0 < U)
    (hK1 : K * sc (2 * mx_ehh κ) N ≤ sc (mx_ehh κ) N) (hK2 : K * sc (2 * mx_ehh κ) N ≤ sc (mx_ebb κ) N)
    (hK3 : K * sc (2 * mx_ehh κ - 2 * eWr) N ≤ sc (mx_ehh κ) N)
    (hK4 : K * sc (2 * mx_ehh κ) N ≤ sc (mx_ebb κ + eWr) N) :
    K * (mx_hh N κ / U) ^ 2 ≤ mx_width N κ U := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hWr : 0 < sc eWr N := mx_sc_pos _ N hNp
  have hh0 : 0 ≤ sc (mx_ehh κ) N := mx_sc_nonneg _ N
  have hbb0 : 0 ≤ sc (mx_ebb κ) N := mx_sc_nonneg _ N
  have hsq : sc (mx_ehh κ) N ^ 2 = sc (2 * mx_ehh κ) N := by
    rw [sq, mx_sc_add _ _ N hNp]; congr 1; ring
  have hA0 : 0 ≤ mx_A0 N κ := by
    cases κ <;> first | exact mx_sc_nonneg _ N | exact le_rfl
  unfold mx_width
  rw [mx_hh_eq, mx_bcl_eq]
  rcases le_total 1 U with h1 | h1
  · have hm : min 1 (U ^ (3 / 2 : ℝ)) = 1 := min_eq_left (Real.one_le_rpow h1 (by norm_num))
    rw [hm, div_one]
    have hsqU : (sc (mx_ehh κ) N / U) ^ 2 ≤ sc (mx_ehh κ) N ^ 2 := by
      rw [div_pow]; exact div_le_self (sq_nonneg _) (one_le_pow₀ h1)
    apply le_min
    · calc K * (sc (mx_ehh κ) N / U) ^ 2 ≤ K * sc (mx_ehh κ) N ^ 2 := mul_le_mul_of_nonneg_left hsqU hK
        _ = K * sc (2 * mx_ehh κ) N := by rw [hsq]
        _ ≤ sc (mx_ehh κ) N := hK1
    · have : K * (sc (mx_ehh κ) N / U) ^ 2 ≤ sc (mx_ebb κ) N := by
        calc K * (sc (mx_ehh κ) N / U) ^ 2 ≤ K * sc (mx_ehh κ) N ^ 2 := mul_le_mul_of_nonneg_left hsqU hK
          _ = K * sc (2 * mx_ehh κ) N := by rw [hsq]
          _ ≤ sc (mx_ebb κ) N := hK2
      linarith [hA0]
  · have hU32 : U ^ (3 / 2 : ℝ) ≤ U := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hU, Real.rpow_one]
      exact mul_le_of_le_one_right hU.le (Real.rpow_le_one hU.le h1 (by norm_num))
    have hU32p : 0 < U ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hU _
    have hm : min 1 (U ^ (3 / 2 : ℝ)) = U ^ (3 / 2 : ℝ) :=
      min_eq_right (le_trans hU32 h1)
    rw [hm]
    apply le_min
    · have hsq2 : (sc (mx_ehh κ) N / U) ^ 2 ≤ (sc (mx_ehh κ) N / sc eWr N) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hh0 hU.le) (div_le_div_of_nonneg_left hh0 hWr hUr) 2
      rw [mxl_sq N (by omega) (mx_ehh κ) eWr] at hsq2
      calc K * (sc (mx_ehh κ) N / U) ^ 2 ≤ K * sc (2 * mx_ehh κ - 2 * eWr) N :=
            mul_le_mul_of_nonneg_left hsq2 hK
        _ ≤ sc (mx_ehh κ) N := hK3
    · calc K * (sc (mx_ehh κ) N / U) ^ 2 = (K * sc (mx_ehh κ) N ^ 2 / U) / U := by ring
        _ ≤ sc (mx_ebb κ) N / U := by
            apply div_le_div_of_nonneg_right _ hU.le
            rw [div_le_iff₀ hU]
            calc K * sc (mx_ehh κ) N ^ 2 = K * sc (2 * mx_ehh κ) N := by rw [hsq]
              _ ≤ sc (mx_ebb κ + eWr) N := hK4
              _ = sc (mx_ebb κ) N * sc eWr N := (mx_sc_add _ _ N hNp).symm
              _ ≤ sc (mx_ebb κ) N * U := mul_le_mul_of_nonneg_left hUr hbb0
        _ ≤ sc (mx_ebb κ) N / U ^ (3 / 2 : ℝ) :=
            div_le_div_of_nonneg_left hbb0 hU32p hU32
        _ ≤ mx_A0 N κ + sc (mx_ebb κ) N / U ^ (3 / 2 : ℝ) := by linarith [hA0]

/-- `hh/U ≤ sc(ehh - eWr)` for `U ≥ sc eWr`. -/
lemma mxl_l_le (N : ℕ) (κ : Cls) (U : ℝ) (hUr : sc eWr N ≤ U) (hNp : (0 : ℝ) < N) :
    mx_hh N κ / U ≤ sc (mx_ehh κ - eWr) N := by
  rw [mx_hh_eq, mx_sc_sub _ _ N hNp]
  exact div_le_div_of_nonneg_left (mx_sc_nonneg _ N) (mx_sc_pos _ N hNp) hUr

/-- The exponent facts of one class, with the constant `K`. -/
def mxl_P (Cf : ℝ) (κ : Cls) (N : ℕ) : Prop :=
  16 * (Cf + 1) * sc (mx_ehh κ) N ≤ sc (2 * eWr) N ∧
  9 * sc (mx_ehh κ - eWr) N ≤ sc eH N ∧
  128 * (Cf + 1) * sc (2 * mx_ehh κ) N ≤ sc (mx_ehh κ) N ∧
  128 * (Cf + 1) * sc (2 * mx_ehh κ) N ≤ sc (mx_ebb κ) N ∧
  128 * (Cf + 1) * sc (2 * mx_ehh κ - 2 * eWr) N ≤ sc (mx_ehh κ) N ∧
  128 * (Cf + 1) * sc (2 * mx_ehh κ) N ≤ sc (mx_ebb κ + eWr) N

lemma mxl_num_k (Cf : ℝ) (κ : Cls) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → mxl_P Cf κ N := by
  have e1 : mx_ehh κ < 2 * eWr ∧ mx_ehh κ < 0 ∧ 2 * mx_ehh κ < mx_ebb κ ∧ 2 * mx_ehh κ < mx_ebb κ + eWr ∧
      mx_ehh κ - eWr < eH := by
    cases κ <;> norm_num [mx_ehh, mx_ebb, eWr, eH, eh0, cStar, aStar, eP, ehe, eW, eb, ebs, eta]
  obtain ⟨a1, h1⟩ := mx_absorb (16 * (Cf + 1)) (mx_ehh κ) (2 * eWr) e1.1
  obtain ⟨a2, h2⟩ := mx_absorb 9 (mx_ehh κ - eWr) eH e1.2.2.2.2
  obtain ⟨a3, h3⟩ := mx_absorb (128 * (Cf + 1)) (2 * mx_ehh κ) (mx_ehh κ) (by linarith [e1.2.1])
  obtain ⟨a4, h4⟩ := mx_absorb (128 * (Cf + 1)) (2 * mx_ehh κ) (mx_ebb κ) (by linarith [e1.2.2.1])
  obtain ⟨a5, h5⟩ := mx_absorb (128 * (Cf + 1)) (2 * mx_ehh κ - 2 * eWr) (mx_ehh κ) (by linarith [e1.1])
  obtain ⟨a6, h6⟩ := mx_absorb (128 * (Cf + 1)) (2 * mx_ehh κ) (mx_ebb κ + eWr) e1.2.2.2.1
  refine ⟨a1 + a2 + a3 + a4 + a5 + a6, fun N hN => ?_⟩
  have m1 : a1 ≤ N := by omega
  have m2 : a2 ≤ N := by omega
  have m3 : a3 ≤ N := by omega
  have m4 : a4 ≤ N := by omega
  have m5 : a5 ≤ N := by omega
  have m6 : a6 ≤ N := by omega
  exact ⟨h1 N m1, h2 N m2, h3 N m3, h4 N m4, h5 N m5, h6 N m6⟩

lemma mxl_num_all (Cf : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ κ : Cls, mxl_P Cf κ N := by
  obtain ⟨a, ha⟩ := mxl_num_k Cf .primary
  obtain ⟨b, hb⟩ := mxl_num_k Cf .medium
  obtain ⟨c, hc⟩ := mxl_num_k Cf .secondary
  refine ⟨a + b + c, fun N hN κ => ?_⟩
  cases κ
  · exact ha N (by omega)
  · exact hb N (by omega)
  · exact hc N (by omega)

lemma mxl_pad_abs (pad : ℝ) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 0 < pad → 3 * sc eH N < pad := by
  obtain ⟨N₁, h⟩ := mx_absorb (6 / pad) eH 0 (by norm_num [eH, eta])
  refine ⟨N₁, fun N hN hp => ?_⟩
  have h1 := h N hN
  have h0 : sc 0 N = 1 := by unfold sc; simp
  rw [h0, div_mul_eq_mul_div, div_le_one hp] at h1
  have hs := mx_sc_nonneg eH N
  linarith

/-- The line test, with the mx_line count of the sources (`mxd_Forall` shape). -/
def mxd_LineStmt (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) : Prop :=
  mxd_Forall ζ T pad Cf cf m₀ m₁ K CR fun N x _M C _c p => ∀ u ∈ Icc 0 x.t, ∀ q : Phase, ‖q‖ ≤ (N : ℝ) ^ 6 →
    ∀ l : ℕ, let U := 2 ^ l * sc eWr N; U ≤ (N : ℝ) ^ 4 → x.vs * U ≤ 8 * (N : ℝ) ^ (1 / 100000 : ℝ) →
      2000 * mx_width N x.κ U < x.hh →
      ((x.J.filter fun j => U / 4 ≤ ‖q.2 - x.V j u‖ ∧ ‖q.2 - x.V j u‖ ≤ 4 * U ∧
        ‖mx_p (q.1 - x.Xb j u) (q.2 - x.V j u)‖ ≤ 100 * (2 * mx_width N x.κ U) ∧
        -2 * x.hh ≤ mx_sig (q.1 - x.Xb j u) (q.2 - x.V j u) ∧
        mx_sig (q.1 - x.Xb j u) (q.2 - x.V j u) ≤ 60 * (2 * mx_width N x.κ U)).card : ℝ) ≤ C * logScale N ^ p

/-- **The count of the sources along a line** (`mx_line`): for `U = 2^l sc(eWr) ≤ N^4`, the sources in the line tube
are at most `9 CR logScale N`. -/
theorem mxd_line (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) (hζ : Cutoff ζ) (hK : RegK T pad Cf cf K)
    (hCR : 1 ≤ CR) : mxd_LineStmt ζ T pad Cf cf m₀ m₁ K CR := by
  obtain ⟨Nc, hc0⟩ := mx_c0 T pad Cf cf m₀ m₁ K CR
  obtain ⟨Nn, hnn⟩ := mxl_num_all Cf
  obtain ⟨Np, hpa⟩ := mxl_pad_abs pad
  unfold mxd_LineStmt mxd_Forall
  intro CE C₀ _ _ M _
  refine ⟨9 * CR, 1, by linarith, one_pos, 1, max (max Nc Nn) (max Np 2), ?_⟩
  intro f N hN hN2 x hx
  have hNc : Nc ≤ N := (le_max_left Nc Nn).trans ((le_max_left _ _).trans hN)
  have hNn : Nn ≤ N := (le_max_right Nc Nn).trans ((le_max_left _ _).trans hN)
  have hNp' : Np ≤ N := (le_max_left Np 2).trans ((le_max_right _ _).trans hN)
  have hpad0 : 0 < pad := hx.ready.data.pad_pos
  have hpad : 3 * sc eH N < pad := hpa N hNp' hpad0
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hnn N hNn x.κ
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : 1 ≤ N := by omega
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hCf : 0 ≤ Cf := mxl_Cf_nonneg x.D hx.ready.physical hx.ready.data hpad
  intro u hu q hq l U hUN _ _
  have hUdef : U = 2 ^ l * sc eWr N := rfl
  have hUpos : 0 < U := by rw [hUdef]; exact mul_pos (by positivity) (mx_sc_pos _ N hNp)
  have hUWr : sc eWr N ≤ U := by
    rw [hUdef]; exact le_mul_of_one_le_left (mx_sc_nonneg _ N) (one_le_pow₀ (by norm_num))
  have hU5 : U ≤ (N : ℝ) ^ 5 := le_trans hUN (pow_le_pow_right₀ hN1r (by norm_num))
  have hu_tf : u ≤ x.D.tf := hu.2.trans hx.pref.1.2.2.1
  have hu2 : u ≤ 2 * sc eH N := hu_tf.trans hx.ready.physical.range.2
  have hu3 : u ∈ Icc 0 (3 * sc eH N) := ⟨hu.1, by linarith [mx_sc_nonneg eH N]⟩
  obtain ⟨z, hzq, hzN⟩ := hc0 f N hNc x.D hx.ready u ⟨hu.1, hu_tf⟩ q hq
  have hhpos : 0 < mx_hh N x.κ := by rw [mx_hh_eq]; exact mx_sc_pos _ N hNp
  have hh0 : 0 ≤ mx_hh N x.κ := hhpos.le
  have hwd0 : 0 ≤ mx_width N x.κ U := mx_width_nonneg hNp x.κ U hUpos
  have hℓpos : 0 < mx_hh N x.κ / U := div_pos hhpos hUpos
  have hℓ : mx_hh N x.κ / U ≤ sc (mx_ehh x.κ - eWr) N := mxl_l_le N x.κ U hUWr hNp
  have hn3 : 9 * (mx_hh N x.κ / U) ≤ sc eH N := (mul_le_mul_of_nonneg_left hℓ (by norm_num)).trans k2
  have hn1 : 16 * Cf * mx_hh N x.κ ≤ U ^ 2 := by
    have hsq : sc (2 * eWr) N = sc eWr N ^ 2 := by
      rw [sq, mx_sc_add _ _ N hNp]; congr 1; ring
    have hW2 : sc eWr N ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (mx_sc_nonneg _ N) hUWr 2
    rw [mx_hh_eq]
    nlinarith [k1, hsq, hW2, mx_sc_nonneg (mx_ehh x.κ) N, hCf]
  have hn2 : 128 * Cf * (mx_hh N x.κ / U) ^ 2 ≤ mx_width N x.κ U :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      (mxl_werr N hN1 x.κ (128 * (Cf + 1)) (by linarith) U hUWr hUpos k3 k4 k5 k6)
  have hXb : ∀ j, x.Xb j u = (x.D.bar u j).1 := fun j => by simp only [mx_Par.Xb, max_eq_left hu.1]
  have hVb : ∀ j, x.V j u = (x.D.bar u j).2 := fun j => by simp only [mx_Par.V, max_eq_left hu.1]
  set F : ℕ → Finset (Fin N) := fun k => mxl_set x.D x.κ
    (Icc (u + (k : ℝ) * (mx_hh N x.κ / U)) (u + ((k : ℝ) + 1) * (mx_hh N x.κ / U))) (10000 * mx_width N x.κ U) U z
    with hF
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card (t := (Finset.range 9).biUnion F) ?_)) ?_
  · intro j hj
    obtain ⟨hjJ, hA1, hA2, hA3, hA4, hA5⟩ := Finset.mem_filter.1 hj
    have hjk : x.D.kind j = x.κ ∧ j ∉ x.D.O := (Finset.mem_filter.1 hjJ).2
    rw [hVb j] at hA1 hA2
    rw [hXb j, hVb j] at hA3 hA4 hA5
    have hA3' : ‖mx_p (q.1 - (x.D.bar u j).1) (q.2 - (x.D.bar u j).2)‖ ≤ 200 * mx_width N x.κ U := by
      linarith [hA3]
    have hA4' : -2 * mx_hh N x.κ ≤ mx_sig (q.1 - (x.D.bar u j).1) (q.2 - (x.D.bar u j).2) := hA4
    have hA5' : mx_sig (q.1 - (x.D.bar u j).1) (q.2 - (x.D.bar u j).2) ≤ 120 * mx_width N x.κ U := by
      linarith [hA5]
    obtain ⟨s, hs, h1, h2⟩ := mxl_close x.D hx.ready.physical hx.ready.data hpad hu3 hu2 hzq j hUpos hh0 hwd0 hCf
      hA1 hA2 hA3' hA4' hA5' hn1 hn2 hn3
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (s - u) / (mx_hh N x.κ / U) := ⟨_, rfl⟩
    have hsu0 : 0 ≤ s - u := by linarith [hs.1]
    have hr0 : 0 ≤ r := by rw [hr]; exact div_nonneg hsu0 hℓpos.le
    have hrℓ : r * (mx_hh N x.κ / U) = s - u := by rw [hr]; exact div_mul_cancel₀ _ hℓpos.ne'
    have hr8 : r ≤ 8 := by rw [hr, div_le_iff₀ hℓpos]; linarith [hs.2]
    obtain ⟨k, hk'⟩ : ∃ k : ℕ, k = ⌊r⌋₊ := ⟨_, rfl⟩
    have hk1 : (k : ℝ) ≤ r := by rw [hk']; exact Nat.floor_le hr0
    have hk2 : r < (k : ℝ) + 1 := by rw [hk']; exact Nat.lt_floor_add_one r
    have hk9 : k < 9 := by
      rw [hk']; exact (Nat.floor_lt hr0).2 (by push_cast; linarith)
    refine Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk9, ?_⟩
    have hlo : u + (k : ℝ) * (mx_hh N x.κ / U) ≤ s := by
      have := mul_le_mul_of_nonneg_right hk1 hℓpos.le
      linarith [hrℓ]
    have hhi : s ≤ u + ((k : ℝ) + 1) * (mx_hh N x.κ / U) := by
      have := mul_lt_mul_of_pos_right hk2 hℓpos
      linarith [hrℓ]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hjk.1, hjk.2, s, ⟨hlo, hhi⟩,
      h1.trans (by linarith), h2.trans (by linarith)⟩
  · have hsum : ∑ k ∈ Finset.range 9, ((F k).card : ℝ) ≤ ∑ k ∈ Finset.range 9, CR * logScale N := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hk9 : k < 9 := Finset.mem_range.1 hk
      have hk8 : (k : ℝ) ≤ 8 := by exact_mod_cast (by omega : k ≤ 8)
      have hkl := mul_le_mul_of_nonneg_right hk8 hℓpos.le
      have hk9' : ((k : ℝ) + 1) * (mx_hh N x.κ / U) ≤ 9 * (mx_hh N x.κ / U) :=
        mul_le_mul_of_nonneg_right (by linarith) hℓpos.le
      have hk0 : 0 ≤ (k : ℝ) * (mx_hh N x.κ / U) := mul_nonneg (Nat.cast_nonneg k) hℓpos.le
      exact mxl_win x.D hx.ready x.κ l _ _ hN1 hU5
        ⟨by linarith [hu.1], by linarith [hu2, hn3, hkl]⟩
        ⟨by linarith, by linarith [hu2, hn3, hk9']⟩
        (le_of_eq (by rw [← hUdef]; ring)) z hzN
    have hconst : ∑ k ∈ Finset.range 9, CR * logScale N = 9 * CR * logScale N ^ 1 := by
      simp [Finset.sum_const, Finset.card_range]; ring
    have hbc : (((Finset.range 9).biUnion F).card : ℝ) ≤ ∑ k ∈ Finset.range 9, ((F k).card : ℝ) := by
      rw [← Nat.cast_sum]; exact Nat.cast_le.2 Finset.card_biUnion_le
    exact hbc.trans (hsum.trans hconst.le)

end ChaosF.Proofs

module

public import VPFPChaos.Tracking.H4.H4CompSource

/-!
# H4 closing: pointwise majorants of the comparison integrand (item 3)

Real-variable bounds for the integrand `q Y_k^{q-1} S_k` of `trkH4_compIntegrand`, where the
`Y_j` are bounded by `K`, and `U, g_1, g_2` are bounded by `W ≥ 1`.

Main declarations: `trkH4f_ratio_bdd`, `trkH4f_P_mul_bdd`, `trkH4f_term`, `trkH4f_pt_k0`,
`trkH4f_pt_else`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

/-- `|y^(q-1) (z²/y)| ≤ K^q` for `q ≥ 2` and `|y|,|z| ≤ K`. -/
lemma trkH4f_ratio_bdd {y z K : ℝ} {q : ℕ} (hq : 2 ≤ q) (hy : |y| ≤ K) (hz : |z| ≤ K) :
    |y ^ (q - 1) * (z ^ 2 / y)| ≤ K ^ q := by
  have hK : 0 ≤ K := le_trans (abs_nonneg y) hy
  by_cases h0 : y = 0
  · rw [h0, div_zero, mul_zero, abs_zero]
    exact pow_nonneg hK q
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
    have e : y ^ (p + 2 - 1) * (z ^ 2 / y) = y ^ p * z ^ 2 := by
      rw [show p + 2 - 1 = p + 1 by omega, pow_succ]
      field_simp
    rw [e, abs_mul, abs_pow, abs_pow]
    calc |y| ^ p * |z| ^ 2 ≤ K ^ p * K ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy p)
            (pow_le_pow_left₀ (abs_nonneg _) hz 2) (by positivity) (by positivity)
      _ = K ^ (p + 2) := by ring

/-- `|y^(q-1) z| ≤ K^q` for `1 ≤ q` and `|y|,|z| ≤ K`. -/
lemma trkH4f_P_mul_bdd {y z K : ℝ} {q : ℕ} (hq : 1 ≤ q) (hy : |y| ≤ K) (hz : |z| ≤ K) :
    |y ^ (q - 1) * z| ≤ K ^ q := by
  have hK : 0 ≤ K := le_trans (abs_nonneg y) hy
  have hKq : K ^ q = K ^ (q - 1) * K := by
    rw [← pow_succ, Nat.sub_add_cancel hq]
  rw [abs_mul, abs_pow, hKq]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy _) hz (abs_nonneg _)
    (pow_nonneg hK _)

/-- A product `p c X Z` with `|X| ≤ W`, `|Z| ≤ Kq` and `1 ≤ W` is bounded by `|p||c| Kq W`. -/
lemma trkH4f_term {p c X Z Kq W : ℝ} (hX : |X| ≤ W) (hZ : |Z| ≤ Kq) (hW : 1 ≤ W) :
    |p * c * X * Z| ≤ |p| * |c| * Kq * W := by
  have hW0 : 0 ≤ W := by linarith
  have hKq : 0 ≤ Kq := le_trans (abs_nonneg Z) hZ
  have h0 : 0 ≤ |p| * |c| := by positivity
  rw [abs_mul, abs_mul, abs_mul]
  calc |p| * |c| * |X| * |Z| ≤ |p| * |c| * W * Kq :=
        mul_le_mul (mul_le_mul_of_nonneg_left hX h0) hZ (abs_nonneg _) (mul_nonneg h0 hW0)
    _ = |p| * |c| * Kq * W := by ring

/-- The `k = 0` branch of the comparison integrand is bounded by `M W`. -/
lemma trkH4f_pt_k0 {q : ℕ} (hq : 2 ≤ q) {C N ν α a K W x w y0 y1 y2 : ℝ}
    (hy0 : |y0| ≤ K) (hy1 : |y1| ≤ K) (hy2 : |y2| ≤ K) (hx : |x| ≤ W) (hw : |w| ≤ W)
    (hW : 1 ≤ W) :
    |(q : ℝ) * y0 ^ (q - 1) * (C * N * |α| * a * x * y2 + C * N * ν * α ^ 2 * w * y1)| ≤
      |(q : ℝ)| * K ^ q * (|C * N * |α| * a| + |C * N * ν * α ^ 2|) * W := by
  have hid : (q : ℝ) * y0 ^ (q - 1) * (C * N * |α| * a * x * y2 + C * N * ν * α ^ 2 * w * y1) =
      (q : ℝ) * (C * N * |α| * a) * x * (y0 ^ (q - 1) * y2) +
        (q : ℝ) * (C * N * ν * α ^ 2) * w * (y0 ^ (q - 1) * y1) := by ring
  rw [hid]
  have hA := trkH4f_term (p := (q : ℝ)) (c := C * N * |α| * a) (X := x)
    (Z := y0 ^ (q - 1) * y2) (Kq := K ^ q) (W := W) hx (trkH4f_P_mul_bdd (by omega) hy0 hy2) hW
  have hB := trkH4f_term (p := (q : ℝ)) (c := C * N * ν * α ^ 2) (X := w)
    (Z := y0 ^ (q - 1) * y1) (Kq := K ^ q) (W := W) hw (trkH4f_P_mul_bdd (by omega) hy0 hy1) hW
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add hA hB
    _ = |(q : ℝ)| * K ^ q * (|C * N * |α| * a| + |C * N * ν * α ^ 2|) * W := by ring

/-- The `k ≥ 1` branch of the comparison integrand is bounded by `M W`. -/
lemma trkH4f_pt_else {q : ℕ} (hq : 2 ≤ q) {C N ν α a B kk K W u x w y0 y1 y2 : ℝ}
    (hy0 : |y0| ≤ K) (hy1 : |y1| ≤ K) (hy2 : |y2| ≤ K) (hu : |u| ≤ W) (hx : |x| ≤ W)
    (hw : |w| ≤ W) (hW : 1 ≤ W) :
    |(q : ℝ) * y0 ^ (q - 1) * (C * kk * (1 + (q : ℝ) * B ^ 2 / ν + |α| * B * u) * y0 +
        C * kk * ((q : ℝ) * a ^ 2 / ν) * (y1 ^ 2 / y0) + C * kk * |α| * a * u * y1 +
        C * N * |α| * a * x * y2 + C * N * ν * α ^ 2 * w * y1)| ≤
      |(q : ℝ)| * K ^ q * (|C * kk * (1 + (q : ℝ) * B ^ 2 / ν)| + |C * kk * |α| * B| +
        |C * kk * ((q : ℝ) * a ^ 2 / ν)| + |C * kk * |α| * a| + |C * N * |α| * a| +
        |C * N * ν * α ^ 2|) * W := by
  have hid : (q : ℝ) * y0 ^ (q - 1) * (C * kk * (1 + (q : ℝ) * B ^ 2 / ν + |α| * B * u) * y0 +
        C * kk * ((q : ℝ) * a ^ 2 / ν) * (y1 ^ 2 / y0) + C * kk * |α| * a * u * y1 +
        C * N * |α| * a * x * y2 + C * N * ν * α ^ 2 * w * y1) =
      (q : ℝ) * (C * kk * (1 + (q : ℝ) * B ^ 2 / ν)) * 1 * (y0 ^ (q - 1) * y0) +
      (q : ℝ) * (C * kk * |α| * B) * u * (y0 ^ (q - 1) * y0) +
      (q : ℝ) * (C * kk * ((q : ℝ) * a ^ 2 / ν)) * 1 * (y0 ^ (q - 1) * (y1 ^ 2 / y0)) +
      (q : ℝ) * (C * kk * |α| * a) * u * (y0 ^ (q - 1) * y1) +
      (q : ℝ) * (C * N * |α| * a) * x * (y0 ^ (q - 1) * y2) +
      (q : ℝ) * (C * N * ν * α ^ 2) * w * (y0 ^ (q - 1) * y1) := by ring
  rw [hid]
  have h1W : |(1 : ℝ)| ≤ W := by rw [abs_one]; exact hW
  have hq1 : 1 ≤ q := by omega
  have hP0 := trkH4f_P_mul_bdd hq1 hy0 hy0
  have hP1 := trkH4f_P_mul_bdd hq1 hy0 hy1
  have hP2 := trkH4f_P_mul_bdd hq1 hy0 hy2
  have hR := trkH4f_ratio_bdd hq hy0 hy1
  have t1 := trkH4f_term (p := (q : ℝ)) (c := C * kk * (1 + (q : ℝ) * B ^ 2 / ν)) (X := 1)
    (Z := y0 ^ (q - 1) * y0) (Kq := K ^ q) (W := W) h1W hP0 hW
  have t2 := trkH4f_term (p := (q : ℝ)) (c := C * kk * |α| * B) (X := u)
    (Z := y0 ^ (q - 1) * y0) (Kq := K ^ q) (W := W) hu hP0 hW
  have t3 := trkH4f_term (p := (q : ℝ)) (c := C * kk * ((q : ℝ) * a ^ 2 / ν)) (X := 1)
    (Z := y0 ^ (q - 1) * (y1 ^ 2 / y0)) (Kq := K ^ q) (W := W) h1W hR hW
  have t4 := trkH4f_term (p := (q : ℝ)) (c := C * kk * |α| * a) (X := u)
    (Z := y0 ^ (q - 1) * y1) (Kq := K ^ q) (W := W) hu hP1 hW
  have t5 := trkH4f_term (p := (q : ℝ)) (c := C * N * |α| * a) (X := x)
    (Z := y0 ^ (q - 1) * y2) (Kq := K ^ q) (W := W) hx hP2 hW
  have t6 := trkH4f_term (p := (q : ℝ)) (c := C * N * ν * α ^ 2) (X := w)
    (Z := y0 ^ (q - 1) * y1) (Kq := K ^ q) (W := W) hw hP1 hW
  have hsum : |(q : ℝ) * (C * kk * (1 + (q : ℝ) * B ^ 2 / ν)) * 1 * (y0 ^ (q - 1) * y0) +
      (q : ℝ) * (C * kk * |α| * B) * u * (y0 ^ (q - 1) * y0) +
      (q : ℝ) * (C * kk * ((q : ℝ) * a ^ 2 / ν)) * 1 * (y0 ^ (q - 1) * (y1 ^ 2 / y0)) +
      (q : ℝ) * (C * kk * |α| * a) * u * (y0 ^ (q - 1) * y1) +
      (q : ℝ) * (C * N * |α| * a) * x * (y0 ^ (q - 1) * y2) +
      (q : ℝ) * (C * N * ν * α ^ 2) * w * (y0 ^ (q - 1) * y1)| ≤
      |(q : ℝ) * (C * kk * (1 + (q : ℝ) * B ^ 2 / ν)) * 1 * (y0 ^ (q - 1) * y0)| +
      |(q : ℝ) * (C * kk * |α| * B) * u * (y0 ^ (q - 1) * y0)| +
      |(q : ℝ) * (C * kk * ((q : ℝ) * a ^ 2 / ν)) * 1 * (y0 ^ (q - 1) * (y1 ^ 2 / y0))| +
      |(q : ℝ) * (C * kk * |α| * a) * u * (y0 ^ (q - 1) * y1)| +
      |(q : ℝ) * (C * N * |α| * a) * x * (y0 ^ (q - 1) * y2)| +
      |(q : ℝ) * (C * N * ν * α ^ 2) * w * (y0 ^ (q - 1) * y1)| := by
    refine (abs_add_le _ _).trans ?_
    gcongr
    refine (abs_add_le _ _).trans ?_
    gcongr
    refine (abs_add_le _ _).trans ?_
    gcongr
    refine (abs_add_le _ _).trans ?_
    gcongr
    refine (abs_add_le _ _).trans ?_
    gcongr
  refine hsum.trans ?_
  have e : |(q : ℝ)| * K ^ q * (|C * kk * (1 + (q : ℝ) * B ^ 2 / ν)| + |C * kk * |α| * B| +
        |C * kk * ((q : ℝ) * a ^ 2 / ν)| + |C * kk * |α| * a| + |C * N * |α| * a| +
        |C * N * ν * α ^ 2|) * W =
      |(q : ℝ)| * |C * kk * (1 + (q : ℝ) * B ^ 2 / ν)| * K ^ q * W +
      |(q : ℝ)| * |C * kk * |α| * B| * K ^ q * W +
      |(q : ℝ)| * |C * kk * ((q : ℝ) * a ^ 2 / ν)| * K ^ q * W +
      |(q : ℝ)| * |C * kk * |α| * a| * K ^ q * W +
      |(q : ℝ)| * |C * N * |α| * a| * K ^ q * W +
      |(q : ℝ)| * |C * N * ν * α ^ 2| * K ^ q * W := by ring
  rw [e]
  linarith [t1, t2, t3, t4, t5, t6]

end VPFPChaos.Tracking.H4.Close

module

public import ChaosF.Section3.Proofs.LnP
public import ChaosF.Section3.Proofs.LnA2
public import ChaosF.Section3.Proofs.LnT

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse Real MeasureTheory Set Filter Topology

variable {ι : Type*} [DecidableEq ι]

noncomputable def la_cw (H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) : ℝ := la_chi 1 H V a c t z
noncomputable def la_ew (H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) : ℝ := la_chi (1 / 2) H V a c t z

noncomputable def la_Bj (H V a : ℝ) (c : Phase) (t ε : ℝ) (zi zj : Phase) : Pos :=
  la_cw H V a c t zi • la_T ε (zi.1 - zj.1)
    + inner ℝ (la_T ε (zi.1 - zj.1)) (zi.2 - zj.2) • la_grad 1 H V a c t zi

lemma la_F_neg (ζ : ℝ → ℝ) (q ε : ℝ) (v : Pos) : la_F ζ q ε (-v) = la_F ζ q ε v := by
  unfold la_F
  congr 1
  unfold coreForce
  by_cases hv : v = 0
  · simp [hv]
  · rw [if_neg hv, if_neg (neg_ne_zero.mpr hv), norm_neg, smul_neg, smul_neg, norm_neg]

lemma la_p_symm (ζ : ℝ → ℝ) (q ε : ℝ) (P S R : Pos) :
    la_p ζ q ε P S R = la_p ζ q ε S P R := by
  unfold la_p
  have h1 : S - P = -(P - S) := by abel
  have h2 : la_T ε (S - R) - la_T ε (P - R) = -(la_T ε (P - R) - la_T ε (S - R)) := by abel
  rw [h1, h2, la_F_neg, inner_neg_neg, norm_neg]

lemma la_cw_nonneg (H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) : 0 ≤ la_cw H V a c t z :=
  la_chi_nonneg 1 H V a c t z

lemma la_ew_nonneg (H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) : 0 ≤ la_ew H V a c t z :=
  la_chi_nonneg (1 / 2) H V a c t z

lemma la_cw_le_ew (H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) :
    la_cw H V a c t z ≤ la_ew H V a c t z :=
  la_chi_le_eta H V a c t z

lemma la_ew_le_one (H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) : la_ew H V a c t z ≤ 1 := by
  unfold la_ew la_chi
  apply Real.exp_le_one_iff.mpr
  have := la_Sig_ge_one H V a c t z
  nlinarith

lemma la_cw_sig_le (H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) :
    la_Sig H V a c t z * la_cw H V a c t z ≤ la_ew H V a c t z :=
  la_sig_chi_le H V a c t z

lemma la_cw_ratio {H V a : ℝ} {c : Phase} {t : ℝ} {zi zl : Phase} (hH : 0 < H) (hV : 0 < V)
    (hκ : |t - a| ≤ 3 * H) (hu : relSize H zi zl ≤ V) :
    la_cw H V a c t zl ≤ Real.exp 4 * la_cw H V a c t zi := by
  have h := la_sig_diff_le H V a c t zi zl hH hV hκ
  have hr : relSize H zi zl / V ≤ 1 := (div_le_one hV).mpr hu
  have h4 : |la_Sig H V a c t zi - la_Sig H V a c t zl| ≤ 4 := by linarith
  have hab := abs_le.mp h4
  unfold la_cw la_chi
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith [hab.1, hab.2]

lemma la_Bj_norm {H V a : ℝ} {c : Phase} {t ε Λ : ℝ} (hH : 0 < H) (hV : 0 < V)
    (hκ : |t - a| ≤ 3 * H) (zi zj : Phase) (hT : ‖la_T ε (zi.1 - zj.1)‖ ≤ Λ) :
    ‖la_Bj H V a c t ε zi zj‖
      ≤ Λ * la_cw H V a c t zi * (1 + 4 * (la_Sig H V a c t zi + la_Sig H V a c t zj)) := by
  unfold la_Bj
  have hw : ‖zi.2 - zj.2‖ ≤ V * (la_Sig H V a c t zi + la_Sig H V a c t zj) := by
    have h1 := la_vel_le H V a c t zi hV
    have h2 := la_vel_le H V a c t zj hV
    have e : zi.2 - zj.2 = (zi.2 - c.2) - (zj.2 - c.2) := by abel
    have e2 : V * (la_Sig H V a c t zi + la_Sig H V a c t zj)
        = V * la_Sig H V a c t zi + V * la_Sig H V a c t zj := by ring
    rw [e, e2]
    linarith [norm_sub_le (zi.2 - c.2) (zj.2 - c.2)]
  have hg : ‖la_grad 1 H V a c t zi‖ ≤ 4 * la_cw H V a c t zi / V := by
    have := la_grad_norm_le 1 H V a c t zi (by norm_num) hV hH hκ
    unfold la_cw
    convert this using 1
    ring
  have hc := la_cw_nonneg H V a c t zi
  have hTw : |inner ℝ (la_T ε (zi.1 - zj.1)) (zi.2 - zj.2)|
      ≤ Λ * (V * (la_Sig H V a c t zi + la_Sig H V a c t zj)) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hT hw (norm_nonneg _) (le_trans (norm_nonneg _) hT))
  have h1 : ‖la_cw H V a c t zi • la_T ε (zi.1 - zj.1)‖ ≤ Λ * la_cw H V a c t zi := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    nlinarith
  have h2 : ‖inner ℝ (la_T ε (zi.1 - zj.1)) (zi.2 - zj.2) • la_grad 1 H V a c t zi‖
      ≤ 4 * Λ * la_cw H V a c t zi * (la_Sig H V a c t zi + la_Sig H V a c t zj) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |inner ℝ (la_T ε (zi.1 - zj.1)) (zi.2 - zj.2)| * ‖la_grad 1 H V a c t zi‖
        ≤ (Λ * (V * (la_Sig H V a c t zi + la_Sig H V a c t zj))) * (4 * la_cw H V a c t zi / V) :=
          mul_le_mul hTw hg (norm_nonneg _)
            (mul_nonneg ((norm_nonneg _).trans hT)
              (mul_nonneg hV.le (by linarith [la_Sig_ge_one H V a c t zi, la_Sig_ge_one H V a c t zj])))
      _ = 4 * Λ * la_cw H V a c t zi * (la_Sig H V a c t zi + la_Sig H V a c t zj) := by
          field_simp
  calc ‖la_cw H V a c t zi • la_T ε (zi.1 - zj.1)
        + inner ℝ (la_T ε (zi.1 - zj.1)) (zi.2 - zj.2) • la_grad 1 H V a c t zi‖
      ≤ _ := norm_add_le _ _
    _ ≤ Λ * la_cw H V a c t zi + 4 * Λ * la_cw H V a c t zi
          * (la_Sig H V a c t zi + la_Sig H V a c t zj) := add_le_add h1 h2
    _ = _ := by ring

lemma la_cw_f_bd {H V a : ℝ} {c : Phase} {t ε Λ : ℝ} (hH : 0 < H) (hV : 0 < V)
    (hκ : |t - a| ≤ 3 * H) (hΛ : 0 ≤ Λ) (zi zj : Phase) (hT : ‖la_T ε (zi.1 - zj.1)‖ ≤ Λ) :
    la_cw H V a c t zj * ‖la_Bj H V a c t ε zi zj‖
      ≤ 9 * Λ * la_ew H V a c t zi * la_ew H V a c t zj := by
  have hB := la_Bj_norm (c := c) (ε := ε) hH hV hκ zi zj hT
  have hcj := la_cw_nonneg H V a c t zj
  have hci := la_cw_nonneg H V a c t zi
  have A1 : la_cw H V a c t zi * la_cw H V a c t zj
      ≤ la_ew H V a c t zi * la_ew H V a c t zj :=
    mul_le_mul (la_cw_le_ew H V a c t zi) (la_cw_le_ew H V a c t zj) hcj (la_ew_nonneg H V a c t zi)
  have A2 : la_Sig H V a c t zi * la_cw H V a c t zi * la_cw H V a c t zj
      ≤ la_ew H V a c t zi * la_ew H V a c t zj :=
    mul_le_mul (la_cw_sig_le H V a c t zi) (la_cw_le_ew H V a c t zj) hcj (la_ew_nonneg H V a c t zi)
  have A3 : la_cw H V a c t zi * (la_Sig H V a c t zj * la_cw H V a c t zj)
      ≤ la_ew H V a c t zi * la_ew H V a c t zj :=
    mul_le_mul (la_cw_le_ew H V a c t zi) (la_cw_sig_le H V a c t zj)
      (mul_nonneg (by linarith [la_Sig_ge_one H V a c t zj]) hcj)
      (la_ew_nonneg H V a c t zi)
  have key : la_cw H V a c t zj * (Λ * la_cw H V a c t zi * (1 + 4 * (la_Sig H V a c t zi
      + la_Sig H V a c t zj)))
      = Λ * (la_cw H V a c t zi * la_cw H V a c t zj
        + 4 * (la_Sig H V a c t zi * la_cw H V a c t zi * la_cw H V a c t zj)
        + 4 * (la_cw H V a c t zi * (la_Sig H V a c t zj * la_cw H V a c t zj))) := by ring
  have h3 : la_cw H V a c t zi * la_cw H V a c t zj
        + 4 * (la_Sig H V a c t zi * la_cw H V a c t zi * la_cw H V a c t zj)
        + 4 * (la_cw H V a c t zi * (la_Sig H V a c t zj * la_cw H V a c t zj))
      ≤ 9 * (la_ew H V a c t zi * la_ew H V a c t zj) := by linarith
  calc la_cw H V a c t zj * ‖la_Bj H V a c t ε zi zj‖
      ≤ la_cw H V a c t zj * (Λ * la_cw H V a c t zi * (1 + 4 * (la_Sig H V a c t zi
          + la_Sig H V a c t zj))) := mul_le_mul_of_nonneg_left hB hcj
    _ = Λ * (la_cw H V a c t zi * la_cw H V a c t zj
        + 4 * (la_Sig H V a c t zi * la_cw H V a c t zi * la_cw H V a c t zj)
        + 4 * (la_cw H V a c t zi * (la_Sig H V a c t zj * la_cw H V a c t zj))) := key
    _ ≤ Λ * (9 * (la_ew H V a c t zi * la_ew H V a c t zj)) :=
        mul_le_mul_of_nonneg_left h3 hΛ
    _ = 9 * Λ * la_ew H V a c t zi * la_ew H V a c t zj := by ring

lemma la_w_le_V (H V a : ℝ) (c : Phase) (t : ℝ) (hV : 0 < V) (zi zj : Phase) :
    ‖zi.2 - zj.2‖ ≤ V * (la_Sig H V a c t zi + la_Sig H V a c t zj) := by
  have h1 := la_vel_le H V a c t zi hV
  have h2 := la_vel_le H V a c t zj hV
  have e : zi.2 - zj.2 = (zi.2 - c.2) - (zj.2 - c.2) := by abel
  have e2 : V * (la_Sig H V a c t zi + la_Sig H V a c t zj)
      = V * la_Sig H V a c t zi + V * la_Sig H V a c t zj := by ring
  rw [e, e2]
  linarith [norm_sub_le (zi.2 - c.2) (zj.2 - c.2)]

lemma la_w_le_rel (H V : ℝ) (hH : 0 < H) (zi zj : Phase) :
    ‖zi.2 - zj.2‖ ≤ relSize H zi zj := by
  unfold relSize
  have : 0 ≤ ‖zi.1 - zj.1‖ / H := by positivity
  linarith

lemma la_grad_le {H V a : ℝ} {c : Phase} {t : ℝ} (hH : 0 < H) (hV : 0 < V)
    (hκ : |t - a| ≤ 3 * H) (zi : Phase) :
    ‖la_grad 1 H V a c t zi‖ ≤ 4 * la_cw H V a c t zi / V := by
  have := la_grad_norm_le 1 H V a c t zi (by norm_num) hV hH hκ
  unfold la_cw
  convert this using 1
  ring

lemma la_q1_bd {H V a : ℝ} {c : Phase} {t : ℝ} (hH : 0 < H) (hV : 0 < V) (ε : ℝ) (hε : 0 < ε)
    (zi zj : Phase) :
    la_cw H V a c t zi * la_cw H V a c t zj * (‖zi.2 - zj.2‖ / V)
      ≤ 2 * (min (relSize H zi zj) V / V) * la_ew H V a c t zi * la_ew H V a c t zj := by
  have hci := la_cw_nonneg H V a c t zi
  have hcj := la_cw_nonneg H V a c t zj
  have hei := la_ew_nonneg H V a c t zi
  have hej := la_ew_nonneg H V a c t zj
  have A1 : la_cw H V a c t zi * la_cw H V a c t zj
      ≤ la_ew H V a c t zi * la_ew H V a c t zj :=
    mul_le_mul (la_cw_le_ew H V a c t zi) (la_cw_le_ew H V a c t zj) hcj hei
  have hw1 := la_w_le_rel H V hH zi zj
  rcases le_total (relSize H zi zj) V with hu | hu
  · rw [min_eq_left hu]
    have hm : 0 ≤ relSize H zi zj / V := div_nonneg ((norm_nonneg _).trans (la_w_le_rel H V hH zi zj)) hV.le
    have h1 : ‖zi.2 - zj.2‖ / V ≤ relSize H zi zj / V := div_le_div_of_nonneg_right hw1 hV.le
    calc la_cw H V a c t zi * la_cw H V a c t zj * (‖zi.2 - zj.2‖ / V)
        ≤ la_cw H V a c t zi * la_cw H V a c t zj * (relSize H zi zj / V) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hci hcj)
      _ ≤ la_ew H V a c t zi * la_ew H V a c t zj * (relSize H zi zj / V) :=
          mul_le_mul_of_nonneg_right A1 hm
      _ ≤ 2 * (relSize H zi zj / V) * la_ew H V a c t zi * la_ew H V a c t zj := by
          have := mul_nonneg (mul_nonneg hei hej) hm
          linarith [show 2 * (relSize H zi zj / V) * la_ew H V a c t zi * la_ew H V a c t zj
            = 2 * (la_ew H V a c t zi * la_ew H V a c t zj * (relSize H zi zj / V)) by ring]
  · rw [min_eq_right hu, div_self hV.ne']
    have hw2 := la_w_le_V H V a c t hV zi zj
    have B2 : la_Sig H V a c t zi * la_cw H V a c t zi * la_cw H V a c t zj
        ≤ la_ew H V a c t zi * la_ew H V a c t zj :=
      mul_le_mul (la_cw_sig_le H V a c t zi) (la_cw_le_ew H V a c t zj) hcj hei
    have B3 : la_cw H V a c t zi * (la_Sig H V a c t zj * la_cw H V a c t zj)
        ≤ la_ew H V a c t zi * la_ew H V a c t zj :=
      mul_le_mul (la_cw_le_ew H V a c t zi) (la_cw_sig_le H V a c t zj)
        (mul_nonneg (by linarith [la_Sig_ge_one H V a c t zj]) hcj) hei
    have h1 : ‖zi.2 - zj.2‖ / V ≤ la_Sig H V a c t zi + la_Sig H V a c t zj := by
      rw [div_le_iff₀ hV]; linarith [hw2, mul_comm V (la_Sig H V a c t zi + la_Sig H V a c t zj)]
    calc la_cw H V a c t zi * la_cw H V a c t zj * (‖zi.2 - zj.2‖ / V)
        ≤ la_cw H V a c t zi * la_cw H V a c t zj
            * (la_Sig H V a c t zi + la_Sig H V a c t zj) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hci hcj)
      _ = la_Sig H V a c t zi * la_cw H V a c t zi * la_cw H V a c t zj
            + la_cw H V a c t zi * (la_Sig H V a c t zj * la_cw H V a c t zj) := by ring
      _ ≤ 2 * 1 * la_ew H V a c t zi * la_ew H V a c t zj := by linarith

lemma la_pair_diag {H V a : ℝ} {c : Phase} {t ε Λ : ℝ} (hH : 0 < H) (hV : 0 < V)
    (hκ : |t - a| ≤ 3 * H) (hε : 0 < ε) {zi zj : Phase} (hne : zi.1 ≠ zj.1)
    (hT : ‖la_T ε (zi.1 - zj.1)‖ ≤ Λ) :
    la_cw H V a c t zi * la_cw H V a c t zj
        - 8 * Λ * (min (relSize H zi zj) V / V) * (la_ew H V a c t zi * la_ew H V a c t zj)
      ≤ la_cw H V a c t zj * inner ℝ (la_Bj H V a c t ε zi zj)
          (‖zi.1 - zj.1‖⁻¹ • (zi.1 - zj.1)) := by
  have hx : zi.1 - zj.1 ≠ 0 := sub_ne_zero.mpr hne
  have hr : 0 < ‖zi.1 - zj.1‖ := norm_pos_iff.mpr hx
  have hTn : inner ℝ (la_T ε (zi.1 - zj.1)) (‖zi.1 - zj.1‖⁻¹ • (zi.1 - zj.1))
      = la_g ε ‖zi.1 - zj.1‖ := by
    unfold la_T
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hn1 : ‖‖zi.1 - zj.1‖⁻¹ • (zi.1 - zj.1)‖ = 1 := norm_smul_inv_norm hx
  have hg1 : 1 ≤ la_g ε ‖zi.1 - zj.1‖ := la_g_ge_one hε (norm_nonneg _)
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans hT
  have hci := la_cw_nonneg H V a c t zi
  have hcj := la_cw_nonneg H V a c t zj
  set n := ‖zi.1 - zj.1‖⁻¹ • (zi.1 - zj.1) with hn
  have hB : inner ℝ (la_Bj H V a c t ε zi zj) n
      = la_cw H V a c t zi * la_g ε ‖zi.1 - zj.1‖
        + inner ℝ (la_T ε (zi.1 - zj.1)) (zi.2 - zj.2) * inner ℝ (la_grad 1 H V a c t zi) n := by
    unfold la_Bj
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hTn]
  have hG : |inner ℝ (la_grad 1 H V a c t zi) n| ≤ 4 * la_cw H V a c t zi / V := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hn1, mul_one]
    exact la_grad_le hH hV hκ zi
  have hs : |inner ℝ (la_T ε (zi.1 - zj.1)) (zi.2 - zj.2)| ≤ Λ * ‖zi.2 - zj.2‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  have herr : |la_cw H V a c t zj * (inner ℝ (la_T ε (zi.1 - zj.1)) (zi.2 - zj.2)
      * inner ℝ (la_grad 1 H V a c t zi) n)|
      ≤ 8 * Λ * (min (relSize H zi zj) V / V) * (la_ew H V a c t zi * la_ew H V a c t zj) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hcj]
    have hq := la_q1_bd (c := c) (t := t) (a := a) hH hV ε hε zi zj
    calc la_cw H V a c t zj * (|inner ℝ (la_T ε (zi.1 - zj.1)) (zi.2 - zj.2)|
            * |inner ℝ (la_grad 1 H V a c t zi) n|)
        ≤ la_cw H V a c t zj * ((Λ * ‖zi.2 - zj.2‖) * (4 * la_cw H V a c t zi / V)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hs hG (abs_nonneg _) (mul_nonneg hΛ (norm_nonneg _))) hcj
      _ = 4 * Λ * (la_cw H V a c t zi * la_cw H V a c t zj * (‖zi.2 - zj.2‖ / V)) := by ring
      _ ≤ 4 * Λ * (2 * (min (relSize H zi zj) V / V) * la_ew H V a c t zi * la_ew H V a c t zj) :=
          mul_le_mul_of_nonneg_left hq (by linarith)
      _ = 8 * Λ * (min (relSize H zi zj) V / V) * (la_ew H V a c t zi * la_ew H V a c t zj) := by ring
  have hgcw : la_cw H V a c t zi * la_cw H V a c t zj
      ≤ la_cw H V a c t zj * (la_cw H V a c t zi * la_g ε ‖zi.1 - zj.1‖) := by
    have : la_cw H V a c t zi ≤ la_cw H V a c t zi * la_g ε ‖zi.1 - zj.1‖ :=
      le_mul_of_one_le_right hci hg1
    linarith [mul_le_mul_of_nonneg_left this hcj]
  rw [hB, mul_add]
  have := neg_abs_le (la_cw H V a c t zj * (inner ℝ (la_T ε (zi.1 - zj.1)) (zi.2 - zj.2)
      * inner ℝ (la_grad 1 H V a c t zi) n))
  linarith

lemma la_mix_w {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε Λ V : ℝ} (hq : 0 ≤ q) (hε : 0 < ε)
    (hΛ : 1 ≤ Λ) (hV : 0 < V) {xi xl xj : Pos} (hil : xi ≠ xl) (hlj : xl ≠ xj) (hij : xi ≠ xj)
    (g1 : la_g ε ‖xi - xl‖ ≤ Λ) (g2 : la_g ε ‖xi - xj‖ ≤ Λ) (g3 : la_g ε ‖xl - xj‖ ≤ Λ)
    {wi wl cj cl : ℝ} (hwi : 0 ≤ wi) (hwl : 0 ≤ wl) (hcj : 0 ≤ cj) (hcl : 0 ≤ cl) :
    cj * cl * (la_F ζ q ε (xi - xl) * ‖la_T ε (xi - xj) - la_T ε (xl - xj)‖ * (wi + wl)) * (2 / V)
      ≤ 4 / 1000 * (cj * cl)
          * (la_p ζ q ε xi xl xj + la_p ζ q ε xl xj xi + la_p ζ q ε xi xj xl)
        + 2 * (2304000 * Λ ^ 2 * (q / ε) / V ^ 2) * (cj * cl)
          * (wi ^ 2 / (ε + ‖xi - xj‖) + wl ^ 2 / (ε + ‖xl - xj‖)) := by
  have h1 := la_tri hζ hq hε hΛ (by norm_num : (0:ℝ) < 1 / 1000) (by norm_num) hwi hV
    hil hlj hij g1 g2 g3
  have h2 := la_tri hζ hq hε hΛ (by norm_num : (0:ℝ) < 1 / 1000) (by norm_num) hwl hV
    hil.symm hij hlj (by rw [norm_sub_rev]; exact g1) g3 g2
  rw [show xl - xi = -(xi - xl) by abel, la_F_neg, norm_sub_rev (la_T ε (xl - xj)),
    la_p_symm ζ q ε xl xi xj] at h2
  have hk : 0 ≤ 2 * (cj * cl) := by positivity
  have k1 := mul_le_mul_of_nonneg_left h1 hk
  have k2 := mul_le_mul_of_nonneg_left h2 hk
  have key : cj * cl * (la_F ζ q ε (xi - xl) * ‖la_T ε (xi - xj) - la_T ε (xl - xj)‖ * (wi + wl))
      * (2 / V)
      = 2 * (cj * cl) * (la_F ζ q ε (xi - xl) * ‖la_T ε (xi - xj) - la_T ε (xl - xj)‖ * wi / V)
        + 2 * (cj * cl) * (la_F ζ q ε (xi - xl) * ‖la_T ε (xi - xj) - la_T ε (xl - xj)‖ * wl / V) := by
    ring
  have e1 : 2 * (cj * cl) * (2304 * Λ ^ 2 / (1 / 1000) * (q / ε) / V ^ 2 * wi ^ 2
      / (ε + ‖xi - xj‖))
      = 2 * (2304000 * Λ ^ 2 * (q / ε) / V ^ 2) * (cj * cl) * (wi ^ 2 / (ε + ‖xi - xj‖)) := by
    ring
  have e2 : 2 * (cj * cl) * (2304 * Λ ^ 2 / (1 / 1000) * (q / ε) / V ^ 2 * wl ^ 2
      / (ε + ‖xl - xj‖))
      = 2 * (2304000 * Λ ^ 2 * (q / ε) / V ^ 2) * (cj * cl) * (wl ^ 2 / (ε + ‖xl - xj‖)) := by
    ring
  have e3 : 2 * (cj * cl) * (1 / 1000 * (la_p ζ q ε xi xl xj + la_p ζ q ε xl xj xi
      + la_p ζ q ε xi xj xl)) + 2 * (cj * cl) * (1 / 1000 * (la_p ζ q ε xi xl xj
      + la_p ζ q ε xi xj xl + la_p ζ q ε xl xj xi))
      = 4 / 1000 * (cj * cl) * (la_p ζ q ε xi xl xj + la_p ζ q ε xl xj xi
      + la_p ζ q ε xi xj xl) := by ring
  rw [key]
  linarith [k1, k2, e1, e2, e3]

end ChaosF.Proofs

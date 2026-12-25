module

public import ChaosF.Section3.Proofs.LnB

/-! # Part F, Section 3: differences of the exponential weights (B3, prefix `la_`, file LnB2) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse Real MeasureTheory Set Filter Topology

/-! ### Differences of the weights (B3) -/

/-- Real form of the Lipschitz bound for `√(1 + p² + q²)`. -/
lemma la_real_sqrt_diff (p p' q q' : ℝ) (hp : 0 ≤ p) (hp' : 0 ≤ p') (hq : 0 ≤ q) (hq' : 0 ≤ q') :
    |√(1 + p ^ 2 + q ^ 2) - √(1 + p' ^ 2 + q' ^ 2)| ≤ |p - p'| + |q - q'| := by
  set s := √(1 + p ^ 2 + q ^ 2) with hs
  set s' := √(1 + p' ^ 2 + q' ^ 2) with hs'
  have hs2 : s ^ 2 = 1 + p ^ 2 + q ^ 2 := Real.sq_sqrt (by positivity)
  have hs2' : s' ^ 2 = 1 + p' ^ 2 + q' ^ 2 := Real.sq_sqrt (by positivity)
  have hps : p ≤ s := le_trans (le_abs_self p) (Real.abs_le_sqrt (by nlinarith [sq_nonneg q]))
  have hqs : q ≤ s := le_trans (le_abs_self q) (Real.abs_le_sqrt (by nlinarith [sq_nonneg p]))
  have hps' : p' ≤ s' := le_trans (le_abs_self p') (Real.abs_le_sqrt (by nlinarith [sq_nonneg q']))
  have hqs' : q' ≤ s' := le_trans (le_abs_self q') (Real.abs_le_sqrt (by nlinarith [sq_nonneg p']))
  have hpos : 0 < s + s' := by
    have : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have : 0 ≤ s' := Real.sqrt_nonneg _
    linarith
  have e : (s - s') * (s + s') = (p - p') * (p + p') + (q - q') * (q + q') := by
    nlinarith [hs2, hs2']
  have key : |s - s'| * (s + s') ≤ (|p - p'| + |q - q'|) * (s + s') := by
    have habs : |s - s'| * (s + s') = |(s - s') * (s + s')| := by
      rw [abs_mul, abs_of_pos hpos]
    rw [habs, e]
    calc |(p - p') * (p + p') + (q - q') * (q + q')|
        ≤ |(p - p') * (p + p')| + |(q - q') * (q + q')| := abs_add_le _ _
      _ = |p - p'| * (p + p') + |q - q'| * (q + q') := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ p + p'),
            abs_of_nonneg (by linarith : 0 ≤ q + q')]
      _ ≤ |p - p'| * (s + s') + |q - q'| * (s + s') := by
          gcongr
      _ = (|p - p'| + |q - q'|) * (s + s') := by ring
  exact le_of_mul_le_mul_right key hpos

lemma la_Sig_diff (H V a : ℝ) (c : Phase) (t : ℝ) (z z' : Phase) :
    |la_Sig H V a c t z - la_Sig H V a c t z'|
      ≤ ‖la_P H V a c t z - la_P H V a c t z'‖ + ‖la_Q V c z - la_Q V c z'‖ := by
  unfold la_Sig
  have h := la_real_sqrt_diff ‖la_P H V a c t z‖ ‖la_P H V a c t z'‖ ‖la_Q V c z‖ ‖la_Q V c z'‖
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  have h1 := abs_norm_sub_norm_le (la_P H V a c t z) (la_P H V a c t z')
  have h2 := abs_norm_sub_norm_le (la_Q V c z) (la_Q V c z')
  linarith

lemma la_chi_diff_sig (ϑ H V a : ℝ) (c : Phase) (t : ℝ) (z z' : Phase) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) :
    |la_chi ϑ H V a c t z - la_chi ϑ H V a c t z'|
      ≤ |la_Sig H V a c t z - la_Sig H V a c t z'| *
        (la_chi ϑ H V a c t z + la_chi ϑ H V a c t z') := by
  unfold la_chi
  set S := la_Sig H V a c t z
  set S' := la_Sig H V a c t z'
  have h1 := la_exp_sub_le (-ϑ * S) (-ϑ * S')
  have h2 : |-ϑ * S' - -ϑ * S| ≤ |S - S'| := by
    rw [show -ϑ * S' - -ϑ * S = -(ϑ * (S' - S)) by ring, abs_neg, abs_mul, abs_of_nonneg hϑ0,
      abs_sub_comm]
    exact mul_le_of_le_one_left (abs_nonneg _) hϑ1
  rw [abs_sub_comm]
  calc |exp (-ϑ * S') - exp (-ϑ * S)| ≤ |-ϑ * S' - -ϑ * S| * (exp (-ϑ * S) + exp (-ϑ * S')) := h1
    _ ≤ |S - S'| * (exp (-ϑ * S) + exp (-ϑ * S')) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring_nf

lemma la_mark1_diff (H a t : ℝ) (z z' : Phase) (hH : 0 < H) (hκ : |t - a| ≤ 3 * H) :
    ‖(mark H a t z).1 - (mark H a t z').1‖ ≤ 3 * relSize H z z' := by
  have e : (mark H a t z).1 - (mark H a t z').1
      = H⁻¹ • ((z.1 - z'.1) - (t - a) • (z.2 - z'.2)) := by
    simp only [mark]
    module
  rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hH.le)]
  unfold relSize
  have hk : H⁻¹ * |t - a| ≤ 3 := by
    rw [inv_mul_le_iff₀ hH]; linarith
  have h1 := norm_sub_le (z.1 - z'.1) ((t - a) • (z.2 - z'.2))
  rw [norm_smul, Real.norm_eq_abs] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hH.le)
  have h3 := mul_le_mul_of_nonneg_right hk (norm_nonneg (z.2 - z'.2))
  have h4 : H⁻¹ * ‖z.1 - z'.1‖ = ‖z.1 - z'.1‖ / H := by ring
  have h5 : 0 ≤ ‖z.1 - z'.1‖ / H := by positivity
  nlinarith

lemma la_P_diff (H V a : ℝ) (c : Phase) (t : ℝ) (z z' : Phase) (hH : 0 < H) (hV : 0 < V)
    (hκ : |t - a| ≤ 3 * H) :
    ‖la_P H V a c t z - la_P H V a c t z'‖ ≤ 3 * relSize H z z' / V := by
  have e : la_P H V a c t z - la_P H V a c t z' = V⁻¹ • ((mark H a t z).1 - (mark H a t z').1) := by
    unfold la_P
    rw [← smul_sub]
    congr 1
    abel
  rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hV.le), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (la_mark1_diff H a t z z' hH hκ) (inv_nonneg.mpr hV.le)

lemma la_Q_diff (H V : ℝ) (c : Phase) (z z' : Phase) (hH : 0 < H) (hV : 0 < V) :
    ‖la_Q V c z - la_Q V c z'‖ ≤ relSize H z z' / V := by
  have e : la_Q V c z - la_Q V c z' = V⁻¹ • (z.2 - z'.2) := by
    unfold la_Q
    rw [← smul_sub]
    congr 1
    abel
  rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hV.le), div_eq_inv_mul]
  unfold relSize
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hV.le)
  have : 0 ≤ ‖z.1 - z'.1‖ / H := by positivity
  linarith

lemma la_W_diff (H V a : ℝ) (c : Phase) (t : ℝ) (z z' : Phase) (hH : 0 < H) (hV : 0 < V)
    (hκ : |t - a| ≤ 3 * H) :
    ‖((t - a) / H) • la_P H V a c t z - la_Q V c z - (((t - a) / H) • la_P H V a c t z' - la_Q V c z')‖
      ≤ 10 * relSize H z z' / V := by
  have e : ((t - a) / H) • la_P H V a c t z - la_Q V c z - (((t - a) / H) • la_P H V a c t z' - la_Q V c z')
      = ((t - a) / H) • (la_P H V a c t z - la_P H V a c t z') - (la_Q V c z - la_Q V c z') := by
    module
  rw [e]
  have hk := la_kappa_abs hH hκ
  have h1 := norm_sub_le (((t - a) / H) • (la_P H V a c t z - la_P H V a c t z')) (la_Q V c z - la_Q V c z')
  rw [norm_smul, Real.norm_eq_abs] at h1
  have h2 := mul_le_mul_of_nonneg_right hk (norm_nonneg (la_P H V a c t z - la_P H V a c t z'))
  have h3 := la_P_diff H V a c t z z' hH hV hκ
  have h4 := la_Q_diff H V c z z' hH hV
  have h5 : 0 ≤ relSize H z z' := by unfold relSize; positivity
  have h6 : 3 * (3 * relSize H z z' / V) = 9 * relSize H z z' / V := by ring
  have h7 : 3 * ‖la_P H V a c t z - la_P H V a c t z'‖ ≤ 9 * relSize H z z' / V := by
    linarith
  have h8 : 9 * relSize H z z' / V + relSize H z z' / V = 10 * relSize H z z' / V := by ring
  linarith


/-- Algebra of the gradient difference: `g W - g' W' = (g - g') W + g' (W - W')`. -/
lemma la_grad_aux (ϑ V S1 S2 χ χ' E : ℝ) (W W' : Pos) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1) (hV : 0 < V)
    (hSg₁ : 1 ≤ S1) (hSg₂ : 1 ≤ S2) (hχ : 0 ≤ χ) (hχ' : 0 ≤ χ')
    (hD : |χ - χ'| ≤ |S1 - S2| * (χ + χ')) (hW : ‖W‖ ≤ 4 * S1) (hWW : ‖W - W'‖ ≤ E) :
    ‖(ϑ / V * (χ / S1)) • W - (ϑ / V * (χ' / S2)) • W'‖
      ≤ (8 * |S1 - S2| * (χ + χ') + χ' * E) / V := by
  have hp1 : 0 < S1 := by linarith
  have hp2 : 0 < S2 := by linarith
  have e : (ϑ / V * (χ / S1)) • W - (ϑ / V * (χ' / S2)) • W'
      = (ϑ / V) • ((χ / S1 - χ' / S2) • W + (χ' / S2) • (W - W')) := by
    module
  have hA : ‖(χ / S1 - χ' / S2) • W‖ ≤ 8 * |S1 - S2| * (χ + χ') := by
    rw [norm_smul, Real.norm_eq_abs]
    have e2 : (χ / S1 - χ' / S2) * S1 = (χ - χ') + χ' * ((S2 - S1) / S2) := by
      field_simp
      ring
    have hk : |χ / S1 - χ' / S2| * S1 ≤ |S1 - S2| * (χ + χ') + χ' * |S1 - S2| := by
      have habs : |χ / S1 - χ' / S2| * S1 = |(χ / S1 - χ' / S2) * S1| := by
        rw [abs_mul, abs_of_pos hp1]
      rw [habs, e2]
      have h3 : |χ' * ((S2 - S1) / S2)| ≤ χ' * |S1 - S2| := by
        rw [abs_mul, abs_of_nonneg hχ', abs_div, abs_of_pos hp2, abs_sub_comm]
        apply mul_le_mul_of_nonneg_left _ hχ'
        rw [div_le_iff₀ hp2]
        nlinarith [abs_nonneg (S1 - S2)]
      calc |(χ - χ') + χ' * ((S2 - S1) / S2)|
          ≤ |χ - χ'| + |χ' * ((S2 - S1) / S2)| := abs_add_le _ _
        _ ≤ |S1 - S2| * (χ + χ') + χ' * |S1 - S2| := add_le_add hD h3
    have hW' : |χ / S1 - χ' / S2| * ‖W‖ ≤ |χ / S1 - χ' / S2| * (4 * S1) :=
      mul_le_mul_of_nonneg_left hW (abs_nonneg _)
    have hχχ : 0 ≤ |S1 - S2| * (χ + χ') := by positivity
    have hcχ : χ' * |S1 - S2| ≤ |S1 - S2| * (χ + χ') := by nlinarith [abs_nonneg (S1 - S2)]
    nlinarith
  have hB : ‖(χ' / S2) • (W - W')‖ ≤ χ' * E := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : χ' / S2 ≤ χ' := div_le_self hχ' hSg₂
    exact mul_le_mul h1 hWW (norm_nonneg _) hχ'
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum := norm_add_le ((χ / S1 - χ' / S2) • W) ((χ' / S2) • (W - W'))
  have hX : 0 ≤ 8 * |S1 - S2| * (χ + χ') + χ' * E := by
    have : 0 ≤ E := le_trans (norm_nonneg _) hWW
    positivity
  calc ϑ / V * ‖(χ / S1 - χ' / S2) • W + (χ' / S2) • (W - W')‖
      ≤ ϑ / V * (8 * |S1 - S2| * (χ + χ') + χ' * E) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ ≤ 1 / V * (8 * |S1 - S2| * (χ + χ') + χ' * E) := by
        apply mul_le_mul_of_nonneg_right _ hX
        apply div_le_div_of_nonneg_right hϑ1 hV.le
    _ = (8 * |S1 - S2| * (χ + χ') + χ' * E) / V := by ring

/-- `‖W z‖ ≤ 4 Σ` for `W = κ P - Q`. -/
lemma la_W_norm (H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) (hH : 0 < H) (hκ : |t - a| ≤ 3 * H) :
    ‖((t - a) / H) • la_P H V a c t z - la_Q V c z‖ ≤ 4 * la_Sig H V a c t z := by
  have hk := la_kappa_abs hH hκ
  have h1 := norm_sub_le (((t - a) / H) • la_P H V a c t z) (la_Q V c z)
  rw [norm_smul, Real.norm_eq_abs] at h1
  have h2 := mul_le_mul_of_nonneg_right hk (norm_nonneg (la_P H V a c t z))
  have h3 := la_P_le_Sig H V a c t z
  have h4 := la_Q_le_Sig H V a c t z
  nlinarith

/-- The weight difference, with the cut-off `min(u, V)/V`. -/
lemma la_chi_diff (ϑ H V a : ℝ) (c : Phase) (t : ℝ) (z z' : Phase) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1)
    (hH : 0 < H) (hV : 0 < V) (hκ : |t - a| ≤ 3 * H) :
    |la_chi ϑ H V a c t z - la_chi ϑ H V a c t z'|
      ≤ 4 * (min (relSize H z z') V / V) * (la_chi ϑ H V a c t z + la_chi ϑ H V a c t z') := by
  have hc := (exp_pos (-ϑ * la_Sig H V a c t z)).le
  have hc' := (exp_pos (-ϑ * la_Sig H V a c t z')).le
  have hn : 0 ≤ la_chi ϑ H V a c t z + la_chi ϑ H V a c t z' := by
    unfold la_chi; positivity
  by_cases hu : V ≤ relSize H z z'
  · rw [min_eq_right hu, div_self hV.ne', mul_one]
    have hc0 : 0 ≤ la_chi ϑ H V a c t z := hc
    have hc0' : 0 ≤ la_chi ϑ H V a c t z' := hc'
    rw [abs_sub_le_iff]
    constructor <;> nlinarith
  · rw [not_le] at hu
    rw [min_eq_left hu.le]
    have hD := la_chi_diff_sig ϑ H V a c t z z' hϑ0 hϑ1
    have hS := la_Sig_diff H V a c t z z'
    have hP := la_P_diff H V a c t z z' hH hV hκ
    have hQ := la_Q_diff H V c z z' hH hV
    have hS' : |la_Sig H V a c t z - la_Sig H V a c t z'| ≤ 4 * (relSize H z z' / V) := by
      have : 3 * relSize H z z' / V + relSize H z z' / V = 4 * (relSize H z z' / V) := by ring
      linarith
    calc _ ≤ _ := hD
      _ ≤ 4 * (relSize H z z' / V) * (la_chi ϑ H V a c t z + la_chi ϑ H V a c t z') :=
          mul_le_mul_of_nonneg_right hS' hn
      _ = _ := by ring

/-- The gradient difference, with the cut-off `min(u, V)/V`. -/
lemma la_grad_diff (ϑ H V a : ℝ) (c : Phase) (t : ℝ) (z z' : Phase) (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ ≤ 1)
    (hH : 0 < H) (hV : 0 < V) (hκ : |t - a| ≤ 3 * H) :
    ‖la_grad ϑ H V a c t z - la_grad ϑ H V a c t z'‖
      ≤ 42 / V * (min (relSize H z z') V / V) *
        (la_chi ϑ H V a c t z + la_chi ϑ H V a c t z') := by
  have hcz : 0 ≤ la_chi ϑ H V a c t z := (exp_pos _).le
  have hcz' : 0 ≤ la_chi ϑ H V a c t z' := (exp_pos _).le
  by_cases hu : V ≤ relSize H z z'
  · rw [min_eq_right hu, div_self hV.ne', mul_one]
    have h1 := la_grad_norm_le ϑ H V a c t z hϑ0 hV hH hκ
    have h2 := la_grad_norm_le ϑ H V a c t z' hϑ0 hV hH hκ
    have h3 : 4 * ϑ * la_chi ϑ H V a c t z / V ≤ 4 * la_chi ϑ H V a c t z / V := by
      apply div_le_div_of_nonneg_right _ hV.le
      nlinarith
    have h4 : 4 * ϑ * la_chi ϑ H V a c t z' / V ≤ 4 * la_chi ϑ H V a c t z' / V := by
      apply div_le_div_of_nonneg_right _ hV.le
      nlinarith
    have h5 := norm_sub_le (la_grad ϑ H V a c t z) (la_grad ϑ H V a c t z')
    have h6 : 4 * la_chi ϑ H V a c t z / V + 4 * la_chi ϑ H V a c t z' / V
        = 4 / V * (la_chi ϑ H V a c t z + la_chi ϑ H V a c t z') := by ring
    have h8 : 4 / V * (la_chi ϑ H V a c t z + la_chi ϑ H V a c t z')
        ≤ 42 / V * (la_chi ϑ H V a c t z + la_chi ϑ H V a c t z') :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hV.le) (by positivity)
    linarith
  · rw [not_le] at hu
    rw [min_eq_left hu.le]
    have hcu := la_chi_diff ϑ H V a c t z z' hϑ0 hϑ1 hH hV hκ
    have hS := la_Sig_diff H V a c t z z'
    have hP := la_P_diff H V a c t z z' hH hV hκ
    have hQ := la_Q_diff H V c z z' hH hV
    have hSd : |la_Sig H V a c t z - la_Sig H V a c t z'| ≤ 4 * (relSize H z z' / V) := by
      have : 3 * relSize H z z' / V + relSize H z z' / V = 4 * (relSize H z z' / V) := by ring
      linarith
    have hE := la_W_diff H V a c t z z' hH hV hκ
    have hgap := la_grad_aux ϑ V (la_Sig H V a c t z) (la_Sig H V a c t z')
      (la_chi ϑ H V a c t z) (la_chi ϑ H V a c t z') (10 * relSize H z z' / V)
      (((t - a) / H) • la_P H V a c t z - la_Q V c z) (((t - a) / H) • la_P H V a c t z' - la_Q V c z')
      hϑ0 hϑ1 hV (la_Sig_ge_one H V a c t z) (la_Sig_ge_one H V a c t z') hcz hcz'
      (la_chi_diff_sig ϑ H V a c t z z' hϑ0 hϑ1)
      (la_W_norm H V a c t z hH hκ) hE
    have hm0 : 0 ≤ relSize H z z' / V := by unfold relSize; positivity
    have hn : 0 ≤ la_chi ϑ H V a c t z + la_chi ϑ H V a c t z' := by linarith
    have hN : 8 * |la_Sig H V a c t z - la_Sig H V a c t z'| * (la_chi ϑ H V a c t z + la_chi ϑ H V a c t z')
        + la_chi ϑ H V a c t z' * (10 * relSize H z z' / V)
        ≤ 42 * (relSize H z z' / V) * (la_chi ϑ H V a c t z + la_chi ϑ H V a c t z') := by
      have h1 : 8 * |la_Sig H V a c t z - la_Sig H V a c t z'| * (la_chi ϑ H V a c t z + la_chi ϑ H V a c t z')
          ≤ 32 * (relSize H z z' / V) * (la_chi ϑ H V a c t z + la_chi ϑ H V a c t z') := by
        have := mul_le_mul_of_nonneg_right hSd hn
        nlinarith
      have h2 : la_chi ϑ H V a c t z' * (10 * relSize H z z' / V)
          ≤ 10 * (relSize H z z' / V) * (la_chi ϑ H V a c t z + la_chi ϑ H V a c t z') := by
        have : 10 * relSize H z z' / V = 10 * (relSize H z z' / V) := by ring
        rw [this]
        nlinarith
      nlinarith
    have hfin := le_trans hgap (div_le_div_of_nonneg_right hN hV.le)
    unfold la_grad
    refine le_trans hfin (le_of_eq ?_)
    ring


lemma la_chi_nonneg (ϑ H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) : 0 ≤ la_chi ϑ H V a c t z :=
  (exp_pos _).le

/-- `χ_1 ≤ χ_{1/2}`. -/
lemma la_chi_le_eta (H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) :
    la_chi 1 H V a c t z ≤ la_chi (1 / 2) H V a c t z := by
  unfold la_chi
  apply exp_le_exp.mpr
  linarith [la_Sig_ge_one H V a c t z]

/-- `|Σ - Σ'| ≤ 4 u / V`. -/
lemma la_sig_diff_le (H V a : ℝ) (c : Phase) (t : ℝ) (z z' : Phase) (hH : 0 < H) (hV : 0 < V)
    (hκ : |t - a| ≤ 3 * H) :
    |la_Sig H V a c t z - la_Sig H V a c t z'| ≤ 4 * (relSize H z z' / V) := by
  have hS := la_Sig_diff H V a c t z z'
  have hP := la_P_diff H V a c t z z' hH hV hκ
  have hQ := la_Q_diff H V c z z' hH hV
  have : 3 * relSize H z z' / V + relSize H z z' / V = 4 * (relSize H z z' / V) := by ring
  linarith

/-- The mark difference in the sup norm of `Phase`. -/
lemma la_mark_diff (H a t : ℝ) (z z' : Phase) (hH : 0 < H) (hκ : |t - a| ≤ 3 * H) :
    ‖mark H a t z - mark H a t z'‖ ≤ 3 * relSize H z z' := by
  have h1 := la_mark1_diff H a t z z' hH hκ
  have h5 : 0 ≤ relSize H z z' := by unfold relSize; positivity
  have h6 : ‖z.2 - z'.2‖ ≤ relSize H z z' := by
    unfold relSize; have : 0 ≤ ‖z.1 - z'.1‖ / H := by positivity
    linarith
  rw [Prod.norm_def]
  apply max_le
  · exact h1
  · show ‖z.2 - z'.2‖ ≤ _
    linarith

end ChaosF.Proofs

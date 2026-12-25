module

public import ChaosF.Section3.Proofs.CpTest

/-! # Part F, Section 3: velocity bounds of one generic term (FILE CpHessA, prefix `ch_`)

For a constant phase shift `c`, a linear map `P : Pos →L Phase` with `‖P‖ ≤ 1/w`, and a constant
vector `G`, the term `v ↦ mx_be (P v + c) · ⟪G, J_U(v − V)⟫` has velocity derivatives of order
`n ≤ 3` bounded by `C ‖G‖ mx_be(P y + c) / (ρ(y) w^n)` where `ρ(y) = √(U² + ‖y − V‖²) ≥ U ≥ w`
(`h1`). The weight difference `mx_be(P v + c + δ) − mx_be(P v + c)` gets the factor `‖δ‖` (`h2`,
`h3`). These are the generic statements behind `cp_g`'s derivatives, with `G` arbitrary. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The radius `ρ(y) = √(U² + ‖y − V‖²)` of the velocity factor `J_U(· − V)` at `y`. -/
noncomputable def ch_rho (U : ℝ) (V y : Pos) : ℝ := √(U ^ 2 + ‖y - V‖ ^ 2)

lemma ch_rho_ge {U w : ℝ} (hw : 0 < w) (hwU : w ≤ U) (V y : Pos) : w ≤ ch_rho U V y := by
  unfold ch_rho
  exact Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg (y - V)])

lemma ch_rho_pos {U w : ℝ} (hw : 0 < w) (hwU : w ≤ U) (V y : Pos) : 0 < ch_rho U V y :=
  lt_of_lt_of_le hw (ch_rho_ge hw hwU V y)

/-- Derivatives of `v ↦ J_U(v − V)` at `y`, with the radius `ρ(y)`. -/
lemma ch_J_rho {C : ℝ} (hC : ∀ a : ℝ, 0 < a → ∀ v : Pos, ∀ m : ℕ, m ≤ 4 →
    ‖iteratedFDeriv ℝ m (mx_J a) v‖ ≤ C * (√(a ^ 2 + ‖v‖ ^ 2)) ^ (-((m : ℤ) + 1)))
    {U : ℝ} (hU : 0 < U) (V y : Pos) (m : ℕ) (hm : m ≤ 4) :
    ‖iteratedFDeriv ℝ m (fun v => mx_J U (v - V)) y‖ ≤
      C * (ch_rho U V y) ^ (-((m : ℤ) + 1)) := by
  have hfun : (fun v => mx_J U (v - V)) = fun v => mx_J U (v + (-V)) := by
    funext v; simp [sub_eq_add_neg]
  rw [hfun, iteratedFDeriv_comp_add_right]
  have h := hC U hU (y + -V) m hm
  rw [← sub_eq_add_neg] at h
  unfold ch_rho
  exact h

/-- The inner product with a constant vector `G`, derivatives of order `j`. -/
lemma ch_inner_deriv {C : ℝ} (hC : ∀ a : ℝ, 0 < a → ∀ v : Pos, ∀ m : ℕ, m ≤ 4 →
    ‖iteratedFDeriv ℝ m (mx_J a) v‖ ≤ C * (√(a ^ 2 + ‖v‖ ^ 2)) ^ (-((m : ℤ) + 1)))
    {U : ℝ} (hU : 0 < U) (G V y : Pos) (j : ℕ) (hj : j ≤ 4) :
    ‖iteratedFDeriv ℝ j (fun v => inner ℝ G (mx_J U (v - V))) y‖ ≤
      ‖G‖ * (C * (ch_rho U V y) ^ (-((j : ℤ) + 1))) := by
  have hfun : (fun v => inner ℝ G (mx_J U (v - V))) =
      (innerSL ℝ G) ∘ (fun v => mx_J U (v - V)) := rfl
  have hfc : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => mx_J U (v - V)) y :=
    ((mx_J_contDiff hU.ne').comp (contDiff_id.sub contDiff_const)).contDiffAt
  rw [hfun]
  have hc := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (innerSL ℝ G) hfc
    (n := j) (by simp)
  rw [innerSL_apply_norm (𝕜 := ℝ) G] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (ch_J_rho hC hU V y j hj) (norm_nonneg _))

/-- Derivatives of the weight `v ↦ mx_be(P v + c)`: each order costs `w⁻¹`. -/
lemma ch_wt_deriv {Cb : ℝ} (hCb0 : 0 ≤ Cb) (hCb : ∀ p : Phase, ∀ m : ℕ, m ≤ 4 →
    ‖iteratedFDeriv ℝ m mx_be p‖ ≤ Cb * mx_be p)
    {w : ℝ} (_hw : 0 < w) (P : Pos →L[ℝ] Phase) (hP : ‖P‖ ≤ w⁻¹) (c : Phase) (y : Pos)
    (i : ℕ) (hi : i ≤ 4) :
    ‖iteratedFDeriv ℝ i (fun v => mx_be (P v + c)) y‖ ≤ Cb * (w⁻¹) ^ i * mx_be (P y + c) := by
  have hfun : (fun v => mx_be (P v + c)) = (fun z => mx_be (z + c)) ∘ P := rfl
  have hcont : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => mx_be (z + c)) :=
    mx_be_contDiff.comp (contDiff_id.add contDiff_const)
  rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right _ hcont y (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : ‖P‖ ^ i ≤ (w⁻¹) ^ i := pow_le_pow_left₀ (norm_nonneg _) hP i
  have hb : ‖iteratedFDeriv ℝ i (fun z : Phase => mx_be (z + c)) (P y)‖ ≤
      Cb * mx_be (P y + c) := by
    rw [iteratedFDeriv_comp_add_right]
    exact hCb _ i hi
  have hbe : 0 ≤ mx_be (P y + c) := (mx_be_pos _).le
  calc ‖iteratedFDeriv ℝ i (fun z : Phase => mx_be (z + c)) (P y)‖ * ‖P‖ ^ i
      ≤ (Cb * mx_be (P y + c)) * ‖P‖ ^ i := mul_le_mul_of_nonneg_right hb (by positivity)
    _ ≤ (Cb * mx_be (P y + c)) * (w⁻¹) ^ i :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hCb0 hbe)
    _ = Cb * (w⁻¹) ^ i * mx_be (P y + c) := by ring

/-- Shifts of the weight: the `m`-th derivative changes by `C‖δ‖` times the weights, `m ≤ 3`. -/
lemma ch_shift {Cb : ℝ} (hCb0 : 0 ≤ Cb) (hCb : ∀ p : Phase, ∀ m : ℕ, m ≤ 4 →
    ‖iteratedFDeriv ℝ m mx_be p‖ ≤ Cb * mx_be p) (p δ : Phase) (m : ℕ) (hm : m ≤ 3) :
    ‖iteratedFDeriv ℝ m mx_be (p + δ) - iteratedFDeriv ℝ m mx_be p‖ ≤
      Cb * Real.exp 3 * ‖δ‖ * (mx_be p + mx_be (p + δ)) := by
  have hSnn : 0 ≤ mx_be p + mx_be (p + δ) := add_nonneg (mx_be_pos _).le (mx_be_pos _).le
  rcases le_total ‖δ‖ 1 with h1 | h1
  · have hdiff : ∀ q ∈ Metric.closedBall p 1,
        DifferentiableAt ℝ (iteratedFDeriv ℝ m mx_be) q := fun q _ =>
      (mx_be_contDiff.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top m) q)
    have hbound : ∀ q ∈ Metric.closedBall p 1,
        ‖fderiv ℝ (iteratedFDeriv ℝ m mx_be) q‖ ≤ Cb * Real.exp 3 * mx_be p := by
      intro q hq
      rw [norm_fderiv_iteratedFDeriv]
      have hqp : ‖q - p‖ ≤ 1 := by simpa [dist_eq_norm] using hq
      calc ‖iteratedFDeriv ℝ (m + 1) mx_be q‖ ≤ Cb * mx_be q := hCb q (m + 1) (by omega)
        _ ≤ Cb * (Real.exp 3 * mx_be p) := mul_le_mul_of_nonneg_left (mx_be_shift hqp) hCb0
        _ = Cb * Real.exp 3 * mx_be p := by ring
    have hp0 : p ∈ Metric.closedBall p 1 := Metric.mem_closedBall_self zero_le_one
    have hmem : p + δ ∈ Metric.closedBall p 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact h1
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := iteratedFDeriv ℝ m mx_be)
      (C := Cb * Real.exp 3 * mx_be p) hdiff hbound (convex_closedBall p 1) hp0 hmem
    rw [add_sub_cancel_left] at hmv
    have hsum : mx_be p ≤ mx_be p + mx_be (p + δ) := le_add_of_nonneg_right (mx_be_pos _).le
    have h0 : 0 ≤ Cb * Real.exp 3 * ‖δ‖ := by
      have := Real.exp_pos 3
      exact mul_nonneg (mul_nonneg hCb0 this.le) (norm_nonneg _)
    calc _ ≤ (Cb * Real.exp 3 * mx_be p) * ‖δ‖ := hmv
      _ ≤ (Cb * Real.exp 3 * ‖δ‖) * (mx_be p + mx_be (p + δ)) := by
          nlinarith [mul_le_mul_of_nonneg_left hsum h0]
      _ = _ := by ring
  · have f1 : ‖iteratedFDeriv ℝ m mx_be (p + δ)‖ ≤ Cb * mx_be (p + δ) := hCb _ m (by omega)
    have f2 : ‖iteratedFDeriv ℝ m mx_be p‖ ≤ Cb * mx_be p := hCb p m (by omega)
    have hA : 1 ≤ Real.exp 3 * ‖δ‖ :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) h1
    have hpos : 0 ≤ Cb * (mx_be p + mx_be (p + δ)) := mul_nonneg hCb0 hSnn
    calc _ ≤ ‖iteratedFDeriv ℝ m mx_be (p + δ)‖ + ‖iteratedFDeriv ℝ m mx_be p‖ := norm_sub_le _ _
      _ ≤ Cb * mx_be (p + δ) + Cb * mx_be p := add_le_add f1 f2
      _ = Cb * (mx_be p + mx_be (p + δ)) := by ring
      _ ≤ Cb * (mx_be p + mx_be (p + δ)) * (Real.exp 3 * ‖δ‖) := le_mul_of_one_le_right hpos hA
      _ = _ := by ring

/-- Derivatives of order `i ≤ 3` of the weight difference `v ↦ mx_be(P v + c + δ) − mx_be(P v + c)`. -/
lemma ch_diff_deriv {Cb : ℝ} (hCb0 : 0 ≤ Cb) (hCb : ∀ p : Phase, ∀ m : ℕ, m ≤ 4 →
    ‖iteratedFDeriv ℝ m mx_be p‖ ≤ Cb * mx_be p)
    {w : ℝ} (_hw : 0 < w) (P : Pos →L[ℝ] Phase) (hP : ‖P‖ ≤ w⁻¹) (c δ : Phase) (y : Pos)
    (i : ℕ) (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (fun v => mx_be (P v + c + δ) - mx_be (P v + c)) y‖ ≤
      Cb * Real.exp 3 * ‖δ‖ * (mx_be (P y + c) + mx_be (P y + c + δ)) * (w⁻¹) ^ i := by
  set H : Phase → ℝ := fun z => mx_be (z + (c + δ)) - mx_be (z + c) with hH
  have hA : (fun v => mx_be (P v + c + δ) - mx_be (P v + c)) = H ∘ P := by
    funext v; simp only [Function.comp, hH, add_assoc]
  have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => mx_be (z + (c + δ))) :=
    mx_be_contDiff.comp (contDiff_id.add contDiff_const)
  have hc2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => mx_be (z + c)) :=
    mx_be_contDiff.comp (contDiff_id.add contDiff_const)
  have hHc : ContDiff ℝ (⊤ : ℕ∞) H := hc1.sub hc2
  rw [hA, ContinuousLinearMap.iteratedFDeriv_comp_right _ hHc y (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hD : iteratedFDeriv ℝ i H (P y) =
      iteratedFDeriv ℝ i (fun z : Phase => mx_be (z + (c + δ))) (P y) -
        iteratedFDeriv ℝ i (fun z : Phase => mx_be (z + c)) (P y) :=
    iteratedFDeriv_sub_apply (hc1.contDiffAt.of_le (by exact_mod_cast le_top))
      (hc2.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [hD, iteratedFDeriv_comp_add_right, iteratedFDeriv_comp_add_right, ← add_assoc]
  have hsh := ch_shift hCb0 hCb (P y + c) δ i (by omega)
  have hpow : ‖P‖ ^ i ≤ (w⁻¹) ^ i := pow_le_pow_left₀ (norm_nonneg _) hP i
  have hK : 0 ≤ Cb * Real.exp 3 * ‖δ‖ * (mx_be (P y + c) + mx_be (P y + c + δ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCb0 (Real.exp_pos 3).le) (norm_nonneg _))
      (add_nonneg (mx_be_pos _).le (mx_be_pos _).le)
  calc _ ≤ (Cb * Real.exp 3 * ‖δ‖ * (mx_be (P y + c) + mx_be (P y + c + δ))) * ‖P‖ ^ i :=
        mul_le_mul_of_nonneg_right hsh (pow_nonneg (norm_nonneg _) i)
    _ ≤ (Cb * Real.exp 3 * ‖δ‖ * (mx_be (P y + c) + mx_be (P y + c + δ))) * (w⁻¹) ^ i :=
        mul_le_mul_of_nonneg_left hpow hK
    _ = _ := by ring

/-- The Leibniz bound for a product of two real functions, of order `n ≤ 3`, in terms of
bounds `a₀ (w⁻¹)^i` on the factor `A` and `b₀ ρ^{-(j+1)}` on the factor `B`. -/
lemma ch_sum_bound {A B : Pos → ℝ} (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    (hB : ContDiff ℝ (⊤ : ℕ∞) B) (y : Pos) (n : ℕ) (hn : n ≤ 3) {w ρ : ℝ} (hw : 0 < w)
    (hρw : w ≤ ρ) {a₀ b₀ : ℝ} (ha0 : 0 ≤ a₀) (hb0 : 0 ≤ b₀)
    (hA' : ∀ i ≤ n, ‖iteratedFDeriv ℝ i A y‖ ≤ a₀ * (w⁻¹) ^ i)
    (hB' : ∀ j ≤ n, ‖iteratedFDeriv ℝ j B y‖ ≤ b₀ * ρ ^ (-((j : ℤ) + 1))) :
    ‖iteratedFDeriv ℝ n (fun v => A v * B v) y‖ ≤ 32 * a₀ * b₀ * (ρ⁻¹ * (w ^ n)⁻¹) := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le hw hρw
  have h := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hA hB y (n := n) (by exact_mod_cast le_top)
  refine h.trans ?_
  have hK : 0 ≤ 8 * a₀ * b₀ := by positivity
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i A y‖ *
        ‖iteratedFDeriv ℝ (n - i) B y‖
      ≤ ∑ i ∈ Finset.range (n + 1), (8 * a₀ * b₀) *
          ((w⁻¹) ^ i * ρ ^ (-(((n - i : ℕ) : ℤ) + 1))) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have hch : (n.choose i : ℝ) ≤ 8 := by
          have h2 : n.choose i ≤ 2 ^ n := Nat.choose_le_two_pow n i
          have h8 : (2 : ℕ) ^ n ≤ 8 := by
            calc (2 : ℕ) ^ n ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hn
              _ = 8 := by norm_num
          exact_mod_cast h2.trans h8
        have e1 := hA' i hi'
        have e2 := hB' (n - i) (Nat.sub_le n i)
        have hn0 : 0 ≤ ‖iteratedFDeriv ℝ i A y‖ := norm_nonneg _
        have hm : ‖iteratedFDeriv ℝ i A y‖ * ‖iteratedFDeriv ℝ (n - i) B y‖ ≤
            (a₀ * (w⁻¹) ^ i) * (b₀ * ρ ^ (-(((n - i : ℕ) : ℤ) + 1))) :=
          mul_le_mul e1 e2 (norm_nonneg _)
            (mul_nonneg ha0 (pow_nonneg (inv_nonneg.2 hw.le) i))
        calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i A y‖ * ‖iteratedFDeriv ℝ (n - i) B y‖
            = (n.choose i : ℝ) * (‖iteratedFDeriv ℝ i A y‖ * ‖iteratedFDeriv ℝ (n - i) B y‖) := by
              ring
          _ ≤ 8 * (‖iteratedFDeriv ℝ i A y‖ * ‖iteratedFDeriv ℝ (n - i) B y‖) :=
              mul_le_mul_of_nonneg_right hch (mul_nonneg hn0 (norm_nonneg _))
          _ ≤ 8 * ((a₀ * (w⁻¹) ^ i) * (b₀ * ρ ^ (-(((n - i : ℕ) : ℤ) + 1)))) :=
              mul_le_mul_of_nonneg_left hm (by norm_num)
          _ = (8 * a₀ * b₀) * ((w⁻¹) ^ i * ρ ^ (-(((n - i : ℕ) : ℤ) + 1))) := by ring
    _ ≤ ∑ i ∈ Finset.range (n + 1), (8 * a₀ * b₀) * (ρ⁻¹ * (w ^ n)⁻¹) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        exact mul_le_mul_of_nonneg_left (cp_split_pow hw hρw hi') hK
    _ = ((n : ℝ) + 1) * ((8 * a₀ * b₀) * (ρ⁻¹ * (w ^ n)⁻¹)) := by
        simp [Finset.sum_const, Finset.card_range]
    _ ≤ 4 * ((8 * a₀ * b₀) * (ρ⁻¹ * (w ^ n)⁻¹)) := by
        have hn3 : (n : ℝ) ≤ 3 := by exact_mod_cast hn
        apply mul_le_mul_of_nonneg_right (by linarith)
        exact mul_nonneg hK (mul_nonneg (inv_nonneg.2 hρ0.le) (inv_nonneg.2 (pow_nonneg hw.le n)))
    _ = 32 * a₀ * b₀ * (ρ⁻¹ * (w ^ n)⁻¹) := by ring

/-- **Sharp velocity bound of one term (`h1`).** For `n ≤ 3`,
`‖D_v^n [mx_be(P v + c) · ⟪G, J_U(v − V)⟫]‖ ≤ C ‖G‖ mx_be(P y + c) / (ρ(y) w^n)`, with the
absolute constant `C`, `ρ(y) = √(U² + ‖y − V‖²)`, `w ≤ U`, `‖P‖ ≤ 1/w`. -/
theorem ch_h1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (U w : ℝ) (P : Pos →L[ℝ] Phase) (c : Phase) (G V y : Pos)
    (n : ℕ), 0 < w → w ≤ U → ‖P‖ ≤ w⁻¹ → n ≤ 3 →
    ‖iteratedFDeriv ℝ n (fun v => mx_be (P v + c) * inner ℝ G (mx_J U (v - V))) y‖ ≤
      C * ‖G‖ * mx_be (P y + c) / (ch_rho U V y * w ^ n) := by
  obtain ⟨Cb, hCb0, hCb⟩ := cp_be_const
  obtain ⟨Cj, hCj0, hCj⟩ := cp_J_const
  refine ⟨32 * Cb * Cj, mul_nonneg (mul_nonneg (by norm_num) hCb0) hCj0,
    fun U w P c G V y n hw hwU hP hn => ?_⟩
  have hU : 0 < U := lt_of_lt_of_le hw hwU
  have hρw := ch_rho_ge hw hwU V y
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun v => mx_be (P v + c)) :=
    mx_be_contDiff.comp (P.contDiff.add contDiff_const)
  have hB := cp_inner_contDiff hU.ne' G V
  have hbe : 0 ≤ mx_be (P y + c) := (mx_be_pos _).le
  have key := ch_sum_bound hA hB y n hn hw hρw (a₀ := Cb * mx_be (P y + c)) (b₀ := ‖G‖ * Cj)
    (mul_nonneg hCb0 hbe) (mul_nonneg (norm_nonneg _) hCj0)
    (fun i hi => by
      calc _ ≤ Cb * (w⁻¹) ^ i * mx_be (P y + c) := ch_wt_deriv hCb0 hCb hw P hP c y i (by omega)
        _ = _ := by ring)
    (fun j hj => by
      calc _ ≤ ‖G‖ * (Cj * ch_rho U V y ^ (-((j : ℤ) + 1))) :=
            ch_inner_deriv hCj hU G V y j (by omega)
        _ = _ := by ring)
  have hwn : (0 : ℝ) < w ^ n := pow_pos hw n
  calc _ ≤ _ := key
    _ = 32 * Cb * Cj * ‖G‖ * mx_be (P y + c) / (ch_rho U V y * w ^ n) := by
        rw [div_eq_mul_inv, mul_inv]; ring

/-- **Velocity bound of a weight difference (`h3`).** For `n ≤ 3`,
`‖D_v^n [(mx_be(P v + c + δ) − mx_be(P v + c)) · ⟪G, J_U(v − V)⟫]‖
  ≤ C ‖G‖ ‖δ‖ (mx_be(P y + c) + mx_be(P y + c + δ)) / (ρ(y) w^n)`. -/
theorem ch_h3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (U w : ℝ) (P : Pos →L[ℝ] Phase) (c δ : Phase) (G V y : Pos)
    (n : ℕ), 0 < w → w ≤ U → ‖P‖ ≤ w⁻¹ → n ≤ 3 →
    ‖iteratedFDeriv ℝ n (fun v => (mx_be (P v + c + δ) - mx_be (P v + c)) *
        inner ℝ G (mx_J U (v - V))) y‖ ≤
      C * ‖G‖ * ‖δ‖ * (mx_be (P y + c) + mx_be (P y + c + δ)) / (ch_rho U V y * w ^ n) := by
  obtain ⟨Cb, hCb0, hCb⟩ := cp_be_const
  obtain ⟨Cj, hCj0, hCj⟩ := cp_J_const
  refine ⟨32 * (Cb * Real.exp 3) * Cj, mul_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg hCb0 (Real.exp_pos 3).le)) hCj0,
    fun U w P c δ G V y n hw hwU hP hn => ?_⟩
  have hU : 0 < U := lt_of_lt_of_le hw hwU
  have hρw := ch_rho_ge hw hwU V y
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun v => mx_be (P v + c + δ) - mx_be (P v + c)) :=
    (mx_be_contDiff.comp ((P.contDiff.add contDiff_const).add contDiff_const)).sub
      (mx_be_contDiff.comp (P.contDiff.add contDiff_const))
  have hB := cp_inner_contDiff hU.ne' G V
  have hS : 0 ≤ mx_be (P y + c) + mx_be (P y + c + δ) :=
    add_nonneg (mx_be_pos _).le (mx_be_pos _).le
  have key := ch_sum_bound hA hB y n hn hw hρw
    (a₀ := Cb * Real.exp 3 * ‖δ‖ * (mx_be (P y + c) + mx_be (P y + c + δ))) (b₀ := ‖G‖ * Cj)
    (mul_nonneg (mul_nonneg (mul_nonneg hCb0 (Real.exp_pos 3).le) (norm_nonneg _)) hS)
    (mul_nonneg (norm_nonneg _) hCj0)
    (fun i hi => by
      calc _ ≤ Cb * Real.exp 3 * ‖δ‖ * (mx_be (P y + c) + mx_be (P y + c + δ)) * (w⁻¹) ^ i :=
            ch_diff_deriv hCb0 hCb hw P hP c δ y i (by omega)
        _ = _ := by ring)
    (fun j hj => by
      calc _ ≤ ‖G‖ * (Cj * ch_rho U V y ^ (-((j : ℤ) + 1))) :=
            ch_inner_deriv hCj hU G V y j (by omega)
        _ = _ := by ring)
  have hwn : (0 : ℝ) < w ^ n := pow_pos hw n
  calc _ ≤ _ := key
    _ = 32 * (Cb * Real.exp 3) * Cj * ‖G‖ * ‖δ‖ * (mx_be (P y + c) + mx_be (P y + c + δ)) /
          (ch_rho U V y * w ^ n) := by
        rw [div_eq_mul_inv, mul_inv]; ring

end ChaosF.Proofs

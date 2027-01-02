module

public import VPFPChaos.Tracking.H2.Close.AsmDefs

/-!
# H2 closing, uniform bounds for the fibre operator

Bounds on the fibre gradients and on the velocity Laplacian of a `C²` function `F` on `Pos × Pos`
in terms of uniform bounds on its first and second derivatives. These feed the uniform bound
for `trkH2a_Lu` used in the time-derivative estimate.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface

/-- Iterated derivative of the position slice `x ↦ F (x, v)`. -/
lemma trkH2b_iter_slice_x {F : Pos × Pos → ℝ} (hF : ContDiff ℝ 2 F) (v : Pos) {i : ℕ}
    (hi : i ≤ 2) (x : Pos) :
    iteratedFDeriv ℝ i (fun x' : Pos => F (x', v)) x =
      (iteratedFDeriv ℝ i F (((0 : Pos), v) + ContinuousLinearMap.inl ℝ Pos Pos x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ Pos Pos) := by
  have hshift : (fun x' : Pos => F (x', v)) =
      (fun z : Pos × Pos => F (((0 : Pos), v) + z)) ∘ ContinuousLinearMap.inl ℝ Pos Pos := by
    funext x'
    simp
  have hFs : ContDiff ℝ 2 (fun z : Pos × Pos => F (((0 : Pos), v) + z)) :=
    hF.comp (contDiff_const.add contDiff_id)
  rw [hshift, ContinuousLinearMap.iteratedFDeriv_comp_right (i := i) _ hFs x (by exact_mod_cast hi),
    iteratedFDeriv_comp_add_left (f := F)]

/-- Iterated derivative of the velocity slice `w ↦ F (x, w)`. -/
lemma trkH2b_iter_slice_v {F : Pos × Pos → ℝ} (hF : ContDiff ℝ 2 F) (x : Pos) {i : ℕ}
    (hi : i ≤ 2) (v : Pos) :
    iteratedFDeriv ℝ i (fun w : Pos => F (x, w)) v =
      (iteratedFDeriv ℝ i F ((x, (0 : Pos)) + ContinuousLinearMap.inr ℝ Pos Pos v)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ Pos Pos) := by
  have hshift : (fun w : Pos => F (x, w)) =
      (fun z : Pos × Pos => F ((x, (0 : Pos)) + z)) ∘ ContinuousLinearMap.inr ℝ Pos Pos := by
    funext w
    simp
  have hFs : ContDiff ℝ 2 (fun z : Pos × Pos => F ((x, (0 : Pos)) + z)) :=
    hF.comp (contDiff_const.add contDiff_id)
  rw [hshift, ContinuousLinearMap.iteratedFDeriv_comp_right (i := i) _ hFs v (by exact_mod_cast hi),
    iteratedFDeriv_comp_add_left (f := F)]

/-- The position gradient of a `C²` function with bounded first derivative. -/
lemma trkH2b_gradX_le {F : Pos × Pos → ℝ} (hF : ContDiff ℝ 2 F) {K1 : ℝ}
    (hK1 : ∀ z, ‖iteratedFDeriv ℝ 1 F z‖ ≤ K1) (v x : Pos) :
    ‖gradient (fun x' : Pos => F (x', v)) x‖ ≤ K1 * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ := by
  have hg : ‖gradient (fun x' : Pos => F (x', v)) x‖ =
      ‖iteratedFDeriv ℝ 1 (fun x' : Pos => F (x', v)) x‖ := by
    rw [norm_iteratedFDeriv_one]
    unfold gradient
    exact (InnerProductSpace.toDual ℝ Pos).symm.norm_map _
  rw [hg, trkH2b_iter_slice_x hF v (by norm_num) x]
  have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ 1 F (((0 : Pos), v) + ContinuousLinearMap.inl ℝ Pos Pos x))
    (fun _ : Fin 1 => ContinuousLinearMap.inl ℝ Pos Pos)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hK1 _) (norm_nonneg _))

/-- The velocity gradient of a `C²` function with bounded first derivative. -/
lemma trkH2b_gradV_le {F : Pos × Pos → ℝ} (hF : ContDiff ℝ 2 F) {K1 : ℝ}
    (hK1 : ∀ z, ‖iteratedFDeriv ℝ 1 F z‖ ≤ K1) (x v : Pos) :
    ‖gradient (fun w : Pos => F (x, w)) v‖ ≤ K1 * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ := by
  have hg : ‖gradient (fun w : Pos => F (x, w)) v‖ =
      ‖iteratedFDeriv ℝ 1 (fun w : Pos => F (x, w)) v‖ := by
    rw [norm_iteratedFDeriv_one]
    unfold gradient
    exact (InnerProductSpace.toDual ℝ Pos).symm.norm_map _
  rw [hg, trkH2b_iter_slice_v hF x (by norm_num) v]
  have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ 1 F ((x, (0 : Pos)) + ContinuousLinearMap.inr ℝ Pos Pos v))
    (fun _ : Fin 1 => ContinuousLinearMap.inr ℝ Pos Pos)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hK1 _) (norm_nonneg _))

/-- The velocity Laplacian of a `C²` function with bounded second derivative. -/
lemma trkH2b_lapV_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ Pos)
    {F : Pos × Pos → ℝ} (hF : ContDiff ℝ 2 F) {K2 : ℝ}
    (hK2 : ∀ z, ‖iteratedFDeriv ℝ 2 F z‖ ≤ K2) (x v : Pos) :
    |Laplacian.laplacian (fun w : Pos => F (x, w)) v|
      ≤ (Fintype.card ι : ℝ) * (K2 * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ^ 2) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (v := b)]
  dsimp only
  calc |∑ i, iteratedFDeriv ℝ 2 (fun w : Pos => F (x, w)) v ![b i, b i]|
      ≤ ∑ i, |iteratedFDeriv ℝ 2 (fun w : Pos => F (x, w)) v ![b i, b i]| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, (K2 * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [trkH2b_iter_slice_v hF x (by norm_num) v, ← Real.norm_eq_abs]
        have h1 := ContinuousMultilinearMap.le_opNorm
          ((iteratedFDeriv ℝ 2 F ((x, (0 : Pos)) + ContinuousLinearMap.inr ℝ Pos Pos v)).compContinuousLinearMap
            (fun _ : Fin 2 => ContinuousLinearMap.inr ℝ Pos Pos)) ![b i, b i]
        have h2 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (iteratedFDeriv ℝ 2 F ((x, (0 : Pos)) + ContinuousLinearMap.inr ℝ Pos Pos v))
          (fun _ : Fin 2 => ContinuousLinearMap.inr ℝ Pos Pos)
        have h3 := hK2 ((x, (0 : Pos)) + ContinuousLinearMap.inr ℝ Pos Pos v)
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, b.norm_eq_one, mul_one]
          at h1
        have h4 : ‖(iteratedFDeriv ℝ 2 F ((x, (0 : Pos)) + ContinuousLinearMap.inr ℝ Pos Pos v)).compContinuousLinearMap
            (fun _ : Fin 2 => ContinuousLinearMap.inr ℝ Pos Pos)‖
            ≤ K2 * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ^ 2 := by
          refine h2.trans ?_
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul_of_nonneg_right h3 (by positivity)
        exact h1.trans h4
    _ = (Fintype.card ι : ℝ) * (K2 * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ^ 2) := by
        simp [mul_comm]

/-- Uniform bound of the fibre generator `trkH2a_Lu` of a `C²` phase function. -/
lemma trkH2b_Lu_abs {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ Pos) {ν : ℝ}
    {F : Pos × Pos → ℝ} (hF : ContDiff ℝ 2 F) {K : ℝ}
    (hK1 : ∀ z, ‖iteratedFDeriv ℝ 1 F z‖ ≤ K) (hK2 : ∀ z, ‖iteratedFDeriv ℝ 2 F z‖ ≤ K)
    {M C₀ : ℝ} (e : Pos) (he : ‖e‖ ≤ C₀) (p : Pos × Pos) (hv : ‖p.2‖ ≤ M) :
    |inner ℝ p.2 (gradient (fun x => F (x, p.2)) p.1)
      + inner ℝ e (gradient (fun w => F (p.1, w)) p.2)
      + ν * Laplacian.laplacian (fun w => F (p.1, w)) p.2|
      ≤ M * (K * ‖ContinuousLinearMap.inl ℝ Pos Pos‖)
        + C₀ * (K * ‖ContinuousLinearMap.inr ℝ Pos Pos‖)
        + |ν| * ((Fintype.card ι : ℝ) * (K * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ^ 2)) := by
  have hM : 0 ≤ M := le_trans (norm_nonneg _) hv
  have hC : 0 ≤ C₀ := le_trans (norm_nonneg _) he
  have h1 : |inner ℝ p.2 (gradient (fun x => F (x, p.2)) p.1)|
      ≤ M * (K * ‖ContinuousLinearMap.inl ℝ Pos Pos‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hv (trkH2b_gradX_le hF hK1 p.2 p.1) (norm_nonneg _) hM)
  have h2 : |inner ℝ e (gradient (fun w => F (p.1, w)) p.2)|
      ≤ C₀ * (K * ‖ContinuousLinearMap.inr ℝ Pos Pos‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul he (trkH2b_gradV_le hF hK1 p.1 p.2) (norm_nonneg _) hC)
  have h3 : |ν * Laplacian.laplacian (fun w => F (p.1, w)) p.2|
      ≤ |ν| * ((Fintype.card ι : ℝ) * (K * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ ^ 2)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (trkH2b_lapV_le b hF hK2 p.1 p.2) (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)

/-- The extension term of the weighted test is bounded by `n` times the bound of `u` shifted. -/
lemma trkH2b_ext_abs {n k : ℕ} (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ) (t s : ℝ) {Mu : ℝ}
    (hMu : ∀ z : Phase, |u s z| ≤ Mu) (z : Fin n → Phase) :
    |trkH2_extPhi (n := n) k u mfun t s z| ≤ (n : ℝ) * (Mu + |mfun t|) := by
  have hMu0 : 0 ≤ Mu := le_trans (abs_nonneg _) (hMu 0)
  unfold trkH2_extPhi
  calc |∑ j : Fin n, (if k ≤ (j : ℕ) then u s (z j) - mfun t else 0)|
      ≤ ∑ j : Fin n, |if k ≤ (j : ℕ) then u s (z j) - mfun t else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin n, (Mu + |mfun t|) := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs with h
        · exact (abs_sub _ _).trans (add_le_add (hMu _) le_rfl)
        · simp only [abs_zero]
          exact add_nonneg hMu0 (abs_nonneg _)
    _ = (n : ℝ) * (Mu + |mfun t|) := by simp [mul_add]

/-- The weighted test is bounded uniformly on `[0,t]` in terms of the bound of `u`. -/
lemma trkH2b_wt_abs {n k : ℕ} (hk : k ≤ n) {ψ : (Fin k → Phase) → ℝ} {Cψ : ℝ}
    (hCψ : ∀ x, ‖ψ x‖ ≤ Cψ) (hC0 : 0 ≤ Cψ) (u : ℝ → Phase → ℝ) (mfun : ℝ → ℝ) (t α s : ℝ)
    {Mu : ℝ} (hMu : ∀ z : Phase, |u s z| ≤ Mu) (z : Fin n → Phase) :
    |trkH2_weightedTest (n := n) hk ψ u mfun t α s z|
      ≤ Cψ * Real.exp (|α| * ((n : ℝ) * (Mu + |mfun t|))) := by
  unfold trkH2_weightedTest trkH2_psiPre
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hpsi : |ψ (trkH2_sub hk z)| ≤ Cψ := by
    have h := hCψ (trkH2_sub hk z)
    rw [Real.norm_eq_abs] at h
    exact h
  have hexp : Real.exp (α * trkH2_extPhi (n := n) k u mfun t s z)
      ≤ Real.exp (|α| * ((n : ℝ) * (Mu + |mfun t|))) := by
    apply Real.exp_le_exp.mpr
    have h := trkH2b_ext_abs (n := n) (k := k) u mfun t s hMu z
    calc α * trkH2_extPhi (n := n) k u mfun t s z
        ≤ |α * trkH2_extPhi (n := n) k u mfun t s z| := le_abs_self _
      _ = |α| * |trkH2_extPhi (n := n) k u mfun t s z| := abs_mul _ _
      _ ≤ |α| * ((n : ℝ) * (Mu + |mfun t|)) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
  exact mul_le_mul hpsi hexp (Real.exp_pos _).le hC0

end VPFPChaos.Tracking.H2.Close

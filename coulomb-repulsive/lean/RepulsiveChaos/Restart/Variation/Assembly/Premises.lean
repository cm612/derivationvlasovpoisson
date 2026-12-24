module
public import RepulsiveChaos.Restart.Variation.SignedFibre

/-! Section C of the plan `VariationAssemblySplit.lean`: abstract deterministic premises of VT5 / VT6.
Pure estimates on finite sums; no library objects beyond `gradGram`. -/

@[expose] public section
namespace RepulsiveChaos.VariationAssembly
open MeasureTheory Set
open Classical

/-- (VC1) Sup premise of VT5 (column sum). -/
theorem signed_sup_bound {N : ℕ} (g : Phase → Phase → Phase →L[ℝ] ℝ) (I : Phase → Phase → ℝ) (Z : Config N)
    (Bg Rw Cm : ℝ) (hBg : 0 ≤ Bg) (hCm : 0 ≤ Cm) (hsym : ∀ z z', I z z' = I z' z) (hI0 : ∀ z z', 0 ≤ I z z')
    (hg : ∀ z z', ‖g z z'‖ ≤ Bg*I z z') (S₀ S Ic : Finset (Fin N)) (hS : S ⊆ S₀)
    (c : Fin N → Phase) (hc : ∀ i ∈ S₀, ‖c i‖ ≤ Cm)
    (hrows : ∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), I (Z i) (Z j)) ≤ Rw)
    (j : Fin N) (hj : j ∈ S) (hjI : j ∉ Ic) :
    |∑ i ∈ Ic ∩ S, g (Z i) (Z j) (c i)| ≤ Bg*Cm*Rw := by
  have hsub : Ic ∩ S ⊆ S₀.filter (fun i => i ≠ j) := by
    intro i hi
    rw [Finset.mem_inter] at hi
    rw [Finset.mem_filter]
    refine ⟨hS hi.2, ?_⟩
    rintro rfl
    exact hjI hi.1
  have hrow : ∑ i ∈ S₀.filter (fun i => i ≠ j), I (Z i) (Z j) ≤ Rw := by
    have h := hrows j (hS hj)
    calc ∑ i ∈ S₀.filter (fun i => i ≠ j), I (Z i) (Z j)
        = ∑ i ∈ S₀.filter (fun i => i ≠ j), I (Z j) (Z i) :=
          Finset.sum_congr rfl (fun i _ => hsym _ _)
      _ ≤ Rw := h
  have hterm : ∀ i ∈ Ic ∩ S, |g (Z i) (Z j) (c i)| ≤ Bg*I (Z i) (Z j)*Cm := by
    intro i hi
    have hiS₀ : i ∈ S₀ := hS (Finset.mem_inter.1 hi).2
    calc |g (Z i) (Z j) (c i)| = ‖g (Z i) (Z j) (c i)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖g (Z i) (Z j)‖ * ‖c i‖ := (g (Z i) (Z j)).le_opNorm (c i)
      _ ≤ (Bg*I (Z i) (Z j)) * Cm :=
          mul_le_mul (hg _ _) (hc i hiS₀) (norm_nonneg _) (mul_nonneg hBg (hI0 _ _))
  calc |∑ i ∈ Ic ∩ S, g (Z i) (Z j) (c i)| ≤ ∑ i ∈ Ic ∩ S, |g (Z i) (Z j) (c i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Ic ∩ S, Bg*I (Z i) (Z j)*Cm := Finset.sum_le_sum hterm
    _ = (Bg*Cm) * ∑ i ∈ Ic ∩ S, I (Z i) (Z j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ (Bg*Cm) * ∑ i ∈ S₀.filter (fun i => i ≠ j), I (Z i) (Z j) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hI0 _ _)) (mul_nonneg hBg hCm)
    _ ≤ (Bg*Cm) * Rw := mul_le_mul_of_nonneg_left hrow (mul_nonneg hBg hCm)
    _ = Bg*Cm*Rw := by ring

/-- (VC2) Variance premise of VT5. -/
theorem gram_variance_bound {N : ℕ} (μ : Measure Phase) (g : Phase → Phase → Phase →L[ℝ] ℝ) (Z : Config N)
    (S₀ S Ic : Finset (Fin N)) (hS : S ⊆ S₀) (c : Fin N → Phase) (Qs Gr : ℝ)
    (hQ : (∑ i ∈ S₀, ‖c i‖^2) ≤ Qs) (hGr : 0 ≤ Gr)
    (hG : ∀ i ∈ S₀, (∑ i' ∈ S₀, gradGram N μ g (Z i) (Z i')) ≤ Gr) :
    (∑ i ∈ Ic ∩ S, ‖c i‖^2*∑ i' ∈ Ic ∩ S, gradGram N μ g (Z i) (Z i')) ≤ Qs*Gr := by
  have hsub : Ic ∩ S ⊆ S₀ := Finset.inter_subset_right.trans hS
  have hinner : ∀ i ∈ Ic ∩ S, (∑ i' ∈ Ic ∩ S, gradGram N μ g (Z i) (Z i')) ≤ Gr := by
    intro i hi
    have hiS₀ : i ∈ S₀ := hsub hi
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i' _ _ => gradGram_nonneg μ g (Z i) (Z i'))).trans (hG i hiS₀)
  calc (∑ i ∈ Ic ∩ S, ‖c i‖^2*∑ i' ∈ Ic ∩ S, gradGram N μ g (Z i) (Z i'))
      ≤ ∑ i ∈ Ic ∩ S, ‖c i‖^2*Gr :=
        Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hinner i hi) (sq_nonneg _))
    _ ≤ ∑ i ∈ S₀, ‖c i‖^2*Gr :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => mul_nonneg (sq_nonneg _) hGr)
    _ = (∑ i ∈ S₀, ‖c i‖^2)*Gr := by rw [Finset.sum_mul]
    _ ≤ Qs*Gr := mul_le_mul_of_nonneg_right hQ hGr

/-- (VC3) Sup premise of VT6. -/
theorem pos_sup_bound {N : ℕ} (M' : Phase → Phase → ℝ → ℝ) (I : Phase → Phase → ℝ) (Z : Config N)
    (Bl Rw Wm : ℝ) (hBl : 0 ≤ Bl) (hWm : 0 ≤ Wm) (hsym : ∀ z z', I z z' = I z' z) (hI0 : ∀ z z', 0 ≤ I z z')
    (hM : ∀ z z' (s : ℝ), 0 ≤ s → M' z z' s ≤ Bl*s*I z z') (hM0 : ∀ z z' s, 0 ≤ M' z z' s)
    (S₀ S Ic : Finset (Fin N)) (hS : S ⊆ S₀) (wt : Fin N → ℝ) (hwt0 : ∀ i, 0 ≤ wt i) (hwt : ∀ i ∈ S₀, wt i ≤ Wm)
    (hrows : ∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), I (Z i) (Z j)) ≤ Rw)
    (j : Fin N) (hj : j ∈ S) (hjI : j ∉ Ic) :
    ∑ i ∈ Ic ∩ S, M' (Z i) (Z j) (wt i) ≤ Bl*Wm*Rw := by
  have hsub : Ic ∩ S ⊆ S₀.filter (fun i => i ≠ j) := by
    intro i hi
    rw [Finset.mem_inter] at hi
    rw [Finset.mem_filter]
    refine ⟨hS hi.2, ?_⟩
    rintro rfl
    exact hjI hi.1
  have hrow : ∑ i ∈ S₀.filter (fun i => i ≠ j), I (Z i) (Z j) ≤ Rw := by
    have h := hrows j (hS hj)
    calc ∑ i ∈ S₀.filter (fun i => i ≠ j), I (Z i) (Z j)
        = ∑ i ∈ S₀.filter (fun i => i ≠ j), I (Z j) (Z i) :=
          Finset.sum_congr rfl (fun i _ => hsym _ _)
      _ ≤ Rw := h
  have hterm : ∀ i ∈ Ic ∩ S, M' (Z i) (Z j) (wt i) ≤ Bl*Wm*I (Z i) (Z j) := by
    intro i hi
    have hiS₀ : i ∈ S₀ := hS (Finset.mem_inter.1 hi).2
    calc M' (Z i) (Z j) (wt i) ≤ Bl*(wt i)*I (Z i) (Z j) := hM _ _ _ (hwt0 i)
      _ ≤ Bl*Wm*I (Z i) (Z j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hwt i hiS₀) hBl) (hI0 _ _)
  calc ∑ i ∈ Ic ∩ S, M' (Z i) (Z j) (wt i) ≤ ∑ i ∈ Ic ∩ S, Bl*Wm*I (Z i) (Z j) :=
        Finset.sum_le_sum hterm
    _ = (Bl*Wm) * ∑ i ∈ Ic ∩ S, I (Z i) (Z j) := by
        rw [Finset.mul_sum]
    _ ≤ (Bl*Wm) * ∑ i ∈ S₀.filter (fun i => i ≠ j), I (Z i) (Z j) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hI0 _ _)) (mul_nonneg hBl hWm)
    _ ≤ (Bl*Wm) * Rw := mul_le_mul_of_nonneg_left hrow (mul_nonneg hBl hWm)
    _ = Bl*Wm*Rw := by ring

/-- (VC4) Mean premise of VT6. -/
theorem pos_mean_bound {N : ℕ} (hN : 0 < N) (μ : Measure Phase) (M' : Phase → Phase → ℝ → ℝ) (Z : Config N)
    (Bl m K₀ ell Qs : ℝ) (hBl : 0 ≤ Bl) (hm : 0 ≤ m) (hell : 0 < ell)
    (hM : ∀ z (s : ℝ), 0 ≤ s → (∫ w, M' z w s ∂μ) ≤ Bl*s^2*m/N) (hM0 : ∀ z z' s, 0 ≤ M' z z' s)
    (S₀ S Ic : Finset (Fin N)) (hS : S ⊆ S₀) (x : Fin N → ℝ) (hx : ∀ i, 0 ≤ x i) (hK₀ : 0 ≤ K₀)
    (hQ : (∑ i ∈ S₀, (x i)^2) ≤ Qs) :
    (∑ i ∈ Ic ∩ S, ∫ w, M' (Z i) w (K₀*x i/ell) ∂μ)*(N:ℝ) ≤ Bl*m*(K₀/ell)^2*Qs := by
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hnn : ∀ i, 0 ≤ ∫ w, M' (Z i) w (K₀*x i/ell) ∂μ :=
    fun i => integral_nonneg (fun w => hM0 _ _ _)
  have hterm : ∀ i ∈ S₀, ∫ w, M' (Z i) w (K₀*x i/ell) ∂μ ≤ Bl*m*(K₀/ell)^2*(x i)^2/N := by
    intro i _
    have h := hM (Z i) (K₀*x i/ell) (div_nonneg (mul_nonneg hK₀ (hx i)) hell.le)
    calc (∫ w, M' (Z i) w (K₀*x i/ell) ∂μ) ≤ Bl*(K₀*x i/ell)^2*m/N := h
      _ = Bl*m*(K₀/ell)^2*(x i)^2/N := by ring
  have hsub : Ic ∩ S ⊆ S₀ := Finset.inter_subset_right.trans hS
  have hC0 : 0 ≤ Bl*m*(K₀/ell)^2 := mul_nonneg (mul_nonneg hBl hm) (sq_nonneg _)
  have hfin : (∑ i ∈ Ic ∩ S, ∫ w, M' (Z i) w (K₀*x i/ell) ∂μ) ≤ Bl*m*(K₀/ell)^2/N*Qs := by
    calc (∑ i ∈ Ic ∩ S, ∫ w, M' (Z i) w (K₀*x i/ell) ∂μ)
        ≤ ∑ i ∈ S₀, ∫ w, M' (Z i) w (K₀*x i/ell) ∂μ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hnn i)
      _ ≤ ∑ i ∈ S₀, Bl*m*(K₀/ell)^2*(x i)^2/N := Finset.sum_le_sum hterm
      _ = Bl*m*(K₀/ell)^2/N * ∑ i ∈ S₀, (x i)^2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ Bl*m*(K₀/ell)^2/N * Qs :=
          mul_le_mul_of_nonneg_left hQ (div_nonneg hC0 hN0.le)
  calc (∑ i ∈ Ic ∩ S, ∫ w, M' (Z i) w (K₀*x i/ell) ∂μ)*(N:ℝ)
      ≤ (Bl*m*(K₀/ell)^2/N*Qs)*(N:ℝ) := mul_le_mul_of_nonneg_right hfin hN0.le
    _ = Bl*m*(K₀/ell)^2*Qs := by field_simp

end RepulsiveChaos.VariationAssembly

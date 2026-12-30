module

public import RieszChaos.Information.PosteriorMeasure

@[expose] public section

namespace RieszChaos.ProofsB

open Filter

set_option maxHeartbeats 100000 in
/-- Cauchy–Schwarz bounds the quadratic form by the Frobenius norm and the
squared Euclidean norm of the input. -/
private theorem mixture_quad_hs {ell : ℕ} (A : Matrix (Fin ell) (Fin ell) ℝ)
    (v : ParameterSpace ell) :
    (matrixQuad A v) ^ 2 ≤ matrixHSSq A * (∑ i, (v i) ^ 2) ^ 2 := by
  have H := Finset.sum_mul_sq_le_sq_mul_sq
    (s := (Finset.univ : Finset (Fin ell × Fin ell)))
    (f := fun p => A p.1 p.2) (g := fun p => v p.1 * v p.2)
  simp only [Fintype.sum_prod_type] at H
  have h₁ : matrixQuad A v = ∑ i, ∑ j, A i j * (v i * v j) := by
    unfold matrixQuad
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have h₂ : (∑ i : Fin ell, ∑ j : Fin ell, (v i * v j) ^ 2) = (∑ i, (v i) ^ 2) ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum]
    rw [← Finset.sum_mul, sq]
  rw [h₂] at H
  rw [h₁]
  exact H

set_option maxHeartbeats 100000 in
/-- A Hilbert–Schmidt perturbation of size at most `c / 2` preserves a lower
spectral bound of `c / 2` and increases the upper bound by `c / 2`. -/
theorem varSup_spectral_hs_stable {ell : ℕ} (A H : Matrix (Fin ell) (Fin ell) ℝ)
    {c C : ℝ} (hc : 0 < c) (hs : matrixSpectralBounds c C H)
    (hh : matrixHSSq (A - H) ≤ (c / 2) ^ 2) :
    matrixSpectralBounds (c / 2) (C + c / 2) A := by
  have hdiff (v : ParameterSpace ell) :
      |matrixQuad A v - matrixQuad H v| ≤ (c / 2) * (∑ i, (v i) ^ 2) := by
    have hd : matrixQuad (A - H) v = matrixQuad A v - matrixQuad H v := by
      simp only [matrixQuad, Matrix.sub_apply, Finset.mul_sum, sub_mul, mul_sub, Finset.sum_sub_distrib]
    have h := (mixture_quad_hs (A - H) v).trans (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
    rw [hd, ← mul_pow, ← sq_abs (matrixQuad A v - matrixQuad H v)] at h
    have hnn : 0 ≤ (c / 2) * (∑ i, (v i) ^ 2) := by positivity
    exact (sq_le_sq₀ (abs_nonneg _) hnn).mp h
  constructor
  · intro v
    have h := (abs_le.mp (hdiff v)).1
    have g := hs.1 v
    rw [matrixQuad_smul_one] at g ⊢
    nlinarith
  · intro v
    have h := (abs_le.mp (hdiff v)).2
    have g := hs.2 v
    rw [matrixQuad_smul_one] at g ⊢
    nlinarith

set_option maxHeartbeats 100000 in
/-- Summing the squared entrywise errors over the score coordinates bounds the
squared Hilbert–Schmidt error. -/
private theorem mixture_hs_bound {ell : ℕ} (A B : Matrix (Fin ell) (Fin ell) ℝ)
    (K C m N : ℝ) (hC : 0 ≤ C) (hN : 0 < N)
    (hell : (ell : ℝ) ≤ K * m ^ 6)
    (hentry : ∀ i j, |A i j - B i j| ≤ C * m ^ 18 / N) :
    matrixHSSq (A - B) ≤ (K * C * m ^ 24 / N) ^ 2 := by
  let E := C * m ^ 18 / N
  have hE : 0 ≤ E := by unfold E; positivity
  calc
    _ = ∑ i : Fin ell, ∑ j : Fin ell, (A i j - B i j) ^ 2 := by
      simp only [matrixHSSq, Matrix.sub_apply]
    _ ≤ ∑ _i : Fin ell, ∑ _j : Fin ell, E ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hentry i j) 2
    _ = (ell : ℝ) ^ 2 * E ^ 2 := by simp; ring
    _ ≤ (K * m ^ 6) ^ 2 * E ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hell 2) (sq_nonneg _)
    _ = _ := by unfold E; ring

set_option maxHeartbeats 100000 in
/-- The squared mixture error tends to zero uniformly over the meshes allowed
by the posterior bound. -/
theorem varSup_mixture_scale (K C : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10000) →
      ∀ {ell : ℕ}, (ell : ℝ) ≤ K * (m : ℝ) ^ 6 →
      ∀ (A H : Matrix (Fin ell) (Fin ell) ℝ),
      (∀ i j, |A i j - H i j| ≤ C * (m : ℝ) ^ 18 / N) → matrixHSSq (A - H) ≤ ε := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((K * C) ^ 2 / ε)
  filter_upwards [eventually_ge_atTop (max 2 N₀)] with N hN
  intro m hmesh ell hell A H herr
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN0 : (0 : ℝ)<N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hmp : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hbd : (m : ℝ) ^ 48 ≤ N := by
    calc
      _ ≤ ((N : ℝ) ^ ((1 : ℝ) / 10000)) ^ 48 := pow_le_pow_left₀ hmp hmesh _
      _ = (N : ℝ) ^ ((48 : ℝ) / 10000) := by rw [← Real.rpow_mul_natCast hN0.le]; norm_num
      _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans_eq (Real.rpow_one _)
  have hcost := mixture_hs_bound A H K C m N hC hN0 hell herr
  refine hcost.trans ?_
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hN0)).mpr
  have h1 : (K * C) ^ 2 ≤ ε * N := by
    have hNN : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast ((le_max_right 2 N₀).trans hN)
    have hh := hN₀.trans hNN
    exact (div_le_iff₀ hε).mp hh |>.trans_eq (by ring)
  have h2 := mul_le_mul_of_nonneg_left hbd (pow_nonneg (mul_nonneg hK hC) 2)
  have h3 := mul_le_mul_of_nonneg_right h1 hN0.le
  calc
    _ = (K * C) ^ 2 * (m : ℝ) ^ 48 := by ring
    _ ≤ (K * C) ^ 2 * N := h2
    _ ≤ _ := h3.trans_eq (by ring)

end RieszChaos.ProofsB

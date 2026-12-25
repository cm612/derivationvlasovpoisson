module

public import ChaosF.Section7.Proofs.OutAffineShift

/-! # Geometry of the corrected affine projections -/

@[expose] public section

namespace ChaosF.Proofs

open Set

theorem out_affine_geom {n : ℕ} (hn : 0 < n) (X F : ℝ → Fin n → Pos)
    (a t : ℝ) (y w : Pos) (e : Fin 6 → Pos) (he : ∀ j, ‖e j‖ = 1)
    (hax : ∀ (x : Pos) (r : ℝ), 0 ≤ r → (∀ j, inner ℝ (e j) x ≤ r) → ‖x‖ ≤ 3 * r)
    {A M : ℝ} (hG : out_affine_G F a t ∈ Icc 0 A)
    (hb : ‖((n : ℝ)⁻¹ • ∑ i, X t i) - (y + (t - a) • w)‖ ≤ A)
    (hdiam : ∀ i l, ‖X t i - X t l‖ ≤ M) :
    let p := fun j i => out_affine_proj X F a y w (e j) i t
    (∀ j, ∃ i, p j i ≤ 2 * A) ∧
    (∀ j i, p j i ≤ M + 2 * A) ∧
    (∀ R : ℝ, 0 ≤ R → (∀ j i, p j i ≤ R) → ∀ i,
      ‖X t i - (y + (t - a) • w)‖ ≤ 3 * R ∧ ∀ j, |p j i| ≤ 3 * R + A) ∧
    ∀ j i l, p j i - p j l ≤ ‖X t i - X t l‖ := by
  intro p
  let c := y + (t - a) • w
  let G := out_affine_G F a t
  have hnorm (j : Fin 6) (z : Pos) : |inner ℝ (e j) z| ≤ ‖z‖ := by
    simpa only [he j, one_mul] using abs_real_inner_le_norm (e j) z
  have hp (j : Fin 6) (i : Fin n) : p j i = inner ℝ (e j) (X t i - c) + G := rfl
  have hdiff (j : Fin 6) (i l : Fin n) : p j i - p j l ≤ ‖X t i - X t l‖ := by
    have hd : p j i - p j l = inner ℝ (e j) (X t i - X t l) := by
      simp only [hp, inner_sub_right]
      ring
    rw [hd]
    exact (le_abs_self _).trans (hnorm j _)
  have hsmall (j : Fin 6) : ∃ i, p j i ≤ 2 * A := by
    by_contra! h
    have hN : (0 : ℝ) < n := by exact_mod_cast hn
    have hmean : (n : ℝ)⁻¹ * (∑ i, inner ℝ (e j) (X t i)) - inner ℝ (e j) c ≤ A := by
      have h' := (le_abs_self (inner ℝ (e j) ((n : ℝ)⁻¹ • (∑ i, X t i) - c))).trans
        ((hnorm j _).trans hb)
      rw [inner_sub_right, real_inner_smul_right, inner_sum] at h'
      exact h'
    have hsum := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin n)))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun i _ => h i)
    simp only [hp, inner_sub_right, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hm : (n : ℝ) * ((n : ℝ)⁻¹ * (∑ i, inner ℝ (e j) (X t i))) =
        ∑ i, inner ℝ (e j) (X t i) := by rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]
    have hmean' := mul_le_mul_of_nonneg_left hmean hN.le
    rw [mul_sub, hm] at hmean'
    linarith only [hsum, hmean', mul_le_mul_of_nonneg_left hG.2 hN.le]
  refine ⟨hsmall, ?_, ?_, hdiff⟩
  · intro j i
    obtain ⟨l, hl⟩ := hsmall j
    linarith only [(hdiff j i l).trans (hdiam i l), hl]
  · intro R hR hR' i
    have hx : ‖X t i - c‖ ≤ 3 * R := by
      refine hax _ R hR fun j => ?_
      have h := hR' j i
      rw [hp] at h
      exact (le_add_of_nonneg_right hG.1).trans h
    refine ⟨hx, fun j => ?_⟩
    rw [hp]
    exact (abs_add_le _ _).trans (add_le_add ((hnorm j _).trans hx)
      (by unfold G; rw [abs_of_nonneg hG.1]; exact hG.2))

end ChaosF.Proofs

module

public import ChaosF.Section7.Proofs.PthThirdPacking

@[expose] public section

namespace ChaosF.Proofs

/-- Select a closest source in each nonempty row and use the ball count on those representatives. -/
theorem pth_third_closest {N : ℕ} (hN : 2 ≤ N) (S : Finset (Fin N × Fin N))
    (K : Fin N × Fin N → Finset (Fin N)) (X : Fin N → Pos)
    (T : Fin N × Fin N → Fin N → ℝ) (d M Λ : ℝ) (hd : 0 < d) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ)
    (hn : ∀ e k, 0 ≤ T e k) (ht : ∀ e ∈ S, ∑ k ∈ K e, T e k ≤ Λ)
    (hc : ∀ x : Pos, ((S.filter fun e => ∃ k ∈ K e, ‖X k - x‖ ≤ d).card : ℝ) ≤ M)
    (x : Pos) :
    (∑ e ∈ S, ∑ k ∈ K e, T e k * ((max d ‖X k - x‖) ^ 3)⁻¹) ≤
      Λ * (10000 * M * logScale N / d ^ 3) := by
  classical
  let A := S.filter (fun e => (K e).Nonempty)
  let D (k : Fin N) := ‖X k - x‖
  let f (k : Fin N) := ((max d (D k)) ^ 3)⁻¹
  let c (e : Fin N × Fin N) : Fin N :=
    if he : (K e).Nonempty then Classical.choose (Finset.exists_min_image (K e) D he) else e.1
  have hc_min (e) (he : e ∈ A) : c e ∈ K e ∧ ∀ k ∈ K e, D (c e) ≤ D k := by
    have he' := (Finset.mem_filter.mp he).2
    simpa only [c, dite_eq_left he'] using
      Classical.choose_spec (Finset.exists_min_image (K e) D he')
  have hc_count (y : Pos) : ((A.filter fun e => ‖X (c e) - y‖ ≤ d).card : ℝ) ≤ M := by
    have hb : A.filter (fun e => ‖X (c e) - y‖ ≤ d) ⊆
        S.filter (fun e => ∃ k ∈ K e, ‖X k - y‖ ≤ d) := by
      intro e he
      obtain ⟨he, hy⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, c e, (hc_min e he).1, hy⟩
    exact (by exact_mod_cast Finset.card_le_card hb : (_ : ℝ) ≤ _).trans (hc y)
  have hbound (e) (he : e ∈ A) : (∑ k ∈ K e, T e k * f k) ≤ Λ * f (c e) := by
    have hf : 0 < max d (D (c e)) := hd.trans_le (le_max_left _ _)
    calc
      _ ≤ ∑ k ∈ K e, T e k * f (c e) := by
        refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hn e k)
        exact inv_anti₀ (pow_pos hf _) (pow_le_pow_left₀ hf.le
          (max_le_max le_rfl ((hc_min e he).2 k hk)) _)
      _ = (∑ k ∈ K e, T e k) * f (c e) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (ht e (Finset.mem_filter.mp he).1) (by
        unfold f
        positivity)
  calc
    _ = ∑ e ∈ A, ∑ k ∈ K e, T e k * f k := by
      unfold A
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : (K e).Nonempty
      · simp [he, f, D]
      · have he₀ := Finset.not_nonempty_iff_eq_empty.mp he
        simp [he₀]
    _ ≤ ∑ e ∈ A, Λ * f (c e) := Finset.sum_le_sum hbound
    _ = Λ * ∑ e ∈ A, f (c e) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pth_third_packing hN (fun e => X (c e)) A d M hd hM hc_count x) hΛ

end ChaosF.Proofs

module

public import RieszChaos.Information.PosteriorMeasure

@[expose] public section

namespace RieszChaos.ProofsB

open Filter

/-- The contribution from the smallest encounter scale survives a uniformly
bounded Hilbert–Schmidt perturbation. -/
theorem varSup_scale_gap {α : ℝ} (hα : 2 < α ∧ α < 3)
    (a b M : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ {ell : ℕ}
      (J H : Matrix (Fin ell) (Fin ell) ℝ) (s : Finset (Fin ell × Fin ell)),
        a*(m:ℝ)^10 ≤ s.card → (∀ p ∈ s, b*(m:ℝ)^(α-7) ≤ |J p.1 p.2|) →
        matrixHSSq (H-J) ≤ M → (a*b^2/4)*(m:ℝ)^(2*(α-2)) ≤ matrixHSSq H := by
  have hab : 0 < a*b^2 := mul_pos ha (sq_pos_of_pos hb)
  have he : 0 < 2*(α-2) := by linarith [hα.1]
  have htop : Tendsto (fun m : ℕ => (m:ℝ)^(2*(α-2))) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧ 4*M/(a*b^2) ≤ (m:ℝ)^(2*(α-2)) :=
    (eventually_ge_atTop 1).and (htop.eventually (eventually_ge_atTop _))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hev
  refine ⟨m₀, fun m hm ell J H s hcard hJ hclose => ?_⟩
  obtain ⟨hm1, hM⟩ := hm₀ m hm
  have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let w := b*(m:ℝ)^(α-7)
  have hw : 0 ≤ w := mul_nonneg hb.le (Real.rpow_nonneg hmpos.le _)
  have hpower : a*(m:ℝ)^10*w^2 = (a*b^2)*(m:ℝ)^(2*(α-2)) := by
    unfold w
    rw [mul_pow, ← Real.rpow_natCast (m:ℝ) 10, ← Real.rpow_natCast ((m:ℝ)^(α-7)) 2,
      ← Real.rpow_mul hmpos.le]
    calc
      _ = (a*b^2)*((m:ℝ)^(10:ℝ)*(m:ℝ)^((α-7)*2)) := by ring
      _ = _ := by rw [← Real.rpow_add hmpos]; congr 2; ring
  have hsum : (a*b^2)*(m:ℝ)^(2*(α-2)) ≤ matrixHSSq J := by
    calc
      _ = a*(m:ℝ)^10*w^2 := hpower.symm
      _ ≤ (s.card:ℝ)*w^2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = ∑ _p ∈ s, w^2 := by simp [Finset.sum_const,nsmul_eq_mul]
      _ ≤ ∑ p ∈ s, (J p.1 p.2)^2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        simpa only [sq_abs] using pow_le_pow_left₀ hw (hJ p hp) 2
      _ ≤ ∑ p : Fin ell × Fin ell, (J p.1 p.2)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = _ := by rw [Fintype.sum_prod_type, matrixHSSq]
  have htriangle : matrixHSSq J ≤ 2 * (matrixHSSq H + matrixHSSq (H-J)) := by
    unfold matrixHSSq
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [Matrix.sub_apply]
    nlinarith [sq_nonneg (2*H i j - J i j)]
  have hthreshold := (div_le_iff₀ hab).mp hM
  nlinarith only [hsum, htriangle, hclose, hthreshold]

end RieszChaos.ProofsB

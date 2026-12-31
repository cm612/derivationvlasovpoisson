module

public import RieszChaos.ProofsB.Cut.SymbolLogJets

@[expose] public section
namespace RieszChaos.ProofsB

theorem cut_symbol_fractional_jet {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hp : UniformPolynomialLogDerivativeBounds T f) (n : ℕ)
    {l : ℝ} (hl : 0 < l) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (f t) z‖ ≤ A * (f t z)^(1-l) := by
  obtain ⟨k,C,hC,H⟩ := cut_symbol_density_jets hf hp n
  obtain ⟨N,hN⟩ := exists_nat_gt ((k:ℝ)/l)
  obtain ⟨M,hM,B⟩ := hf.schwartz.bound 0 N
  refine ⟨C*M^l,by positivity,?_⟩
  intro t ht z
  have hz := one_le_japaneseBracket z
  have hpz := hf.positive t ht z
  have hb : japaneseBracket z^N * f t z ≤ M := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos hpz] using B t ht z
  have hL : japaneseBracket z^k * (f t z)^l ≤ M^l := by
    have hbr : 0 ≤ japaneseBracket z := zero_le_one.trans hz
    have h := Real.rpow_le_rpow (by positivity) hb hl.le
    rw [Real.mul_rpow (pow_nonneg hbr _) hpz.le, ← Real.rpow_natCast_mul hbr] at h
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hpz.le l)) h
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hz ((div_lt_iff₀ hl).mp hN).le
  refine (H t ht z).trans ?_
  calc
    _ = C * (japaneseBracket z^k * (f t z)^l) * (f t z)^(1-l) := by
      rw [mul_assoc C, mul_assoc, mul_assoc (japaneseBracket z^k), ← Real.rpow_add hpz, show l + (1-l) = 1 by ring,
        Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hC) (by positivity)

end RieszChaos.ProofsB

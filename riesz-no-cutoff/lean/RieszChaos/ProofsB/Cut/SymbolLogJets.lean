module

public import RieszChaos.Estimates.MicroDefs
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
namespace RieszChaos.ProofsB

open Set

theorem cut_symbol_log_jets {T : ℝ} {f : ℝ → Phase → ℝ}
    (hp : UniformPolynomialLogDerivativeBounds T f) (n : ℕ) :
    ∃ k : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i (fun w => Real.log (f t w)) z‖ ≤ (C * japaneseBracket z ^ k)^i := by
  choose k B hB H using fun j => hp.bound (j+1) (Nat.succ_pos j)
  let K := ∑ j ∈ Finset.range n, k j
  let C := 1 + ∑ j ∈ Finset.range n, B j
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hB j)
  refine ⟨K,C,hC,?_⟩
  rintro t ht z (_|j) hi hj
  · omega
  have hmem : j ∈ Finset.range n := Finset.mem_range.mpr hj
  have hK : k j ≤ K := Finset.single_le_sum (fun i _ => Nat.zero_le (k i)) hmem
  have hb : B j ≤ C := (Finset.single_le_sum (fun i _ => hB i) hmem).trans
    (le_add_of_nonneg_left zero_le_one)
  have hz := one_le_japaneseBracket z
  exact (H j t ht z).trans ((mul_le_mul hb (pow_le_pow_right₀ hz hK)
    (pow_nonneg (zero_le_one.trans hz) _) (zero_le_one.trans hC)).trans
    (le_self_pow₀ (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hz)) (by omega)))

theorem cut_symbol_density_jets {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hp : UniformPolynomialLogDerivativeBounds T f) (n : ℕ) :
    ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (f t) z‖ ≤ C * japaneseBracket z^k * f t z := by
  obtain ⟨k,C,hC,H⟩ := cut_symbol_log_jets hp n
  refine ⟨k*n,(n.factorial : ℝ)*C^n,by positivity,?_⟩
  intro t ht z
  let g := fun w => Real.log (f t w)
  have he : Real.exp ∘ g = f t := funext fun w => Real.exp_log (hf.positive t ht w)
  have hexp (j : ℕ) (_ : j ≤ n) : ‖iteratedFDeriv ℝ j Real.exp (g z)‖ ≤ f t z := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      show g z = Real.log (f t z) from rfl, Real.exp_log (hf.positive t ht z),
      Real.norm_eq_abs, abs_of_pos (hf.positive t ht z)]
  have h := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := n) (N := (⊤ : ℕ∞))
    (g := Real.exp) (f := g) Real.contDiff_exp (hf.log_contDiff t ht) (by simp) z
    (C := f t z) (D := C * japaneseBracket z ^ k) hexp (H t ht z)
  rw [he, mul_pow, ← pow_mul] at h
  exact h.trans_eq (by ring)

end RieszChaos.ProofsB

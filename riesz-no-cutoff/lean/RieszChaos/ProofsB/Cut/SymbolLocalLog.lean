module

public import RieszChaos.ProofsB.Cut.SymbolLogJets
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace RieszChaos.ProofsB
open Set

theorem cut_symbol_bracket_shift {x y : Phase} (hy : ‖y-x‖ ≤ 1) :
    japaneseBracket y ≤ 4*japaneseBracket x := by
  have hx : ‖y.1‖ ≤ 1 + ‖x.1‖ := by
    have h := (norm_fst_le (y-x)).trans hy
    exact (norm_le_norm_sub_add y.1 x.1).trans (add_le_add h le_rfl)
  have hv : ‖y.2‖ ≤ 1 + ‖x.2‖ := by
    have h := (norm_snd_le (y-x)).trans hy
    exact (norm_le_norm_sub_add y.2 x.2).trans (add_le_add h le_rfl)
  rw [← sq_le_sq₀ (japaneseBracket_pos y).le (by positivity [japaneseBracket_pos x]),
    mul_pow,japaneseBracket_sq,japaneseBracket_sq]
  unfold phaseNormSq
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hx 2,pow_le_pow_left₀ (norm_nonneg _) hv 2,
    sq_nonneg (‖x.1‖-1),sq_nonneg (‖x.2‖-1),sq_nonneg ‖x.1‖,sq_nonneg ‖x.2‖]

/-- On the polynomial cutoff the logarithmic derivative controls the whole
segment. No bound on the density score away from the cutoff is needed. -/
theorem cut_symbol_log_local {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hp : UniformPolynomialLogDerivativeBounds T f) :
    ∃ k : ℕ, ∃ A ≥ 0, ∀ t ∈ profileTimeInterval T, ∀ (x y : Phase), ‖y-x‖ ≤ 1 →
      |Real.log (f t y) - Real.log (f t x)| ≤ A*japaneseBracket x^k*‖y-x‖ := by
  obtain ⟨k,C,hC,H⟩ := hp.bound 1 (by decide)
  refine ⟨k,C*4^k,by positivity,?_⟩
  intro t ht x y hy
  let g := fun q => Real.log (f t q)
  have hg : Differentiable ℝ g := (hf.log_contDiff t ht).differentiable (by simp)
  have hb (q : Phase) (hq : q ∈ Metric.closedBall x 1) :
      ‖fderiv ℝ g q‖ ≤ C*4^k*japaneseBracket x^k := by
    rw [← norm_iteratedFDeriv_one,mul_assoc,← mul_pow]
    exact (H t ht q).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (japaneseBracket_pos _).le (cut_symbol_bracket_shift
        (by simpa [Metric.mem_closedBall,dist_eq_norm] using hq)) _) hC)
  rw [← Real.norm_eq_abs]
  exact (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le (fun q _ => hg q) hb
    (Metric.mem_closedBall_self (by norm_num)) (by simpa [Metric.mem_closedBall,dist_eq_norm] using hy)

end RieszChaos.ProofsB

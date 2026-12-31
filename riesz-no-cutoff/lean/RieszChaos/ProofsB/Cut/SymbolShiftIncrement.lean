module

public import RieszChaos.ProofsB.Cut.SymbolShiftTail

@[expose] public section
namespace RieszChaos.ProofsB
open Set

set_option maxHeartbeats 510000 in
/-- The increment form needed after taking the common velocity translation.
The tail still contains the length of the translation. -/
theorem cut_symbol_shift_increment {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    (hp : UniformPolynomialLogDerivativeBounds T f) :
    ∃ A ≥ 0, ∃ C ≥ 0, ∀ m p : ℕ, ∃ B ≥ 0, ∀ t ∈ profileTimeInterval T, ∀ x y : Phase,
      ‖y-x‖ ≤ 1 → ∀ L : ℝ, 0 < L → A*L*‖y-x‖ ≤ Real.log 2 →
      |f t y - f t x| ≤
        (C*L*f t x + B / (L^m * japaneseBracket x^p))*‖y-x‖ := by
  obtain ⟨A,hA,H⟩ := cut_symbol_shift_ratio hf hp
  obtain ⟨k,C,hC,Hd⟩ := cut_symbol_density_jets hf hp 1
  let D := C*4^k
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨A,hA,2*D,by positivity,?_⟩
  intro m p
  obtain ⟨B,hB,HB⟩ := H (m+1) p
  obtain ⟨E,hE,HE⟩ := cut_symbol_shift_tail hf.schwartz k m p 1
  refine ⟨D*B+E,by positivity,?_⟩
  intro t ht x y hy L hL hs
  have hx := japaneseBracket_pos x
  have hpx := hf.positive t ht x
  have hdiff := (hf.schwartz.contDiff t ht).differentiable (by simp)
  rw [← Real.norm_eq_abs]
  refine (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun q _ => hdiff q) ?_ (Metric.mem_closedBall_self (norm_nonneg _))
    (by simp [Metric.mem_closedBall,dist_eq_norm])
  intro q hq
  rw [Metric.mem_closedBall,dist_eq_norm] at hq
  have hu := hq.trans hy
  rw [← norm_iteratedFDeriv_one]
  rcases le_total (japaneseBracket x^k) L with hsmall | hlarge
  · have hr := HB t ht x q hu L hL ((mul_le_mul_of_nonneg_left hq (by positivity)).trans hs)
    have hk : C*japaneseBracket q^k ≤ D*L := by
      unfold D
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC
      refine (pow_le_pow_left₀ (japaneseBracket_pos q).le (cut_symbol_bracket_shift hu) k).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hsmall (by positivity)
    refine (Hd t ht q).trans ((mul_le_mul hk hr (hf.positive t ht q).le (by positivity)).trans ?_)
    rw [mul_add, show D*L*(2*f t x) = 2*D*L*f t x by ring]
    apply add_le_add le_rfl
    rw [show D*L*(B/(L^(m+1)*japaneseBracket x^p)) = D*B/(L^m*japaneseBracket x^p) by
      rw [pow_succ]; field_simp]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right hE) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (HE t ht x q hu L hL.le hlarge).trans (le_add_of_nonneg_left (by positivity))

end RieszChaos.ProofsB

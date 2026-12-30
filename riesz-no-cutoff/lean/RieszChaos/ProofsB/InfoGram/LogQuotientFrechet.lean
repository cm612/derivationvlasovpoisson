module

public import RieszChaos.ProofsB.InfoGram.LogQuotientContraction

/-! # A uniform Volterra residual yields a true Fréchet derivative -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter Topology Asymptotics

/-- Direction-by-direction convergence alone would not justify the
Fisher score. The same contraction bound in all increments yields the
actual Fréchet derivative, including in a multidimensional block. -/
theorem infoGram_log_quotient_frechet {Ω E : Type*} [Nonempty Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T Q B : ℝ} (hT : 0 ≤ T) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (hSmall : Q*T ≤ 1/2) (L : E→ℝ→Ω→ℝ) (η : E) (D : ℝ→Ω→E→L[ℝ] ℝ)
    (F : E→ℝ→Ω→ℝ) (e : E→ℝ) {U : Set E} (hU : U∈𝓝 (0:E))
    (he : Tendsto e (𝓝 (0:E)) (𝓝 0)) (he₀ : ∀ h∈U,0 ≤ e h) :
    let w (h : E) (t : ℝ) (p : Ω) := (L (η+h) t p-L η t p-D t p h)/‖h‖
    (∀ h∈U,∀ t∈Icc 0 T,∀ p,|w h t p| ≤ B) →
    (∀ h∈U,∀ M : ℝ,0 ≤ M→ (∀ t∈Icc 0 T,∀ p,|w h t p| ≤ M) →
      ∀ t∈Icc 0 T,∀ p,|F h t p| ≤ Q*M) →
    (∀ h∈U,∀ t∈Icc 0 T,∀ p,|w h t p-∫ s in (0:ℝ)..t,F h s p| ≤ e h) →
    ∀ t∈Icc 0 T,∀ p,HasFDerivAt (fun ζ=>L ζ t p) (D t p) η := by
  intro w hBound hForce hEq t ht p
  have h (v : E) (hv : v∈U) : |w v t p| ≤ 2*e v :=
    infoGram_short_log_quotient_contraction hT hQ hB (he₀ v hv) hSmall
      (w v) (F v) (hBound v hv) (hForce v hv) (hEq v hv) t ht p
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε hε
  filter_upwards [hU,he (gt_mem_nhds (show 0 < ε/2 by positivity))] with v hv he'
  by_cases hv₀ : v=0
  · simp [hv₀]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv₀
  have H := h v hv
  change |(L (η+v) t p-L η t p-D t p v)/‖v‖| ≤ 2*e v at H
  rw [abs_div,abs_of_nonneg (norm_nonneg v)] at H
  have H' := (div_le_iff₀ hn).mp H
  rw [Real.norm_eq_abs]
  change e v < ε/2 at he'
  exact H'.trans (mul_le_mul_of_nonneg_right (by linarith) hn.le)

end RieszChaos.ProofsB

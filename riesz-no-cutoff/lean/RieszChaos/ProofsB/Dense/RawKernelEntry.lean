module

public import RieszChaos.ProofsB.Dense.GridRawOrthonormal

/-! # Exact conversion of raw L² operator entries to bump-pair integrals -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped RealInnerProductSpace

/-- A row-kernel realization of a bounded operator yields the actual
double integral for a raw grid entry, without any pointwise
identification of the chosen L² representative. -/
theorem dense_raw_kernel_entry (μ : Measure Phase) [IsFiniteMeasure μ] (m : ℕ)
    (a b : Phase) (Q : Phase → Phase → ℝ) (S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hS : ∀ᵐ x ∂μ,(S (denseRawBumpLp μ m b) : Phase → ℝ) x =
      ∫ y,Q x y*(denseRawBumpLp μ m b : Phase → ℝ) y ∂μ)
    (hi : Integrable (fun p : Phase×Phase=>bumpAt m a p.1*bumpAt m b p.2*Q p.1 p.2)
      (μ.prod μ)) :
    inner ℝ (denseRawBumpLp μ m a) (S (denseRawBumpLp μ m b)) =
      ∫ p : Phase×Phase,bumpAt m a p.1*bumpAt m b p.2*Q p.1 p.2 ∂(μ.prod μ) := by
  have hL (c : Phase) : (denseRawBumpLp μ m c : Phase → ℝ) =ᵐ[μ] bumpAt m c :=
    ((bumpAt_isSmoothBounded m c).memLp (μ:=μ)).coeFn_toLp
  rw [L2.inner_def,integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hL a,hS] with x ha hx
  simp only [RCLike.inner_apply,conj_trivial]
  rw [ha,hx,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hL b] with y hy
  rw [hy]
  ring

end RieszChaos.ProofsB

module

public import RieszChaos.ProofsB.VarSup.PicardODE

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ContDiff Interval

/-- Passing a uniform spatial derivative bound through a time integral. -/
theorem mthree_flow_integral_norm
    {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {m k : ℕ} (hk : k ≤ m) {u C : ℝ} (hu : 0 ≤ u)
    {B F : E → G} {A : ℝ → E → G}
    (hB : ContDiff ℝ m B)
    (hF : ∀ x, F x = B x + ∫ r in (0 : ℝ)..u, A r x)
    (hA : ∀ r ∈ Icc (0 : ℝ) u, ContDiff ℝ m (A r))
    (hc : ∀ j ≤ m, ContinuousOn
      (fun p : ℝ × E => iteratedFDeriv ℝ j (A p.1) p.2) (Icc 0 u ×ˢ univ))
    (hC : ∀ r ∈ Icc (0 : ℝ) u, ∀ x, ‖iteratedFDeriv ℝ k (A r) x‖ ≤ C)
    (x : E) :
    ‖iteratedFDeriv ℝ k F x‖ ≤ ‖iteratedFDeriv ℝ k B x‖ + C * u := by
  let D : ℝ → E → G := fun r => -A r
  have hD (r : ℝ) (hr : r ∈ Icc 0 u) : ContDiffOn ℝ m (D r) univ :=
    (hA r hr).neg.contDiffOn
  have hneg (j : ℕ) (hj : j ≤ m) (r : ℝ) (hr : r ∈ Icc 0 u) (y : E) :
      iteratedFDeriv ℝ j (D r) y = -iteratedFDeriv ℝ j (A r) y :=
    iteratedFDeriv_neg_apply
  have hDc (j : ℕ) (hj : j ≤ m) : ContinuousOn
      (fun p : ℝ × E => iteratedFDeriv ℝ j (D p.1) p.2) (Icc 0 u ×ˢ univ) :=
    ((hc j hj).neg).congr (fun p hp => hneg j hj p.1 hp.1 p.2)
  have hEq : EqOn F (fun y => B y - ∫ r in (0 : ℝ)..u, D r y) univ := by
    intro y _
    dsimp only
    rw [show (fun r => D r y) = fun r => -A r y by rfl,
      intervalIntegral.integral_neg, sub_neg_eq_add, hF]
  have hmain := VarSupPicard.backward_jet_actual m univ isOpen_univ hu
    B F D hB.contDiffOn hEq hD hDc k hk x (mem_univ _)
  refine hmain.trans (add_le_add_right ?_ _)
  have hle (r : ℝ) (hr : r ∈ Icc (0 : ℝ) u) : ‖iteratedFDeriv ℝ k (D r) x‖ ≤ C := by
    rw [hneg k hk r hr, norm_neg]
    exact hC r hr x
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun r => ‖iteratedFDeriv ℝ k (D r) x‖) (a := 0) (b := u) (C := C)
    (fun r hr => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      rw [uIoc_of_le hu] at hr
      exact hle r (Ioc_subset_Icc_self hr))
  rw [sub_zero, abs_of_nonneg hu] at hbound
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hbound)

end RieszChaos.ProofsB

module

public import RieszChaos.Proofs.RegBackward2

/-! # Derivative and uniform norm bounds for a continuous generator -/

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- Bounds and both endpoint derivatives depend only on the interval
length and the operator-norm bound of the generator. -/
theorem zsk_propagator_bounds_derivs {μ : Measure Phase} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M)
    {K : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hU : IsLinearisedPropagator (Icc a b) K T U)
    (hTc : ContinuousOn T (Icc a b)) (hTb : ∀ r ∈ Icc a b, ‖T r‖ ≤ M) :
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖U t s‖ ≤ ∑' n : ℕ, ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * ((M * (b - a)) ^ n / n.factorial)) ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun r => U r s) (-(T t * U t s)) (Icc a b) t) ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun r => U t r) (U t s * T s) (Icc a b) s) := by
  let Tg := fun r => T (Set.projIcc a b hab r)
  have hTg : Continuous Tg :=
    hTc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun r => (Set.projIcc a b hab r).2)
  have hTgb (r : ℝ) : ‖Tg r‖ ≤ M := hTb _ (Set.projIcc a b hab r).2
  have hEq := hU.unique (rb_isLinearisedPropagator_pr hab hU.represents hTc) hTc
  have hNorm (s) (hs : s ∈ Icc a b) (t) (ht : t ∈ Icc a b) :
      ‖U t s‖ ≤ ∑' n : ℕ, ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ *
        ((M * (b - a)) ^ n / n.factorial) := by
    rw [hEq s hs t ht]
    change ‖pr_U Tg t s‖ ≤ _
    have habs : |t - s| ≤ b - a := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
    have hsum := (Real.summable_pow_div_factorial (M * (b - a))).mul_left
      ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖
    unfold pr_U
    refine tsum_of_norm_bounded hsum.hasSum fun n => ?_
    exact (pr_dyson_norm_le hTg hTgb s n t).trans (by rw [mul_div_assoc]; gcongr)
  have hDeriv (s) (hs : s ∈ Icc a b) (t) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun r => U r s) (-(T t * U t s)) (Icc a b) t := by
    have hd := pr_W_hasDerivAt hTg hTgb s t
    change HasDerivAt (fun r => pr_U Tg r s) (-(Tg t * pr_U Tg t s)) t at hd
    have htEq : Tg t = T t := by simp [Tg, Set.projIcc_of_mem hab ht]
    rw [htEq, ← hEq s hs t ht] at hd
    exact hd.hasDerivWithinAt.congr (fun r hr => hEq s hs r hr) (hEq s hs t ht)
  refine ⟨hNorm, hDeriv, ?_⟩
  intro s hs t ht
  have hleft : U s t * U t s = 1 := hU.inverse_right hs ht
  have hright (r) (hr : r ∈ Icc a b) : U t r * U r t = 1 := hU.inverse_left hr ht
  have hd := rb_inv_hasDerivWithinAt (I := Icc a b) (G := fun r => U r t)
    (H := fun r => U t r) (g := -(T s * U s t)) (hDeriv t ht s hs) hleft hright
    (fun r hr => hNorm r hr t ht)
  convert hd using 1
  calc
    _ = U t s * T s * (U s t * U t s) := by rw [hleft, mul_one]
    _ = _ := by
      ext1 x
      change U t s (T s (U s t (U t s x))) = -(U t s (-(T s (U s t (U t s x)))))
      simp

#print axioms zsk_propagator_bounds_derivs

end RieszChaos.ProofsB

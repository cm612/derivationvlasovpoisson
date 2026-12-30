module
public import RieszChaos.ProofsB.InfoData.PerturbInitialParam
public import RieszChaos.ProofsB.InfoData.MixtureJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

/-- First three scalar jets of the log mixture are bounded by one,
irrespective of the mixture weights or value of the log density. -/
theorem w1_mix_log_jets {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b) :
    ContDiff ℝ 3 (fun x => Real.log (a*Real.exp x+b)) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ x,
      ‖iteratedFDeriv ℝ j (fun y => Real.log (a*Real.exp y+b)) x‖ ≤ 1 := by
  let g := fun x => Real.log (a*Real.exp x+b)
  let w := w1MixWeight a b
  have hgc : ContDiff ℝ 3 g :=
    ((contDiff_const.mul Real.contDiff_exp).add contDiff_const).log
      (fun x => (w1_mix_denom_pos ha hb hab x).ne')
  have h1 : deriv g = w := funext fun x => (w1_mix_log_deriv ha hb hab x).deriv
  have h2 : deriv w = fun x => w x*(1-w x) :=
    funext fun x => (w1_mix_weight_deriv ha hb hab x).deriv
  have h3 : deriv (fun x=>w x*(1-w x)) = fun x=>w x*(1-w x)*(1-2*w x) := by
    funext x
    have hw := w1_mix_weight_deriv ha hb hab x
    have h := hw.mul ((hasDerivAt_const x (1:ℝ)).sub hw)
    change deriv (w * ((fun _ => (1:ℝ)) - w)) x = _
    rw [h.deriv]
    change w x*(1-w x)*(1-w x)+w x*(0-w x*(1-w x)) = _
    ring
  refine ⟨hgc,?_⟩
  intro j hj hj3 x
  change ‖iteratedFDeriv ℝ j g x‖ ≤ 1
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  interval_cases j
  · simpa [iteratedDeriv_succ,iteratedDeriv_zero,h1] using (w1_mix_coeff_bounds ha hb hab x).1
  · simpa [iteratedDeriv_succ,iteratedDeriv_zero,h1,h2] using (w1_mix_coeff_bounds ha hb hab x).2.1
  · simpa [iteratedDeriv_succ,iteratedDeriv_zero,h1,h2,h3] using (w1_mix_coeff_bounds ha hb hab x).2.2

/-- The third-order composition bound remains uniform through
the positive additive mixture. Subtract its value at the base point
before applying the composition estimate, avoiding an uncontrolled
order-zero logarithm. -/
theorem w1_mix_param_opnorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} (hu : UniqueDiffOn ℝ s) {u : V → ℝ}
    (huc : ContDiffOn ℝ 3 u s) {D : ℝ} (hD : 0 ≤ D)
    (hU : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ x ∈ s,
      ‖iteratedFDerivWithin ℝ j u s x‖ ≤ D^j)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b) :
    ContDiffOn ℝ 3 (fun x => Real.log (a*Real.exp (u x)+b)) s ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ x ∈ s,
      ‖iteratedFDerivWithin ℝ j (fun x=>Real.log (a*Real.exp (u x)+b)) s x‖ ≤ 6*D^j := by
  let g := fun x=>Real.log (a*Real.exp x+b)
  obtain ⟨hg,hgb⟩ := w1_mix_log_jets ha hb hab
  refine ⟨hg.comp_contDiffOn huc,?_⟩
  intro j hj hj3 x hx
  let G := fun y=>g y-g (u x)
  have hGc : ContDiff ℝ 3 G := hg.sub contDiff_const
  have hC (i : ℕ) (hi : i ≤ j) : ‖iteratedFDerivWithin ℝ i G univ (u x)‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos i with rfl|hi0
    · simp [G,norm_iteratedFDerivWithin_zero]
    · rw [iteratedFDerivWithin_univ]
      unfold G
      rw [←iteratedFDerivWithin_univ,iteratedFDerivWithin_sub_const_apply hi0 uniqueDiffOn_univ (mem_univ _),
        iteratedFDerivWithin_univ]
      exact hgb _ hi0 (hi.trans hj3) _
  have hcomp := norm_iteratedFDerivWithin_comp_le hGc.contDiffOn huc
    (by exact_mod_cast hj3) uniqueDiffOn_univ hu (mapsTo_univ _ _) hx hC
    (fun i hi1 hi=>hU i hi1 (hi.trans hj3) x hx)
  change ‖iteratedFDerivWithin ℝ j (g ∘ u) s x‖ ≤ _
  have he : (g ∘ u) = fun y=> (G ∘ u) y+g (u x) := by
    funext y
    simp only [Function.comp_apply,G,sub_add_cancel]
  rw [he,iteratedFDerivWithin_add_const_apply hj hu hx]
  have hfact : (j.factorial:ℝ) ≤ 6 := by
    exact_mod_cast (show j.factorial ≤ 6 by simpa [Nat.factorial] using Nat.factorial_le hj3)
  exact hcomp.trans (by simpa using mul_le_mul_of_nonneg_right hfact (pow_nonneg hD j))

end RieszChaos.ProofsB

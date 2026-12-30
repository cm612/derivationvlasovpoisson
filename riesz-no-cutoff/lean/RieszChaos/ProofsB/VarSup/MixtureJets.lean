module

public import RieszChaos.ProofsB.VarSup.MixtureEntry
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

namespace RieszChaos.ProofsB

open Set
open scoped ContDiff

set_option maxHeartbeats 200000 in
/-- Weight of the moving density in the logarithm of a mixture. -/
noncomputable def varSupMixWeight (a b x : ℝ) : ℝ :=
  a * Real.exp x / (a * Real.exp x + b)

set_option maxHeartbeats 200000 in
theorem varSup_mix_denom_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a + b) (x : ℝ) :
    0 < a * Real.exp x + b := by
  by_cases ha' : a = 0
  · rw [ha'] at h ⊢
    simpa using h
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha')) (Real.exp_pos _)) hb

set_option maxHeartbeats 200000 in
theorem varSup_mix_weight_unit {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a + b) (x : ℝ) :
    varSupMixWeight a b x ∈ Set.Icc 0 1 := by
  have hp := varSup_mix_denom_pos ha hb h x
  exact ⟨div_nonneg (mul_nonneg ha (Real.exp_pos _).le) hp.le,
    (div_le_one hp).2 (le_add_of_nonneg_right hb)⟩

set_option maxHeartbeats 200000 in
/-- First logarithmic derivative of a positive two-term mixture.
The additive part b may depend on phase but not on the varied parameter. -/
theorem varSup_mix_log_deriv {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a + b) (x : ℝ) :
    HasDerivAt (fun y => Real.log (a * Real.exp y + b)) (varSupMixWeight a b x) x := by
  exact (((Real.hasDerivAt_exp x).const_mul a).add_const b).log (ne_of_gt (varSup_mix_denom_pos ha hb h x))

set_option maxHeartbeats 200000 in
/-- Logistic derivative of the mixture coefficient. -/
theorem varSup_mix_weight_deriv {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a + b) (x : ℝ) :
    HasDerivAt (varSupMixWeight a b) (varSupMixWeight a b x * (1 - varSupMixWeight a b x)) x := by
  have hd := (Real.hasDerivAt_exp x).const_mul a
  have hp := varSup_mix_denom_pos ha hb h x
  have H := hd.div (hd.add_const b) (ne_of_gt hp)
  have he : varSupMixWeight a b x * (1 - varSupMixWeight a b x)=
      (a * Real.exp x * (a * Real.exp x + b) - a * Real.exp x * (a * Real.exp x)) / (a * Real.exp x + b)^2 := by
    unfold varSupMixWeight
    field_simp [hp.ne']
  rw [he]
  exact H

set_option maxHeartbeats 200000 in
/-- The mixed third-order coefficient has the same uniform bound
as the first two coefficients. -/
theorem varSup_mix_coeff_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a + b) (x : ℝ) :
    |varSupMixWeight a b x| ≤ 1 ∧
    |varSupMixWeight a b x * (1 - varSupMixWeight a b x)| ≤ 1 ∧
    |varSupMixWeight a b x * (1 - varSupMixWeight a b x) * (1 - 2 * varSupMixWeight a b x)| ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := varSup_mix_weight_unit ha hb h x
  let w := varSupMixWeight a b x
  have h₀' : 0 ≤ w := h₀
  have h₁' : w ≤ 1 := h₁
  have ha₁ : |w| ≤ 1 := by rwa [abs_of_nonneg h₀']
  have ha₂ : |1 - w| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have ha₃ : |1 - 2 * w| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  change |w| ≤ 1 ∧ |w * (1 - w)| ≤ 1 ∧ |w * (1 - w) * (1 - 2 * w)| ≤ 1
  have hab : |w * (1 - w)| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul ha₁ ha₂ (abs_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)
  refine ⟨ha₁, hab, ?_⟩
  rw [abs_mul]
  simpa using mul_le_mul hab ha₃ (abs_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)

set_option maxHeartbeats 200000 in
/-- First three scalar jets of the log mixture are bounded by one,
irrespective of the mixture weights or value of the log density. -/
theorem varSup_mix_log_jets {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    ContDiff ℝ 3 (fun x => Real.log (a * Real.exp x + b)) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ x,
      ‖iteratedFDeriv ℝ j (fun y => Real.log (a * Real.exp y + b)) x‖ ≤ 1 := by
  let g := fun x => Real.log (a * Real.exp x + b)
  let w := varSupMixWeight a b
  have hgc : ContDiff ℝ 3 g :=
    ((contDiff_const.mul Real.contDiff_exp).add contDiff_const).log
      (fun x => (varSup_mix_denom_pos ha hb hab x).ne')
  have h1 : deriv g = w := funext fun x => (varSup_mix_log_deriv ha hb hab x).deriv
  have h2 : deriv w = fun x => w x * (1 - w x) :=
    funext fun x => (varSup_mix_weight_deriv ha hb hab x).deriv
  have h3 : deriv (fun x => w x * (1 - w x)) = fun x => w x * (1 - w x) * (1 - 2 * w x) := by
    funext x
    have hw := varSup_mix_weight_deriv ha hb hab x
    have h := hw.mul ((hasDerivAt_const x (1 : ℝ)).sub hw)
    change deriv (w * ((fun _ => (1 : ℝ)) - w)) x = _
    rw [h.deriv]
    change w x * (1 - w x) * (1 - w x) + w x * (0 - w x * (1 - w x)) = _
    ring
  refine ⟨hgc, ?_⟩
  intro j hj hj3 x
  change ‖iteratedFDeriv ℝ j g x‖ ≤ 1
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  interval_cases j
  · simpa [iteratedDeriv_succ, iteratedDeriv_zero, h1] using (varSup_mix_coeff_bounds ha hb hab x).1
  · simpa [iteratedDeriv_succ, iteratedDeriv_zero, h1, h2] using (varSup_mix_coeff_bounds ha hb hab x).2.1
  · simpa [iteratedDeriv_succ, iteratedDeriv_zero, h1, h2, h3] using (varSup_mix_coeff_bounds ha hb hab x).2.2

set_option maxHeartbeats 200000 in
/-- The third-order composition bound remains uniform through
the positive additive mixture. Subtract its value at the base point
before applying the composition estimate, avoiding an uncontrolled
order-zero logarithm. -/
theorem varSup_mix_param_opnorm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} (hu : UniqueDiffOn ℝ s) {u : V → ℝ}
    (huc : ContDiffOn ℝ 3 u s) {D : ℝ} (hD : 0 ≤ D)
    (hU : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ x ∈ s,
      ‖iteratedFDerivWithin ℝ j u s x‖ ≤ D^j)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    ContDiffOn ℝ 3 (fun x => Real.log (a * Real.exp (u x) + b)) s ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ x ∈ s,
      ‖iteratedFDerivWithin ℝ j (fun x => Real.log (a * Real.exp (u x) + b)) s x‖ ≤ 6 * D^j := by
  let g := fun x => Real.log (a * Real.exp x + b)
  obtain ⟨hg, hgb⟩ := varSup_mix_log_jets ha hb hab
  refine ⟨hg.comp_contDiffOn huc, ?_⟩
  intro j hj hj3 x hx
  let G := fun y => g y - g (u x)
  have hGc : ContDiff ℝ 3 G := hg.sub contDiff_const
  have hC (i : ℕ) (hi : i ≤ j) : ‖iteratedFDerivWithin ℝ i G univ (u x)‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos i with rfl|hi0
    · simp [G, norm_iteratedFDerivWithin_zero]
    · rw [iteratedFDerivWithin_univ]
      unfold G
      rw [←iteratedFDerivWithin_univ, iteratedFDerivWithin_sub_const_apply hi0 uniqueDiffOn_univ (mem_univ _),
        iteratedFDerivWithin_univ]
      exact hgb _ hi0 (hi.trans hj3) _
  have hcomp := norm_iteratedFDerivWithin_comp_le hGc.contDiffOn huc
    (by exact_mod_cast hj3) uniqueDiffOn_univ hu (mapsTo_univ _ _) hx hC
    (fun i hi1 hi => hU i hi1 (hi.trans hj3) x hx)
  change ‖iteratedFDerivWithin ℝ j (g ∘ u) s x‖ ≤ _
  have he : (g ∘ u) = fun y => (G ∘ u) y + g (u x) := by
    funext y
    simp only [Function.comp_apply, G, sub_add_cancel]
  rw [he, iteratedFDerivWithin_add_const_apply hj hu hx]
  have hfact : (j.factorial : ℝ) ≤ 6 := by
    exact_mod_cast (show j.factorial ≤ 6 by simpa [Nat.factorial] using Nat.factorial_le hj3)
  exact hcomp.trans (by simpa using mul_le_mul_of_nonneg_right hfact (pow_nonneg hD j))

set_option maxHeartbeats 200000 in
/-- Operator-norm bounds on the first three parameter derivatives of the log density. -/
def VarSupLogJets {ell : ℕ} (g : ParameterSpace ell → Phase → ℝ)
    (a D : ℝ) : Prop :=
  ∀ z, ContDiffOn ℝ 3 (fun η => Real.log (g η z)) (doubledParameterBox a ell) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ η ∈ doubledParameterBox a ell,
      ‖iteratedFDerivWithin ℝ j (fun ξ => Real.log (g ξ z))
        (doubledParameterBox a ell) η‖ ≤ D^j

set_option maxHeartbeats 200000 in
/-- Mixing with a fixed positive density preserves the parameter log-jet
bounds up to a factor of six in their base constant. -/
theorem varSup_mix_jet_bound {ell : ℕ} {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D)
    (g : ParameterSpace ell → Phase → ℝ)
    (hp : ∀ η ∈ doubledParameterBox a ell, ∀ z, 0 < g η z)
    (hJ : VarSupLogJets g a D) (δ : ℝ) (hδ : δ ∈ Icc 0 1)
    (W : Phase → ℝ) (hW : ∀ z, 0 < W z) :
    VarSupLogJets (fun η z => (1 - δ) * g η z + δ * W z) a (6 * D) := by
  intro z
  let A : ℝ := 1 - δ
  let B := δ * W z
  have hA : 0 ≤ A := sub_nonneg.mpr hδ.2
  have hB : 0 ≤ B := mul_nonneg hδ.1 (hW z).le
  have hab : 0 < A + B := by
    rcases hδ.1.eq_or_lt with hzero | hpos
    · simp [A, B, ← hzero]
    · exact add_pos_of_nonneg_of_pos hA (mul_pos hpos (hW z))
  obtain ⟨hcont, hbound⟩ := varSup_mix_param_opnorm (varSup_doubled_uniqueDiff ha ell)
    (hJ z).1 hD (hJ z).2 hA hB hab
  have he : EqOn (fun η => Real.log ((1 - δ) * g η z + δ * W z))
      (fun η => Real.log (A * Real.exp (Real.log (g η z)) + B))
      (doubledParameterBox a ell) := by
    intro η hη
    simp only [A, B, Real.exp_log (hp η hη z)]
  refine ⟨hcont.congr he, ?_⟩
  intro j hj hj3 η hη
  rw [iteratedFDerivWithin_congr he hη j]
  refine (hbound j hj hj3 η hη).trans ?_
  rw [mul_pow]
  have hpow : (6 : ℝ) ≤ 6 ^ j := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ 6 by norm_num) hj
  exact mul_le_mul_of_nonneg_right hpow (pow_nonneg hD j)

end RieszChaos.ProofsB

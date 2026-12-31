module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace RieszChaos.ProofsB

open Set
open scoped ContDiff

/-- The logarithm costs at most the order of the derivative in powers of a
uniform bound for the normalized density jet. -/
theorem cut_mix_log_jet_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : E → ℝ), ContDiff ℝ n f → (∀ z, 0 < f z) →
      ∀ A : ℝ, 1 ≤ A →
      (∀ i, 1 ≤ i → i ≤ n → ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ A * f z) →
      ∀ z, ‖iteratedFDeriv ℝ n (Real.log ∘ f) z‖ ≤ C * A^n := by
  let S : Set ℝ := Ioi 0
  let B := ∑ i ∈ Finset.range (n+1), ‖iteratedFDerivWithin ℝ i Real.log S 1‖
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨(n.factorial : ℝ)*B, by positivity, ?_⟩
  intro f hf hpos A hA hjet z
  let g : E → ℝ := fun w => (f z)⁻¹ • f w
  have hg : ContDiff ℝ n g := hf.const_smul _
  have hg1 : g z = 1 := by simp [g, smul_eq_mul, (hpos z).ne']
  have hgS : range g ⊆ S := by
    rintro w ⟨u, rfl⟩
    change 0 < (f z)⁻¹ * f u
    exact mul_pos (inv_pos.mpr (hpos z)) (hpos u)
  have hlog : ContDiffOn ℝ n Real.log S :=
    Real.contDiffOn_log.mono (fun w hw => (show 0 < w from hw).ne')
  have hnorm (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ‖iteratedFDeriv ℝ i g z‖ ≤ A^i := by
    have hfi : ContDiffAt ℝ i f z := (hf.of_le (by exact_mod_cast hin)).contDiffAt
    rw [show iteratedFDeriv ℝ i g z = (f z)⁻¹ • iteratedFDeriv ℝ i f z from
      by simpa only [g, Pi.smul_apply] using
        (iteratedFDeriv_const_smul_apply' (a := (f z)⁻¹) hfi)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hpos z).le)]
    calc
      _ ≤ (f z)⁻¹ * (A * f z) := mul_le_mul_of_nonneg_left (hjet i hi hin z) (inv_nonneg.mpr (hpos z).le)
      _ = A := by field_simp [(hpos z).ne']
      _ ≤ A^i := le_self_pow₀ hA (by omega)
  have hb (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i Real.log S (g z)‖ ≤ B := by
    rw [hg1]
    exact Finset.single_le_sum (f := fun j => ‖iteratedFDerivWithin ℝ j Real.log S 1‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
  have hcomp := norm_iteratedFDeriv_comp_le' hgS
    (uniqueDiffOn_Ioi (0:ℝ)) hlog hg (by rfl : (n : ℕ∞ω) ≤ n) z hb hnorm
  have heq : Real.log ∘ f = (fun w => (Real.log ∘ g) w + Real.log (f z)) := by
    funext w
    simp [g, smul_eq_mul, Real.log_mul (inv_ne_zero (hpos z).ne')
      (hpos w).ne', Real.log_inv]
  rw [heq, iteratedFDeriv_add_const_apply hn (Real.log (f z))]
  exact hcomp

/-- A first logarithmic jet bound controls the density ratio for arbitrary
phase translations. -/
theorem cut_mix_log_translation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Differentiable ℝ (Real.log ∘ f)) (hpos : ∀ z, 0 < f z)
    {A : ℝ} (hA : ∀ z, ‖iteratedFDeriv ℝ 1 (Real.log ∘ f) z‖ ≤ A)
    (z t : E) :
    f (z+t) ≤ Real.exp (A * ‖t‖) * f z := by
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (f := Real.log ∘ f) (fun x _ => hf x)
    (fun x _ => by simpa only [norm_iteratedFDeriv_one] using hA x)
    (mem_univ z) (mem_univ (z+t))
  rw [Real.norm_eq_abs, add_sub_cancel_left] at h
  have hlog : Real.log (f (z+t)) ≤ A * ‖t‖ + Real.log (f z) := by
    exact sub_le_iff_le_add.mp ((le_abs_self _).trans h)
  have he := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_add, Real.exp_log (hpos _), Real.exp_log (hpos _)] at he

end RieszChaos.ProofsB

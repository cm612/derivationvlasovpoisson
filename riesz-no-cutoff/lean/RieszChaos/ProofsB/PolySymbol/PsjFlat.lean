module

public import RieszChaos.Estimates.MicroDefs
public import RieszChaos.Variants.ZeroDensityDefs
public import RieszChaos.ProofsB.Cut.SymbolLogJets
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # A positive profile with polynomial log-derivative bounds is flat -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory

/-- A positive classical uniformly Schwartz solution of mass one, whose derivatives of `log f` have
polynomial bounds, satisfies the hypotheses of the zero-density theorem. -/
theorem psj_flat {α T : ℝ} {f : ℝ → Phase → ℝ} (hT : 0 < T)
    (hpos : ∀ t ∈ profileTimeInterval T, ∀ z, 0 < f t z)
    (hcl : IsClassicalVlasovOnInterval α T f) (hs : UniformSchwartz T f)
    (hm : (∫ z : Phase, f 0 z) = 1) (hp : UniformPolynomialLogDerivativeBounds T f) :
    FlatProfile α T f := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hpos0 : ∀ z : Phase, 0 < f 0 z := fun z => hpos 0 h0 z
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (f 0) := hs.contDiff 0 h0
  refine
    { hT := hT
      nonnegative := fun t ht z => (hpos t ht z).le
      classical := hcl
      schwartz := hs
      initial_mass_one := hm
      flat := ?_ }
  intro n _ ell hell
  have hell0 : 0 < ell := hell.1
  obtain ⟨k, C, hC1, H⟩ := cut_symbol_log_jets hp n
  obtain ⟨kk, hkk⟩ := exists_nat_gt (((k * n : ℕ) : ℝ) / ell)
  have hM : ((k * n : ℕ) : ℝ) < (kk : ℝ) * ell := (div_lt_iff₀ hell0).mp hkk
  obtain ⟨Ck, hCk0, hCk⟩ := hs.bound 0 kk
  have hnn : 0 ≤ (n.factorial : ℝ) * C ^ n * Ck ^ ell :=
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hC1) n))
      (Real.rpow_nonneg hCk0 _)
  refine ⟨(n.factorial : ℝ) * C ^ n * Ck ^ ell, hnn, fun z => ?_⟩
  have hz := one_le_japaneseBracket z
  have hbr : 0 ≤ japaneseBracket z := zero_le_one.trans hz
  have hpz := hpos0 z
  -- pointwise Faa di Bruno bound for `f 0`
  have hgz : ContDiff ℝ (⊤ : ℕ∞) (fun w => Real.log (f 0 w)) :=
    hsm.log (fun w => (hpos0 w).ne')
  have he : Real.exp ∘ (fun w => Real.log (f 0 w)) = f 0 :=
    funext fun w => Real.exp_log (hpos0 w)
  have hexp (j : ℕ) (_ : j ≤ n) :
      ‖iteratedFDeriv ℝ j Real.exp (Real.log (f 0 z))‖ ≤ f 0 z := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.exp_log hpz, Real.norm_eq_abs, abs_of_pos hpz]
  have h := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := n) (N := (⊤ : ℕ∞))
    (g := Real.exp) (f := fun w => Real.log (f 0 w)) Real.contDiff_exp hgz (by simp) z
    (C := f 0 z) (D := C * japaneseBracket z ^ k) hexp
    (fun i hi1 hin => H 0 h0 z i hi1 hin)
  have hpowform : (C * japaneseBracket z ^ k) ^ n = C ^ n * japaneseBracket z ^ (k * n) := by
    rw [mul_pow, ← pow_mul]
  rw [he, hpowform] at h
  -- uniform Schwartz bound at `z`
  have hsch : japaneseBracket z ^ kk * f 0 z ≤ Ck := by
    have := hCk 0 h0 z
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos hpz] using this
  -- the weight `⟨z⟩^(k n)` times `f 0 ^ ell` is bounded
  have hkey : japaneseBracket z ^ (k * n) * f 0 z ^ ell ≤ Ck ^ ell := by
    have hmono : japaneseBracket z ^ (k * n) ≤ japaneseBracket z ^ ((kk : ℝ) * ell) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hz hM.le
    have hprod : japaneseBracket z ^ ((kk : ℝ) * ell) * f 0 z ^ ell =
        (japaneseBracket z ^ kk * f 0 z) ^ ell := by
      rw [Real.rpow_mul hbr, Real.rpow_natCast, Real.mul_rpow (pow_nonneg hbr _) hpz.le]
    calc japaneseBracket z ^ (k * n) * f 0 z ^ ell
        ≤ japaneseBracket z ^ ((kk : ℝ) * ell) * f 0 z ^ ell :=
          mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg hpz.le _)
      _ = (japaneseBracket z ^ kk * f 0 z) ^ ell := hprod
      _ ≤ Ck ^ ell :=
          Real.rpow_le_rpow (mul_nonneg (pow_nonneg hbr _) hpz.le) hsch hell0.le
  have hsplit : f 0 z = f 0 z ^ ell * f 0 z ^ (1 - ell) := by
    have hsum : ell + (1 - ell) = 1 := by ring
    rw [← Real.rpow_add hpz, hsum, Real.rpow_one]
  have hstep : (n.factorial : ℝ) * f 0 z * (C ^ n * japaneseBracket z ^ (k * n)) ≤
      (n.factorial : ℝ) * C ^ n * Ck ^ ell * f 0 z ^ (1 - ell) := by
    have hid : (n.factorial : ℝ) * f 0 z * (C ^ n * japaneseBracket z ^ (k * n)) =
        ((n.factorial : ℝ) * C ^ n) * (japaneseBracket z ^ (k * n) * f 0 z ^ ell) *
          f 0 z ^ (1 - ell) := by
      linear_combination ((n.factorial : ℝ) * C ^ n * japaneseBracket z ^ (k * n)) * hsplit
    rw [hid]
    have hnC : 0 ≤ (n.factorial : ℝ) * C ^ n := mul_nonneg (by positivity)
      (pow_nonneg (zero_le_one.trans hC1) n)
    have hmid : ((n.factorial : ℝ) * C ^ n) * (japaneseBracket z ^ (k * n) * f 0 z ^ ell) ≤
        ((n.factorial : ℝ) * C ^ n) * Ck ^ ell := mul_le_mul_of_nonneg_left hkey hnC
    exact mul_le_mul_of_nonneg_right hmid (Real.rpow_nonneg hpz.le _)
  exact h.trans hstep

end RieszChaos.ProofsB

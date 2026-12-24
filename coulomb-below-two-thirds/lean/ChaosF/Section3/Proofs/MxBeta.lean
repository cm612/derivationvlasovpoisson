module

public import ChaosF.Setting.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.InnerProductSpace.NormPow

/-! # Part F, Section 3: the exponential weight on phase space (FILE MxBeta, prefix `mx_`)

`mx_be p = exp(-√(1+|p.1|²+|p.2|²))`: smooth, in `(0,1]`, and Lipschitz in the exponent under a unit shift. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The exponential weight `exp(-√(1+|p₁|²+|p₂|²))` on phase space. -/
noncomputable def mx_be (p : Phase) : ℝ := Real.exp (-√(1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))

lemma mx_be_contDiff : ContDiff ℝ (⊤ : ℕ∞) mx_be := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Phase => 1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) :=
    (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_fst)).add
      ((contDiff_norm_sq ℝ).comp contDiff_snd)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Phase => √(1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) :=
    h1.sqrt (fun p => by positivity)
  exact (Real.contDiff_exp.comp h2.neg)

lemma mx_be_pos (p : Phase) : 0 < mx_be p := Real.exp_pos _

lemma mx_be_le_one (p : Phase) : mx_be p ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.sqrt_nonneg _))

lemma mx_aux_sqrt {u w u' w' : ℝ} (hu0 : 0 ≤ u) (hw0 : 0 ≤ w) (hu' : 0 ≤ u') (hw' : 0 ≤ w')
    (h1 : u' ≤ u + 1) (h2 : w' ≤ w + 1) :
    √(1 + u' ^ 2 + w' ^ 2) ≤ √(1 + u ^ 2 + w ^ 2) + 3 := by
  have hS0 : 0 ≤ √(1 + u ^ 2 + w ^ 2) := Real.sqrt_nonneg _
  have hSsq : √(1 + u ^ 2 + w ^ 2) ^ 2 = 1 + u ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
  have hSu : u ≤ √(1 + u ^ 2 + w ^ 2) := (Real.le_sqrt hu0 (by positivity)).2 (by nlinarith)
  have hSw : w ≤ √(1 + u ^ 2 + w ^ 2) := (Real.le_sqrt hw0 (by positivity)).2 (by nlinarith)
  rw [Real.sqrt_le_iff]
  refine ⟨by linarith, ?_⟩
  have a1 : u' ^ 2 ≤ (u + 1) ^ 2 := pow_le_pow_left₀ hu' h1 2
  have a2 : w' ^ 2 ≤ (w + 1) ^ 2 := pow_le_pow_left₀ hw' h2 2
  nlinarith

/-- Unit shifts change the weight by at most the factor `e³`. -/
theorem mx_be_shift {p p' : Phase} (h : ‖p - p'‖ ≤ 1) :
    mx_be p ≤ Real.exp 3 * mx_be p' := by
  have h1 : ‖p.1 - p'.1‖ ≤ 1 := le_trans (by simpa using norm_fst_le (p - p')) h
  have h2 : ‖p.2 - p'.2‖ ≤ 1 := le_trans (by simpa using norm_snd_le (p - p')) h
  have hu' : ‖p'.1‖ ≤ ‖p.1‖ + 1 := by
    linarith [norm_sub_norm_le p'.1 p.1, norm_sub_rev p.1 p'.1]
  have hw' : ‖p'.2‖ ≤ ‖p.2‖ + 1 := by
    linarith [norm_sub_norm_le p'.2 p.2, norm_sub_rev p.2 p'.2]
  have hexp : -√(1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ≤ 3 + -√(1 + ‖p'.1‖ ^ 2 + ‖p'.2‖ ^ 2) := by
    have := mx_aux_sqrt (norm_nonneg p.1) (norm_nonneg p.2) (norm_nonneg p'.1) (norm_nonneg p'.2) hu' hw'
    linarith
  unfold mx_be
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 hexp

end ChaosF.Proofs

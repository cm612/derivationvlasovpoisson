module
public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBase
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivUniform04

/-!
# Uniform weighted bounds for the scaled regularised force

The `WB` calculus keeps its derivative constant inside the predicate.  The
constructor `PredictionScaledForceDerivInput` needs a single constant family
uniform in the phase point.  This module exposes the constant (`WBu`),
proves its closure under sums, products, bilinear maps, smooth reparametrisation
and powers, and constructs the uniform transition-region bound for `Q_l` from
the smooth outer factors of `predictionQ_eq_explicit`.
-/

@[expose] public section

open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos
open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma WBu_predictionQ_uniform {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ {p : Phase}, p.1 ≠ 0 →
      predictionRadius row N lval p.2 ≤ ‖p.1‖ →
      ‖p.1‖ ≤ 2 * predictionRadius row N lval p.2 →
      WBu p (predictionRadius row N lval p.2) (signH row N) α C
        (fun q : Phase => predictionQ α χ row N lval q.1 q.2) := by
  choose Cr hCr0 hCr using WBu_r row hrow hd hα.pos hN hl hlh
  choose Cg1 hCg10 hCg1 using fun k =>
    exists_bound_iteratedFDeriv_one_sub_smoothExtend hχ k
  choose Cg2 hCg20 hCg2 using fun k =>
    exists_bound_iteratedFDeriv_mul_r_deriv_smoothExtend hχ k
  choose CK hCK0 hCK using WBu_kernel_fst (α := α) hα.pos
  choose CG hCG0 hCG using
    WBu_predictionQGammaCurl hα row hrow hd hN hl hlh
  let Ccomp1 : ℕ → ℝ := fun k => (k.factorial : ℝ) *
    (∑ i ∈ Finset.range (k + 1), Cg1 i) *
    (1 + ∑ i ∈ Finset.range (k + 1), Cr i) ^ k
  let Ccomp2 : ℕ → ℝ := fun k => (k.factorial : ℝ) *
    (∑ i ∈ Finset.range (k + 1), Cg2 i) *
    (1 + ∑ i ∈ Finset.range (k + 1), Cr i) ^ k
  let C2 : ℕ → ℝ := fun k => predictionP row * Ccomp2 k
  let CS1K : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1),
    (Nat.choose k i : ℝ) * Ccomp1 i * CK (k - i)
  let CS2G : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1),
    (Nat.choose k i : ℝ) * C2 i * CG (k - i)
  let C : ℕ → ℝ := fun k => CS1K k + CS2G k
  have hCcomp10 : ∀ k, 0 ≤ Ccomp1 k := by
    intro k
    have h1 : (0 : ℝ) ≤ (k.factorial : ℝ) := by positivity
    have h2 : 0 ≤ ∑ i ∈ Finset.range (k + 1), Cg1 i :=
      Finset.sum_nonneg (fun i _ => hCg10 i)
    have h3 : 0 ≤ 1 + ∑ i ∈ Finset.range (k + 1), Cr i := by
      have hsum : 0 ≤ ∑ i ∈ Finset.range (k + 1), Cr i :=
        Finset.sum_nonneg (fun i _ => hCr0 i)
      linarith
    exact mul_nonneg (mul_nonneg h1 h2) (pow_nonneg h3 k)
  have hCcomp20 : ∀ k, 0 ≤ Ccomp2 k := by
    intro k
    have h1 : (0 : ℝ) ≤ (k.factorial : ℝ) := by positivity
    have h2 : 0 ≤ ∑ i ∈ Finset.range (k + 1), Cg2 i :=
      Finset.sum_nonneg (fun i _ => hCg20 i)
    have h3 : 0 ≤ 1 + ∑ i ∈ Finset.range (k + 1), Cr i := by
      have hsum : 0 ≤ ∑ i ∈ Finset.range (k + 1), Cr i :=
        Finset.sum_nonneg (fun i _ => hCr0 i)
      linarith
    exact mul_nonneg (mul_nonneg h1 h2) (pow_nonneg h3 k)
  have hC20 : ∀ k, 0 ≤ C2 k := fun k =>
    mul_nonneg (predictionP_pos_s1 hd).le (hCcomp20 k)
  have hCS1K0 : ∀ k, 0 ≤ CS1K k := by
    intro k; refine Finset.sum_nonneg ?_; intro i _
    exact mul_nonneg (mul_nonneg (by positivity) (hCcomp10 i)) (hCK0 (k - i))
  have hCS2G0 : ∀ k, 0 ≤ CS2G k := by
    intro k; refine Finset.sum_nonneg ?_; intro i _
    exact mul_nonneg (mul_nonneg (by positivity) (hC20 i)) (hCG0 (k - i))
  have hC0 : ∀ k, 0 ≤ C k := fun k => add_nonneg (hCS1K0 k) (hCS2G0 k)
  refine ⟨C, hC0, ?_⟩
  intro p hp hBY hY2B
  have hB0 : 0 < predictionRadius row N lval p.2 := predictionRadius_pos row hN hl p.2
  have hB1 : predictionRadius row N lval p.2 ≤ 1 := by
    have h1 := predictionRadius_le_signH (row := row) hd hN hl hlh p.2
    have h2 := signH_le_one'' row hrow hN
    linarith
  have hh : 0 < signH row N := signH_pos'' row hN
  have hr := hCr (p := p) hp hBY hY2B
  have hS1raw := WBu.comp_bounded (E := ℝ)
    (g := fun u : ℝ => 1 - smoothExtend χ u) (Cr := Cr) (Cg := Cg1)
    (contDiff_const.sub (contDiff_smoothExtend hχ)) hCg10
    (fun k u => hCg1 k u) hr
  have hS1 : WBu p (predictionRadius row N lval p.2) (signH row N) 0 Ccomp1
      (fun q : Phase => 1 - smoothExtend χ
        (‖q.1‖ / predictionRadius row N lval q.2)) := by
    simpa [Ccomp1] using hS1raw
  have hK := hCK (p := p) (B := predictionRadius row N lval p.2)
    (h := signH row N) hp hh hB0 hB1 hBY
  have ht1 := WBu.smul hS1 hK
  have ht1' : WBu p (predictionRadius row N lval p.2) (signH row N) α CS1K
      (fun q : Phase =>
        (1 - smoothExtend χ (‖q.1‖ / predictionRadius row N lval q.2)) •
          rieszKernel α q.1) := by
    have htmp : WBu p (predictionRadius row N lval p.2) (signH row N) (0 + α) CS1K
        (fun q : Phase =>
          (1 - smoothExtend χ (‖q.1‖ / predictionRadius row N lval q.2)) •
            rieszKernel α q.1) := by
      simpa [CS1K] using ht1
    rwa [zero_add] at htmp
  have hS2raw := WBu.comp_bounded (E := ℝ)
    (g := fun u : ℝ => u * deriv (smoothExtend χ) u) (Cr := Cr) (Cg := Cg2)
    (contDiff_mul_r_deriv_smoothExtend hχ) hCg20 (fun k u => hCg2 k u) hr
  have hS2raw' : WBu p (predictionRadius row N lval p.2) (signH row N) 0 Ccomp2
      (fun q : Phase =>
        (‖q.1‖ / predictionRadius row N lval q.2) *
          deriv (smoothExtend χ) (‖q.1‖ / predictionRadius row N lval q.2)) := by
    simpa [Ccomp2] using hS2raw
  let c : ℝ := (1 / 2 : ℝ) * (-(predictionP row) *
    (1 - predictionTheta row N lval ^ 2))
  have hcsmul := WBu.const_smul c hS2raw'
  have hc_bound : ∀ k, ‖c‖ * Ccomp2 k ≤ C2 k := by
    intro k
    have hc_le : ‖c‖ ≤ predictionP row := by
      have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
      have hθle : predictionTheta row N lval ≤ 1 :=
        predictionTheta_le_one_s1 hd hN hl hlh
      have hθsq : predictionTheta row N lval ^ 2 ≤ 1 := by nlinarith
      have hp0 : 0 ≤ predictionP row := (predictionP_pos_s1 hd).le
      have hc_eq : ‖c‖ = (1 / 2 : ℝ) * (predictionP row *
          (1 - predictionTheta row N lval ^ 2)) := by
        have hp0 : 0 ≤ predictionP row := (predictionP_pos_s1 hd).le
        have h1 : 0 ≤ 1 - predictionTheta row N lval ^ 2 := by linarith
        simp only [c, norm_mul, Real.norm_eq_abs]
        have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
        have hneg : |-(predictionP row)| = predictionP row := by
          rw [abs_neg, abs_of_nonneg hp0]
        rw [hhalf, hneg, abs_of_nonneg h1]
      rw [hc_eq]
      nlinarith [hp0, hθsq]
    exact mul_le_mul_of_nonneg_right hc_le (hCcomp20 k)
  have hS2 : WBu p (predictionRadius row N lval p.2) (signH row N) 0 C2
      (fun q : Phase =>
        c * ((‖q.1‖ / predictionRadius row N lval q.2) *
          deriv (smoothExtend χ) (‖q.1‖ / predictionRadius row N lval q.2))) := by
    refine WBu.mono_const ?_ hcsmul
    intro k
    simpa using hc_bound k
  have hG := hCG (p := p) hp hBY
  have ht2 := WBu.smul hS2 hG
  have ht2' : WBu p (predictionRadius row N lval p.2) (signH row N) α CS2G
      (fun q : Phase =>
        (c * ((‖q.1‖ / predictionRadius row N lval q.2) *
            deriv (smoothExtend χ) (‖q.1‖ / predictionRadius row N lval q.2))) •
          (predictionQAlpha row N lval q.2 • rieszKernel α q.1 -
            predictionQL row N lval q.2 (rieszKernel α q.1))) := by
    have htmp : WBu p (predictionRadius row N lval p.2) (signH row N) (0 + α) CS2G
        (fun q : Phase =>
          (c * ((‖q.1‖ / predictionRadius row N lval q.2) *
              deriv (smoothExtend χ) (‖q.1‖ / predictionRadius row N lval q.2))) •
            (predictionQAlpha row N lval q.2 • rieszKernel α q.1 -
              predictionQL row N lval q.2 (rieszKernel α q.1))) := by
      simpa [CS2G] using ht2
    rwa [zero_add] at htmp
  have hsum := WBu.add ht1' ht2'
  have hsum' : WBu p (predictionRadius row N lval p.2) (signH row N) α C
      (fun q : Phase =>
        (1 - smoothExtend χ (‖q.1‖ / predictionRadius row N lval q.2)) •
            rieszKernel α q.1 +
          ((c * ((‖q.1‖ / predictionRadius row N lval q.2) *
              deriv (smoothExtend χ) (‖q.1‖ / predictionRadius row N lval q.2))) •
            (predictionQAlpha row N lval q.2 • rieszKernel α q.1 -
              predictionQL row N lval q.2 (rieszKernel α q.1)))) := by
    have htmp := hsum
    change WBu p (predictionRadius row N lval p.2) (signH row N) α C
      (fun q : Phase =>
        ((1 - smoothExtend χ (‖q.1‖ / predictionRadius row N lval q.2)) •
            rieszKernel α q.1) +
          ((c * ((‖q.1‖ / predictionRadius row N lval q.2) *
              deriv (smoothExtend χ) (‖q.1‖ / predictionRadius row N lval q.2))) •
            (predictionQAlpha row N lval q.2 • rieszKernel α q.1 -
              predictionQL row N lval q.2 (rieszKernel α q.1)))) at htmp
    exact htmp
  refine WBu.congr hsum' (fun q => ?_)
  rw [predictionQ_eq_decomp hχ row hN hl q.1 q.2]


end RieszChaos

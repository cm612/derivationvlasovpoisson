module

public import VPFPChaos.Tracking.MollifyApprox

/-!
# P3 support: time-Hölder preservation under joint mollification

The joint space-time mollification `trkP3_mollField T n mm E` convolves the time-clamped
field with the product bump kernel `trkP3_bumpKernel n m`.  If `E` has a uniform
`1/4`-Hölder modulus in time with constant `Cfin` on `[0,T]`, then the mollified field
has the same bound with the same constant `Cfin`.  The proof is the average-of-differences
decomposition: the difference of the mollified field at `s` and `t` is the integral of the
kernel against the difference of the clamped fields, and clamping to `[0,T]` is
nonexpansive.

Main declarations: `trkP3_clamp_abs_sub_le`, `trkP3_mollField_time_holder`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.P3

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Convolution
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S3
open VPFPChaos.Tracking.S2

/-- Clamping to `[0,T]` is nonexpansive. -/
lemma trkP3_clamp_abs_sub_le (T x y : ℝ) :
    |trkS2_clamp 0 T x - trkS2_clamp 0 T y| ≤ |x - y| := by
  unfold trkS2_clamp
  have hmin : |min x T - min y T| ≤ |x - y| := by
    simpa using abs_min_sub_min_le_max x T y T
  have hmax : |max 0 (min x T) - max 0 (min y T)| ≤ |min x T - min y T| := by
    simpa using abs_max_sub_max_le_max 0 (min x T) 0 (min y T)
  exact hmax.trans hmin

/-- The joint space-time mollification preserves a uniform `1/4`-Hölder modulus in time
with the same constant `Cfin`. -/
lemma trkP3_mollField_time_holder {T C₀ m κ ν Cfin : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (hCfin : 0 ≤ Cfin)
    (hHolder : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
      ‖E s x - E t x‖ ≤ Cfin * |s - t| ^ (1 / 4 : ℝ))
    (n mm : ℕ) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
      ‖trkP3_mollField T n mm E s x - trkP3_mollField T n mm E t x‖ ≤
        Cfin * |s - t| ^ (1 / 4 : ℝ) := by
  intro s hs t ht x
  rw [trkP3_mollField_apply, trkP3_mollField_apply]
  have hsx := trkP3_mollField_integrand_integrable hT hD n mm s x
  have htx := trkP3_mollField_integrand_integrable hT hD n mm t x
  have hdiff :
      (∫ p : ℝ × Pos,
          trkP3_bumpKernel n mm p • E (trkS2_clamp 0 T (s - p.1)) (x - p.2) ∂volume) -
        (∫ p : ℝ × Pos,
          trkP3_bumpKernel n mm p • E (trkS2_clamp 0 T (t - p.1)) (x - p.2) ∂volume) =
      ∫ p : ℝ × Pos,
        trkP3_bumpKernel n mm p •
          (E (trkS2_clamp 0 T (s - p.1)) (x - p.2) -
            E (trkS2_clamp 0 T (t - p.1)) (x - p.2)) ∂volume := by
    rw [← integral_sub hsx htx]
    congr 1
    funext p
    rw [smul_sub]
  rw [hdiff]
  have hsub_int : Integrable (fun p : ℝ × Pos =>
      trkP3_bumpKernel n mm p •
        (E (trkS2_clamp 0 T (s - p.1)) (x - p.2) -
          E (trkS2_clamp 0 T (t - p.1)) (x - p.2))) volume :=
    (hsx.sub htx).congr (Eventually.of_forall fun p => by
      simp only [Pi.sub_apply, smul_sub])
  let B : ℝ := Cfin * |s - t| ^ (1 / 4 : ℝ)
  have hB : Integrable (fun p : ℝ × Pos => trkP3_bumpKernel n mm p * B) volume :=
    (trkP3_bumpKernel_integrable n mm).mul_const B
  have hpoint : ∀ p : ℝ × Pos,
      ‖trkP3_bumpKernel n mm p •
          (E (trkS2_clamp 0 T (s - p.1)) (x - p.2) -
            E (trkS2_clamp 0 T (t - p.1)) (x - p.2))‖ ≤
        trkP3_bumpKernel n mm p * B := by
    intro p
    have hKnn : 0 ≤ trkP3_bumpKernel n mm p := trkP3_bumpKernel_nonneg n mm p
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hKnn]
    refine mul_le_mul_of_nonneg_left ?_ hKnn
    have hcl1 : trkS2_clamp 0 T (s - p.1) ∈ Icc (0 : ℝ) T :=
      trkS2_clamp_mem hT.le _
    have hcl2 : trkS2_clamp 0 T (t - p.1) ∈ Icc (0 : ℝ) T :=
      trkS2_clamp_mem hT.le _
    have h1 : ‖E (trkS2_clamp 0 T (s - p.1)) (x - p.2) -
        E (trkS2_clamp 0 T (t - p.1)) (x - p.2)‖ ≤
        Cfin * |trkS2_clamp 0 T (s - p.1) - trkS2_clamp 0 T (t - p.1)| ^
          (1 / 4 : ℝ) :=
      hHolder _ hcl1 _ hcl2 (x - p.2)
    have hcl : |trkS2_clamp 0 T (s - p.1) - trkS2_clamp 0 T (t - p.1)| ≤
        |(s - p.1) - (t - p.1)| := trkP3_clamp_abs_sub_le T (s - p.1) (t - p.1)
    have hst : |(s - p.1) - (t - p.1)| = |s - t| := by
      congr 1
      ring
    rw [hst] at hcl
    have hpow : |trkS2_clamp 0 T (s - p.1) - trkS2_clamp 0 T (t - p.1)| ^
          (1 / 4 : ℝ) ≤ |s - t| ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) hcl (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left hpow hCfin)
  calc ‖∫ p : ℝ × Pos,
        trkP3_bumpKernel n mm p •
          (E (trkS2_clamp 0 T (s - p.1)) (x - p.2) -
            E (trkS2_clamp 0 T (t - p.1)) (x - p.2)) ∂volume‖
      ≤ ∫ p : ℝ × Pos,
          ‖trkP3_bumpKernel n mm p •
            (E (trkS2_clamp 0 T (s - p.1)) (x - p.2) -
              E (trkS2_clamp 0 T (t - p.1)) (x - p.2))‖ ∂volume :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p : ℝ × Pos, trkP3_bumpKernel n mm p * B ∂volume :=
        integral_mono hsub_int.norm hB hpoint
    _ = B := by
        rw [integral_mul_const, trkP3_bumpKernel_integral, one_mul]

end VPFPChaos.Tracking.P3

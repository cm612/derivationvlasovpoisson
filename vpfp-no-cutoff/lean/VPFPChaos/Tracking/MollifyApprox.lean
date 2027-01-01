module

public import VPFPChaos.Tracking.MollifyTime
public import VPFPChaos.Tracking.S3.Holder
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# P3 support: approximation bound for the joint space-time mollification

The joint space-time mollification `trkP3_mollField T n m E` of the field of an
`IsData` datum approximates `E` uniformly on `[0,T]` by `C₀ (1/(n+1)) + C (1/(m+1))^{1/4}`,
where the second term uses the uniform `1/4`-Hölder modulus in time proved in block S3.

Main declaration: `trkP3_mollField_sub_le`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.P3

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Convolution
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.S3
open VPFPChaos.Tracking.S2

/-- Clamping to `[0,T]` is a contraction towards every point of `[0,T]`. -/
lemma trkP3_clamp_sub_le {T r t : ℝ} (hT : 0 ≤ T) (ht : t ∈ Icc (0 : ℝ) T) :
    |trkS2_clamp 0 T r - t| ≤ |r - t| := by
  unfold trkS2_clamp
  rcases le_total r 0 with hr | hr
  · have hmin : min r T = r := min_eq_left (hr.trans hT)
    rw [hmin, max_eq_left hr]
    rw [abs_of_nonpos (by linarith [ht.1] : (0 : ℝ) - t ≤ 0),
      abs_of_nonpos (by linarith [hr, ht.1] : r - t ≤ 0)]
    linarith [hr]
  · rcases le_total T r with hTr | hTr
    · have hmin : min r T = T := min_eq_right hTr
      rw [hmin, max_eq_right hT]
      rw [abs_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ T - t),
        abs_of_nonneg (by linarith [hTr, ht.2] : (0 : ℝ) ≤ r - t)]
      linarith [hTr]
    · have hmin : min r T = r := min_eq_left hTr
      rw [hmin, max_eq_right hr]

/-- The joint space-time mollification of an `IsData` field approximates `E` uniformly
on `[0,T]` by `C₀/(n+1) + Cfin (1/(m+1))^{1/4}`, where `Cfin` bounds the uniform
`1/4`-Hölder modulus of `E` in time. -/
lemma trkP3_mollField_sub_le {T C₀ m κ ν Cfin : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hT : 0 < T) (hD : IsData T C₀ m κ ν fIn W E γ) (hCfin : 0 ≤ Cfin)
    (hHolder : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
      ‖E s x - E t x‖ ≤ Cfin * |s - t| ^ (1 / 4 : ℝ))
    (n m : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : Pos) :
    ‖trkP3_mollField T n m E t x - E t x‖ ≤
      C₀ * (1 / ((n : ℝ) + 1)) + Cfin * (1 / ((m : ℝ) + 1)) ^ (1 / 4 : ℝ) := by
  have hC₀ : 0 ≤ C₀ := by
    have h := hD.field_le 0 ⟨le_refl 0, hT.le⟩ 0
    exact (norm_nonneg _).trans h
  have hmn : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  have hnn : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hmn4 : 0 ≤ (1 / ((m : ℝ) + 1)) ^ (1 / 4 : ℝ) :=
    Real.rpow_nonneg hmn _
  rw [trkP3_mollField_apply]
  have hint := trkP3_mollField_integrand_integrable hT hD n m t x
  have hint0 : Integrable (fun p : ℝ × Pos =>
      trkP3_bumpKernel n m p • E t x) volume :=
    (trkP3_bumpKernel_integrable n m).smul_const (E t x)
  have hconst_int : (∫ p : ℝ × Pos, trkP3_bumpKernel n m p • E t x ∂volume) = E t x := by
    rw [integral_smul_const, trkP3_bumpKernel_integral, one_smul]
  have hdiff : (∫ p : ℝ × Pos,
        trkP3_bumpKernel n m p • E (trkS2_clamp 0 T (t - p.1)) (x - p.2) ∂volume) -
      E t x =
      ∫ p : ℝ × Pos, trkP3_bumpKernel n m p •
        (E (trkS2_clamp 0 T (t - p.1)) (x - p.2) - E t x) ∂volume := by
    calc (∫ p : ℝ × Pos,
          trkP3_bumpKernel n m p • E (trkS2_clamp 0 T (t - p.1)) (x - p.2) ∂volume) -
        E t x
        = (∫ p : ℝ × Pos,
            trkP3_bumpKernel n m p • E (trkS2_clamp 0 T (t - p.1)) (x - p.2) ∂volume) -
          (∫ p : ℝ × Pos, trkP3_bumpKernel n m p • E t x ∂volume) := by
          rw [hconst_int]
      _ = ∫ p : ℝ × Pos,
            (trkP3_bumpKernel n m p • E (trkS2_clamp 0 T (t - p.1)) (x - p.2) -
              trkP3_bumpKernel n m p • E t x) ∂volume := by
          rw [integral_sub hint hint0]
      _ = ∫ p : ℝ × Pos, trkP3_bumpKernel n m p •
            (E (trkS2_clamp 0 T (t - p.1)) (x - p.2) - E t x) ∂volume := by
          congr 1
          funext p
          rw [smul_sub]
  rw [hdiff]
  let B : ℝ := C₀ * (1 / ((n : ℝ) + 1)) + Cfin * (1 / ((m : ℝ) + 1)) ^ (1 / 4 : ℝ)
  have hB : Integrable (fun p : ℝ × Pos => trkP3_bumpKernel n m p * B) volume :=
    (trkP3_bumpKernel_integrable n m).mul_const B
  have hpoint : ∀ p : ℝ × Pos,
      ‖trkP3_bumpKernel n m p •
        (E (trkS2_clamp 0 T (t - p.1)) (x - p.2) - E t x)‖ ≤
        trkP3_bumpKernel n m p * B := by
    intro p
    by_cases hp : trkP3_bumpKernel n m p = 0
    · rw [hp, zero_smul, norm_zero, zero_mul]
    · have hsupp := trkP3_bumpKernel_support n m hp
      have hKnn : 0 ≤ trkP3_bumpKernel n m p := trkP3_bumpKernel_nonneg n m p
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hKnn]
      refine mul_le_mul_of_nonneg_left ?_ hKnn
      have hsplit : E (trkS2_clamp 0 T (t - p.1)) (x - p.2) - E t x =
          (E (trkS2_clamp 0 T (t - p.1)) (x - p.2) -
              E (trkS2_clamp 0 T (t - p.1)) x) +
            (E (trkS2_clamp 0 T (t - p.1)) x - E t x) := by abel
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖E (trkS2_clamp 0 T (t - p.1)) (x - p.2) -
          E (trkS2_clamp 0 T (t - p.1)) x‖ ≤ C₀ * ‖p.2‖ := by
        have hlip := hD.field_lip (trkS2_clamp 0 T (t - p.1))
          (trkS2_clamp_mem hT.le _) (x - p.2) x
        have hdist : ‖(x - p.2) - x‖ = ‖p.2‖ := by
          rw [show (x - p.2) - x = -p.2 by abel, norm_neg]
        rwa [hdist] at hlip
      have h2 : ‖E (trkS2_clamp 0 T (t - p.1)) x - E t x‖ ≤
          Cfin * (1 / ((m : ℝ) + 1)) ^ (1 / 4 : ℝ) := by
        have hclmem : trkS2_clamp 0 T (t - p.1) ∈ Icc (0 : ℝ) T :=
          trkS2_clamp_mem hT.le _
        have hbase := hHolder (trkS2_clamp 0 T (t - p.1)) hclmem t ht x
        have hcl := trkP3_clamp_sub_le hT.le ht (r := t - p.1)
        have hcl' : |trkS2_clamp 0 T (t - p.1) - t| ≤ |p.1| := by
          have hsub : t - p.1 - t = -p.1 := by ring
          rw [hsub, abs_neg] at hcl
          exact hcl
        have hpow : |trkS2_clamp 0 T (t - p.1) - t| ^ (1 / 4 : ℝ) ≤
            |p.1| ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg _) hcl' (by norm_num)
        have hp1 : |p.1| ^ (1 / 4 : ℝ) ≤ (1 / ((m : ℝ) + 1)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg _) hsupp.1 (by norm_num)
        exact hbase.trans (mul_le_mul_of_nonneg_left (hpow.trans hp1) hCfin)
      have h1' : C₀ * ‖p.2‖ ≤ C₀ * (1 / ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hsupp.2 hC₀
      calc ‖E (trkS2_clamp 0 T (t - p.1)) (x - p.2) -
            E (trkS2_clamp 0 T (t - p.1)) x‖ +
          ‖E (trkS2_clamp 0 T (t - p.1)) x - E t x‖
          ≤ C₀ * ‖p.2‖ + Cfin * (1 / ((m : ℝ) + 1)) ^ (1 / 4 : ℝ) := add_le_add h1 h2
        _ ≤ C₀ * (1 / ((n : ℝ) + 1)) + Cfin * (1 / ((m : ℝ) + 1)) ^ (1 / 4 : ℝ) :=
            add_le_add h1' le_rfl
        _ = B := rfl
  have hintsub : Integrable (fun p : ℝ × Pos => trkP3_bumpKernel n m p •
      (E (trkS2_clamp 0 T (t - p.1)) (x - p.2) - E t x)) volume :=
    (hint.sub hint0).congr (Eventually.of_forall fun p => by simp only [Pi.sub_apply, smul_sub])
  calc ‖∫ p : ℝ × Pos, trkP3_bumpKernel n m p •
        (E (trkS2_clamp 0 T (t - p.1)) (x - p.2) - E t x) ∂volume‖
      ≤ ∫ p : ℝ × Pos, ‖trkP3_bumpKernel n m p •
          (E (trkS2_clamp 0 T (t - p.1)) (x - p.2) - E t x)‖ ∂volume :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p : ℝ × Pos, trkP3_bumpKernel n m p * B ∂volume :=
        integral_mono hintsub.norm hB hpoint
    _ = B := by
        rw [integral_mul_const, trkP3_bumpKernel_integral, one_mul]

/-- The uniform time-Hölder constant and bound extracted from `trkS3Holder_proved`. -/
lemma trkP3_holder_bound {T C₀ m κ : ℝ} (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : ℝ), 0 ≤ ν → ν ≤ 1 →
      ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
        (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        IsData T C₀ m κ ν fIn W E γ →
        ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
          ‖E s x - E t x‖ ≤ C * |s - t| ^ (1 / 4 : ℝ) := by
  obtain ⟨C, hC, h⟩ := trkS3Holder_proved T C₀ m κ hT hm hκ
  exact ⟨C, hC, fun ν hν0 hν1 fIn W E γ hD => (h ν hν0 hν1 fIn W E γ hD).1⟩

end VPFPChaos.Tracking.P3

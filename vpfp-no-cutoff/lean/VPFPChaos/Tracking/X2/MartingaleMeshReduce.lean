module

public import VPFPChaos.Tracking.X2.MartingaleMesh
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# X2: reducing the mesh conditional-MGF hypothesis to its substantive parts

`trkX2_MartMeshHyp` has five components: vanishing at zero, adaptedness of mesh
slices, exponential integrability of mesh slices, exponential integrability of
mesh increments, and the conditional MGF bound on every dyadic mesh increment.

This file shows that, once adaptedness and the conditional MGF bound are known,
the two integrability fields are equivalent to each other: each follows from
the other by writing an increment as a product of two slices and applying
Hölder's inequality in `L^2`.  Consequently, a discharge only has to supply
`zero`, `adapted`, `condMGF`, and one of the two integrability families.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open scoped NNReal ENNReal

/-- Square of a real exponential of a half multiple is the exponential of the multiple. -/
private lemma trkX2_exp_half_sq (a x : ℝ) :
    (Real.exp (a / 2 * x)) ^ 2 = Real.exp (a * x) := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

/-- If `exp (a * f)` is integrable and `f` is measurable, then `exp (a/2 * f)` is in `L²`. -/
private lemma trkX2_memLp_two_exp_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {a : ℝ} (hf : Measurable f)
    (hint : Integrable (fun ω => Real.exp (a * f ω)) P) :
    MemLp (fun ω => Real.exp (a / 2 * f ω)) 2 P := by
  have hmeas : AEStronglyMeasurable (fun ω => Real.exp (a / 2 * f ω)) P :=
    ((Real.measurable_exp.comp (measurable_const.mul hf))).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  refine hint.congr (Filter.Eventually.of_forall fun ω => ?_)
  exact (trkX2_exp_half_sq a (f ω)).symm

/-- If `exp (a * (M_{k+1} - M_k))` is integrable for every `a`, then the exponential
slices of `M` inherit exponential integrability by induction. -/
theorem trkX2_expIntegrable_of_incr
    {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ → Ω → ℝ}
    (h0 : ∀ ω, M 0 ω = 0)
    (hmeas : ∀ k : ℕ, Measurable (M k))
    (hIncr : ∀ (k : ℕ) (lam : ℝ),
      Integrable (fun ω => Real.exp (lam * (M (k + 1) ω - M k ω))) P) :
    ∀ (k : ℕ) (lam : ℝ), Integrable (fun ω => Real.exp (lam * M k ω)) P := by
  intro k
  induction k with
  | zero =>
      intro lam
      have hfun : (fun ω => Real.exp (lam * M 0 ω)) = fun _ => (1 : ℝ) := by
        funext ω; rw [h0 ω, mul_zero, Real.exp_zero]
      rw [hfun]
      exact integrable_const _
  | succ k ih =>
      intro lam
      have hmul := MemLp.integrable_mul
        (trkX2_memLp_two_exp_half (hmeas k) (ih (2 * lam)))
        (trkX2_memLp_two_exp_half ((hmeas (k + 1)).sub (hmeas k))
          (hIncr k (2 * lam)))
      refine hmul.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Pi.mul_apply, Pi.sub_apply]
      rw [← Real.exp_add]
      congr 1
      ring

/-- Full inverse direction: exponential integrability of all slices gives exponential
integrability of all increments by Hölder in `L²`. -/
theorem trkX2_incrIntegrable_of_exp
    {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ → Ω → ℝ}
    (hmeas : ∀ k : ℕ, Measurable (M k))
    (hExp : ∀ (k : ℕ) (lam : ℝ), Integrable (fun ω => Real.exp (lam * M k ω)) P) :
    ∀ (k : ℕ) (lam : ℝ),
      Integrable (fun ω => Real.exp (lam * (M (k + 1) ω - M k ω))) P := by
  intro k lam
  have hmul := MemLp.integrable_mul
    (trkX2_memLp_two_exp_half (hmeas (k + 1)) (hExp (k + 1) (2 * lam)))
    (trkX2_memLp_two_exp_half (hmeas k) (hExp k (-2 * lam)))
  refine hmul.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.mul_apply]
  rw [← Real.exp_add]
  congr 1
  ring

/-- Discharge of `trkX2_MartMeshHyp` from `zero`, `adapted`, `condMGF` and
exponential integrability of all mesh slices. -/
theorem trkX2_MartMeshHyp_of_expIntegrable
    {N : ℕ} {Tnn : ℝ≥0} {P : Measure (Config N × Noise N)} [IsProbabilityMeasure P]
    {M : ℝ → (Config N × Noise N) → ℝ} {C : ℝ}
    (hzero : ∀ ω, M 0 ω = 0)
    (hadapted : ∀ (m k : ℕ),
      StronglyMeasurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N)
        (trkX2_meshTime Tnn (2 ^ m) k)]
        (fun ω => M ((trkX2_meshTime Tnn (2 ^ m) k : ℝ≥0) : ℝ) ω))
    (hcond : ∀ (m k : ℕ), k < 2 ^ m → ∀ lam : ℝ, ∀ᵐ ω ∂P,
      (P[fun ω' => Real.exp (lam *
          (M ((trkX2_meshTime Tnn (2 ^ m) (k + 1) : ℝ≥0) : ℝ) ω' -
            M ((trkX2_meshTime Tnn (2 ^ m) k : ℝ≥0) : ℝ) ω')) |
            VPFPChaos.Dynkin.filt (U := Config N) (N := N)
              (trkX2_meshTime Tnn (2 ^ m) k)]) ω
        ≤ Real.exp (C * (Tnn : ℝ) / ((2 ^ m : ℕ) : ℝ) * lam ^ 2 / 2))
    (hExp : ∀ (m k : ℕ) (lam : ℝ),
      Integrable (fun ω => Real.exp (lam *
        M ((trkX2_meshTime Tnn (2 ^ m) k : ℝ≥0) : ℝ) ω)) P) :
    trkX2_MartMeshHyp N Tnn P M C where
  zero := hzero
  adapted := hadapted
  expIntegrable := hExp
  incrIntegrable := by
    intro m k lam
    have hmeasSlice : ∀ j : ℕ, Measurable
        (fun ω => M ((trkX2_meshTime Tnn (2 ^ m) j : ℝ≥0) : ℝ) ω) := by
      intro j
      exact ((hadapted m j).mono (VPFPChaos.Dynkin.filt_le _)).measurable
    have hExpSeq : ∀ (j : ℕ) (a : ℝ),
        Integrable (fun ω => Real.exp (a *
          M ((trkX2_meshTime Tnn (2 ^ m) j : ℝ≥0) : ℝ) ω)) P :=
      fun j a => hExp m j a
    exact trkX2_incrIntegrable_of_exp hmeasSlice hExpSeq k lam
  condMGF := hcond

/-- Discharge of `trkX2_MartMeshHyp` from `zero`, `adapted`, `condMGF` and
exponential integrability of all mesh increments. -/
theorem trkX2_MartMeshHyp_of_incrIntegrable
    {N : ℕ} {Tnn : ℝ≥0} {P : Measure (Config N × Noise N)} [IsProbabilityMeasure P]
    {M : ℝ → (Config N × Noise N) → ℝ} {C : ℝ}
    (hzero : ∀ ω, M 0 ω = 0)
    (hadapted : ∀ (m k : ℕ),
      StronglyMeasurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N)
        (trkX2_meshTime Tnn (2 ^ m) k)]
        (fun ω => M ((trkX2_meshTime Tnn (2 ^ m) k : ℝ≥0) : ℝ) ω))
    (hcond : ∀ (m k : ℕ), k < 2 ^ m → ∀ lam : ℝ, ∀ᵐ ω ∂P,
      (P[fun ω' => Real.exp (lam *
          (M ((trkX2_meshTime Tnn (2 ^ m) (k + 1) : ℝ≥0) : ℝ) ω' -
            M ((trkX2_meshTime Tnn (2 ^ m) k : ℝ≥0) : ℝ) ω')) |
            VPFPChaos.Dynkin.filt (U := Config N) (N := N)
              (trkX2_meshTime Tnn (2 ^ m) k)]) ω
        ≤ Real.exp (C * (Tnn : ℝ) / ((2 ^ m : ℕ) : ℝ) * lam ^ 2 / 2))
    (hIncr : ∀ (m k : ℕ) (lam : ℝ),
      Integrable (fun ω => Real.exp (lam *
        (M ((trkX2_meshTime Tnn (2 ^ m) (k + 1) : ℝ≥0) : ℝ) ω -
          M ((trkX2_meshTime Tnn (2 ^ m) k : ℝ≥0) : ℝ) ω))) P) :
    trkX2_MartMeshHyp N Tnn P M C where
  zero := hzero
  adapted := hadapted
  expIntegrable := by
    intro m k lam
    set n := 2 ^ m with hn
    have hmeasSeq : ∀ j : ℕ, Measurable
        (fun ω => M ((trkX2_meshTime Tnn n j : ℝ≥0) : ℝ) ω) := by
      intro j
      exact ((hadapted m j).mono (VPFPChaos.Dynkin.filt_le _)).measurable
    have h0seq : ∀ ω, M ((trkX2_meshTime Tnn n 0 : ℝ≥0) : ℝ) ω = 0 := by
      intro ω
      rw [trkX2_meshTime_zero]
      exact hzero ω
    have hIncrSeq : ∀ (j : ℕ) (a : ℝ),
        Integrable (fun ω => Real.exp (a *
          (M ((trkX2_meshTime Tnn n (j + 1) : ℝ≥0) : ℝ) ω -
            M ((trkX2_meshTime Tnn n j : ℝ≥0) : ℝ) ω))) P := by
      intro j a
      simpa only [hn] using hIncr m j a
    exact trkX2_expIntegrable_of_incr h0seq hmeasSeq hIncrSeq k lam
  incrIntegrable := hIncr
  condMGF := hcond

end VPFPChaos.Tracking.X2

module

public import RieszChaos.ProofsB.VarSup.LaplaceExponent
public import RieszChaos.ProofsB.VarSup.LaplaceFinite
public import RieszChaos.ProofsB.VarSup.LaplaceSequence
public import RieszChaos.ProofsB.VarSup.LaplaceTail
public import RieszChaos.ProofsB.VarSup.LaplaceMean

/-! # Normalization of the quadratic Gaussian likelihood (TeX 184–194) -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped Topology

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : H → Ω → ℝ} {A : H →L[ℝ] H}

/-- The spectral truncations preserve the full exponential mean in the limit.
A single exponent controls the tails for all finite spectral subsets. -/
theorem varSup_laplace_limit (hW : IsonormalProcess μ W)
    (res : HasSpectralResolution A) :
    let Y := fun z => -(1 / 2) * secondChaos res W μ z - m A
    (∀ K : ℝ, 0 < K → (∫ z, min (Real.exp (Y z)) K ∂μ) ≤ 1) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      1 - ε < ∫ z, min (Real.exp (Y z)) K ∂μ) := by
  classical
  intro Y
  obtain ⟨F,hF,hconv⟩ := varSup_laplace_sequence hW res
  let X (n : ℕ) (z : Ω) := -(1 / 2) * partialSecondChaos res W (F n) z - m A
  let L (p : ℝ) (i : res.ι) := p * res.lam i - Real.log (1 + p * res.lam i)
  have hh (p : ℝ) (hp : ∀ i, 0 < 1 + p * res.lam i) (n : ℕ) :
      Integrable (fun z => Real.exp (p * X n z)) μ ∧
      (∫ z, Real.exp (p * X n z) ∂μ) =
        Real.exp ((1/2) * ∑ i ∈ F n, L p i - p * m A) := by
    obtain ⟨hi,he⟩ := varSup_laplace_finite hW res p hp (F n)
    have heq (z : Ω) : Real.exp (p * X n z) =
        Real.exp (-(1/2) * p * partialSecondChaos res W (F n) z) / Real.exp (p * m A) := by
      rw [← Real.exp_sub]
      congr 1
      unfold X
      ring
    simp_rw [heq]
    exact ⟨hi.div_const _, by rw [integral_div, he, Real.exp_sub]⟩
  have h1 (n : ℕ) := hh 1 (fun i => by simpa only [one_mul] using res.one_add_pos i) n
  simp only [one_mul, L] at h1
  have hm : Tendsto (fun n => ∫ z, Real.exp (X n z) ∂μ) atTop (𝓝 1) := by
    simp_rw [fun n => (h1 n).2]
    simpa only [sub_self, Real.exp_zero] using (hF.sub_const (m A)).rexp
  constructor
  · intro K hK
    refine le_of_tendsto_of_tendsto (hconv K hK) hm (Eventually.of_forall fun n => ?_)
    exact integral_mono ((h1 n).1.inf (integrable_const K)) (h1 n).1
      (fun z => min_le_left _ _)
  · intro ε hε
    obtain ⟨p,hp,hpos,hs⟩ := varSup_laplace_exponent res
    let C := Real.exp ((1/2) * (∑' i, L p i) - p * m A)
    refine varSup_laplace_tail X Y p C hp (fun n => (h1 n).1)
      (fun n => (hh p hpos n).1) ?_ hm hconv hε
    intro n
    rw [(hh p hpos n).2]
    exact Real.exp_le_exp.mpr (sub_le_sub
      (mul_le_mul_of_nonneg_left (hs.sum_le_tsum (F n)
        (fun i _ => spectralLogTerm_nonneg (by linarith [hpos i]))) (by norm_num : (0:ℝ) ≤ 1/2)) le_rfl)

/-- The trace-log correction makes the Gaussian density integrate to one. -/
theorem varSup_laplace_normalized (hW : IsonormalProcess μ W)
    (res : HasSpectralResolution A) :
    let Y := fun z => Real.exp (-(1 / 2 * secondChaos res W μ z + m A))
    Integrable Y μ ∧ (∫ z, Y z ∂μ) = 1 := by
  have hc := varSup_laplace_limit hW res
  have h := (isSecondChaosLimit_secondChaos_of_isonormal res hW).1.aemeasurable
  have hy : AEMeasurable (fun z => -(1/2) * secondChaos res W μ z - m A) μ :=
    (aemeasurable_const.mul h).sub aemeasurable_const
  simpa only [sub_eq_add_neg, neg_mul, neg_add] using varSup_laplace_mean hy hc.1 hc.2

end RieszChaos.ProofsB

module

public import RieszChaos.ProofsB.GaussianLossCorrected
public import RieszChaos.ProofsB.M2MixLossAux

/-!
# Assembly of the corrected Gaussian quadratic-loss bound

This module proves the corrected empirical-to-Gaussian quadratic-loss
predicate `GaussianQuadraticLossBoundCorrected` for a `PathLossProfile`,
using the abstract replacement bounds `quadratic_loss_upper_replace` and
`quadratic_loss_lower_replace`, the empirical `X`/`Y` laws and covariances,
the Gaussian moment bounds, the spectral Gaussian tails, and the profile
backward-test adjoint `gaussianBackwardTestAdjoint_of_profile`.

The literal `GaussianQuadraticLossBound` is neither used nor modified.
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos

open PathLossMixture

noncomputable section

/-- Corrected mixture empirical-to-Gaussian quadratic-loss bound under a
`PathLossProfile`, for the actual frame `D.Φ`, with the `X` law under the
mixture reference law. -/
def MixtureQuadraticLossBoundCorrected {T : ℝ} {f : ℝ → Phase → ℝ}
    (Φ : ℝ → ℝ → Phase → Phase) (D : LinearisedPropagatorData 2 T f)
    (W : Phase → ℝ) (Mbound : ℝ)
    (m : ℕ → ℕ) (C3 c0 C6 : ℝ) : Prop := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  exact IsProbabilityMeasure (vlasovMeasure f 0) ∧ Φ = D.Φ ∧
    ∃ cq Cq : ℝ, 0 < cq ∧ 0 ≤ Cq ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (τ : ℝ), 0 < τ → τ ≤ T →
      ∀ (l : ℕ) (φ : Fin l → Phase → ℝ)
        (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)),
        Orthonormal ℝ
          (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) →
        (∀ a : Fin l, IsCbBound 3 (φ a) (C3 * (m N : ℝ) ^ 6)) →
        (l : ℝ) ≤ C6 * (m N : ℝ) ^ 6 →
        let B := gaussPLTubeCovMatrix D τ φ hφ
        let S := gaussPLMatrixEnergy B
        c0 * τ * Real.log (m N : ℝ) ≤ S → 1 ≤ S →
        (m N : ℝ) ≤ max 2 ((N : ℝ) ^ (1 / 500 : ℝ)) →
          (referenceLaw f W N .mixture τ).real
              {Z : Config N |
                gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) > S / 3} +
            (initialProductLaw (f 0) N).real
              {Z0 : Config N |
                gaussPLQuadraticForm B
                  (gaussPLVectorY D τ φ hφ Z0) < 2 * S / 3} ≤
            Cq * Real.exp (-(cq * S)) + (N : ℝ) ^ (-(1 / 4 : ℝ))

set_option maxHeartbeats 790000 in
/-- The corrected empirical-to-Gaussian quadratic-loss bound under a
`PathLossProfile`, for the actual frame `D.Φ`. -/
theorem m2mix_quadraticLossBoundCorrected_uniform_core
    {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    {Mbound : ℝ}
    (m : ℕ → ℕ) (C3 c0 C6 : ℝ) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    IsProbabilityMeasure (vlasovMeasure f 0) ∧
      (∃ cq Cq : ℝ, 0 < cq ∧ 0 ≤ Cq ∧
        ∀ (W : Phase → ℝ), IsReferenceMixtureDensity W Mbound →
        ∀ (N : ℕ), 2 ≤ N → ∀ (τ : ℝ), 0 < τ → τ ≤ T →
        ∀ (l : ℕ) (φ : Fin l → Phase → ℝ)
          (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)),
          Orthonormal ℝ
            (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) →
          (∀ a : Fin l, IsCbBound 3 (φ a) (C3 * (m N : ℝ) ^ 6)) →
          (l : ℝ) ≤ C6 * (m N : ℝ) ^ 6 →
          let B := gaussPLTubeCovMatrix D τ φ hφ
          let S := gaussPLMatrixEnergy B
          c0 * τ * Real.log (m N : ℝ) ≤ S → 1 ≤ S →
          (m N : ℝ) ≤ max 2 ((N : ℝ) ^ (1 / 500 : ℝ)) →
            (referenceLaw f W N .mixture τ).real
                {Z : Config N |
                  gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) > S / 3} +
              (initialProductLaw (f 0) N).real
                {Z0 : Config N |
                  gaussPLQuadraticForm B
                    (gaussPLVectorY D τ φ hφ Z0) < 2 * S / 3} ≤
              Cq * Real.exp (-(cq * S)) + (N : ℝ) ^ (-(1 / 4 : ℝ))) := by
  letI hfin : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  have hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ProofsB.m3_probabilityMeasure_vlasov_zero hbase
  letI hprobI : IsProbabilityMeasure (vlasovMeasure f 0) := hprob
  refine ⟨hprob, ?_⟩
  -- profile-level constants
  obtain ⟨Cb, hCbpos, hback⟩ := ProofsB.gaussianBackwardTestAdjoint_of_profile hbase D
  obtain ⟨K2, K3, hK2nn, hK3nn, hK2, hK3⟩ := gaussCutoff_deriv_bounds
  obtain ⟨K1, hK1nn, hK1⟩ := ProofsB.Mixture.gaussCutoff_deriv_one_bound
  obtain ⟨MU, hMU0, hMU⟩ := Ufam_norm_bound_gauss D hbase.hT
  let MB : ℝ := MU ^ 2 + 1
  have hMB1 : 1 ≤ MB := by
    dsimp [MB]
    have := sq_nonneg MU
    linarith only [this]
  have hMBpos : 0 < MB := lt_of_lt_of_le zero_lt_one hMB1
  let G6 : ℝ := ∫ t : ℝ, t ^ 6 ∂(gaussianReal 0 1)
  let K6 : ℝ := max 1 G6
  have hK6_1 : 1 ≤ K6 := le_max_left _ _
  have hK6nn : 0 ≤ K6 := le_trans (le_of_lt zero_lt_one) hK6_1
  have hG6_le_K6 : G6 ≤ K6 := le_max_right _ _
  let cTailUp : ℝ := 1 / (128 * MB)
  let cTailLo : ℝ := 1 / (1024 * MB ^ 2)
  let cq : ℝ := min cTailUp cTailLo
  have hcq_pos : 0 < cq := by
    dsimp [cq, cTailUp, cTailLo]
    exact lt_min (by positivity) (by positivity)
  have hcq_up : cq ≤ cTailUp := min_le_left _ _
  have hcq_lo : cq ≤ cTailLo := min_le_right _ _
  by_cases hC6 : 0 ≤ C6
  · -- main branch: test-family size is polynomially bounded
    let Cpoly : ℝ := 1 + C6 ^ 3 * C3 ^ 6 + C6 ^ 3 * (2 * Cb * C3) ^ 6 +
      (1 + MB) ^ 3 * C6 ^ 3 * K6
    have hCpoly0 : 0 ≤ Cpoly := by
      have hC6p : 0 ≤ C6 ^ 3 := pow_nonneg hC6 3
      have hC3p : 0 ≤ C3 ^ 6 := by
        rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul]
        exact sq_nonneg _
      have h2p : 0 ≤ (2 * Cb * C3) ^ 6 := by
        rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul]
        exact sq_nonneg _
      have hMBp : 0 ≤ (1 + MB) ^ 3 := pow_nonneg (by linarith only [hMB1]) 3
      have hK6p : 0 ≤ K6 := hK6nn
      dsimp [Cpoly]
      have h1 : 0 ≤ C6 ^ 3 * C3 ^ 6 := mul_nonneg hC6p hC3p
      have h2 : 0 ≤ C6 ^ 3 * (2 * Cb * C3) ^ 6 := mul_nonneg hC6p h2p
      have h3 : 0 ≤ (1 + MB) ^ 3 * C6 ^ 3 * K6 :=
        mul_nonneg (mul_nonneg hMBp hC6p) hK6p
      linarith only [h1, h2, h3]
    let Kerr : ℝ := 64 * 4 ^ (3 / 4 : ℝ) * K3 + 64 * K3 +
      24 * 4 ^ (1 / 4 : ℝ) * K2 + 24 * K2
    have h4a0 : 0 ≤ (4 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have h4b0 : 0 ≤ (4 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hKerr0 : 0 ≤ Kerr := by
      dsimp [Kerr]
      have h1 : 0 ≤ 64 * 4 ^ (3 / 4 : ℝ) * K3 :=
        mul_nonneg (mul_nonneg (by positivity) h4a0) hK3nn
      have h2 : 0 ≤ 64 * K3 := mul_nonneg (by positivity) hK3nn
      have h3 : 0 ≤ 24 * 4 ^ (1 / 4 : ℝ) * K2 :=
        mul_nonneg (mul_nonneg (by positivity) h4b0) hK2nn
      have h4 : 0 ≤ 24 * K2 := mul_nonneg (by positivity) hK2nn
      linarith only [h1, h2, h3, h4]
    let CpolyN : ℝ := Cpoly * 2 ^ 54
    have hCpolyN0 : 0 ≤ CpolyN := mul_nonneg hCpoly0 (by positivity)
    let Cbig : ℝ := (2 * Kerr + 16 * K1) * CpolyN ^ (3 / 2 : ℝ)
    have hCbignn : 0 ≤ Cbig := by
      dsimp [Cbig]
      have h32 : 0 ≤ CpolyN ^ (3 / 2 : ℝ) := Real.rpow_nonneg hCpolyN0 _
      positivity
    -- threshold above which the polynomial error is ≤ N^{-1/4}
    obtain ⟨n0, hn0⟩ := exists_nat_gt ((Cbig ^ (16 : ℕ) : ℝ))
    let N0 : ℕ := max 2 n0
    have hN02 : 2 ≤ N0 := le_max_left _ _
    have hn0real : (n0 : ℝ) ≤ (N0 : ℝ) := by
      exact_mod_cast (le_max_right 2 n0 : n0 ≤ max 2 n0)
    have hCbig16_le : (Cbig ^ (16 : ℕ) : ℝ) ≤ (N0 : ℝ) := by
      exact le_of_lt (lt_of_lt_of_le hn0 hn0real)
    have hCbig_le_N0pow : Cbig ≤ (N0 : ℝ) ^ (1 / 16 : ℝ) := by
      have hCbig16r : (Cbig ^ (16 : ℕ) : ℝ) = Cbig ^ ((16 : ℕ) : ℝ) :=
        (Real.rpow_natCast Cbig 16).symm
      have hraise := Real.rpow_le_rpow (show 0 ≤ (Cbig ^ (16 : ℕ) : ℝ) by positivity)
        hCbig16_le (by norm_num : (0 : ℝ) ≤ 1 / 16)
      have hCbig_eq : ((Cbig ^ (16 : ℕ) : ℝ)) ^ (1 / 16 : ℝ) = Cbig := by
        rw [hCbig16r, ← Real.rpow_mul hCbignn]
        norm_num
      calc Cbig = ((Cbig ^ (16 : ℕ) : ℝ)) ^ (1 / 16 : ℝ) := hCbig_eq.symm
        _ ≤ (N0 : ℝ) ^ (1 / 16 : ℝ) := hraise
    let M0 : ℝ := max 2 ((N0 : ℝ) ^ (1 / 500 : ℝ))
    let Smax0 : ℝ := C6 * M0 ^ 6 * MB ^ 2
    have hSmax0_nonneg : 0 ≤ Smax0 := by
      dsimp [Smax0]
      have hM00 : 0 ≤ M0 := le_trans (by norm_num : (0 : ℝ) ≤ 2) (le_max_left _ _)
      positivity
    let Cq : ℝ := max 2 (2 * Real.exp (cq * Smax0))
    have hCq_ge2 : 2 ≤ Cq := le_max_left _ _
    have hCq_nonneg : 0 ≤ Cq := le_trans (by norm_num : (0 : ℝ) ≤ 2) hCq_ge2
    have hCq_exp : 2 * Real.exp (cq * Smax0) ≤ Cq := le_max_right _ _
    refine ⟨cq, Cq, hcq_pos, hCq_nonneg, ?_⟩
    dsimp only
    intro W hW Nraw hN2 τ hτ0 hτT l φ hφ horth hCb hlb hSlow hS1 hmN
    cases Nraw with
    | zero => omega
    | succ n =>
    have hnpos : 1 ≤ n := by omega
    let N : ℕ := n + 1
    let B : Matrix (Fin l) (Fin l) ℝ := gaussPLTubeCovMatrix D τ φ hφ
    let S : ℝ := gaussPLMatrixEnergy B
    have hSlowB : c0 * τ * Real.log (m N : ℝ) ≤ S := by simpa [B, S] using hSlow
    have hS1B : 1 ≤ S := by simpa [B, S] using hS1
    have hl_pos : 1 ≤ l := one_le_of_one_le_gaussPLMatrixEnergy (l := l) (B := B) (by simpa [S] using hS1B)
    have hτmem : τ ∈ profileTimeInterval T := ⟨le_of_lt hτ0, by linarith only [hτT]⟩
    let A : ℝ := C3 * (m N : ℝ) ^ 6
    have hA0 : 0 ≤ A := by
      have a0 : Fin l := ⟨0, by omega⟩
      exact cbBound_nonneg (hCb a0)
    have hBherm : B.IsHermitian := gaussPLTubeCovMatrix_isHermitian D τ φ hφ
    obtain ⟨hpos, hMB⟩ := tubeCovMatrix_norm_bound D φ hφ horth hMU0 (hMU τ hτmem)
    have hMB' : ∀ i : Fin l, |hBherm.eigenvalues i| ≤ MB := by
      intro i
      have := hMB i
      simpa [MB, hBherm, B] using this
    have hpos' : ∀ i : Fin l, 0 ≤ 1 + hBherm.eigenvalues i := by
      intro i
      simpa [hBherm, B] using hpos i
    -- n and s (N is definitionally n+1)
    have hn : n + 1 = N := rfl
    let s : ℝ := (Real.sqrt ((N : ℝ)))⁻¹
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hs0 : 0 < s := by
      dsimp [s]
      positivity
    have hs2 : s ^ 2 = (((n + 1 : ℕ) : ℝ))⁻¹ := by
      rw [hn]
      dsimp [s]
      rw [inv_pow, Real.sq_sqrt hNpos.le]
    -- common sixth-moment majorant
    let M6 : ℝ := max 1 ((l : ℝ) ^ 3 * A ^ 6 +
      (l : ℝ) ^ 3 * (2 * Cb * A) ^ 6 +
      (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6)
    have hM6_1 : 1 ≤ M6 := le_max_left _ _
    have hM6nn : 0 ≤ M6 := le_trans zero_le_one hM6_1
    let M2 : ℝ := M6 ^ (2 / 3 : ℝ)
    let M4 : ℝ := M6 ^ (2 / 3 : ℝ)
    have hM2nn : 0 ≤ M2 := Real.rpow_nonneg hM6nn _
    have hM4nn : 0 ≤ M4 := Real.rpow_nonneg hM6nn _
    have hM13_le_M23 : M6 ^ (1 / 3 : ℝ) ≤ M6 ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hM6_1 (by norm_num)
    -- measures
    let μX : Measure (Euc l) := gaussPLXLaw f φ
    let μY : Measure (Euc l) := gaussPLYLaw D (τ := τ) φ hφ
    let μG : Measure (Euc l) := ProofsB.eigenGaussianLaw B hBherm
    haveI hμXprob : IsProbabilityMeasure μX := by
      dsimp [μX, gaussPLXLaw]
      infer_instance
    haveI hμYprob : IsProbabilityMeasure μY := by
      dsimp [μY, gaussPLYLaw]
      infer_instance
    haveI hμGprob : IsProbabilityMeasure μG := by
      dsimp [μG]
      infer_instance
    -- sixth-moment bounds
    have hX6raw := gaussPLXLaw_norm_pow_le φ hφ hA0 hCb 3
    have hX6int : Integrable (fun z : Euc l => ‖z‖ ^ 6) μX := by
      dsimp [μX]
      simpa using hX6raw.1
    have hX6bound : (∫ z : Euc l, ‖z‖ ^ 6 ∂μX) ≤ M6 := by
      have hle1 : (∫ z : Euc l, ‖z‖ ^ 6 ∂μX) ≤ ((l : ℝ) * A ^ 2) ^ 3 := by
        dsimp [μX]
        simpa [mul_comm] using hX6raw.2
      have hle2 : ((l : ℝ) * A ^ 2) ^ 3 ≤ (l : ℝ) ^ 3 * A ^ 6 := by
        exact le_of_eq (by ring)
      have hsum_le : (l : ℝ) ^ 3 * A ^ 6 ≤ M6 := by
        have hterm_le : (l : ℝ) ^ 3 * A ^ 6 ≤ (l : ℝ) ^ 3 * A ^ 6 +
            (l : ℝ) ^ 3 * (2 * Cb * A) ^ 6 +
            (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6 := by
          have hR1 : 0 ≤ (l : ℝ) ^ 3 * (2 * Cb * A) ^ 6 := by positivity
          have hR2 : 0 ≤ (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6 := by positivity
          linarith only [hR1, hR2]
        exact le_trans hterm_le (le_max_right 1 _)
      exact hle1.trans (hle2.trans hsum_le)
    have hstd6raw := stdGaussian_norm_pow2_moments (l := l) 3 (by norm_num)
    have hstd6int : Integrable (fun z : Euc l => ‖z‖ ^ 6) (stdGaussian (Euc l)) := by
      simpa using hstd6raw.1
    have hstd6bound : (∫ z : Euc l, ‖z‖ ^ 6 ∂(stdGaussian (Euc l))) ≤ M6 := by
      have hle1 : (∫ z : Euc l, ‖z‖ ^ 6 ∂(stdGaussian (Euc l))) ≤
          (l : ℝ) ^ 3 * G6 := by
        have := hstd6raw.2
        simpa [G6, mul_comm, mul_left_comm, mul_assoc] using this
      have hle2 : (l : ℝ) ^ 3 * G6 ≤ (l : ℝ) ^ 3 * K6 :=
        mul_le_mul_of_nonneg_left hG6_le_K6 (by positivity)
      have hle3 : (l : ℝ) ^ 3 * K6 ≤ (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6 := by
        have h1MB : 1 ≤ (1 + MB) ^ 3 := by
          have : 1 ≤ 1 + MB := by linarith only [hMB1]
          calc (1 : ℝ) = 1 ^ 3 := by norm_num
            _ ≤ (1 + MB) ^ 3 := pow_le_pow_left₀ (by norm_num) this 3
        have hL0 : 0 ≤ (l : ℝ) ^ 3 * K6 := by positivity
        calc (l : ℝ) ^ 3 * K6 = 1 * ((l : ℝ) ^ 3 * K6) := (one_mul _).symm
          _ ≤ (1 + MB) ^ 3 * ((l : ℝ) ^ 3 * K6) :=
              mul_le_mul_of_nonneg_right h1MB hL0
          _ = (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6 := by ring
      have hsum_le : (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6 ≤ M6 := by
        have hterm_le : (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6 ≤
            (l : ℝ) ^ 3 * A ^ 6 +
            (l : ℝ) ^ 3 * (2 * Cb * A) ^ 6 +
            (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6 := by
          have hR1 : 0 ≤ (l : ℝ) ^ 3 * A ^ 6 := by positivity
          have hR2 : 0 ≤ (l : ℝ) ^ 3 * (2 * Cb * A) ^ 6 := by positivity
          linarith only [hR1, hR2]
        exact le_trans hterm_le (le_max_right 1 _)
      exact hle1.trans (hle2.trans (hle3.trans hsum_le))
    have heig6raw := eigenGaussianLaw_norm_pow2_moments B hBherm hpos' MB hMB1 hMB' 3 (by norm_num)
    have heig6int : Integrable (fun z : Euc l => ‖z‖ ^ 6) μG := by
      dsimp [μG]
      simpa using heig6raw.1
    have heig6bound : (∫ z : Euc l, ‖z‖ ^ 6 ∂μG) ≤ M6 := by
      have hle1 : (∫ z : Euc l, ‖z‖ ^ 6 ∂μG) ≤
          (1 + MB) ^ 3 * ((l : ℝ) ^ 3 * G6) := by
        dsimp [μG]
        have := heig6raw.2
        simpa [G6, mul_comm, mul_left_comm, mul_assoc] using this
      have hle2 : (1 + MB) ^ 3 * ((l : ℝ) ^ 3 * G6) ≤
          (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6 := by
        have h1 : 0 ≤ (1 + MB) ^ 3 := by positivity
        have h2 : (l : ℝ) ^ 3 * G6 ≤ (l : ℝ) ^ 3 * K6 :=
          mul_le_mul_of_nonneg_left hG6_le_K6 (by positivity)
        calc (1 + MB) ^ 3 * ((l : ℝ) ^ 3 * G6)
            ≤ (1 + MB) ^ 3 * ((l : ℝ) ^ 3 * K6) := mul_le_mul_of_nonneg_left h2 h1
          _ = (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6 := by ring
      have hsum_le : (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6 ≤ M6 := by
        have hterm_le : (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6 ≤
            (l : ℝ) ^ 3 * A ^ 6 +
            (l : ℝ) ^ 3 * (2 * Cb * A) ^ 6 +
            (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6 := by
          have hR1 : 0 ≤ (l : ℝ) ^ 3 * A ^ 6 := by positivity
          have hR2 : 0 ≤ (l : ℝ) ^ 3 * (2 * Cb * A) ^ 6 := by positivity
          linarith only [hR1, hR2]
        exact le_trans hterm_le (le_max_right 1 _)
      exact hle1.trans (hle2.trans hsum_le)
    have hYraw := yVec_norm_six_le_of_backward D hCbpos hback hτmem φ hφ hA0 hCb
    have hYlaw6 := gaussPLYLaw_norm_six_le D φ hφ hYraw.1 hYraw.2
    have hY6int : Integrable (fun z : Euc l => ‖z‖ ^ 6) μY := by
      dsimp [μY]
      exact hYlaw6.1
    have hY6bound : (∫ z : Euc l, ‖z‖ ^ 6 ∂μY) ≤ M6 := by
      have hle1 : (∫ z : Euc l, ‖z‖ ^ 6 ∂μY) ≤ (l : ℝ) ^ 3 * (2 * Cb * A) ^ 6 := by
        dsimp [μY]
        exact hYlaw6.2
      have hsum_le : (l : ℝ) ^ 3 * (2 * Cb * A) ^ 6 ≤ M6 := by
        have hterm_le : (l : ℝ) ^ 3 * (2 * Cb * A) ^ 6 ≤
            (l : ℝ) ^ 3 * A ^ 6 +
            (l : ℝ) ^ 3 * (2 * Cb * A) ^ 6 +
            (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6 := by
          have hR1 : 0 ≤ (l : ℝ) ^ 3 * A ^ 6 := by positivity
          have hR2 : 0 ≤ (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6 := by positivity
          linarith only [hR1, hR2]
        exact le_trans hterm_le (le_max_right 1 _)
      exact hle1.trans hsum_le
    -- moment-two/four consequences
    obtain ⟨hX2int, hX4int, hX2b, hX4b⟩ :=
      moment_two_four_of_six (l := l) (μ := μX) hX6int hM6nn hX6bound
    have hX2b' : (∫ z : Euc l, ‖z‖ ^ 2 ∂μX) ≤ M2 := by
      exact hX2b.trans (by simpa [M2] using hM13_le_M23)
    have hX4b' : (∫ z : Euc l, ‖z‖ ^ 4 ∂μX) ≤ M4 := by
      simpa [M4] using hX4b
    obtain ⟨hY2int, hY4int, hY2b, hY4b⟩ :=
      moment_two_four_of_six (l := l) (μ := μY) hY6int hM6nn hY6bound
    have hY2b' : (∫ z : Euc l, ‖z‖ ^ 2 ∂μY) ≤ M2 := by
      exact hY2b.trans (by simpa [M2] using hM13_le_M23)
    have hY4b' : (∫ z : Euc l, ‖z‖ ^ 4 ∂μY) ≤ M4 := by
      simpa [M4] using hY4b
    obtain ⟨hG2int, hG4int, hG2b, hG4b⟩ :=
      moment_two_four_of_six (l := l) (μ := μG) heig6int hM6nn heig6bound
    have hG2b' : (∫ z : Euc l, ‖z‖ ^ 2 ∂μG) ≤ M2 := by
      exact hG2b.trans (by simpa [M2] using hM13_le_M23)
    have hG4b' : (∫ z : Euc l, ‖z‖ ^ 4 ∂μG) ≤ M4 := by
      simpa [M4] using hG4b
    obtain ⟨hS2int, hS4int, hS2b, hS4b⟩ :=
      moment_two_four_of_six (l := l) (μ := stdGaussian (Euc l)) hstd6int hM6nn hstd6bound
    have hS2b' : (∫ z : Euc l, ‖z‖ ^ 2 ∂(stdGaussian (Euc l))) ≤ M2 := by
      exact hS2b.trans (by simpa [M2] using hM13_le_M23)
    have hS4b' : (∫ z : Euc l, ‖z‖ ^ 4 ∂(stdGaussian (Euc l))) ≤ M4 := by
      simpa [M4] using hS4b
    -- mixture X-event law identity and upper replacement bound
    have hXeq_raw := ProofsB.Mixture.measureReal_X_upper_event_mixture hbase D hW hτmem n φ hφ B
    let μW : Measure (Euc l) :=
      (oneParticleMeasure W).map (fun z : Phase => testVec φ (D.Φ 0 τ z))
    let q : Measure (Euc l) :=
      ENNReal.ofReal (1 - (((n + 1 : ℕ) : ℝ))⁻¹) • μX +
        ENNReal.ofReal (((n + 1 : ℕ) : ℝ))⁻¹ • μW
    have hXevent_eq : (referenceLaw f W N .mixture τ).real
        {Z : Config N | S / 3 < gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z)} =
      (Measure.pi (fun _ : Fin (n + 1) => q)).real
        {x : Fin (n + 1) → Euc l |
          S / 3 < ProofsB.euclidQuad B (sumNorm_v3 n s x)} := by
      simpa [μX, μW, q, B, S, s, N] using hXeq_raw
    have hμWprob : IsProbabilityMeasure μW := by
      dsimp [μW]
      have hLmeas : Measurable (fun z : Phase => testVec φ (D.Φ 0 τ z)) :=
        (measurable_testVec φ hφ).comp ((D.frame.pushes_measure_backward τ hτmem).measurable)
      exact (Measure.isProbabilityMeasure_map_iff hLmeas.aemeasurable).2 hW.probability
    have hqprob : IsProbabilityMeasure q := by
      have ha0 : 0 ≤ 1 - (((n + 1 : ℕ) : ℝ))⁻¹ :=
        one_sub_inv_natCast_nonneg (n + 1)
      have hb0 : 0 ≤ (((n + 1 : ℕ) : ℝ))⁻¹ := inv_natCast_nonneg (n + 1)
      have hab : (1 - (((n + 1 : ℕ) : ℝ))⁻¹) + (((n + 1 : ℕ) : ℝ))⁻¹ = 1 := by ring
      exact ProofsB.Mixture.isProbabilityMeasure_convex ha0 hb0 hab
    have hW2data := ProofsB.Mixture.mixtureWLaw_second_moment_le (W := W) D hτmem φ hφ hA0 hCb hW.probability
    have hW2int : Integrable (fun z : Euc l => ‖z‖ ^ 2) μW := hW2data.1
    have hW2le : (∫ z : Euc l, ‖z‖ ^ 2 ∂μW) ≤ (l : ℝ) * A ^ 2 := hW2data.2
    let A2 : ℝ := (l : ℝ) * A ^ 2
    let M2w : ℝ := max M2 A2
    have hM2w0 : 0 ≤ M2w := le_trans hM2nn (le_max_left _ _)
    have hX2w : (∫ z : Euc l, ‖z‖ ^ 2 ∂μX) ≤ M2w := hX2b'.trans (le_max_left _ _)
    have hW2w : (∫ z : Euc l, ‖z‖ ^ 2 ∂μW) ≤ M2w := by
      simpa [M2w, A2] using hW2le.trans (le_max_right M2 ((l : ℝ) * A ^ 2))
    let delta : ℝ := 16 * K1 * s ^ 2 * Real.sqrt (N : ℝ) * M2w
    have hFB_lip : ∀ x y : Euc l,
        |gaussCutoff (quadU B B.trace S x) - gaussCutoff (quadU B B.trace S y)| ≤
          K1 * (‖x‖ + ‖y‖) * ‖x - y‖ := by
      have h := ProofsB.Mixture.majorant_energy_lipschitz B (by simpa [S] using hS1B) hK1
      simpa [S] using h
    have hmix_diff := ProofsB.Mixture.integral_pi_convex_weighted_le (l := l) (n := n) hnpos
      (μ := μX) (ν := μW)
      (gaussPLXLaw_mean_zero φ hφ) hX2int hW2int hM2w0 hX2w hW2w
      (majorant_continuous B B.trace S) (majorant_abs_le_one B B.trace S)
      hK1nn hFB_lip hs0.le
    have hmix_diff' : |(∫ x : Fin (n + 1) → Euc l,
          gaussCutoff (quadU B B.trace S (sumNorm_v3 n s x)) ∂
            (Measure.pi (fun _ : Fin (n + 1) => q))) -
        (∫ x : Fin (n + 1) → Euc l,
          gaussCutoff (quadU B B.trace S (sumNorm_v3 n s x)) ∂
            (Measure.pi (fun _ : Fin (n + 1) => μX)))| ≤ delta := by
      simpa [delta, N, q] using hmix_diff
    have hμXint_bound : (∫ x : Fin (n + 1) → Euc l,
        gaussCutoff (quadU B B.trace S (sumNorm_v3 n s x)) ∂
          (Measure.pi (fun _ : Fin (n + 1) => μX))) ≤
        quadraticReplaceError n B S M2 M4 M6 s K2 K3 +
          Real.exp (-(cTailUp * S)) := by
      -- Gaussian proxy is stdGaussian; its normalized sum is standard Gaussian
      have hmap_std : Measure.map (sumNorm_v3 (l := l) n s)
          (Measure.pi (fun _ : Fin (n + 1) => stdGaussian (Euc l))) =
          stdGaussian (Euc l) := by
        have hs0N : 0 < (((n + 1 : ℕ) : ℝ))⁻¹ := by positivity
        have h := stdGaussian_map_sumNorm (E := Euc l) (N := n + 1) hs0N s hs0 hs2
        change Measure.map (fun x : Fin (n + 1) → Euc l => s • ∑ i, x i)
          (Measure.pi (fun _ : Fin (n + 1) => stdGaussian (Euc l))) = stdGaussian (Euc l)
        exact h
      have htail_std := stdGaussian_euclidQuad_upper_tail_of_eigen_bound
        B hBherm MB hMB1 hMB' (S := S) rfl hS1B
      have hcoefUp : S / (128 * MB) = cTailUp * S := by
        dsimp [cTailUp]
        field_simp
      have htail : (Measure.map (sumNorm_v3 n s)
            (Measure.pi (fun _ : Fin (n + 1) => stdGaussian (Euc l)))).real
              {y : Euc l | S / 4 ≤ ProofsB.euclidQuad B y} ≤
          Real.exp (-(cTailUp * S)) := by
        rw [hmap_std]
        calc (stdGaussian (Euc l)).real {y : Euc l | S / 4 ≤ ProofsB.euclidQuad B y}
            ≤ Real.exp (-(S / (128 * MB))) := by simpa [S] using htail_std
          _ = Real.exp (-(cTailUp * S)) := by rw [hcoefUp]
      have hres := ProofsB.Mixture.quadratic_majorant_upper_integral (l := l) (n := n) (B := B)
        hBherm hS1B (μZ := μX) (μG := stdGaussian (Euc l))
        (gaussPLXLaw_mean_zero φ hφ)
        (by simp)
        (fun a b => by
          dsimp [μX]
          exact gaussPLXLaw_cov_eq_stdGaussian φ hφ horth a b)
        hX2int hX4int hX6int hS2int hS4int hstd6int
        hM2nn hM4nn hM6nn hX2b' hX4b' hX6bound
        hS2b' hS4b' hstd6bound hs0 hs2 hK2nn hK3nn hK2 hK3
        (cTail := cTailUp) (by dsimp [cTailUp]; positivity) htail
      simpa [S] using hres
    have hXu : (Measure.pi (fun _ : Fin (n + 1) => q)).real
          {x : Fin (n + 1) → Euc l |
            S / 3 < ProofsB.euclidQuad B (sumNorm_v3 n s x)} ≤
        quadraticReplaceError n B S M2 M4 M6 s K2 K3 +
          Real.exp (-(cTailUp * S)) + delta := by
      have hev := ProofsB.Mixture.event_real_le_majorant_integral (l := l) (n := n)
        B (by simpa [S] using hS1B) q s
      have hev' : (Measure.pi (fun _ : Fin (n + 1) => q)).real
            {x : Fin (n + 1) → Euc l |
              S / 3 < ProofsB.euclidQuad B (sumNorm_v3 n s x)} ≤
          ∫ x : Fin (n + 1) → Euc l,
            gaussCutoff (quadU B B.trace S (sumNorm_v3 n s x)) ∂
              (Measure.pi (fun _ : Fin (n + 1) => q)) := by
        simpa [S] using hev
      have hdiff_le : (∫ x : Fin (n + 1) → Euc l,
            gaussCutoff (quadU B B.trace S (sumNorm_v3 n s x)) ∂
              (Measure.pi (fun _ : Fin (n + 1) => q))) -
          (∫ x : Fin (n + 1) → Euc l,
            gaussCutoff (quadU B B.trace S (sumNorm_v3 n s x)) ∂
              (Measure.pi (fun _ : Fin (n + 1) => μX))) ≤ delta :=
        (le_abs_self _).trans hmix_diff'
      calc (Measure.pi (fun _ : Fin (n + 1) => q)).real
            {x : Fin (n + 1) → Euc l |
              S / 3 < ProofsB.euclidQuad B (sumNorm_v3 n s x)}
          ≤ ∫ x, gaussCutoff (quadU B B.trace S (sumNorm_v3 n s x)) ∂
              (Measure.pi (fun _ : Fin (n + 1) => q)) := hev'
        _ ≤ (∫ x, gaussCutoff (quadU B B.trace S (sumNorm_v3 n s x)) ∂
              (Measure.pi (fun _ : Fin (n + 1) => μX))) + delta := by linarith
        _ ≤ quadraticReplaceError n B S M2 M4 M6 s K2 K3 +
              Real.exp (-(cTailUp * S)) + delta := by linarith
    have hXle : (referenceLaw f W N .mixture τ).real
          {Z : Config N | S / 3 < gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z)} ≤
        quadraticReplaceError n B S M2 M4 M6 s K2 K3 +
          Real.exp (-(cTailUp * S)) + delta := by
      rw [hXevent_eq]; exact hXu
    -- Y-event law identity and lower replacement bound
    have hYeq_raw := measureReal_Y_event_eq (τ := τ) D n φ hφ B
    have hYevent_eq :
        (initialProductLaw (f 0) N).real
            {Z0 : Config N | gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) < 2 * S / 3} =
          (Measure.pi (fun _ : Fin (n + 1) => μY)).real
            {x : Fin (n + 1) → Euc l |
              ProofsB.euclidQuad B (sumNorm_v3 n s x) < 2 * S / 3} := by
      simpa [μY, B, S, s, N] using hYeq_raw
    have hYl : (Measure.pi (fun _ : Fin (n + 1) => μY)).real
          {x : Fin (n + 1) → Euc l |
            ProofsB.euclidQuad B (sumNorm_v3 n s x) < 2 * S / 3} ≤
        quadraticReplaceError n B S M2 M4 M6 s K2 K3 +
          Real.exp (-(cTailLo * S)) := by
      have hmap_eig : Measure.map (sumNorm_v3 (l := l) n s)
          (Measure.pi (fun _ : Fin (n + 1) => ProofsB.eigenGaussianLaw B hBherm)) =
          ProofsB.eigenGaussianLaw B hBherm :=
        eigenGaussianLaw_map_sumNorm B hBherm hs0 hs2
      have htail_eig := eigenGaussianLaw_euclidQuad_lower_tail_of_eigen_bound
        B hBherm hpos' MB hMB1 hMB' (S := S) rfl hS1B
      have hcoefLo : S / (1024 * MB ^ 2) = cTailLo * S := by
        dsimp [cTailLo]
        field_simp
      have htail : (Measure.map (sumNorm_v3 n s)
            (Measure.pi (fun _ : Fin (n + 1) => ProofsB.eigenGaussianLaw B hBherm))).real
              {y : Euc l | ProofsB.euclidQuad B y - S ≤ -(S / 4)} ≤
          Real.exp (-(cTailLo * S)) := by
        rw [hmap_eig]
        calc (ProofsB.eigenGaussianLaw B hBherm).real
              {y : Euc l | ProofsB.euclidQuad B y - S ≤ -(S / 4)}
            ≤ Real.exp (-(S / (1024 * MB ^ 2))) := by simpa [S] using htail_eig
          _ = Real.exp (-(cTailLo * S)) := by rw [hcoefLo]
      have hres := quadratic_loss_lower_replace (l := l) (n := n) (B := B)
        hBherm hS1B (μZ := μY) (μG := ProofsB.eigenGaussianLaw B hBherm)
        (gaussPLYLaw_mean_zero D hbase.hT hτmem φ hφ)
        (by simpa [μG] using ProofsB.eigenGaussianLaw_integral_id B hBherm)
        (fun a b => by
          dsimp [μY]
          exact gaussPLYLaw_cov_eq_eigenGaussianLaw D hbase.hT hτmem φ hφ horth hMB1 hMB' a b)
        hY2int hY4int hY6int hG2int hG4int heig6int
        hM2nn hM4nn hM6nn hY2b' hY4b' hY6bound
        hG2b' hG4b' heig6bound hs0 hs2 hK2nn hK3nn hK2 hK3
        (cTail := cTailLo) (by dsimp [cTailLo]; positivity) htail
      simpa [S] using hres
    -- summation of the mixture X bound and the Y replacement bound
    have hXY_le : (referenceLaw f W N .mixture τ).real
            {Z : Config N | S / 3 < gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z)} +
          (initialProductLaw (f 0) N).real
            {Z0 : Config N | gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) < 2 * S / 3} ≤
        2 * quadraticReplaceError n B S M2 M4 M6 s K2 K3 +
          2 * Real.exp (-(cq * S)) + delta := by
      have hYle : (initialProductLaw (f 0) N).real
            {Z0 : Config N | gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) < 2 * S / 3} ≤
          quadraticReplaceError n B S M2 M4 M6 s K2 K3 +
            Real.exp (-(cTailLo * S)) := by
        rw [hYevent_eq]; exact hYl
      have hSup : Real.exp (-(cTailUp * S)) ≤ Real.exp (-(cq * S)) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right hcq_up (le_of_lt (lt_of_lt_of_le zero_lt_one hS1B))
        linarith only [this]
      have hSlo : Real.exp (-(cTailLo * S)) ≤ Real.exp (-(cq * S)) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right hcq_lo (le_of_lt (lt_of_lt_of_le zero_lt_one hS1B))
        linarith only [this]
      calc _ ≤ (quadraticReplaceError n B S M2 M4 M6 s K2 K3 +
            Real.exp (-(cTailUp * S)) + delta) +
            (quadraticReplaceError n B S M2 M4 M6 s K2 K3 +
              Real.exp (-(cTailLo * S))) := add_le_add hXle hYle
        _ ≤ (quadraticReplaceError n B S M2 M4 M6 s K2 K3 +
            Real.exp (-(cq * S)) + delta) +
            (quadraticReplaceError n B S M2 M4 M6 s K2 K3 +
              Real.exp (-(cq * S))) := by
          have := add_le_add hSup hSlo
          linarith only [this]
        _ = 2 * quadraticReplaceError n B S M2 M4 M6 s K2 K3 +
            2 * Real.exp (-(cq * S)) + delta := by ring
    -- polynomial bound for M6
    have hmN_nonneg : 0 ≤ (m N : ℝ) := Nat.cast_nonneg _
    have hmN_le_two : (m N : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 500 : ℝ) := by
      have hNpow1 : 1 ≤ (N : ℝ) ^ (1 / 500 : ℝ) :=
        Real.one_le_rpow hN1 (by norm_num)
      have hmax : max 2 ((N : ℝ) ^ (1 / 500 : ℝ)) ≤ 2 * (N : ℝ) ^ (1 / 500 : ℝ) := by
        apply max_le
        · linarith only [hNpow1]
        · have hNpow0 : 0 ≤ (N : ℝ) ^ (1 / 500 : ℝ) :=
            Real.rpow_nonneg hNpos.le _
          linarith only [hNpow1, hNpow0]
      exact hmN.trans hmax
    have hM_le_two : max 1 (m N : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 500 : ℝ) := by
      apply max_le
      · have hNpow1 : 1 ≤ (N : ℝ) ^ (1 / 500 : ℝ) :=
          Real.one_le_rpow hN1 (by norm_num)
        linarith only [hNpow1]
      · exact hmN_le_two
    let Mvar : ℝ := max 1 (m N : ℝ)
    have hMvar1 : 1 ≤ Mvar := le_max_left _ _
    have hMvar0 : 0 ≤ Mvar := le_trans zero_le_one hMvar1
    have hMvar_le : Mvar ≤ 2 * (N : ℝ) ^ (1 / 500 : ℝ) := hM_le_two
    have hMvar_pow_le : Mvar ^ 54 ≤ (2 * (N : ℝ) ^ (1 / 500 : ℝ)) ^ 54 :=
      pow_le_pow_left₀ hMvar0 hMvar_le 54
    have hNpow_eq : ((N : ℝ) ^ (1 / 500 : ℝ)) ^ 54 = (N : ℝ) ^ (27 / 250 : ℝ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 500 : ℝ)) 54,
        ← Real.rpow_mul hNpos.le]
      norm_num
    have hNpow_mono : (N : ℝ) ^ (27 / 250 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hMvar_pow_le_N : Mvar ^ 54 ≤ 2 ^ 54 * (N : ℝ) ^ (1 / 8 : ℝ) := by
      calc Mvar ^ 54 ≤ (2 * (N : ℝ) ^ (1 / 500 : ℝ)) ^ 54 := hMvar_pow_le
        _ = 2 ^ 54 * ((N : ℝ) ^ (1 / 500 : ℝ)) ^ 54 := by rw [mul_pow]
        _ = 2 ^ 54 * (N : ℝ) ^ (27 / 250 : ℝ) := by rw [hNpow_eq]
        _ ≤ 2 ^ 54 * (N : ℝ) ^ (1 / 8 : ℝ) := by
          exact mul_le_mul_of_nonneg_left hNpow_mono (by positivity)
    have hM6_def_le : M6 ≤ Cpoly * Mvar ^ 54 := by
      -- bound each of the three summands
      have hl3_le : (l : ℝ) ^ 3 ≤ C6 ^ 3 * (m N : ℝ) ^ 18 := by
        have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
        have hpow := pow_le_pow_left₀ hl0 hlb 3
        calc (l : ℝ) ^ 3 ≤ (C6 * (m N : ℝ) ^ 6) ^ 3 := hpow
          _ = C6 ^ 3 * (m N : ℝ) ^ 18 := by ring
      have hm18_le_M54 : (m N : ℝ) ^ 18 ≤ Mvar ^ 54 := by
        have h1 : (m N : ℝ) ^ 18 ≤ Mvar ^ 18 :=
          pow_le_pow_left₀ hmN_nonneg (le_max_right 1 _) 18
        have h2 : Mvar ^ 18 ≤ Mvar ^ 54 :=
          pow_le_pow_right₀ hMvar1 (by norm_num : 18 ≤ 54)
        exact h1.trans h2
      have hm54_le_M54 : (m N : ℝ) ^ 54 ≤ Mvar ^ 54 := by
        have h := pow_le_pow_left₀ hmN_nonneg (le_max_right 1 _) 54
        exact h
      have hAeq : A = C3 * (m N : ℝ) ^ 6 := rfl
      have ht1 : (l : ℝ) ^ 3 * A ^ 6 ≤ C6 ^ 3 * C3 ^ 6 * Mvar ^ 54 := by
        rw [hAeq]
        calc (l : ℝ) ^ 3 * (C3 * (m N : ℝ) ^ 6) ^ 6
            ≤ (C6 ^ 3 * (m N : ℝ) ^ 18) * (C3 * (m N : ℝ) ^ 6) ^ 6 := by
              gcongr
          _ = (C6 ^ 3 * C3 ^ 6) * (m N : ℝ) ^ 54 := by ring
          _ ≤ (C6 ^ 3 * C3 ^ 6) * Mvar ^ 54 := by
              gcongr
      have ht2 : (l : ℝ) ^ 3 * (2 * Cb * A) ^ 6 ≤
          C6 ^ 3 * (2 * Cb * C3) ^ 6 * Mvar ^ 54 := by
        rw [hAeq]
        calc (l : ℝ) ^ 3 * (2 * Cb * (C3 * (m N : ℝ) ^ 6)) ^ 6
            ≤ (C6 ^ 3 * (m N : ℝ) ^ 18) *
                (2 * Cb * (C3 * (m N : ℝ) ^ 6)) ^ 6 := by gcongr
          _ = (C6 ^ 3 * (2 * Cb * C3) ^ 6) * (m N : ℝ) ^ 54 := by ring
          _ ≤ (C6 ^ 3 * (2 * Cb * C3) ^ 6) * Mvar ^ 54 := by gcongr
      have ht3 : (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6 ≤
          (1 + MB) ^ 3 * C6 ^ 3 * K6 * Mvar ^ 54 := by
        calc (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6
            ≤ (1 + MB) ^ 3 * (C6 ^ 3 * (m N : ℝ) ^ 18) * K6 := by gcongr
          _ = ((1 + MB) ^ 3 * C6 ^ 3 * K6) * (m N : ℝ) ^ 18 := by ring
          _ ≤ ((1 + MB) ^ 3 * C6 ^ 3 * K6) * Mvar ^ 54 := by gcongr
      have hM6_show : M6 = max 1 ( (l : ℝ) ^ 3 * A ^ 6 +
          (l : ℝ) ^ 3 * (2 * Cb * A) ^ 6 +
          (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6) := rfl
      rw [hM6_show]
      apply max_le
      · -- 1 ≤ Cpoly * Mvar^54
        have hM54_1 : 1 ≤ Mvar ^ 54 := by
          calc (1 : ℝ) = 1 ^ 54 := by norm_num
            _ ≤ Mvar ^ 54 := pow_le_pow_left₀ (by norm_num) hMvar1 54
        have hCpoly1 : 1 ≤ Cpoly := by
          dsimp [Cpoly]
          have hC6p : 0 ≤ C6 ^ 3 := pow_nonneg hC6 3
          have hC3p : 0 ≤ C3 ^ 6 := by
            rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul]; exact sq_nonneg _
          have h2p : 0 ≤ (2 * Cb * C3) ^ 6 := by
            rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul]; exact sq_nonneg _
          have h2 : 0 ≤ C6 ^ 3 * (2 * Cb * C3) ^ 6 := mul_nonneg hC6p h2p
          have h3 : 0 ≤ (1 + MB) ^ 3 * C6 ^ 3 * K6 :=
            mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [hMB1]) 3) hC6p) hK6nn
          have h1 : 0 ≤ C6 ^ 3 * C3 ^ 6 := mul_nonneg hC6p hC3p
          linarith only [h1, h2, h3]
        calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
          _ ≤ Cpoly * Mvar ^ 54 := mul_le_mul hCpoly1 hM54_1 (by norm_num) hCpoly0
      · -- the sum is ≤ Cpoly * Mvar^54
        have hsum_le : (l : ℝ) ^ 3 * A ^ 6 +
            (l : ℝ) ^ 3 * (2 * Cb * A) ^ 6 +
            (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6 ≤
            Cpoly * Mvar ^ 54 := by
          have hsum_step : (l : ℝ) ^ 3 * A ^ 6 +
              (l : ℝ) ^ 3 * (2 * Cb * A) ^ 6 +
              (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6 ≤
              (C6 ^ 3 * C3 ^ 6 + C6 ^ 3 * (2 * Cb * C3) ^ 6 +
                (1 + MB) ^ 3 * C6 ^ 3 * K6) * Mvar ^ 54 := by
            calc (l : ℝ) ^ 3 * A ^ 6 +
                  (l : ℝ) ^ 3 * (2 * Cb * A) ^ 6 +
                  (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6
                ≤ C6 ^ 3 * C3 ^ 6 * Mvar ^ 54 +
                    C6 ^ 3 * (2 * Cb * C3) ^ 6 * Mvar ^ 54 +
                    (1 + MB) ^ 3 * C6 ^ 3 * K6 * Mvar ^ 54 := by
                  exact add_le_add (add_le_add ht1 ht2) ht3
              _ = (C6 ^ 3 * C3 ^ 6 + C6 ^ 3 * (2 * Cb * C3) ^ 6 +
                    (1 + MB) ^ 3 * C6 ^ 3 * K6) * Mvar ^ 54 := by ring
          have hcoeff_le : C6 ^ 3 * C3 ^ 6 + C6 ^ 3 * (2 * Cb * C3) ^ 6 +
                (1 + MB) ^ 3 * C6 ^ 3 * K6 ≤ Cpoly := by
            have hCpoly_eq : Cpoly = 1 + (C6 ^ 3 * C3 ^ 6 +
                C6 ^ 3 * (2 * Cb * C3) ^ 6 + (1 + MB) ^ 3 * C6 ^ 3 * K6) := by
              dsimp [Cpoly]; ring
            rw [hCpoly_eq]
            exact le_add_of_nonneg_left (by norm_num)
          have hM54nn : 0 ≤ Mvar ^ 54 := by positivity
          exact hsum_step.trans (mul_le_mul_of_nonneg_right hcoeff_le hM54nn)
        exact hsum_le
    have hM6_le_N : M6 ≤ CpolyN * (N : ℝ) ^ (1 / 8 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hMvar_pow_le_N hCpoly0
      have h := hM6_def_le.trans hmul
      calc M6 ≤ Cpoly * (2 ^ 54 * (N : ℝ) ^ (1 / 8 : ℝ)) := h
        _ = CpolyN * (N : ℝ) ^ (1 / 8 : ℝ) := by dsimp [CpolyN]; ring
    have hM6_32_le : M6 ^ (3 / 2 : ℝ) ≤ CpolyN ^ (3 / 2 : ℝ) * (N : ℝ) ^ (3 / 16 : ℝ) := by
      have hbase := Real.rpow_le_rpow (le_trans zero_le_one hM6_1) hM6_le_N
        (by norm_num : (0 : ℝ) ≤ 3 / 2)
      calc M6 ^ (3 / 2 : ℝ)
          ≤ (CpolyN * (N : ℝ) ^ (1 / 8 : ℝ)) ^ (3 / 2 : ℝ) := hbase
        _ = CpolyN ^ (3 / 2 : ℝ) * ((N : ℝ) ^ (1 / 8 : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.mul_rpow hCpolyN0 (Real.rpow_nonneg hNpos.le _)
        _ = CpolyN ^ (3 / 2 : ℝ) * (N : ℝ) ^ (3 / 16 : ℝ) := by
            rw [← Real.rpow_mul hNpos.le]
            norm_num
    have hM2w_le : M2w ≤ M6 ^ (3 / 2 : ℝ) := by
      have hA2le : A2 ≤ M6 := by
        dsimp [A2]
        by_cases hle : (l : ℝ) * A ^ 2 ≤ 1
        · exact hle.trans hM6_1
        · have hgt : 1 < (l : ℝ) * A ^ 2 := lt_of_not_ge hle
          have hlA0 : 0 ≤ (l : ℝ) * A ^ 2 := by positivity
          have hprod2 : 1 ≤ ((l : ℝ) * A ^ 2) ^ 2 := by nlinarith only [hgt]
          have hterm : (l : ℝ) ^ 3 * A ^ 6 ≤ M6 := by
            have hsum_le : (l : ℝ) ^ 3 * A ^ 6 ≤ (l : ℝ) ^ 3 * A ^ 6 +
                (l : ℝ) ^ 3 * (2 * Cb * A) ^ 6 +
                (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6 := by
              have hR1 : 0 ≤ (l : ℝ) ^ 3 * (2 * Cb * A) ^ 6 := by positivity
              have hR2 : 0 ≤ (1 + MB) ^ 3 * (l : ℝ) ^ 3 * K6 := by positivity
              linarith only [hR1, hR2]
            exact hsum_le.trans (le_max_right 1 _)
          have hmul := mul_le_mul_of_nonneg_left hprod2 hlA0
          have hcomp : (l : ℝ) * A ^ 2 ≤ (l : ℝ) ^ 3 * A ^ 6 := by
            calc (l : ℝ) * A ^ 2 = ((l : ℝ) * A ^ 2) * 1 := (mul_one _).symm
              _ ≤ ((l : ℝ) * A ^ 2) * (((l : ℝ) * A ^ 2) ^ 2) := hmul
              _ = (l : ℝ) ^ 3 * A ^ 6 := by ring
          exact hcomp.trans hterm
      have hM6_le_rpow : M6 ≤ M6 ^ (3 / 2 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le hM6_1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
        simpa using this
      have hM2_le : M2 ≤ M6 ^ (3 / 2 : ℝ) := by
        have h1 : M2 ≤ M6 := by
          dsimp [M2]
          calc M6 ^ (2 / 3 : ℝ) ≤ M6 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hM6_1 (by norm_num)
            _ = M6 := Real.rpow_one M6
        exact h1.trans hM6_le_rpow
      exact max_le hM2_le (hA2le.trans hM6_le_rpow)
    have hmixDelta_le : delta ≤ 16 * K1 * M6 ^ (3 / 2 : ℝ) * s := by
      have hs_sqN : s ^ 2 * Real.sqrt (N : ℝ) = s := by
        have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
        have hs_sq' : s ^ 2 = (N : ℝ)⁻¹ := by
          simpa [N] using hs2
        calc s ^ 2 * Real.sqrt (N : ℝ) = (N : ℝ)⁻¹ * Real.sqrt (N : ℝ) := by rw [hs_sq']
          _ = (Real.sqrt (N : ℝ))⁻¹ := by
              have hsq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
              have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
              have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := hsqrt_pos.ne'
              field_simp [hNne, hsqrt_ne]
              rw [hsq]
          _ = s := by dsimp [s]
      dsimp [delta]
      have hcoef0 : 0 ≤ 16 * K1 * s :=
        mul_nonneg (mul_nonneg (by norm_num) hK1nn) hs0.le
      calc 16 * K1 * s ^ 2 * Real.sqrt (N : ℝ) * M2w
          = 16 * K1 * (s ^ 2 * Real.sqrt (N : ℝ)) * M2w := by ring
        _ = 16 * K1 * s * M2w := by rw [hs_sqN]
        _ ≤ 16 * K1 * s * M6 ^ (3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hM2w_le hcoef0
        _ = 16 * K1 * M6 ^ (3 / 2 : ℝ) * s := by ring
    -- error bound and decay
    have hErr_le : quadraticReplaceError n B S M2 M4 M6 s K2 K3 ≤
        Kerr * M6 ^ (3 / 2 : ℝ) * s := by
      have h := quadraticReplaceError_le (l := l) (B := B) n
        (by simpa [S] using hS1B) (M6 := M6) (s := s) (K2 := K2) (K3 := K3)
        hM6_1 hs0 hs2 hK2nn hK3nn
      simpa [M2, M4, Kerr] using h
    have hs_sq : s ^ 2 = ((N : ℝ))⁻¹ := by
      rw [← hn]; exact hs2
    have hs_eq : s = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      dsimp [s]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hNpos.le]
    have hErrN : quadraticReplaceError n B S M2 M4 M6 s K2 K3 ≤
        Kerr * CpolyN ^ (3 / 2 : ℝ) * (N : ℝ) ^ (-(5 / 16 : ℝ)) := by
      calc quadraticReplaceError n B S M2 M4 M6 s K2 K3
          ≤ Kerr * M6 ^ (3 / 2 : ℝ) * s := hErr_le
        _ ≤ Kerr * (CpolyN ^ (3 / 2 : ℝ) * (N : ℝ) ^ (3 / 16 : ℝ)) * s := by
            gcongr
        _ = Kerr * CpolyN ^ (3 / 2 : ℝ) * ((N : ℝ) ^ (3 / 16 : ℝ) * s) := by ring
        _ = Kerr * CpolyN ^ (3 / 2 : ℝ) * (N : ℝ) ^ (-(5 / 16 : ℝ)) := by
            rw [hs_eq, ← Real.rpow_add hNpos]
            norm_num
    have h2ErrN : 2 * quadraticReplaceError n B S M2 M4 M6 s K2 K3 ≤
        2 * Kerr * CpolyN ^ (3 / 2 : ℝ) * (N : ℝ) ^ (-(5 / 16 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hErrN (by norm_num : (0 : ℝ) ≤ 2)
      calc 2 * quadraticReplaceError n B S M2 M4 M6 s K2 K3
          ≤ 2 * (Kerr * CpolyN ^ (3 / 2 : ℝ) * (N : ℝ) ^ (-(5 / 16 : ℝ))) := this
        _ = 2 * Kerr * CpolyN ^ (3 / 2 : ℝ) * (N : ℝ) ^ (-(5 / 16 : ℝ)) := by ring
    have hdeltaN : delta ≤ 16 * K1 * CpolyN ^ (3 / 2 : ℝ) * (N : ℝ) ^ (-(5 / 16 : ℝ)) := by
      calc delta ≤ 16 * K1 * M6 ^ (3 / 2 : ℝ) * s := hmixDelta_le
        _ ≤ 16 * K1 * (CpolyN ^ (3 / 2 : ℝ) * (N : ℝ) ^ (3 / 16 : ℝ)) * s := by
            gcongr
        _ = 16 * K1 * CpolyN ^ (3 / 2 : ℝ) * ((N : ℝ) ^ (3 / 16 : ℝ) * s) := by ring
        _ = 16 * K1 * CpolyN ^ (3 / 2 : ℝ) * (N : ℝ) ^ (-(5 / 16 : ℝ)) := by
            rw [hs_eq, ← Real.rpow_add hNpos]
            norm_num
    have hPolyN : 2 * quadraticReplaceError n B S M2 M4 M6 s K2 K3 + delta ≤
        (2 * Kerr + 16 * K1) * CpolyN ^ (3 / 2 : ℝ) * (N : ℝ) ^ (-(5 / 16 : ℝ)) := by
      calc 2 * quadraticReplaceError n B S M2 M4 M6 s K2 K3 + delta
          ≤ 2 * Kerr * CpolyN ^ (3 / 2 : ℝ) * (N : ℝ) ^ (-(5 / 16 : ℝ)) +
              16 * K1 * CpolyN ^ (3 / 2 : ℝ) * (N : ℝ) ^ (-(5 / 16 : ℝ)) :=
            add_le_add h2ErrN hdeltaN
        _ = (2 * Kerr + 16 * K1) * CpolyN ^ (3 / 2 : ℝ) * (N : ℝ) ^ (-(5 / 16 : ℝ)) := by ring
    -- split on N < N0
    by_cases hNsmall : N < N0
    · -- small N: probabilities sum to at most 2 and S is bounded above
      haveI hpref : IsProbabilityMeasure
          (referenceLaw f W N .mixture τ) :=
        isProbabilityMeasure_referenceLaw_mixture_of_pathLossProfile hbase hτmem hW N
      haveI hinit : IsProbabilityMeasure (initialProductLaw (f 0) N) :=
        isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
      have hsum2 : (referenceLaw f W N .mixture τ).real
            {Z : Config N | S / 3 < gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z)} +
          (initialProductLaw (f 0) N).real
            {Z0 : Config N | gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) < 2 * S / 3} ≤ 2 := by
        have h1 := measureReal_le_one (μ := referenceLaw f W N .mixture τ)
          (s := {Z : Config N | S / 3 < gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z)})
        have h2 := measureReal_le_one (μ := initialProductLaw (f 0) N)
          (s := {Z0 : Config N | gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) < 2 * S / 3})
        linarith only [h1, h2]
      have hNleN0 : (N : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast le_of_lt hNsmall
      have hNpow_le : (N : ℝ) ^ (1 / 500 : ℝ) ≤ (N0 : ℝ) ^ (1 / 500 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg N) hNleN0 (by norm_num)
      have hmN_le_M0 : (m N : ℝ) ≤ M0 := by
        have hmax : max 2 ((N : ℝ) ^ (1 / 500 : ℝ)) ≤ M0 := by
          dsimp [M0]
          apply max_le_max_left
          exact hNpow_le
        exact hmN.trans hmax
      have hl_le_L0 : (l : ℝ) ≤ C6 * M0 ^ 6 := by
        have hpow : (m N : ℝ) ^ 6 ≤ M0 ^ 6 := pow_le_pow_left₀ hmN_nonneg hmN_le_M0 6
        have h1 : C6 * (m N : ℝ) ^ 6 ≤ C6 * M0 ^ 6 :=
          mul_le_mul_of_nonneg_left hpow hC6
        exact hlb.trans h1
      have hS_le_Smax0 : S ≤ Smax0 := by
        have hMB2nonneg : 0 ≤ MB ^ 2 := sq_nonneg _
        have hS_bound : S ≤ (l : ℝ) * MB ^ 2 := by
          have h := energy_le_mul_eigen_bound B hBherm hMB'
          simpa [S] using h
        have hcast : (l : ℝ) * MB ^ 2 ≤ (C6 * M0 ^ 6) * MB ^ 2 :=
          mul_le_mul_of_nonneg_right hl_le_L0 hMB2nonneg
        exact hS_bound.trans (by simpa [Smax0] using hcast)
      have hexp_ge : Real.exp (-(cq * Smax0)) ≤ Real.exp (-(cq * S)) := by
        apply Real.exp_le_exp.mpr
        have hcqS : cq * S ≤ cq * Smax0 :=
          mul_le_mul_of_nonneg_left hS_le_Smax0 (le_of_lt hcq_pos)
        linarith only [hcqS]
      have hCqexp : 2 ≤ Cq * Real.exp (-(cq * S)) := by
        have h1 : 2 * Real.exp (cq * Smax0) ≤ Cq := hCq_exp
        have h2 : Real.exp (cq * Smax0) * Real.exp (-(cq * S)) =
            Real.exp (cq * (Smax0 - S)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc (2 : ℝ) = 2 * 1 := (mul_one 2).symm
          _ = 2 * (Real.exp (cq * Smax0) * Real.exp (-(cq * Smax0))) := by
              rw [← Real.exp_add]
              have : cq * Smax0 + -(cq * Smax0) = 0 := by ring
              rw [this, Real.exp_zero]
          _ ≤ 2 * (Real.exp (cq * Smax0) * Real.exp (-(cq * S))) := by
              gcongr
          _ = (2 * Real.exp (cq * Smax0)) * Real.exp (-(cq * S)) := by ring
          _ ≤ Cq * Real.exp (-(cq * S)) := by
              exact mul_le_mul_of_nonneg_right hCq_exp (Real.exp_pos _).le
      have hNpow_nonneg : 0 ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_nonneg (Nat.cast_nonneg N) _
      calc (referenceLaw f W N .mixture τ).real
              {Z : Config N | S / 3 < gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z)} +
            (initialProductLaw (f 0) N).real
              {Z0 : Config N | gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) < 2 * S / 3} ≤ 2 := hsum2
        _ ≤ Cq * Real.exp (-(cq * S)) + (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
          linarith only [hCqexp, hNpow_nonneg]
    · -- large N: the polynomial error is ≤ N^{-1/4}
      have hNgeN0 : N0 ≤ N := le_of_not_gt hNsmall
      have hN0leN_real : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNgeN0
      have hN0pow_le : (N0 : ℝ) ^ (1 / 16 : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg N0) hN0leN_real (by norm_num)
      have hCbig_le_Npow : Cbig ≤ (N : ℝ) ^ (1 / 16 : ℝ) :=
        hCbig_le_N0pow.trans hN0pow_le
      have hPoly_small : 2 * quadraticReplaceError n B S M2 M4 M6 s K2 K3 + delta ≤
          (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
        calc 2 * quadraticReplaceError n B S M2 M4 M6 s K2 K3 + delta
            ≤ (2 * Kerr + 16 * K1) * CpolyN ^ (3 / 2 : ℝ) * (N : ℝ) ^ (-(5 / 16 : ℝ)) := hPolyN
          _ = Cbig * (N : ℝ) ^ (-(5 / 16 : ℝ)) := by dsimp [Cbig]
          _ ≤ (N : ℝ) ^ (1 / 16 : ℝ) * (N : ℝ) ^ (-(5 / 16 : ℝ)) := by
              exact mul_le_mul_of_nonneg_right hCbig_le_Npow
                (Real.rpow_nonneg (Nat.cast_nonneg N) _)
          _ = (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
              rw [← Real.rpow_add hNpos]
              norm_num
      have hexp_le : 2 * Real.exp (-(cq * S)) ≤ Cq * Real.exp (-(cq * S)) := by
        exact mul_le_mul_of_nonneg_right hCq_ge2 (Real.exp_pos _).le
      calc (referenceLaw f W N .mixture τ).real
              {Z : Config N | S / 3 < gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z)} +
            (initialProductLaw (f 0) N).real
              {Z0 : Config N | gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) < 2 * S / 3} ≤
            2 * quadraticReplaceError n B S M2 M4 M6 s K2 K3 +
              2 * Real.exp (-(cq * S)) + delta := hXY_le
        _ ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) + Cq * Real.exp (-(cq * S)) := by
          linarith only [hPoly_small, hexp_le]
        _ = Cq * Real.exp (-(cq * S)) + (N : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
  · -- no test family can satisfy the size bound: the predicate is vacuous
    refine ⟨cq, 0, hcq_pos, le_rfl, ?_⟩
    dsimp only
    intro W hW Nraw hN2 τ hτ0 hτT l φ hφ horth hCb hlb hSlow hS1 hmN
    cases Nraw with
    | zero => omega
    | succ n =>
    let N : ℕ := n + 1
    let B : Matrix (Fin l) (Fin l) ℝ := gaussPLTubeCovMatrix D τ φ hφ
    let S : ℝ := gaussPLMatrixEnergy B
    have hS1B : 1 ≤ S := by simpa [B, S] using hS1
    have hl_pos : 1 ≤ l := one_le_of_one_le_gaussPLMatrixEnergy (l := l) (B := B) (by simpa [S] using hS1B)
    have hm_nonneg : 0 ≤ (m N : ℝ) := Nat.cast_nonneg _
    have hC6neg : C6 < 0 := lt_of_not_ge hC6
    have : (l : ℝ) ≤ 0 := by
      have := hlb
      have hpow : 0 ≤ (m N : ℝ) ^ 6 := pow_nonneg hm_nonneg 6
      have hneg : C6 * (m N : ℝ) ^ 6 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt hC6neg) hpow
      linarith only [this, hneg]
    have hl0 : (l : ℝ) ≤ 0 := this
    have : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
    linarith only [hl0, this]

end

end RieszChaos

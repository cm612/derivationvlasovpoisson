module

public import RieszChaos.ProofsB.GenSupport
public import RieszChaos.ProofsB.GenPathwise2
public import RieszChaos.ProofsB.GenSlice
public import RieszChaos.ProofsB.GaussianFinite
public import RieszChaos.ProofsB.GaussianLawIdentities
public import RieszChaos.ProofsB.BackwardAdjointProof
public import RieszChaos.ProofsB.PathwiseComparisonJoint

/-!
# Assembly of `PathLossFiniteBound` for the Gaussian path-loss theorem
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos

noncomputable section

/-- A convenient asymptotic fact: `MB * N^{-1/25} (2 N^{1/50} + N^{-1/25})`
tends to zero. -/
lemma eventually_close_MB_rho_Y_gen (MB : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      MB * (N : ℝ) ^ (-(1 / 25 : ℝ)) *
          (2 * (N : ℝ) ^ (1 / 50 : ℝ) + (N : ℝ) ^ (-(1 / 25 : ℝ))) < 1 / 3 := by
  have hpow1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 50 : ℝ))) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x ^ (-(1 / 50 : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 50)
    exact h.comp tendsto_natCast_atTop_atTop
  have hpow2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(2 / 25 : ℝ))) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x ^ (-(2 / 25 : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 25)
    exact h.comp tendsto_natCast_atTop_atTop
  have heq : ∀ᶠ N : ℕ in atTop,
      MB * (N : ℝ) ^ (-(1 / 25 : ℝ)) *
          (2 * (N : ℝ) ^ (1 / 50 : ℝ) + (N : ℝ) ^ (-(1 / 25 : ℝ))) =
        2 * MB * (N : ℝ) ^ (-(1 / 50 : ℝ)) + MB * (N : ℝ) ^ (-(2 / 25 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have h1 : (N : ℝ) ^ (-(1 / 25 : ℝ)) * (N : ℝ) ^ (1 / 50 : ℝ) =
        (N : ℝ) ^ (-(1 / 50 : ℝ)) := by
      rw [← Real.rpow_add hNpos]
      congr 1; norm_num
    have h2 : (N : ℝ) ^ (-(1 / 25 : ℝ)) * (N : ℝ) ^ (-(1 / 25 : ℝ)) =
        (N : ℝ) ^ (-(2 / 25 : ℝ)) := by
      rw [← Real.rpow_add hNpos]
      congr 1; norm_num
    calc MB * (N : ℝ) ^ (-(1 / 25 : ℝ)) *
          (2 * (N : ℝ) ^ (1 / 50 : ℝ) + (N : ℝ) ^ (-(1 / 25 : ℝ)))
        = MB * (2 * ((N : ℝ) ^ (-(1 / 25 : ℝ)) * (N : ℝ) ^ (1 / 50 : ℝ)) +
            ((N : ℝ) ^ (-(1 / 25 : ℝ)) * (N : ℝ) ^ (-(1 / 25 : ℝ)))) := by ring
      _ = MB * (2 * (N : ℝ) ^ (-(1 / 50 : ℝ)) + (N : ℝ) ^ (-(2 / 25 : ℝ))) := by
          rw [h1, h2]
      _ = 2 * MB * (N : ℝ) ^ (-(1 / 50 : ℝ)) + MB * (N : ℝ) ^ (-(2 / 25 : ℝ)) := by ring
  have htend : Tendsto (fun N : ℕ =>
      MB * (N : ℝ) ^ (-(1 / 25 : ℝ)) *
        (2 * (N : ℝ) ^ (1 / 50 : ℝ) + (N : ℝ) ^ (-(1 / 25 : ℝ)))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ =>
        2 * MB * (N : ℝ) ^ (-(1 / 50 : ℝ)) + MB * (N : ℝ) ^ (-(2 / 25 : ℝ)))
        atTop (𝓝 0) := by
      have h1 := hpow1.const_mul (2 * MB)
      have h2 := hpow2.const_mul MB
      simpa using h1.add h2
    exact hlim.congr' (heq.mono fun N h => h.symm)
  exact htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))


lemma exp_neg_mul_log_eq_rpow_gen {N : ℕ} (hNpos : 0 < (N : ℝ)) (x : ℝ) :
    Real.exp (-(x * Real.log (N : ℝ))) = (N : ℝ) ^ (-x) := by
  rw [show -(x * Real.log (N : ℝ)) = (-x) * Real.log (N : ℝ) by ring]
  rw [← rpow_eq_exp_log hNpos (-x)]

lemma exp_mul_log_eq_rpow_gen {N : ℕ} (hNpos : 0 < (N : ℝ)) (x : ℝ) :
    Real.exp (x * Real.log (N : ℝ)) = (N : ℝ) ^ x := by
  rw [← rpow_eq_exp_log hNpos x]


lemma eventually_close_MB_rho_Y_quarter_gen (MB : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      MB * (N : ℝ) ^ (-(1 / 25 : ℝ)) *
          (2 * (N : ℝ) ^ (1 / 50 : ℝ) + (N : ℝ) ^ (-(1 / 25 : ℝ))) < 1 / 4 := by
  have hpow1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 50 : ℝ))) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x ^ (-(1 / 50 : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 50)
    exact h.comp tendsto_natCast_atTop_atTop
  have hpow2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(2 / 25 : ℝ))) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x ^ (-(2 / 25 : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 25)
    exact h.comp tendsto_natCast_atTop_atTop
  have heq : ∀ᶠ N : ℕ in atTop,
      MB * (N : ℝ) ^ (-(1 / 25 : ℝ)) *
          (2 * (N : ℝ) ^ (1 / 50 : ℝ) + (N : ℝ) ^ (-(1 / 25 : ℝ))) =
        2 * MB * (N : ℝ) ^ (-(1 / 50 : ℝ)) + MB * (N : ℝ) ^ (-(2 / 25 : ℝ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have h1 : (N : ℝ) ^ (-(1 / 25 : ℝ)) * (N : ℝ) ^ (1 / 50 : ℝ) =
        (N : ℝ) ^ (-(1 / 50 : ℝ)) := by
      rw [← Real.rpow_add hNpos]
      congr 1; norm_num
    have h2 : (N : ℝ) ^ (-(1 / 25 : ℝ)) * (N : ℝ) ^ (-(1 / 25 : ℝ)) =
        (N : ℝ) ^ (-(2 / 25 : ℝ)) := by
      rw [← Real.rpow_add hNpos]
      congr 1; norm_num
    calc MB * (N : ℝ) ^ (-(1 / 25 : ℝ)) *
          (2 * (N : ℝ) ^ (1 / 50 : ℝ) + (N : ℝ) ^ (-(1 / 25 : ℝ)))
        = MB * (2 * ((N : ℝ) ^ (-(1 / 25 : ℝ)) * (N : ℝ) ^ (1 / 50 : ℝ)) +
            ((N : ℝ) ^ (-(1 / 25 : ℝ)) * (N : ℝ) ^ (-(1 / 25 : ℝ)))) := by ring
      _ = MB * (2 * (N : ℝ) ^ (-(1 / 50 : ℝ)) + (N : ℝ) ^ (-(2 / 25 : ℝ))) := by
          rw [h1, h2]
      _ = 2 * MB * (N : ℝ) ^ (-(1 / 50 : ℝ)) + MB * (N : ℝ) ^ (-(2 / 25 : ℝ)) := by ring
  have htend : Tendsto (fun N : ℕ =>
      MB * (N : ℝ) ^ (-(1 / 25 : ℝ)) *
        (2 * (N : ℝ) ^ (1 / 50 : ℝ) + (N : ℝ) ^ (-(1 / 25 : ℝ)))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ =>
        2 * MB * (N : ℝ) ^ (-(1 / 50 : ℝ)) + MB * (N : ℝ) ^ (-(2 / 25 : ℝ)))
        atTop (𝓝 0) := by
      have h1 := hpow1.const_mul (2 * MB)
      have h2 := hpow2.const_mul MB
      simpa using h1.add h2
    exact hlim.congr' (heq.mono fun N h => h.symm)
  exact htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))



set_option maxHeartbeats 700000 in
/-- Generic finite-horizon constant selection: fixed reference law `ref` with
mixture marginal bound `Mref`, and fixed quadratic-loss constants
`(cq, Cq, η, Cerr, N0q)` uniform in the one-particle density `W`.
The returned `(tStar, c, C)` depend only on the non-`W` data. -/
theorem pathLossFiniteBound_gen_aux
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D)
    (ref : PathLossReference) (Mref : ℝ) (hMref : 0 < Mref)
    (cq Cq η Cerr : ℝ) (N0q : ℕ)
    (hcq : 0 < cq) (hCq : 0 ≤ Cq) (hη : 0 < η) (hCerr : 0 ≤ Cerr)
    (hQuad : ∀ W : Phase → ℝ,
        (ref = .mixture → IsReferenceMixtureDensity W Mref) →
        Continuous W → (∀ z : Phase, 0 ≤ W z) →
        ∀ N : ℕ, N0q ≤ N → ∀ τ : ℝ, 0 < τ → τ ≤ min T Gd.tStar →
        ∀ (l : ℕ) (φ : Fin l → Phase → ℝ)
          (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)),
          Orthonormal ℝ
            (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) →
          (∀ a : Fin l, IsCbBound 3 (φ a) (Gd.Cj 3 * (gaussianHeadlineM N : ℝ) ^ 6)) →
          (l : ℝ) ≤ Gd.C6 * (gaussianHeadlineM N : ℝ) ^ 6 →
          let B := gaussPLTubeCovMatrix D τ φ hφ
          let S := gaussPLMatrixEnergy B
          Gd.c * τ * Real.log (gaussianHeadlineM N : ℝ) ≤ S → 1 ≤ S →
          (gaussianHeadlineM N : ℝ) ≤ max 2 ((N : ℝ) ^ (1 / 500 : ℝ)) →
            (referenceLaw f W N ref τ).real
                {Z : Config N |
                  gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) > 5 * S / 12} +
              (initialProductLaw (f 0) N).real
                {Z0 : Config N |
                  gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) < 2 * S / 3} ≤
            Cq * Real.exp (-(cq * S)) + Cerr * (N : ℝ) ^ (-η)) :
    ∃ tStar c C : ℝ,
        0 < tStar ∧ tStar ≤ T ∧ 0 < c ∧ 0 < C ∧
        ∀ (W : Phase → ℝ),
          (ref = .mixture → IsReferenceMixtureDensity W Mref) →
          Continuous W → (∀ z : Phase, 0 ≤ W z) →
          ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
            (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
            PathLossFiniteBound f W ref S c C tStar := by
  classical
  obtain ⟨MT, hMT0, hMT⟩ := Tfam_uniform_bound_gauss D hbase.hT
  obtain ⟨MU, hMU0, hMU⟩ := Ufam_norm_bound_gauss D hbase.hT
  -- backward-test adjoint and pathwise-comparison constant
  let hback0 : GaussianBackwardTestAdjoint D.Φ D :=
    ProofsB.gaussianBackwardTestAdjoint_of_profile hbase D
  let Cb0 : ℝ := Classical.choose hback0
  have hCb0spec := Classical.choose_spec hback0
  have hCb0pos : 0 < Cb0 := hCb0spec.1
  have hbackall := hCb0spec.2
  have hCj1pos : 0 < Gd.Cj 1 := Gd.hCj 1
  let CbPath : ℝ := 2 * Cb0 * Gd.Cj 1
  have hCbPathpos : 0 < CbPath := by
    dsimp [CbPath]
    positivity
  obtain ⟨Cpath, hCpath0, hCpath⟩ :=
    ProofsB.pathwiseComparison_pointwise_gen
      (T := T) (f := f) (Φ := D.Φ) hbase D.frame
      (M0 := Mref) hMref ref gaussianHeadlineM
      (Gd.Cj 3) (1 / 1000 : ℝ) CbPath Gd.C6 hCbPathpos
  let tStar : ℝ := min T Gd.tStar
  have htStar_pos : 0 < tStar := lt_min hbase.hT Gd.htStar
  have htStar_le_T : tStar ≤ T := min_le_left _ _
  have htStar_le_Gd : tStar ≤ Gd.tStar := min_le_right _ _
  let K0 : ℝ := max 1 (2000 / Gd.c)
  have hK0pos : 0 < K0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK0_ge : 2000 / Gd.c ≤ K0 := le_max_right _ _
  let MB : ℝ := MT * MU * tStar * (MU + 1)
  have hMB0 : 0 ≤ MB := by
    dsimp [MB]
    have := Gd.hc
    positivity
  let c : ℝ := min (min (cq * Gd.c / 8000) (1 / (2000 * tStar)))
    (η / (2 * tStar))
  have hcpos : 0 < c := by
    refine lt_min ?_ ?_
    · refine lt_min ?_ ?_
      · have := Gd.hc
        positivity
      · have := htStar_pos
        positivity
    · have := htStar_pos
      positivity
  have hc_le_loss : c ≤ cq * Gd.c / 8000 :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hc_le_t : c ≤ 1 / (2000 * tStar) :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hc_le_eta : c ≤ η / (2 * tStar) := min_le_right _ _
  have hctStar : c * tStar ≤ 1 / 2000 := by
    have hmul := mul_le_mul_of_nonneg_right hc_le_t htStar_pos.le
    have hsimp : (1 / (2000 * tStar)) * tStar = 1 / 2000 := by
      field_simp [htStar_pos.ne']
    linarith
  -- asymptotic facts at `N ≥ Ncut`
  let ρf : ℕ → ℝ := fun N => (N : ℝ) ^ (-(1 / 25 : ℝ))
  let Yf : ℕ → ℝ := fun N => (N : ℝ) ^ (1 / 50 : ℝ)
  let δR : ℝ := 1 / 6 - 2 * (1 / 1000 : ℝ) / 3 - 1 / 50 - 1 / 25 - 1 / 2000
  have hδRpos : 0 < δR := by
    dsimp [δR]; norm_num
  have hMfacts := eventually_gaussianHeadlineM_facts Gd.m0
  have hSmallArith := eventually_smallTime_arith_headline (K0 := K0) hK0pos
  have hSmallTube := eventually_smallTubeStart_gaussianHeadlineM_le
    (K := K0 / 2) (c := 1) (by positivity) one_pos
  have hCloseEv := eventually_close_MB_rho_Y_quarter_gen MB
  have hRabsEv := eventually_rpow_mul_log_le_one (δ := δR) hδRpos htStar_pos.le
  have hAllEv : ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧ Gd.m0 ≤ gaussianHeadlineM N ∧
        Real.log (N : ℝ) / 1000 ≤ Real.log (gaussianHeadlineM N : ℝ) ∧
        (gaussianHeadlineM N : ℝ) ≤ (N : ℝ) ^ (1 / 500 : ℝ) ∧
        0 < Real.log (N : ℝ) ∧
        (∀ t : ℝ, K0 / Real.log (N : ℝ) ≤ t → 0 < t →
          ((gaussianHeadlineM N : ℝ) ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤
            t * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
              (Real.log (N : ℝ)) ^ (2 / 3 : ℝ))) ∧
        smallTubeStart (gaussianHeadlineM N) ≤ (K0 / 2) / Real.log (N : ℝ) ∧
        MB * ρf N * (2 * Yf N + ρf N) < 1 / 4 ∧
        tStar * (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (-δR) ≤ 1 := by
    filter_upwards [hMfacts, hSmallArith, hSmallTube, hCloseEv, hRabsEv] with N h1 h2 h3 h4 h5
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2, by simpa using h3, h4, h5⟩
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hAllEv
  let Ncut : ℕ := max (max 2 N0) N0q
  have hNcut2 : 2 ≤ Ncut := by omega
  have hNcut0 : N0 ≤ Ncut := by omega
  have hNcutN0q : N0q ≤ Ncut := by omega
  let CY : ℝ := max (PathLossMixture.gaussPLYPolyConst Cb0 (Gd.Cj 3) Gd.C6) 0
  have hCY0 : 0 ≤ CY := le_max_right _ _
  let C0 : ℝ := 1 + 2 * Cpath + 2 * CY + 4 * Cq + 4 * Cerr
  have hC0pos : 0 < C0 := by
    have h1 : 0 ≤ 2 * Cpath := by positivity
    have h2 : 0 ≤ 2 * CY := by positivity
    have h3 : 0 ≤ 4 * Cq := by positivity
    have h4 : 0 ≤ 4 * Cerr := by positivity
    dsimp [C0]
    linarith
  let Csmall : ℝ := Real.exp (c * K0)
  let Cinit : ℝ := Real.exp (c * tStar * Real.log (Ncut : ℝ))
  let C : ℝ := max (max C0 Csmall) Cinit
  have hCgeC0 : C0 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCgeCsmall : Csmall ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCgeCinit : Cinit ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le hC0pos hCgeC0
  refine ⟨tStar, c, C, htStar_pos, htStar_le_T, hcpos, hCpos, ?_⟩
  intro W hW hWc hWnn S hS N hN t ht0 ht_tStar
  let μ0 : Measure (Config N) := initialProductLaw (f 0) N
  haveI hprob0 : IsProbabilityMeasure μ0 :=
    isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    refine Real.log_pos ?_
    exact_mod_cast (show 1 < N by omega)
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := le_of_lt hlogN_pos
  have hprob_le_one : μ0.real
      {Z0 : Config N | pathVN (S N) f W ref t Z0 <
        c * t * Real.log (N : ℝ)} ≤ 1 := measureReal_le_one
  by_cases hNlt : N < Ncut
  · -- small `N`: absorb the trivial bound in `C`
    have hNle : N ≤ Ncut := le_of_lt hNlt
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (Ncut : ℝ) :=
      Real.log_le_log hNpos (by exact_mod_cast hNle)
    have hlogNcut_pos : 0 < Real.log (Ncut : ℝ) := by
      refine Real.log_pos ?_
      exact_mod_cast (show 1 < Ncut by omega)
    have hlogNcut_nonneg : 0 ≤ Real.log (Ncut : ℝ) := le_of_lt hlogNcut_pos
    have hct_le : c * t ≤ c * tStar :=
      mul_le_mul_of_nonneg_left ht_tStar hcpos.le
    have h1 : c * t * Real.log (N : ℝ) ≤ c * tStar * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_right hct_le hlogN_nonneg
    have h2 : c * tStar * Real.log (N : ℝ) ≤ c * tStar * Real.log (Ncut : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_le (mul_nonneg hcpos.le htStar_pos.le)
    have hle_exp : c * tStar * Real.log (Ncut : ℝ) ≥ c * t * Real.log (N : ℝ) := by linarith
    have hexp_le : Real.exp (-(c * tStar * Real.log (Ncut : ℝ))) ≤
        Real.exp (-(c * t * Real.log (N : ℝ))) := by
      exact Real.exp_le_exp.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-(c * tStar * Real.log (Ncut : ℝ))) := Real.exp_pos _
    have hprod : 1 ≤ C * Real.exp (-(c * t * Real.log (N : ℝ))) := by
      have hone : (1 : ℝ) = Cinit * Real.exp (-(c * tStar * Real.log (Ncut : ℝ))) := by
        dsimp [Cinit]
        rw [← Real.exp_add]
        ring_nf
        simp
      rw [hone]
      exact mul_le_mul hCgeCinit hexp_le (le_of_lt hexp_pos) hCpos.le
    exact hprob_le_one.trans hprod
  · have hNge : Ncut ≤ N := le_of_not_gt hNlt
    have hfacts := hN0 N (le_trans hNcut0 hNge)
    rcases hfacts with ⟨hN2, hm0, hlogm_ge, hmMax, hlogNpos', hsmallTime,
      hsmallTube, hcloseFact, hRabs⟩
    by_cases hSmall : t * Real.log (N : ℝ) < K0
    · -- small `t log N`: absorb in `C`
      have hct_le : c * t ≤ c * tStar :=
        mul_le_mul_of_nonneg_left ht_tStar hcpos.le
      have htlog_le : c * t * Real.log (N : ℝ) ≤ c * K0 := by
        have h1 : c * t * Real.log (N : ℝ) = c * (t * Real.log (N : ℝ)) := by ring
        rw [h1]
        have h2 : c * (t * Real.log (N : ℝ)) ≤ c * K0 :=
          mul_le_mul_of_nonneg_left (le_of_lt hSmall) hcpos.le
        exact h2
      have hexp_le : Real.exp (-(c * K0)) ≤
          Real.exp (-(c * t * Real.log (N : ℝ))) := by
        exact Real.exp_le_exp.mpr (by linarith)
      have hexp_pos : 0 < Real.exp (-(c * K0)) := Real.exp_pos _
      have hprod : 1 ≤ C * Real.exp (-(c * t * Real.log (N : ℝ))) := by
        have hone : (1 : ℝ) = Csmall * Real.exp (-(c * K0)) := by
          dsimp [Csmall]
          rw [← Real.exp_add]
          ring_nf
          simp
        rw [hone]
        exact mul_le_mul hCgeCsmall hexp_le (le_of_lt hexp_pos) hCpos.le
      exact hprob_le_one.trans hprod
    · -- main branch `t log N ≥ K0`
      have hMain : K0 ≤ t * Real.log (N : ℝ) := le_of_not_gt hSmall
      -- re-name the asymptotic facts
      have hN1 : 1 ≤ N := by omega
      have hm1 : (1 : ℝ) ≤ (gaussianHeadlineM N : ℝ) := by
        have h2 : (2 : ℝ) ≤ (gaussianHeadlineM N : ℝ) := by
          exact_mod_cast gaussianHeadlineM_ge_two N
        linarith
      have hlogm_ge' : Real.log (N : ℝ) / 1000 ≤ Real.log (gaussianHeadlineM N : ℝ) := hlogm_ge
      have hlogm_pos : 0 < Real.log (gaussianHeadlineM N : ℝ) := by
        have h1 : 0 < Real.log (N : ℝ) / 1000 := by linarith
        linarith
      let Mval : ℝ := 2 * Real.exp (c * t * Real.log (N : ℝ))
      have hMpos : 0 < Mval := by dsimp [Mval]; positivity
      have hMge1 : 1 ≤ Mval := by
        dsimp [Mval]
        have hxnn : 0 ≤ c * t * Real.log (N : ℝ) :=
          mul_nonneg (mul_nonneg hcpos.le ht0.le) hlogN_nonneg
        have hexp_ge : 1 ≤ Real.exp (c * t * Real.log (N : ℝ)) := by
          have := Real.exp_le_exp.mpr hxnn
          simpa using this
        linarith
      have hctγ : c * t ≤ 1 / 1000 := by
        have h1 : c * t ≤ c * tStar := mul_le_mul_of_nonneg_left ht_tStar hcpos.le
        linarith [hctStar]
      have htT : t ≤ T := le_trans ht_tStar htStar_le_T
      have hAvg := pathVN_average_slice_bound_gen (T := T) (f := f) hbase hN
        (S := S N) (hS N) hWc hWnn (ref := ref) ht0 htT hcpos hctγ
      let Hset : Set (Config N) :=
        {Z0 : Config N |
          pathVN (S N) f W ref t Z0 ≤ (1 / 1000 : ℝ) * Real.log (N : ℝ)}
      let Slice : ℝ → Set (Config N) := fun τ =>
        {Z0 : Config N |
          pathVN (S N) f W ref t Z0 ≤ (1 / 1000 : ℝ) * Real.log (N : ℝ) ∧
            (pathReferenceRatio (S N) f W ref τ Z0) ^ 2 ≤ Mval ^ 2}
      have hAvg' : μ0.real {Z0 : Config N |
            pathVN (S N) f W ref t Z0 < c * t * Real.log (N : ℝ)} ≤
          (4 / t) * ∫ τ in Set.Ioc (t / 2) t, μ0.real (Slice τ) := by
        simpa [μ0, Slice, Mval] using hAvg
      have hρpos : 0 < ρf N := Real.rpow_pos_of_pos hNpos _
      have hYbpos : 0 < Yf N := Real.rpow_pos_of_pos hNpos _
      have ht_ge : K0 / Real.log (N : ℝ) ≤ t := by
        rw [div_le_iff₀ hlogN_pos]
        linarith
      have hsmallN_arith := hsmallTime t ht_ge ht0
      -- common slice bound
      let Bcommon : ℝ :=
        Cpath * t * (gaussianHeadlineM N : ℝ) ^ 10 *
            (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
            (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) / (ρf N) +
          (CY * (gaussianHeadlineM N : ℝ) ^ 18) / (Yf N) ^ 2 +
          Mval * (Cq * Real.exp (-(cq * (Gd.c * t * Real.log (N : ℝ) / 2000))) +
            Cerr * (N : ℝ) ^ (-η))
      have hslice_pointwise : ∀ τ ∈ Set.Ioc (t / 2) t, μ0.real (Slice τ) ≤ Bcommon := by
        intro τ hτ
        have hτpos : 0 < τ := by linarith [ht0, hτ.1]
        have hτhalf : t / 2 ≤ τ := le_of_lt hτ.1
        have hτt : τ ≤ t := hτ.2
        have hτT : τ ≤ T := le_trans hτt htT
        have hτprof : τ ∈ profileTimeInterval T := ⟨le_of_lt hτpos, by linarith [hτT, hbase.hT]⟩
        have hτGd : τ ≤ Gd.tStar := le_trans hτt (le_trans ht_tStar htStar_le_Gd)
        have hstartτ : smallTubeStart (gaussianHeadlineM N) ≤ τ := by
          have h1 : smallTubeStart (gaussianHeadlineM N) ≤ (K0 / 2) / Real.log (N : ℝ) := hsmallTube
          have h2 : (K0 / 2) / Real.log (N : ℝ) ≤ t / 2 := by
            have heq : (K0 / 2) / Real.log (N : ℝ) = (K0 / Real.log (N : ℝ)) / 2 := by
              field_simp [hlogN_pos.ne']
            rw [heq]
            exact div_le_div_of_nonneg_right ht_ge (by norm_num : (0 : ℝ) ≤ 2)
          have h3 : t / 2 ≤ τ := le_of_lt hτ.1
          linarith
        have hlowτ : Gd.c * τ * Real.log (gaussianHeadlineM N : ℝ) ≤
            tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.covariance τ)
              (fun a => centredTestClass (vlasovMeasure f 0)
                ((gaussianHeadlineFamily Gd N).φ a)
                ((gaussianHeadlineFamily Gd N).hφ a)) :=
          (gaussianHeadlineFamily Gd N).hlow hm0 TubeOperatorChoice.covariance τ hstartτ hτGd
        have hlowτ' : Gd.c * τ * Real.log (gaussianHeadlineM N : ℝ) ≤
            gaussPLMatrixEnergy (gaussPLTubeCovMatrix D τ
              (gaussianHeadlineFamily Gd N).φ (gaussianHeadlineFamily Gd N).hφ) := by
          rw [gaussPLMatrixEnergy_tubeCovMatrix (D := D) (τ := τ)
            (φ := (gaussianHeadlineFamily Gd N).φ)
            (hφ := (gaussianHeadlineFamily Gd N).hφ)]
          exact hlowτ
        have hLowerS : Gd.c * t * Real.log (N : ℝ) / 2000 ≤
            gaussPLMatrixEnergy (gaussPLTubeCovMatrix D τ
              (gaussianHeadlineFamily Gd N).φ (gaussianHeadlineFamily Gd N).hφ) := by
          have h1 : t / 2 * (Real.log (N : ℝ) / 1000) ≤
              τ * Real.log (gaussianHeadlineM N : ℝ) := by
            have hlogNdiv : 0 ≤ Real.log (N : ℝ) / 1000 := by linarith
            have hτnn : 0 ≤ τ := le_of_lt hτpos
            exact mul_le_mul hτhalf hlogm_ge' hlogNdiv hτnn
          have h2 := mul_le_mul_of_nonneg_left h1 Gd.hc.le
          have h3 : Gd.c * t * Real.log (N : ℝ) / 2000 =
              Gd.c * (t / 2 * (Real.log (N : ℝ) / 1000)) := by ring
          rw [h3]
          exact h2.trans (by simpa [mul_assoc] using hlowτ')
        have hSge1 : 1 ≤ gaussPLMatrixEnergy (gaussPLTubeCovMatrix D τ
              (gaussianHeadlineFamily Gd N).φ (gaussianHeadlineFamily Gd N).hφ) := by
          have hGcpos : 0 < Gd.c := Gd.hc
          have hKbound : 1 ≤ Gd.c * K0 / 2000 := by
            have hmul := mul_le_mul_of_nonneg_left hK0_ge hGcpos.le
            have hEq : Gd.c * (2000 / Gd.c) = 2000 := by field_simp [hGcpos.ne']
            have hK2 : 2000 ≤ Gd.c * K0 := by linarith
            have hdiv := div_le_div_of_nonneg_right hK2 (by norm_num : (0 : ℝ) ≤ 2000)
            simpa using hdiv
          have hMainS : Gd.c * K0 / 2000 ≤ Gd.c * t * Real.log (N : ℝ) / 2000 := by
            have hm := mul_le_mul_of_nonneg_left hMain hGcpos.le
            have hdiv := div_le_div_of_nonneg_right hm (by norm_num : (0 : ℝ) ≤ 2000)
            have hEq : Gd.c * (t * Real.log (N : ℝ)) / 2000 =
                Gd.c * t * Real.log (N : ℝ) / 2000 := by ring
            rw [hEq] at hdiv
            exact hdiv
          linarith [hLowerS, hKbound, hMainS]
        have hBnorm : ‖gaussPLTubeCovMatrix D τ
              (gaussianHeadlineFamily Gd N).φ (gaussianHeadlineFamily Gd N).hφ‖ ≤ MB := by
          have := norm_tubeCovMatrix_le_of_time_le (D := D) (hT := hbase.hT)
            (MT := MT) (MU := MU) (tStar := tStar) (τ := τ)
            hMT0 hMU0 hMT hMU (le_of_lt hτpos) (le_trans hτt ht_tStar) htStar_le_T
            (φ := (gaussianHeadlineFamily Gd N).φ)
            (hφ := (gaussianHeadlineFamily Gd N).hφ)
            (horth := (gaussianHeadlineFamily Gd N).horth)
          simpa [MB] using this
        have hclose : MB * ρf N * (2 * Yf N + ρf N) <
            gaussPLMatrixEnergy (gaussPLTubeCovMatrix D τ
              (gaussianHeadlineFamily Gd N).φ (gaussianHeadlineFamily Gd N).hφ) / 4 := by
          have h1 : (1 : ℝ) / 4 ≤ gaussPLMatrixEnergy (gaussPLTubeCovMatrix D τ
              (gaussianHeadlineFamily Gd N).φ (gaussianHeadlineFamily Gd N).hφ) / 4 := by
            linarith [hSge1]
          linarith [hcloseFact]
        -- pathwise integral bound for the chosen backward tests
        let Am : ℝ := 2 * (Gd.Cj 1 * (gaussianHeadlineM N : ℝ) ^ 4)
        have hCb1 : ∀ a : Fin (gaussianHeadlineFamily Gd N).l,
            IsCbOneBound ((gaussianHeadlineFamily Gd N).φ a) Am := by
          intro a
          simpa [Am] using (gaussianHeadlineFamily Gd N).hCb1 a
        have hsmooth : ∀ a : Fin (gaussianHeadlineFamily Gd N).l,
            IsSmoothBounded ((gaussianHeadlineFamily Gd N).φ a) := by
          intro a
          exact ((gaussianHeadlineFamily Gd N).hCb3 a).isSmoothBounded
            (cbBound_nonneg ((gaussianHeadlineFamily Gd N).hCb3 a))
        let atest : Fin (gaussianHeadlineFamily Gd N).l → ℝ → Phase → ℝ :=
          fun b s => (Classical.choose (hbackall ((gaussianHeadlineFamily Gd N).φ b)
            Am (hCb1 b) (hsmooth b) τ hτprof)) s
        have hbackatest : ∀ b : Fin (gaussianHeadlineFamily Gd N).l,
            IsBackwardTest 2 T f D.Φ (atest b) ∧
              atest b τ = (gaussianHeadlineFamily Gd N).φ b ∧
              ∀ s ∈ profileTimeInterval T,
                IsCbOneBound (atest b s) (CbPath * (gaussianHeadlineM N : ℝ) ^ 4) := by
          intro b
          have hspec := Classical.choose_spec (hbackall ((gaussianHeadlineFamily Gd N).φ b)
            Am (hCb1 b) (hsmooth b) τ hτprof)
          refine ⟨?_, ?_, ?_⟩
          · simpa [atest] using hspec.1
          · simpa [atest] using hspec.2.1
          · intro s hs
            have hb := hspec.2.2.1 s hs
            have heqcoef : Classical.choose hback0 * Am =
                CbPath * (gaussianHeadlineM N : ℝ) ^ 4 := by
              dsimp [Am, CbPath, Cb0]
              ring
            have hfun : (Classical.choose (hbackall ((gaussianHeadlineFamily Gd N).φ b)
                Am (hCb1 b) (hsmooth b) τ hτprof)) s = atest b s := rfl
            rw [hfun] at hb
            simpa [heqcoef] using hb
        have hm1nat : 1 ≤ gaussianHeadlineM N := by
          have := gaussianHeadlineM_ge_two N
          omega
        have hpath_emp := hCpath W hW hWc hWnn (S := S) hS N hN t ht0 htT τ hτhalf hτt
          (gaussianHeadlineFamily Gd N).l (gaussianHeadlineTestFamily Gd N)
          atest hbackatest (gaussianHeadlineFamily Gd N).hl hm1nat hsmallN_arith
        have hae_vec := jointChosenEmpiricalVector_ae_eq_gaussPLVectorY (T := T) (f := f)
          (l := (gaussianHeadlineFamily Gd N).l) (N := N)
          hbase D (Cb := Cb0) hbackall ((gaussianHeadlineFamily Gd N).φ)
          ((gaussianHeadlineFamily Gd N).hφ) (A := Am) hCb1 hsmooth hτprof
        have hae_sum : (fun Z0 : Config N =>
              ∑ b : Fin (gaussianHeadlineFamily Gd N).l,
                |gaussPLVectorX D.Φ τ (gaussianHeadlineFamily Gd N).φ (S N τ Z0) b -
                  empiricalField (fun z : Phase => atest b 0 z) Z0|)
            =ᵐ[μ0] fun Z0 : Config N =>
              ∑ b : Fin (gaussianHeadlineFamily Gd N).l,
                |gaussPLVectorX D.Φ τ (gaussianHeadlineFamily Gd N).φ (S N τ Z0) b -
                  gaussPLVectorY D τ (gaussianHeadlineFamily Gd N).φ
                    (gaussianHeadlineFamily Gd N).hφ Z0 b| := by
          filter_upwards [hae_vec] with Z0 hvec
          refine Finset.sum_congr rfl fun b _ => ?_
          have hcoord := congrFun hvec b
          have hcoord' : empiricalField (fun z : Phase => atest b 0 z) Z0 =
              gaussPLVectorY D τ (gaussianHeadlineFamily Gd N).φ
                (gaussianHeadlineFamily Gd N).hφ Z0 b := by
            dsimp [jointEmpiricalVector] at hcoord
            have hfun : (fun z : Phase =>
                chosenBackwardZero D hbackall ((gaussianHeadlineFamily Gd N).φ b)
                  Am (hCb1 b) (hsmooth b) τ z) =
                fun z : Phase => atest b 0 z := by
              funext z
              simp [chosenBackwardZero, hτprof, atest]
            rw [hfun] at hcoord
            exact hcoord
          rw [hcoord']
        have hPathIntY :
            (∫ Z0 : Config N,
              (if pathVN (S N) f W ref t Z0 ≤
                  (1 / 1000 : ℝ) * Real.log (N : ℝ)
                then ∑ b : Fin (gaussianHeadlineFamily Gd N).l,
                  |gaussPLVectorX D.Φ τ (gaussianHeadlineFamily Gd N).φ (S N τ Z0) b -
                    gaussPLVectorY D τ (gaussianHeadlineFamily Gd N).φ
                      (gaussianHeadlineFamily Gd N).hφ Z0 b|
                else 0) ∂(initialProductLaw (f 0) N)) ≤
              Cpath * t * (gaussianHeadlineM N : ℝ) ^ 10 *
                (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) := by
          have hcongr_ae :
              (fun Z0 : Config N =>
                (if pathVN (S N) f W ref t Z0 ≤
                    (1 / 1000 : ℝ) * Real.log (N : ℝ)
                  then ∑ b : Fin (gaussianHeadlineFamily Gd N).l,
                    |gaussPLVectorX D.Φ τ (gaussianHeadlineFamily Gd N).φ (S N τ Z0) b -
                      empiricalField (fun z : Phase => atest b 0 z) Z0|
                  else 0))
              =ᵐ[μ0] fun Z0 : Config N =>
                (if pathVN (S N) f W ref t Z0 ≤
                    (1 / 1000 : ℝ) * Real.log (N : ℝ)
                  then ∑ b : Fin (gaussianHeadlineFamily Gd N).l,
                    |gaussPLVectorX D.Φ τ (gaussianHeadlineFamily Gd N).φ (S N τ Z0) b -
                      gaussPLVectorY D τ (gaussianHeadlineFamily Gd N).φ
                        (gaussianHeadlineFamily Gd N).hφ Z0 b|
                  else 0) := by
            filter_upwards [hae_sum] with Z0 hZ
            by_cases hH : pathVN (S N) f W ref t Z0 ≤
                (1 / 1000 : ℝ) * Real.log (N : ℝ) <;> simp [hH, hZ]
          have hEq := integral_congr_ae (μ := μ0) hcongr_ae
          have hEq' : (∫ Z0 : Config N,
                (if pathVN (S N) f W ref t Z0 ≤
                    (1 / 1000 : ℝ) * Real.log (N : ℝ)
                  then ∑ b : Fin (gaussianHeadlineFamily Gd N).l,
                    |gaussPLVectorX D.Φ τ (gaussianHeadlineFamily Gd N).φ (S N τ Z0) b -
                      gaussPLVectorY D τ (gaussianHeadlineFamily Gd N).φ
                        (gaussianHeadlineFamily Gd N).hφ Z0 b|
                  else 0) ∂(initialProductLaw (f 0) N)) =
              ∫ Z0 : Config N,
                (if pathVN (S N) f W ref t Z0 ≤
                    (1 / 1000 : ℝ) * Real.log (N : ℝ)
                  then ∑ b : Fin (gaussianHeadlineFamily Gd N).l,
                    |gaussPLVectorX D.Φ τ (gaussianHeadlineFamily Gd N).φ (S N τ Z0) b -
                      empiricalField (fun z : Phase => atest b 0 z) Z0|
                  else 0) ∂(initialProductLaw (f 0) N) := by
            simpa [μ0] using hEq.symm
          rw [hEq']
          simpa [μ0, gaussianHeadlineTestFamily] using hpath_emp
        -- corrected quadratic-loss bound at this `τ`
        have hmMax' : (gaussianHeadlineM N : ℝ) ≤ max 2 ((N : ℝ) ^ (1 / 500 : ℝ)) :=
          le_trans hmMax (le_max_right _ _)
        have hQuadτ := hQuad W hW hWc hWnn N (le_trans hNcutN0q hNge) τ hτpos (le_trans hτt ht_tStar)
          (gaussianHeadlineFamily Gd N).l (gaussianHeadlineFamily Gd N).φ
          (gaussianHeadlineFamily Gd N).hφ (gaussianHeadlineFamily Gd N).horth
          (gaussianHeadlineFamily Gd N).hCb3 (gaussianHeadlineFamily Gd N).hl
          hlowτ' hSge1 hmMax'
        have hslice_bound := pathLoss_finiteSliceBound_gen (T := T) (f := f) hbase D (Gd := Gd)
          hback0 hN (S := S N) (hS N) hWc hWnn (ref := ref) (Mref := Mref) hW
          (t := t) (τ := τ) (M := Mval)
          (ρ := ρf N) (Yb := Yf N) (Cpath := Cpath) (Cq := Cq) (cq := cq) (MB := MB)
          (err := Cerr * (N : ℝ) ^ (-η))
          ht0 htT hτhalf hτt hMpos hMge1 hρpos hYbpos hMB0 hCpath0 hCq hcq
          hSge1 hBnorm hclose hPathIntY hQuadτ
        have hExpLe : Real.exp (-(cq * gaussPLMatrixEnergy (gaussPLTubeCovMatrix D τ
              (gaussianHeadlineFamily Gd N).φ (gaussianHeadlineFamily Gd N).hφ))) ≤
            Real.exp (-(cq * (Gd.c * t * Real.log (N : ℝ) / 2000))) := by
          refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_left hLowerS hcq.le
          linarith
        have hthird_le : Mval * (Cq * Real.exp (-(cq * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D τ (gaussianHeadlineFamily Gd N).φ
                (gaussianHeadlineFamily Gd N).hφ))) + Cerr * (N : ℝ) ^ (-η)) ≤
            Mval * (Cq * Real.exp (-(cq * (Gd.c * t * Real.log (N : ℝ) / 2000))) +
              Cerr * (N : ℝ) ^ (-η)) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hMpos)
          have h1 : Cq * Real.exp (-(cq * gaussPLMatrixEnergy (gaussPLTubeCovMatrix D τ
                (gaussianHeadlineFamily Gd N).φ (gaussianHeadlineFamily Gd N).hφ))) ≤
              Cq * Real.exp (-(cq * (Gd.c * t * Real.log (N : ℝ) / 2000))) :=
            mul_le_mul_of_nonneg_left hExpLe hCq
          linarith
        have hCYeq : max (PathLossMixture.gaussPLYPolyConst (Classical.choose hback0)
              (Gd.Cj 3) Gd.C6) 0 = CY := rfl
        have hBound' : μ0.real (Slice τ) ≤ Bcommon := by
          have hb := hslice_bound
          rw [hCYeq] at hb
          dsimp [Bcommon]
          linarith [hb, hthird_le]
        simpa [Slice, μ0, Mval, Hset] using hBound'
      -- measurability and integrability of the slice measure in `τ`
      let μI : Measure ℝ := volume.restrict (Set.Ioc (t / 2) t)
      haveI : IsFiniteMeasure μI := by infer_instance
      let Gmfun : ℝ → Config N → ℝ := fun τ Z0 =>
        if Z0 ∈ Hset ∧
            (ProofsB.refPathRatioJoint (T := T) (f := f) (S N) W ref (τ, Z0)) ^ 2 ≤ Mval ^ 2
        then (1 : ℝ) else 0
      have hHmeas : MeasurableSet Hset := by
        have hle : MeasurableSet {Z0 : Config N |
            pathVN (S N) f W ref t Z0 ≤
              (1 / 1000 : ℝ) * Real.log (N : ℝ)} :=
          measurableSet_le (measurable_pathVN_of_profile hbase hWc hWnn hN (hS N) htT) measurable_const
        simpa [Hset] using hle
      have hg_meas : Measurable (fun p : ℝ × Config N =>
          ProofsB.refPathRatioJoint (T := T) (f := f) (S N) W ref p) :=
        ProofsB.measurable_refPathRatioJoint (T := T) (f := f) hbase hWc (hS N) ref
      have hGm_joint : Measurable (fun p : ℝ × Config N => Gmfun p.1 p.2) := by
        have hHcomp : MeasurableSet {p : ℝ × Config N | p.2 ∈ Hset} :=
          hHmeas.preimage measurable_snd
        have hcond : MeasurableSet {p : ℝ × Config N |
            p.2 ∈ Hset ∧ (ProofsB.refPathRatioJoint (T := T) (f := f) (S N) W ref p) ^ 2 ≤ Mval ^ 2} :=
          hHcomp.inter (measurableSet_le (hg_meas.pow measurable_const) measurable_const)
        exact Measurable.ite hcond measurable_const measurable_const
      have hGm_int : Integrable (Function.uncurry (fun (Z0 : Config N) (τ : ℝ) => Gmfun τ Z0))
          (μ0.prod μI) := by
        have hmeas : AEStronglyMeasurable
            (Function.uncurry (fun (Z0 : Config N) (τ : ℝ) => Gmfun τ Z0)) (μ0.prod μI) := by
          have h : Measurable (Function.uncurry (fun (Z0 : Config N) (τ : ℝ) => Gmfun τ Z0)) := by
            change Measurable (fun p : Config N × ℝ => Gmfun p.2 p.1)
            exact hGm_joint.comp measurable_swap
          exact h.aestronglyMeasurable
        have hbdd : ∀ p : Config N × ℝ, ‖Gmfun p.2 p.1‖ ≤ 1 := by
          intro p
          dsimp [Gmfun]
          split_ifs <;> simp
        exact Integrable.of_bound hmeas 1 (Filter.Eventually.of_forall hbdd)
      have hFslice_int : Integrable (fun τ : ℝ => ∫ Z0 : Config N, Gmfun τ Z0 ∂μ0) μI := by
        have h := hGm_int.integral_prod_right
        simpa [μI, Function.uncurry] using h
      have hnull : μ0 (collisionSet N) = 0 :=
        initialProductLaw_collisionSet_eq_zero_of_profile hbase N
      have hIoc_sub : Set.Ioc (t / 2) t ⊆ Set.Ioc (0 : ℝ) (T + 1) := by
        intro s hs
        exact ⟨by linarith [ht0, hs.1], by linarith [hs.2, htT, hbase.hT]⟩
      have hgm_eq : ∀ᵐ Z0 ∂μ0, ∀ τ ∈ Set.Ioc (t / 2) t,
          ProofsB.refPathRatioJoint (T := T) (f := f) (S N) W ref (τ, Z0) =
            pathReferenceRatio (S N) f W ref τ Z0 := by
        have hae : ∀ᵐ Z0 ∂μ0, Z0 ∉ collisionSet N := by
          rw [ae_iff]
          simpa using hnull
        filter_upwards [hae] with Z0 hZ0 τ hτ
        have hτIoc : τ ∈ Set.Ioc (0 : ℝ) (T + 1) := hIoc_sub hτ
        have hmod : ProofsB.m3pFlowMod (S N) τ Z0 = S N τ Z0 := by
          simp [ProofsB.m3pFlowMod, hZ0]
        dsimp [ProofsB.refPathRatioJoint]
        rw [if_pos hτIoc]
        unfold pathReferenceRatio
        rw [hmod]
      have hslice_eq_Gm : ∀ τ ∈ Set.Ioc (t / 2) t,
          μ0.real (Slice τ) = ∫ Z0 : Config N, Gmfun τ Z0 ∂μ0 := by
        intro τ hτ
        have hτpos : 0 < τ := by linarith [ht0, hτ.1]
        have hτT : τ ≤ T := by linarith [hτ.2, htT, hbase.hT]
        have hτprof : τ ∈ profileTimeInterval T := ⟨le_of_lt hτpos, by linarith [hτT, hbase.hT]⟩
        have h0mem : (0 : ℝ) ∈ profileTimeInterval T := by
          refine ⟨le_rfl, ?_⟩
          linarith [hbase.hT]
        have hfτmeas : Measurable (f τ) := hbase.measurable_of_mem hτprof
        have hqmeas : Measurable (referenceOneParticleDensity f W N ref τ) :=
          measurable_referenceOneParticleDensity hfτmeas hWc
        have hRmeas : Measurable (fun Z0 : Config N =>
            pathReferenceRatio (S N) f W ref τ Z0) :=
          measurable_pathReferenceRatio (hS N)
            (hbase.measurable_of_mem h0mem) hqmeas
        have hBmeas : MeasurableSet (Slice τ) := by
          have hcond : MeasurableSet {Z0 : Config N |
              (pathReferenceRatio (S N) f W ref τ Z0) ^ 2 ≤ Mval ^ 2} :=
            measurableSet_le (hRmeas.pow measurable_const) measurable_const
          have hset : Slice τ = Hset ∩ {Z0 : Config N |
              (pathReferenceRatio (S N) f W ref τ Z0) ^ 2 ≤ Mval ^ 2} := by
            ext Z0
            simp [Slice, Hset]
          rw [hset]
          exact hHmeas.inter hcond
        have hGm_eq_ind : ∀ᵐ Z0 ∂μ0, Gmfun τ Z0 =
            (Slice τ).indicator (fun _ => (1 : ℝ)) Z0 := by
          filter_upwards [hgm_eq] with Z0 hZ
          have hτ_eq := hZ τ hτ
          dsimp [Gmfun]
          by_cases hc : Z0 ∈ Hset ∧
              (pathReferenceRatio (S N) f W ref τ Z0) ^ 2 ≤ Mval ^ 2
          · have hc' : Z0 ∈ Hset ∧
                (ProofsB.refPathRatioJoint (T := T) (f := f) (S N) W ref (τ, Z0)) ^ 2 ≤ Mval ^ 2 := by
              rwa [hτ_eq]
            have hmem : Z0 ∈ Slice τ := by simpa [Slice, Hset] using hc
            simp [hc, hc', Set.indicator, hmem]
          · have hc' : ¬ (Z0 ∈ Hset ∧
                (ProofsB.refPathRatioJoint (T := T) (f := f) (S N) W ref (τ, Z0)) ^ 2 ≤ Mval ^ 2) := by
              rwa [hτ_eq]
            have hmem : Z0 ∉ Slice τ := by simpa [Slice, Hset] using hc
            simp [hc, hc', Set.indicator, hmem]
        rw [← integral_indicator_one hBmeas]
        exact (integral_congr_ae hGm_eq_ind).symm
      have hslice_ae_eq : (fun τ : ℝ => μ0.real (Slice τ))
          =ᵐ[volume.restrict (Set.Ioc (t / 2) t)]
          fun τ : ℝ => ∫ Z0 : Config N, Gmfun τ Z0 ∂μ0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        exact hslice_eq_Gm τ hτ
      have hSliceOn_int : IntegrableOn (fun τ : ℝ => μ0.real (Slice τ))
          (Set.Ioc (t / 2) t) volume := by
        have h := hFslice_int.congr hslice_ae_eq.symm
        simpa [IntegrableOn, μI] using h
      have hvol_ne_top : volume (Set.Ioc (t / 2) t) ≠ ⊤ := by
        rw [Real.volume_Ioc]
        simp
      have hConst_int : IntegrableOn (fun _ : ℝ => Bcommon) (Set.Ioc (t / 2) t) volume :=
        integrableOn_const (C := Bcommon) hvol_ne_top
      have hInt_le : ∫ τ in Set.Ioc (t / 2) t, μ0.real (Slice τ) ≤
          ∫ τ in Set.Ioc (t / 2) t, Bcommon := by
        refine setIntegral_mono_on (μ := volume) (s := Set.Ioc (t / 2) t)
          (f := fun τ : ℝ => μ0.real (Slice τ)) (g := fun _ : ℝ => Bcommon)
          hSliceOn_int hConst_int measurableSet_Ioc ?_
        intro τ hτ
        exact hslice_pointwise τ hτ
      have hvolreal : volume.real (Set.Ioc (t / 2) t) = t / 2 := by
        rw [Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ t - t / 2)]
        ring
      have hInt_const : ∫ τ in Set.Ioc (t / 2) t, Bcommon = (t / 2) * Bcommon := by
        rw [setIntegral_const, hvolreal]
        simp [smul_eq_mul, mul_comm]
      have hInt_slice_bound : ∫ τ in Set.Ioc (t / 2) t, μ0.real (Slice τ) ≤
          (t / 2) * Bcommon := by
        calc ∫ τ in Set.Ioc (t / 2) t, μ0.real (Slice τ)
            ≤ ∫ τ in Set.Ioc (t / 2) t, Bcommon := hInt_le
          _ = (t / 2) * Bcommon := hInt_const
      have hMainBound : μ0.real {Z0 : Config N |
            pathVN (S N) f W ref t Z0 < c * t * Real.log (N : ℝ)} ≤
          2 * Bcommon := by
        calc μ0.real {Z0 : Config N |
              pathVN (S N) f W ref t Z0 < c * t * Real.log (N : ℝ)}
            ≤ (4 / t) * ∫ τ in Set.Ioc (t / 2) t, μ0.real (Slice τ) := hAvg'
          _ ≤ (4 / t) * ((t / 2) * Bcommon) :=
              mul_le_mul_of_nonneg_left hInt_slice_bound (by positivity)
          _ = 2 * Bcommon := by
              field_simp [ht0.ne']
              ring
      -- arithmetic: `2 * Bcommon` is bounded by `C * exp(-(c * t * log N))`
      have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have hct_nonneg : 0 ≤ c * t := mul_nonneg hcpos.le ht0.le
      have hct_le : c * t ≤ 1 / 2000 :=
        le_trans (mul_le_mul_of_nonneg_left ht_tStar hcpos.le) hctStar
      have hct_le_gamma : c * t ≤ 1 / 1000 := by linarith
      have hct_le_eta : 2 * (c * t) ≤ η := by
        have h1 : c * t ≤ (η / (2 * tStar)) * t :=
          mul_le_mul_of_nonneg_right hc_le_eta ht0.le
        have h2 : (η / (2 * tStar)) * t ≤ (η / (2 * tStar)) * tStar :=
          mul_le_mul_of_nonneg_left ht_tStar (by positivity)
        have h3 : (η / (2 * tStar)) * tStar = η / 2 := by
          field_simp [htStar_pos.ne']
        linarith
      have hm10_le : ((gaussianHeadlineM N : ℝ)) ^ 10 ≤ (N : ℝ) ^ (1 / 50 : ℝ) := by
        have hbase_nn : 0 ≤ (gaussianHeadlineM N : ℝ) := Nat.cast_nonneg _
        have hpow := pow_le_pow_left₀ hbase_nn hmMax 10
        have hEq : (((N : ℝ) ^ (1 / 500 : ℝ)) ^ 10) = (N : ℝ) ^ (1 / 50 : ℝ) := by
          calc ((N : ℝ) ^ (1 / 500 : ℝ)) ^ 10
              = ((N : ℝ) ^ (1 / 500 : ℝ)) ^ (10 : ℝ) := (Real.rpow_natCast _ 10).symm
            _ = (N : ℝ) ^ ((1 / 500 : ℝ) * 10) := by
                rw [Real.rpow_mul hNpos.le]
            _ = (N : ℝ) ^ (1 / 50 : ℝ) := by norm_num
        exact hpow.trans (le_of_eq hEq)
      have hρ_inv : (ρf N)⁻¹ = (N : ℝ) ^ (1 / 25 : ℝ) := by
        dsimp [ρf]
        rw [Real.rpow_neg hNpos.le (1 / 25 : ℝ), inv_inv]
      have hpow_combine :
          (N : ℝ) ^ (1 / 50 : ℝ) *
              (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
              (N : ℝ) ^ (1 / 25 : ℝ) =
            (N : ℝ) ^ (-(δR + 1 / 2000 : ℝ)) := by
        calc (N : ℝ) ^ (1 / 50 : ℝ) *
              (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
              (N : ℝ) ^ (1 / 25 : ℝ)
            = (N : ℝ) ^ ((1 / 50 : ℝ) +
                (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3)) *
                (N : ℝ) ^ (1 / 25 : ℝ) := by rw [← Real.rpow_add hNpos]
          _ = (N : ℝ) ^ (((1 / 50 : ℝ) +
                (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3)) + 1 / 25) := by
                rw [← Real.rpow_add hNpos]
          _ = (N : ℝ) ^ (-(δR + 1 / 2000 : ℝ)) := by
                congr 1
                dsimp [δR]
                norm_num
      have hT1_le :
          Cpath * t * (gaussianHeadlineM N : ℝ) ^ 10 *
              (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
              (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) / (ρf N) ≤
            Cpath * (N : ℝ) ^ (-(c * t)) := by
        have hlog23_nn : 0 ≤ (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_nonneg hlogN_nonneg _
        have hexp_nn : 0 ≤ (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) :=
          Real.rpow_nonneg hNpos.le _
        have hN25_nn : 0 ≤ (N : ℝ) ^ (1 / 25 : ℝ) := Real.rpow_nonneg hNpos.le _
        have hmul_bound : t * (gaussianHeadlineM N : ℝ) ^ 10 ≤
            tStar * (N : ℝ) ^ (1 / 50 : ℝ) :=
          mul_le_mul ht_tStar hm10_le (pow_nonneg (Nat.cast_nonneg _) 10) htStar_pos.le
        have hstep :
            t * (gaussianHeadlineM N : ℝ) ^ 10 *
                (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 25 : ℝ) ≤
              tStar * (N : ℝ) ^ (1 / 50 : ℝ) *
                (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 25 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hN25_nn
          refine mul_le_mul_of_nonneg_right ?_ hlog23_nn
          exact mul_le_mul_of_nonneg_right hmul_bound hexp_nn
        have hdiv_eq :
            Cpath * t * (gaussianHeadlineM N : ℝ) ^ 10 *
                (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) / (ρf N) =
              Cpath * (t * (gaussianHeadlineM N : ℝ) ^ 10 *
                (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 25 : ℝ)) := by
          rw [div_eq_mul_inv, hρ_inv]
          ring
        have hCstep := mul_le_mul_of_nonneg_left hstep hCpath0
        have hright_eq :
            Cpath * (tStar * (N : ℝ) ^ (1 / 50 : ℝ) *
                (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 25 : ℝ)) =
              Cpath * (tStar * (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) *
                ((N : ℝ) ^ (1 / 50 : ℝ) *
                  (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
                  (N : ℝ) ^ (1 / 25 : ℝ))) := by ring
        rw [hdiv_eq]
        refine hCstep.trans ?_
        rw [hright_eq, hpow_combine]
        have hpow_split : (N : ℝ) ^ (-(δR + 1 / 2000 : ℝ)) =
            (N : ℝ) ^ (-δR) * (N : ℝ) ^ (-(1 / 2000 : ℝ)) := by
          rw [← Real.rpow_add hNpos]
          congr 1
          ring
        have hRterm : tStar * (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) *
              (N : ℝ) ^ (-(δR + 1 / 2000 : ℝ)) ≤ (N : ℝ) ^ (-(c * t)) := by
          rw [hpow_split]
          calc tStar * (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) *
                ((N : ℝ) ^ (-δR) * (N : ℝ) ^ (-(1 / 2000 : ℝ)))
              = (tStar * (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) *
                  (N : ℝ) ^ (-δR)) * (N : ℝ) ^ (-(1 / 2000 : ℝ)) := by ring
            _ ≤ 1 * (N : ℝ) ^ (-(1 / 2000 : ℝ)) :=
                mul_le_mul_of_nonneg_right hRabs (Real.rpow_nonneg hNpos.le _)
            _ = (N : ℝ) ^ (-(1 / 2000 : ℝ)) := one_mul _
            _ ≤ (N : ℝ) ^ (-(c * t)) := by
                refine Real.rpow_le_rpow_of_exponent_le hNge1 ?_
                linarith
        calc Cpath * (tStar * (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) *
              (N : ℝ) ^ (-(δR + 1 / 2000 : ℝ)))
            = Cpath * (tStar * (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) *
                (N : ℝ) ^ (-(δR + 1 / 2000 : ℝ))) := rfl
          _ ≤ Cpath * (N : ℝ) ^ (-(c * t)) :=
              mul_le_mul_of_nonneg_left hRterm hCpath0
      have hT2_le :
          (CY * (gaussianHeadlineM N : ℝ) ^ 18) / (Yf N) ^ 2 ≤
            CY * (N : ℝ) ^ (-(c * t)) := by
        have hYf_sq : (Yf N) ^ 2 = (N : ℝ) ^ (1 / 25 : ℝ) := by
          dsimp [Yf]
          calc ((N : ℝ) ^ (1 / 50 : ℝ)) ^ 2
              = ((N : ℝ) ^ (1 / 50 : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
            _ = (N : ℝ) ^ ((1 / 50 : ℝ) * 2) := by rw [Real.rpow_mul hNpos.le]
            _ = (N : ℝ) ^ (1 / 25 : ℝ) := by norm_num
        have hm18_le : (gaussianHeadlineM N : ℝ) ^ 18 ≤ (N : ℝ) ^ (9 / 250 : ℝ) := by
          have hbase_nn : 0 ≤ (gaussianHeadlineM N : ℝ) := Nat.cast_nonneg _
          have hpow := pow_le_pow_left₀ hbase_nn hmMax 18
          have hEq : (((N : ℝ) ^ (1 / 500 : ℝ)) ^ 18) = (N : ℝ) ^ (9 / 250 : ℝ) := by
            calc ((N : ℝ) ^ (1 / 500 : ℝ)) ^ 18
                = ((N : ℝ) ^ (1 / 500 : ℝ)) ^ (18 : ℝ) := (Real.rpow_natCast _ 18).symm
              _ = (N : ℝ) ^ ((1 / 500 : ℝ) * 18) := by rw [Real.rpow_mul hNpos.le]
              _ = (N : ℝ) ^ (9 / 250 : ℝ) := by norm_num
          exact hpow.trans (le_of_eq hEq)
        have hdiv_eq : (CY * (gaussianHeadlineM N : ℝ) ^ 18) / (Yf N) ^ 2 =
            CY * ((gaussianHeadlineM N : ℝ) ^ 18 * (N : ℝ) ^ (-(1 / 25 : ℝ))) := by
          rw [hYf_sq, div_eq_mul_inv]
          rw [Real.rpow_neg hNpos.le (1 / 25 : ℝ)]
          ring
        rw [hdiv_eq]
        have hprod_le : (gaussianHeadlineM N : ℝ) ^ 18 * (N : ℝ) ^ (-(1 / 25 : ℝ)) ≤
            (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
          calc (gaussianHeadlineM N : ℝ) ^ 18 * (N : ℝ) ^ (-(1 / 25 : ℝ))
              ≤ (N : ℝ) ^ (9 / 250 : ℝ) * (N : ℝ) ^ (-(1 / 25 : ℝ)) :=
                mul_le_mul_of_nonneg_right hm18_le (Real.rpow_nonneg hNpos.le _)
            _ = (N : ℝ) ^ (-(1 / 250 : ℝ)) := by
                rw [← Real.rpow_add hNpos]
                congr 1; norm_num
        have hsmall_le : (N : ℝ) ^ (-(1 / 250 : ℝ)) ≤ (N : ℝ) ^ (-(c * t)) := by
          refine Real.rpow_le_rpow_of_exponent_le hNge1 ?_
          linarith
        exact mul_le_mul_of_nonneg_left (hprod_le.trans hsmall_le) hCY0
      have hT3_le :
          Mval * (Cq * Real.exp (-(cq * (Gd.c * t * Real.log (N : ℝ) / 2000))) +
              Cerr * (N : ℝ) ^ (-η)) ≤
            (2 * Cq + 2 * Cerr) * (N : ℝ) ^ (-(c * t)) := by
        let D : ℝ := cq * Gd.c / 2000
        have hDge : 4 * c ≤ D := by
          dsimp [D]
          linarith [hc_le_loss]
        have hexp1 : Real.exp (c * t * Real.log (N : ℝ)) =
            (N : ℝ) ^ (c * t) := exp_mul_log_eq_rpow_gen hNpos (c * t)
        have hloss_exp :
            Real.exp (c * t * Real.log (N : ℝ)) *
                Real.exp (-(cq * (Gd.c * t * Real.log (N : ℝ) / 2000))) ≤
              (N : ℝ) ^ (-(c * t)) := by
          have hExpEq : -(cq * (Gd.c * t * Real.log (N : ℝ) / 2000)) =
              -(D * (t * Real.log (N : ℝ))) := by
            dsimp [D]; ring
          rw [hExpEq]
          rw [← Real.exp_add]
          have hExpLe : c * t * Real.log (N : ℝ) + -(D * (t * Real.log (N : ℝ))) ≤
              -(c * t * Real.log (N : ℝ)) := by
            have hD : D ≥ 2 * c := by linarith
            have hlogN_nonneg := hlogN_nonneg
            have hct_nonneg := hct_nonneg
            nlinarith [mul_nonneg (by linarith [hD, hcq] : 0 ≤ D - 2 * c) hlogN_nonneg]
          have := Real.exp_le_exp.mpr hExpLe
          calc Real.exp (c * t * Real.log (N : ℝ) + -(D * (t * Real.log (N : ℝ))))
              ≤ Real.exp (-(c * t * Real.log (N : ℝ))) := this
            _ = (N : ℝ) ^ (-(c * t)) := exp_neg_mul_log_eq_rpow_gen hNpos (c * t)
        have hNterm :
            Real.exp (c * t * Real.log (N : ℝ)) * (N : ℝ) ^ (-η) ≤
              (N : ℝ) ^ (-(c * t)) := by
          rw [hexp1]
          calc (N : ℝ) ^ (c * t) * (N : ℝ) ^ (-η)
              = (N : ℝ) ^ (c * t + -η) := by rw [Real.rpow_add hNpos]
            _ ≤ (N : ℝ) ^ (-(c * t)) := by
                refine Real.rpow_le_rpow_of_exponent_le hNge1 ?_
                have hct := hct_le_eta
                linarith
        have hMval_eq : Mval = 2 * Real.exp (c * t * Real.log (N : ℝ)) := rfl
        rw [hMval_eq]
        have hdist : 2 * Real.exp (c * t * Real.log (N : ℝ)) *
              (Cq * Real.exp (-(cq * (Gd.c * t * Real.log (N : ℝ) / 2000))) +
                Cerr * (N : ℝ) ^ (-η)) =
            (2 * Cq) * (Real.exp (c * t * Real.log (N : ℝ)) *
                Real.exp (-(cq * (Gd.c * t * Real.log (N : ℝ) / 2000)))) +
              (2 * Cerr) * (Real.exp (c * t * Real.log (N : ℝ)) *
                (N : ℝ) ^ (-η)) := by ring
        rw [hdist]
        calc (2 * Cq) * (Real.exp (c * t * Real.log (N : ℝ)) *
                Real.exp (-(cq * (Gd.c * t * Real.log (N : ℝ) / 2000)))) +
              (2 * Cerr) * (Real.exp (c * t * Real.log (N : ℝ)) *
                (N : ℝ) ^ (-η))
            ≤ (2 * Cq) * (N : ℝ) ^ (-(c * t)) + (2 * Cerr) * (N : ℝ) ^ (-(c * t)) := by
              have h2Cq : 0 ≤ 2 * Cq := by positivity
              have h2Cerr : 0 ≤ 2 * Cerr := by positivity
              exact add_le_add (mul_le_mul_of_nonneg_left hloss_exp h2Cq)
                (mul_le_mul_of_nonneg_left hNterm h2Cerr)
          _ = (2 * Cq + 2 * Cerr) * (N : ℝ) ^ (-(c * t)) := by ring
      have hTwoB : 2 * Bcommon ≤ C * Real.exp (-(c * t * Real.log (N : ℝ))) := by
        have hExpEq : Real.exp (-(c * t * Real.log (N : ℝ))) = (N : ℝ) ^ (-(c * t)) :=
          exp_neg_mul_log_eq_rpow_gen hNpos (c * t)
        rw [hExpEq]
        dsimp [Bcommon]
        have hC0le : 2 * Cpath + 2 * CY + (4 * Cq + 4 * Cerr) ≤ C0 := by
          dsimp [C0]
          linarith
        have h1 := mul_le_mul_of_nonneg_left hT1_le (by norm_num : (0 : ℝ) ≤ 2)
        have h2 := mul_le_mul_of_nonneg_left hT2_le (by norm_num : (0 : ℝ) ≤ 2)
        have h3 := mul_le_mul_of_nonneg_left hT3_le (by norm_num : (0 : ℝ) ≤ 2)
        have h3' : 2 * ((2 * Cq + 2 * Cerr) * (N : ℝ) ^ (-(c * t))) =
            (4 * Cq + 4 * Cerr) * (N : ℝ) ^ (-(c * t)) := by ring
        calc 2 * (Cpath * t * (gaussianHeadlineM N : ℝ) ^ 10 *
              (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
              (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) / (ρf N) +
            (CY * (gaussianHeadlineM N : ℝ) ^ 18) / (Yf N) ^ 2 +
            Mval * (Cq * Real.exp (-(cq * (Gd.c * t * Real.log (N : ℝ) / 2000))) +
              Cerr * (N : ℝ) ^ (-η)))
            = 2 * (Cpath * t * (gaussianHeadlineM N : ℝ) ^ 10 *
                (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * (1 / 1000 : ℝ) / 3) *
                (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) / (ρf N)) +
              2 * ((CY * (gaussianHeadlineM N : ℝ) ^ 18) / (Yf N) ^ 2) +
              2 * (Mval * (Cq * Real.exp (-(cq * (Gd.c * t * Real.log (N : ℝ) / 2000))) +
                Cerr * (N : ℝ) ^ (-η))) := by ring
          _ ≤ 2 * (Cpath * (N : ℝ) ^ (-(c * t))) + 2 * (CY * (N : ℝ) ^ (-(c * t))) +
              (4 * Cq + 4 * Cerr) * (N : ℝ) ^ (-(c * t)) := by
              linarith [h1, h2, h3, h3']
          _ = (2 * Cpath + 2 * CY + (4 * Cq + 4 * Cerr)) * (N : ℝ) ^ (-(c * t)) := by ring
          _ ≤ C0 * (N : ℝ) ^ (-(c * t)) := by
              exact mul_le_mul_of_nonneg_right hC0le (Real.rpow_nonneg hNpos.le _)
          _ ≤ C * (N : ℝ) ^ (-(c * t)) := by
              exact mul_le_mul_of_nonneg_right hCgeC0 (Real.rpow_nonneg hNpos.le _)
      exact hMainBound.trans hTwoB


end

end RieszChaos

module

public import RieszChaos.Infra.TraceLog
public import RieszChaos.Main.ProcessData
public import RieszChaos.Setting.Linearised
public import RieszChaos.Setting.ProfileDefs
public import RieszChaos.ProofsB.EqUClosing
public import RieszChaos.ProofsB.I1TraceLog.TraceLogPerturb
public import RieszChaos.ProofsB.I1TraceLog.TraceLogDataBounds
public import RieszChaos.ProofsB.I1Compare.Comparison
public import RieszChaos.ProofsB.I1Continuous.KCSq
public import RieszChaos.ProofsB.I1ContinuousModel

/-!
# Deterministic trace-log time regularity

Uniform modulus of `t ↦ m (A_t D.Ufam t)` on `[0,T]`, conditional on the
separate uniform two-endpoint Hilbert–Schmidt modulus
`CovarianceDefectHSModulus D` of the covariance defect `A_t`.  The proof uses
`abs_m_sub_le_hsNorm` (`TraceLogPerturb.lean`) and the unconditional uniform
spectral gap and Hilbert–Schmidt bounds of `TraceLogDataBounds.lean`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.I1

open RieszChaos
open RieszChaos.ProofsB

/-- The uniform two-endpoint Hilbert–Schmidt modulus of the covariance defect
`A_t = (U_t)† U_t - 1`, with exponent `1/2`.  This is a separate root input,
not proved in this module. -/
def CovarianceDefectHSModulus {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, s ∈ Set.Icc (0 : ℝ) T → t ∈ Set.Icc (0 : ℝ) T →
    ∃ h : IsHilbertSchmidt (A_t D.Ufam t - A_t D.Ufam s),
      hsNorm (A_t D.Ufam t - A_t D.Ufam s) h ≤ C * |t - s| ^ (1 / 2 : ℝ)

/-- **Deterministic trace-log modulus (conditional on the HS modulus of `A_t`).**
Under the hypotheses of `theo:main`, if the covariance defect `A_t` has a
uniform two-endpoint Hilbert–Schmidt modulus `C |t - s|^{1/2}` on `[0,T]`,
then the trace-log scalar `t ↦ m(A_t D.Ufam t)` has modulus `C' |t - s|^{1/2}`
on `[0,T]`. -/
theorem traceLog_modulus_of_HS_modulus
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (D : LinearisedData α T f)
    (hmod : CovarianceDefectHSModulus D) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s t : ℝ, s ∈ Set.Icc (0 : ℝ) T → t ∈ Set.Icc (0 : ℝ) T →
        |RieszChaos.m (A_t D.Ufam t) - RieszChaos.m (A_t D.Ufam s)| ≤
          C * |t - s| ^ (1 / 2 : ℝ) := by
  classical
  obtain ⟨c, hcpos, hgap⟩ := spectral_gap_uniform hbase D
  obtain ⟨K, hK0, hHS⟩ := hsNorm_A_uniform_bound hα1 hαmax hbase D
  obtain ⟨C₀, hC00, hmod⟩ := hmod
  refine ⟨K * C₀ / c, by positivity, fun s t hs ht => ?_⟩
  have hsp : s ∈ profileTimeInterval T :=
    ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  have htp : t ∈ profileTimeInterval T :=
    ⟨ht.1, by linarith [ht.2, hbase.hT]⟩
  -- spectral resolutions of `A_s` and `A_t`
  obtain ⟨hSs, _⟩ := hHS s hs
  obtain ⟨hTt, _⟩ := hHS t ht
  have hsaS : IsSelfAdjoint (A_t D.Ufam s) :=
    (ps_A_t_selfAdjoint_and_strictlyPositive hbase.toC2 D hsp).1
  have hposS : IsStrictlyPositive (1 + A_t D.Ufam s) :=
    (ps_A_t_selfAdjoint_and_strictlyPositive hbase.toC2 D hsp).2
  have hsaT : IsSelfAdjoint (A_t D.Ufam t) :=
    (ps_A_t_selfAdjoint_and_strictlyPositive hbase.toC2 D htp).1
  have hposT : IsStrictlyPositive (1 + A_t D.Ufam t) :=
    (ps_A_t_selfAdjoint_and_strictlyPositive hbase.toC2 D htp).2
  let resS : HasSpectralResolution (A_t D.Ufam s) :=
    Classical.choice (exists_hasSpectralResolution (A_t D.Ufam s)
      hSs hsaS hposS)
  let resT : HasSpectralResolution (A_t D.Ufam t) :=
    Classical.choice (exists_hasSpectralResolution (A_t D.Ufam t)
      hTt hsaT hposT)
  -- gap hypotheses along the chosen resolutions
  have hgapS : ∀ i, c ≤ 1 + resS.lam i := fun i =>
    spectral_gap_resolution resS (hgap s hs) i
  have hgapT : ∀ i, c ≤ 1 + resT.lam i := fun i =>
    spectral_gap_resolution resT (hgap t ht) i
  -- Hilbert–Schmidt witnesses
  have hSb : hsNorm (A_t D.Ufam s) hSs ≤ K := by
    obtain ⟨h', hb'⟩ := hHS s hs
    exact hb'
  have hTb : hsNorm (A_t D.Ufam t) hTt ≤ K := by
    obtain ⟨h', hb'⟩ := hHS t ht
    exact hb'
  obtain ⟨hTS, hTSb⟩ := hmod s t hs ht
  -- apply the abstract perturbation bound with `A = A_s`, `B = A_t`
  have hpert := abs_m_sub_le_hsNorm resS resT hSs hTt hTS hcpos hgapS hgapT
  have habs : |RieszChaos.m (A_t D.Ufam t) - RieszChaos.m (A_t D.Ufam s)| =
      |RieszChaos.m (A_t D.Ufam s) - RieszChaos.m (A_t D.Ufam t)| :=
    abs_sub_comm _ _
  rw [habs]
  refine hpert.trans ?_
  have hsum : hsNorm (A_t D.Ufam s) hSs + hsNorm (A_t D.Ufam t) hTt ≤ K + K :=
    add_le_add hSb hTb
  have hsum0 : 0 ≤ hsNorm (A_t D.Ufam s) hSs + hsNorm (A_t D.Ufam t) hTt :=
    add_nonneg (hsNorm_nonneg _ _) (hsNorm_nonneg _ _)
  have hTS0 : 0 ≤ hsNorm (A_t D.Ufam t - A_t D.Ufam s) hTS := hsNorm_nonneg _ _
  calc (1 / (2 * c)) *
        (hsNorm (A_t D.Ufam s) hSs + hsNorm (A_t D.Ufam t) hTt) *
        hsNorm (A_t D.Ufam t - A_t D.Ufam s) hTS
      ≤ (1 / (2 * c)) * (K + K) * (C₀ * |t - s| ^ (1 / 2 : ℝ)) := by
        have h1 : (1 / (2 * c)) * (hsNorm (A_t D.Ufam s) hSs + hsNorm (A_t D.Ufam t) hTt) ≤
            (1 / (2 * c)) * (K + K) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        exact mul_le_mul h1 hTSb hTS0 (mul_nonneg (by positivity) (by linarith))
    _ = (K * C₀ / c) * |t - s| ^ (1 / 2 : ℝ) := by
        field_simp
        ring


/-- The covariance defect `A_t` is Lipschitz in operator norm on `[0,T]`. -/
lemma A_t_opNorm_lipschitz {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (D : LinearisedData α T f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s t : ℝ, s ∈ Set.Icc (0 : ℝ) T → t ∈ Set.Icc (0 : ℝ) T →
      ‖A_t D.Ufam t - A_t D.Ufam s‖ ≤ L * |t - s| := by
  obtain ⟨MU, hMU0, hMU⟩ := U_forward_norm_bound hbase D
  obtain ⟨L1, hL10, hL1⟩ := U_forward_norm_lipschitz hbase D
  refine ⟨2 * MU * L1, by positivity, fun s t hs ht => ?_⟩
  have hsp : s ∈ profileTimeInterval T :=
    ⟨hs.1, by linarith [hs.2, hbase.hT]⟩
  have htp : t ∈ profileTimeInterval T :=
    ⟨ht.1, by linarith [ht.2, hbase.hT]⟩
  have hdiff : ‖D.Ufam t 0 - D.Ufam s 0‖ ≤ L1 * |t - s| := by
    simpa using hL1 t htp s hsp
  have hA : A_t D.Ufam t - A_t D.Ufam s =
      (D.Ufam t 0 - D.Ufam s 0)† ∘L D.Ufam t 0 +
        (D.Ufam s 0)† ∘L (D.Ufam t 0 - D.Ufam s 0) := by
    ext x
    simp [A_t, U_t, ContinuousLinearMap.comp_apply]
  rw [hA]
  have hdiff0 : 0 ≤ L1 * |t - s| := mul_nonneg hL10 (abs_nonneg _)
  calc ‖(D.Ufam t 0 - D.Ufam s 0)† ∘L D.Ufam t 0 +
        (D.Ufam s 0)† ∘L (D.Ufam t 0 - D.Ufam s 0)‖
      ≤ ‖(D.Ufam t 0 - D.Ufam s 0)† ∘L D.Ufam t 0‖ +
          ‖(D.Ufam s 0)† ∘L (D.Ufam t 0 - D.Ufam s 0)‖ := norm_add_le _ _
    _ ≤ ‖(D.Ufam t 0 - D.Ufam s 0)†‖ * ‖D.Ufam t 0‖ +
          ‖(D.Ufam s 0)†‖ * ‖D.Ufam t 0 - D.Ufam s 0‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ L1 * |t - s| * MU + MU * (L1 * |t - s|) := by
        rw [ContinuousLinearMap.adjoint.norm_map, ContinuousLinearMap.adjoint.norm_map]
        exact add_le_add
          (mul_le_mul hdiff (hMU t htp) (norm_nonneg _) hdiff0)
          (mul_le_mul (hMU s hsp) hdiff (norm_nonneg _) hMU0)
    _ = 2 * MU * L1 * |t - s| := by ring

section ContinuousModel

private lemma abs_add_pow_four_le (a b : ℝ) :
    |a + b| ^ 4 ≤ 8 * (|a| ^ 4 + |b| ^ 4) := by
  have h1 : |a + b| ≤ |a| + |b| := abs_add_le a b
  have h2 : |a + b| ^ 4 ≤ (|a| + |b|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) h1 4
  have h3 : (|a| + |b|) ^ 4 ≤ 8 * (|a| ^ 4 + |b| ^ 4) := by
    set x := |a|
    set y := |b|
    have hx : 0 ≤ x := abs_nonneg a
    have hy : 0 ≤ y := abs_nonneg b
    nlinarith [sq_nonneg (x - y), sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x + y),
      sq_nonneg (x * y), sq_nonneg (x ^ 2 + y ^ 2)]
  linarith

private lemma rpow_half_pow_four (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1 / 2 : ℝ)) ^ 4 = x ^ 2 := by
  have h2 : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sq_sqrt hx
  calc (x ^ (1 / 2 : ℝ)) ^ 4 = ((x ^ (1 / 2 : ℝ)) ^ 2) ^ 2 := by ring
    _ = x ^ 2 := by rw [h2]

/-- **Measurable continuous modification of the scalar limit process** under
the single remaining root input `CovarianceDefectHSModulus D`: the fourth
moment of the increments of
`S_t = (1/2) secondChaos (res t) + m(A_t D.Ufam t)` is bounded by
`C |t - s|²`, and `exists_continuous_modification_scalar_sq_ae` produces a
measurable continuous modification on `[0,T]`. -/
theorem exists_continuous_modification_scalar_limit_of_HS_modulus
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (res : ∀ t : ℝ, ∀ _ht : t ∈ profileTimeInterval T,
      HasSpectralResolution (A_t D.Ufam t))
    (hmod : CovarianceDefectHSModulus D) :
    ∃ S : W.Ω → C(processTimeInterval T, ℝ),
      (letI : MeasurableSpace W.Ω := W.mΩ; Measurable S) ∧
      (letI : MeasurableSpace W.Ω := W.mΩ;
        ∀ t : processTimeInterval T, ∀ᵐ ω ∂W.μ,
          S ω t = (1 / 2 : ℝ) *
              secondChaos (res t.1
                (mem_profileTimeInterval_of_mem_processTimeInterval t.2)) W.W W.μ ω +
            RieszChaos.m (A_t D.Ufam t.1)) := by
  classical
  letI : MeasurableSpace W.Ω := W.mΩ
  haveI : IsProbabilityMeasure W.μ := W.prob
  have hT0 : 0 ≤ T := hbase.hT.le
  obtain ⟨Cm, hCm0, hCm⟩ :=
    traceLog_modulus_of_HS_modulus hα1 hαmax hbase D hmod
  obtain ⟨C₀, hC00, hmod⟩ := hmod
  have hC40 : 0 ≤ secondChaosFourthConst := secondChaosFourthConst_nonneg
  -- the scalar process, defined for all real times via clamping
  let sec : ℝ → W.Ω → ℝ := fun t =>
    secondChaos (res (clamp0T hT0 t)
      (mem_profileTimeInterval_of_mem_processTimeInterval (clamp0T_mem hT0 t)))
      W.W W.μ
  let tp : ℝ → ℝ := fun t => RieszChaos.m (A_t D.Ufam (clamp0T hT0 t))
  let X : ℝ → W.Ω → ℝ := fun t ω => (1 / 2 : ℝ) * sec t ω + tp t
  have hmeas : ∀ t : ℝ, AEMeasurable (X t) W.μ := by
    intro t
    have hmem : clamp0T hT0 t ∈ Set.Icc (0 : ℝ) T := clamp0T_mem hT0 t
    have hsec_mem : MemLp (sec t) 2 W.μ := by
      unfold sec
      exact (isSecondChaosLimit_secondChaos_of_isonormal
        (res (clamp0T hT0 t) (mem_profileTimeInterval_of_mem_processTimeInterval hmem))
        W.isonormal).1
    exact (hsec_mem.aestronglyMeasurable.aemeasurable.const_mul _).add_const _
  -- fourth-moment bound
  have hsec_bound : ∀ s t : ℝ,
      Integrable (fun ω => |sec t ω - sec s ω| ^ 4) W.μ ∧
      ∫ ω, |sec t ω - sec s ω| ^ 4 ∂W.μ ≤
        secondChaosFourthConst * C₀ ^ 4 * |t - s| ^ 2 := by
    intro s t
    have hs : clamp0T hT0 s ∈ Set.Icc (0 : ℝ) T := clamp0T_mem hT0 s
    have ht : clamp0T hT0 t ∈ Set.Icc (0 : ℝ) T := clamp0T_mem hT0 t
    have hsp : clamp0T hT0 s ∈ profileTimeInterval T :=
      mem_profileTimeInterval_of_mem_processTimeInterval hs
    have htp : clamp0T hT0 t ∈ profileTimeInterval T :=
      mem_profileTimeInterval_of_mem_processTimeInterval ht
    let resS := res (clamp0T hT0 s) hsp
    let resT := res (clamp0T hT0 t) htp
    obtain ⟨hAB, hABb⟩ := hmod (clamp0T hT0 t) (clamp0T hT0 s) ht hs
    have hcmp := secondChaos_l4_sub_le (μ := W.μ) (W := W.W) W.isonormal resS resT hAB
    have hfun : (fun ω => |sec t ω - sec s ω| ^ 4) =
        fun ω => |secondChaos resS W.W W.μ ω - secondChaos resT W.W W.μ ω| ^ 4 := by
      funext ω
      dsimp only [sec, resS, resT]
      rw [abs_sub_comm]
    refine ⟨by rw [hfun]; exact hcmp.1, ?_⟩
    rw [hfun]
    refine hcmp.2.trans ?_
    have hc : |clamp0T hT0 s - clamp0T hT0 t| ^ (1 / 2 : ℝ) ≤
        |t - s| ^ (1 / 2 : ℝ) := by
      have h1 : |clamp0T hT0 s - clamp0T hT0 t| ≤ |t - s| := by
        have h0 := clamp0T_lipschitz hT0 s t
        simpa only [abs_sub_comm] using h0
      exact Real.rpow_le_rpow (abs_nonneg _) h1 (by norm_num)
    have hABb' : hsNorm (A_t D.Ufam (clamp0T hT0 s) -
        A_t D.Ufam (clamp0T hT0 t)) hAB ≤ C₀ * |t - s| ^ (1 / 2 : ℝ) :=
      hABb.trans (mul_le_mul_of_nonneg_left hc hC00)
    have hnorm4 : (hsNorm (A_t D.Ufam (clamp0T hT0 s) -
        A_t D.Ufam (clamp0T hT0 t)) hAB ^ 2) ^ 2 ≤ C₀ ^ 4 * |t - s| ^ 2 := by
      have hsq : hsNorm (A_t D.Ufam (clamp0T hT0 s) -
          A_t D.Ufam (clamp0T hT0 t)) hAB ^ 2 ≤
          (C₀ * |t - s| ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (hsNorm_nonneg _ _) hABb' 2
      have hsq2 : (hsNorm (A_t D.Ufam (clamp0T hT0 s) -
          A_t D.Ufam (clamp0T hT0 t)) hAB ^ 2) ^ 2 ≤
          ((C₀ * |t - s| ^ (1 / 2 : ℝ)) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hsq 2
      have heq : ((C₀ * |t - s| ^ (1 / 2 : ℝ)) ^ 2) ^ 2 =
          C₀ ^ 4 * |t - s| ^ 2 := by
        have h2 : (|t - s| ^ (1 / 2 : ℝ)) ^ 2 = |t - s| := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.sq_sqrt (abs_nonneg _)
        calc ((C₀ * |t - s| ^ (1 / 2 : ℝ)) ^ 2) ^ 2
            = C₀ ^ 4 * ((|t - s| ^ (1 / 2 : ℝ)) ^ 2) ^ 2 := by ring
          _ = C₀ ^ 4 * |t - s| ^ 2 := by rw [h2]
      exact hsq2.trans_eq heq
    calc secondChaosFourthConst *
          (hsNorm (A_t D.Ufam (clamp0T hT0 s) -
            A_t D.Ufam (clamp0T hT0 t)) hAB ^ 2) ^ 2
        ≤ secondChaosFourthConst * (C₀ ^ 4 * |t - s| ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm4 hC40
      _ = secondChaosFourthConst * C₀ ^ 4 * |t - s| ^ 2 := by ring
  let C : ℝ := 8 * ((1 / 16 : ℝ) * (secondChaosFourthConst * C₀ ^ 4) + Cm ^ 4)
  have hC0 : 0 ≤ C := by positivity
  have hX_bound : ∀ s t : ℝ,
      Integrable (fun ω => |X t ω - X s ω| ^ 4) W.μ ∧
      ∫ ω, |X t ω - X s ω| ^ 4 ∂W.μ ≤ C * |t - s| ^ 2 := by
    intro s t
    have hs : clamp0T hT0 s ∈ Set.Icc (0 : ℝ) T := clamp0T_mem hT0 s
    have ht : clamp0T hT0 t ∈ Set.Icc (0 : ℝ) T := clamp0T_mem hT0 t
    obtain ⟨hsec_int, hsec_b⟩ := hsec_bound s t
    have hm_b : |tp t - tp s| ≤ Cm * |t - s| ^ (1 / 2 : ℝ) := by
      have h := hCm (clamp0T hT0 s) (clamp0T hT0 t) hs ht
      have hc : |clamp0T hT0 t - clamp0T hT0 s| ^ (1 / 2 : ℝ) ≤
          |t - s| ^ (1 / 2 : ℝ) := by
        have h1 : |clamp0T hT0 t - clamp0T hT0 s| ≤ |t - s| :=
          clamp0T_lipschitz hT0 t s
        exact Real.rpow_le_rpow (abs_nonneg _) h1 (by norm_num)
      exact h.trans (mul_le_mul_of_nonneg_left hc hCm0)
    have hm4 : |tp t - tp s| ^ 4 ≤ Cm ^ 4 * |t - s| ^ 2 := by
      have h1 : |tp t - tp s| ^ 4 ≤ (Cm * |t - s| ^ (1 / 2 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (abs_nonneg _) hm_b 4
      have heq : (Cm * |t - s| ^ (1 / 2 : ℝ)) ^ 4 = Cm ^ 4 * |t - s| ^ 2 := by
        have h4 := rpow_half_pow_four |t - s| (abs_nonneg _)
        calc (Cm * |t - s| ^ (1 / 2 : ℝ)) ^ 4 = Cm ^ 4 * (|t - s| ^ (1 / 2 : ℝ)) ^ 4 := by ring
          _ = Cm ^ 4 * |t - s| ^ 2 := by rw [h4]
      exact h1.trans_eq heq
    have hpoint : ∀ ω, |X t ω - X s ω| ^ 4 ≤
        8 * ((1 / 16 : ℝ) * |sec t ω - sec s ω| ^ 4 + |tp t - tp s| ^ 4) := by
      intro ω
      have heq : X t ω - X s ω =
          (1 / 2 : ℝ) * (sec t ω - sec s ω) + (tp t - tp s) := by
        unfold X; ring
      rw [heq]
      have h := abs_add_pow_four_le ((1 / 2 : ℝ) * (sec t ω - sec s ω)) (tp t - tp s)
      have h1 : |(1 / 2 : ℝ) * (sec t ω - sec s ω)| ^ 4 =
          (1 / 16 : ℝ) * |sec t ω - sec s ω| ^ 4 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
        ring
      rw [h1] at h
      linarith
    have hdom_int : Integrable (fun ω =>
        8 * ((1 / 16 : ℝ) * |sec t ω - sec s ω| ^ 4 + |tp t - tp s| ^ 4)) W.μ := by
      have h1 : Integrable (fun ω => (1 / 16 : ℝ) * |sec t ω - sec s ω| ^ 4) W.μ :=
        hsec_int.const_mul _
      have h2 : Integrable (fun _ : W.Ω => |tp t - tp s| ^ 4) W.μ :=
        integrable_const _
      exact (h1.add h2).const_mul 8
    have hX_aesm : AEStronglyMeasurable (fun ω => |X t ω - X s ω| ^ 4) W.μ := by
      have h1 : AEMeasurable (fun ω => X t ω - X s ω) W.μ := (hmeas t).sub (hmeas s)
      exact (((h1.abs).pow_const 4)).aestronglyMeasurable
    have hint : Integrable (fun ω => |X t ω - X s ω| ^ 4) W.μ :=
      Integrable.mono hdom_int hX_aesm (Eventually.of_forall fun ω => by
        have hnormL : ‖|X t ω - X s ω| ^ 4‖ = |X t ω - X s ω| ^ 4 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 4)]
        have hnormR : ‖8 * ((1 / 16 : ℝ) * |sec t ω - sec s ω| ^ 4 +
            |tp t - tp s| ^ 4)‖ = 8 * ((1 / 16 : ℝ) * |sec t ω - sec s ω| ^ 4 +
            |tp t - tp s| ^ 4) := by
          rw [Real.norm_eq_abs]
          apply abs_of_nonneg
          positivity
        rw [hnormL, hnormR]
        exact hpoint ω)
    refine ⟨hint, ?_⟩
    calc ∫ ω, |X t ω - X s ω| ^ 4 ∂W.μ
        ≤ ∫ ω, 8 * ((1 / 16 : ℝ) * |sec t ω - sec s ω| ^ 4 +
            |tp t - tp s| ^ 4) ∂W.μ :=
          integral_mono hint hdom_int hpoint
      _ = 8 * ((1 / 16 : ℝ) * (∫ ω, |sec t ω - sec s ω| ^ 4 ∂W.μ) +
            ∫ _ : W.Ω, |tp t - tp s| ^ 4 ∂W.μ) := by
          rw [integral_const_mul, integral_add
            (hsec_int.const_mul _) (integrable_const _), integral_const_mul]
      _ ≤ 8 * ((1 / 16 : ℝ) * (secondChaosFourthConst * C₀ ^ 4 * |t - s| ^ 2) +
            Cm ^ 4 * |t - s| ^ 2) := by
          have h1 : ∫ _ : W.Ω, |tp t - tp s| ^ 4 ∂W.μ = |tp t - tp s| ^ 4 := by
            rw [integral_const]
            simp [probReal_univ]
          rw [h1]
          gcongr
      _ = C * |t - s| ^ 2 := by
          unfold C
          ring
  obtain ⟨S, hSmeas, hSae⟩ :=
    exists_continuous_modification_scalar_sq_ae X hmeas hT0 hC0
      (fun s t => by
        have h := (hX_bound s t).1
        simpa only [abs_sub_comm] using h)
      (fun s t => by
        have h := (hX_bound s t).2
        have hfun : (fun ω => |X s ω - X t ω| ^ 4) =
            fun ω => |X t ω - X s ω| ^ 4 := by
          funext ω; rw [abs_sub_comm]
        rw [hfun, abs_sub_comm s t]
        exact h)
  -- rewrite the a.e. identity in the form required by the assembly lemma
  have hSae' : ∀ t : processTimeInterval T, ∀ᵐ ω ∂W.μ,
      S ω t = (1 / 2 : ℝ) *
          secondChaos (res t.1
            (mem_profileTimeInterval_of_mem_processTimeInterval t.2)) W.W W.μ ω +
        RieszChaos.m (A_t D.Ufam t.1) := by
    intro t
    filter_upwards [hSae t.1 t.2] with ω hω
    rw [hω]
    let q := clamp0T hT0 t.1
    have hq : q = t.1 := clamp0T_of_mem hT0 t.2
    have hqmem : q ∈ profileTimeInterval T :=
      mem_profileTimeInterval_of_mem_processTimeInterval (by
        have hqI : q ∈ Set.Icc (0 : ℝ) T := by
          dsimp only [q]; exact clamp0T_mem hT0 t.1
        exact hqI)
    change (1 / 2 : ℝ) * secondChaos (res q hqmem) W.W W.μ ω +
        RieszChaos.m (A_t D.Ufam q) =
      (1 / 2 : ℝ) * secondChaos
        (res t.1 (mem_profileTimeInterval_of_mem_processTimeInterval t.2))
        W.W W.μ ω + RieszChaos.m (A_t D.Ufam t.1)
    revert hqmem
    rw [hq]
    intro hqmem
    rfl
  refine ⟨S, hSmeas, ?_⟩
  intro t
  exact hSae' t

/-- **Conditional closure of the continuous-modification node** (local copy
`I1ContinuousLimitModel`, definitionally identical to the production
`ContinuousLimitModel` in `Main/TheoremProcess.lean`).

Under the hypotheses of `theo:main`, given the single remaining root input
`CovarianceDefectHSModulus D` (the uniform two-endpoint Hilbert–Schmidt modulus
of `A_t`), the scalar process admits a measurable continuous modification
(`exists_continuous_modification_scalar_limit_of_HS_modulus`), and
`exists_continuousLimitModel_of_scalar` produces the continuous limit model. -/
theorem exists_continuousLimitModel_of_HS_modulus
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (res : ∀ t : ℝ, ∀ _ht : t ∈ profileTimeInterval T,
      HasSpectralResolution (A_t D.Ufam t))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (hmod : CovarianceDefectHSModulus D) :
    Nonempty (I1ContinuousLimitModel D W res φ) := by
  classical
  letI : MeasurableSpace W.Ω := W.mΩ
  haveI : IsProbabilityMeasure W.μ := W.prob
  obtain ⟨S, hSmeas, hSae⟩ :=
    exists_continuous_modification_scalar_limit_of_HS_modulus
      hα1 hαmax hbase D W res hmod
  exact exists_continuousLimitModel_of_scalar D W res φ S hSmeas hSae

end ContinuousModel

end RieszChaos.I1

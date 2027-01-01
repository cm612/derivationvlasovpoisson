module

public import VPFPChaos.Tracking.R3.FieldDefect
public import VPFPChaos.Tracking.A4.KernelBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Block R3: continuity of the reference law and the mollified convolution field

For `IsData`, the time-indexed spatial law `ρ_t` is weakly continuous on `[0,T]`.
Since `K * φ_ℓ` is bounded and Lipschitz in the spatial variable, the convolution
field `(t,x) ↦ (K * φ_ℓ * ρ_t)(x)` is jointly continuous on `[0,T] × ℝ³`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R3

open CoulombCutoff MeasureTheory Set Classical
open Filter Topology
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open VPFPChaos.Tracking.A4
open VPFPChaos.Tracking.R1

/-- Weak continuity in time of the reference spatial law, tested against any
bounded continuous vector field. -/
lemma trkR3_rho_weak_continuous {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ)
    {g : Pos → Pos} (hgcont : Continuous g) {M : ℝ} (hg_bound : ∀ y : Pos, ‖g y‖ ≤ M) :
    ContinuousOn (fun t : ℝ => ∫ y : Pos, g y ∂(trkR2Rho fIn W γ t)) (Icc (0 : ℝ) T) := by
  haveI hInit : IsProbabilityMeasure (initialMeasure fIn) :=
    VPFPChaos.Tracking.S1.trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  haveI hW : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  haveI hLaw : IsProbabilityMeasure (oneLaw fIn W) := by
    unfold oneLaw
    infer_instance
  have hae_cont : ∀ᵐ p ∂(oneLaw fIn W),
      ContinuousOn (fun t => γ p t) (Icc (0 : ℝ) T) := by
    filter_upwards [hD.solves] with p hp using hp.continuousOn
  intro t0 ht0
  have hEq_one : ∀ t ∈ Icc (0 : ℝ) T,
      ∫ y : Pos, g y ∂(trkR2Rho fIn W γ t) =
        ∫ p : Phase × C(ℝ≥0, Pos), g (γ p t).1 ∂(oneLaw fIn W) := by
    intro t ht
    rw [trkR2Rho]
    have hγt : AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => (γ p t).1)
        (oneLaw fIn W) := by
      have h := hD.aemeasurable t ht
      exact continuous_fst.measurable.comp_aemeasurable h
    refine integral_map hγt ?_
    exact hgcont.aestronglyMeasurable
  have hEq : ∀ᶠ t in 𝓝[Icc (0 : ℝ) T] t0,
      ∫ y : Pos, g y ∂(trkR2Rho fIn W γ t) =
        ∫ p : Phase × C(ℝ≥0, Pos), g (γ p t).1 ∂(oneLaw fIn W) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hEq_one t ht
  have hlim : Tendsto
      (fun t : ℝ => ∫ p : Phase × C(ℝ≥0, Pos), g (γ p t).1 ∂(oneLaw fIn W))
      (𝓝[Icc (0 : ℝ) T] t0)
      (𝓝 (∫ p : Phase × C(ℝ≥0, Pos), g (γ p t0).1 ∂(oneLaw fIn W))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (μ := oneLaw fIn W) (l := 𝓝[Icc (0 : ℝ) T] t0)
      (F := fun (t : ℝ) (p : Phase × C(ℝ≥0, Pos)) => g (γ p t).1)
      (f := fun p : Phase × C(ℝ≥0, Pos) => g (γ p t0).1)
      (bound := fun _ => M) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hγt : AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => (γ p t).1)
          (oneLaw fIn W) := by
        exact continuous_fst.measurable.comp_aemeasurable (hD.aemeasurable t ht)
      exact (hgcont.measurable.comp_aemeasurable hγt).aestronglyMeasurable
    · filter_upwards with t
      filter_upwards with p
      exact hg_bound (γ p t).1
    · exact integrable_const M
    · filter_upwards [hae_cont] with p hp
      have hγ : ContinuousWithinAt (fun t => γ p t) (Icc (0 : ℝ) T) t0 := hp t0 ht0
      have hpos : ContinuousWithinAt (fun t : ℝ => (γ p t).1) (Icc (0 : ℝ) T) t0 :=
        continuous_fst.continuousWithinAt.comp hγ (Set.mapsTo_univ _ _)
      have hcomp : ContinuousWithinAt (fun t : ℝ => g (γ p t).1) (Icc (0 : ℝ) T) t0 :=
        hgcont.continuousWithinAt.comp hpos (Set.mapsTo_univ _ _)
      exact hcomp
  have hlim' : Tendsto (fun t : ℝ =>
        ∫ y : Pos, g y ∂(trkR2Rho fIn W γ t))
      (𝓝[Icc (0 : ℝ) T] t0)
      (𝓝 (∫ p : Phase × C(ℝ≥0, Pos), g (γ p t0).1 ∂(oneLaw fIn W))) :=
    hlim.congr' (hEq.mono fun t ht => ht.symm)
  rwa [← hEq_one t0 ht0] at hlim'

/-- Lipschitz bound for `trkR1ConvK φ a`, uniform in `a`. -/
lemma trkR3_convK_lipschitz {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {a : ℝ}, 0 < a → ∀ x y : Pos,
      ‖trkR1ConvK φ a x - trkR1ConvK φ a y‖ ≤
        L * a ^ (-(3 : ℝ)) * ‖x - y‖ := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  have hA4 : trkA4_Mollifier φ := by
    rcases hA1 with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨L, hL, hLb⟩ := trkA4_convK_lipschitz hA4
  refine ⟨L, hL, fun {a} ha x y => ?_⟩
  have h := hLb a ha x y
  simpa [trkR1ConvK, trkA4_convK, trkR1Mollify, trkA4_phiA] using h

/-- Joint continuity of `(t,x) ↦ (K * φ_ℓ * ρ_t)(x)` on `[0,T] × ℝ³`. -/
lemma trkR3_convRho_joint_continuous {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ)
    {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {N : ℕ} (hN : 2 ≤ N) :
    ContinuousOn (fun p : ℝ × Pos =>
        trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N))
          (trkR2Rho fIn W γ p.1) p.2)
      (Icc (0 : ℝ) T ×ˢ Set.univ) := by
  haveI hInit : IsProbabilityMeasure (initialMeasure fIn) :=
    VPFPChaos.Tracking.S1.trkS1_isProbabilityMeasure_initialMeasure fIn hD.mass
  haveI hW : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  haveI hLaw : IsProbabilityMeasure (oneLaw fIn W) := by
    unfold oneLaw
    infer_instance
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hℓpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  obtain ⟨L, hLnonneg, hLip⟩ := trkR3_convK_lipschitz (φ := φ) hφ
  obtain ⟨Ck, hCkpos, hKbound⟩ := trkR1_convK_norm_bound (φ := φ) hφ
  have hℓinv2 : (trkR1Ell N)⁻¹ ^ 2 = (trkR1Ell N) ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg hℓpos.le, Real.rpow_two, inv_pow]
  have hK_bound' : ∀ x : Pos, ‖trkR1ConvK φ (trkR1Ell N) x‖ ≤
      Ck * (trkR1Ell N) ^ (-(2 : ℝ)) := by
    intro x
    have := hKbound hℓpos x
    simpa [hℓinv2] using this
  have hKLip_const : 0 ≤ L * (trkR1Ell N) ^ (-(3 : ℝ)) :=
    mul_nonneg hLnonneg (Real.rpow_nonneg hℓpos.le _)
  -- Integrability of the translated convolution against a probability measure.
  have hInt : ∀ (t : ℝ) (x : Pos),
      Integrable (fun y : Pos =>
        trkR1ConvK φ (trkR1Ell N) (x - y)) (trkR2Rho fIn W γ t) := by
    intro t x
    haveI hRho : IsProbabilityMeasure (trkR2Rho fIn W γ t) := by
      unfold trkR2Rho
      infer_instance
    have hcont : Continuous fun y : Pos =>
        trkR1ConvK φ (trkR1Ell N) (x - y) := by
      have hkcont : Continuous (trkR1ConvK φ (trkR1Ell N)) := by
        rw [Metric.continuous_iff]
        intro z ε hε
        refine ⟨ε / (L * (trkR1Ell N) ^ (-(3 : ℝ)) + 1), by positivity, fun w hw => ?_⟩
        have h := hLip hℓpos w z
        have hw' : ‖w - z‖ < ε / (L * (trkR1Ell N) ^ (-(3 : ℝ)) + 1) := by
          simpa [dist_eq_norm] using hw
        have hden : 0 < L * (trkR1Ell N) ^ (-(3 : ℝ)) + 1 := by linarith
        calc dist (trkR1ConvK φ (trkR1Ell N) w) (trkR1ConvK φ (trkR1Ell N) z)
            = ‖trkR1ConvK φ (trkR1Ell N) w - trkR1ConvK φ (trkR1Ell N) z‖ := rfl
          _ ≤ L * (trkR1Ell N) ^ (-(3 : ℝ)) * ‖w - z‖ := h
          _ ≤ (L * (trkR1Ell N) ^ (-(3 : ℝ)) + 1) * ‖w - z‖ := by
              nlinarith [norm_nonneg (w - z)]
          _ < ε := by
              calc (L * (trkR1Ell N) ^ (-(3 : ℝ)) + 1) * ‖w - z‖
                  < (L * (trkR1Ell N) ^ (-(3 : ℝ)) + 1) *
                      (ε / (L * (trkR1Ell N) ^ (-(3 : ℝ)) + 1)) :=
                    mul_lt_mul_of_pos_left hw' hden
                _ = ε := by field_simp [hden.ne']
      exact hkcont.comp (continuous_const.sub continuous_id)
    exact Integrable.mono' (integrable_const (Ck * (trkR1Ell N) ^ (-(2 : ℝ))))
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => hK_bound' (x - y))
  intro p0 hp0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨t0, x0⟩ := p0
  have ht0 : t0 ∈ Icc (0 : ℝ) T := hp0.1
  -- weak continuity at t0 for the fixed kernel y ↦ K(x0 - y)
  let g : Pos → Pos := fun y => trkR1ConvK φ (trkR1Ell N) (x0 - y)
  have hgcont : Continuous g := by
    have hkcont : Continuous (trkR1ConvK φ (trkR1Ell N)) := by
      rw [Metric.continuous_iff]
      intro z ε' hε'
      refine ⟨ε' / (L * (trkR1Ell N) ^ (-(3 : ℝ)) + 1), by positivity, fun w hw => ?_⟩
      have h := hLip hℓpos w z
      have hw' : ‖w - z‖ < ε' / (L * (trkR1Ell N) ^ (-(3 : ℝ)) + 1) := by
        simpa [dist_eq_norm] using hw
      have hden : 0 < L * (trkR1Ell N) ^ (-(3 : ℝ)) + 1 := by linarith
      calc dist (trkR1ConvK φ (trkR1Ell N) w) (trkR1ConvK φ (trkR1Ell N) z)
          = ‖trkR1ConvK φ (trkR1Ell N) w - trkR1ConvK φ (trkR1Ell N) z‖ := rfl
        _ ≤ L * (trkR1Ell N) ^ (-(3 : ℝ)) * ‖w - z‖ := h
        _ ≤ (L * (trkR1Ell N) ^ (-(3 : ℝ)) + 1) * ‖w - z‖ := by
            nlinarith [norm_nonneg (w - z)]
        _ < ε' := by
            calc (L * (trkR1Ell N) ^ (-(3 : ℝ)) + 1) * ‖w - z‖
                < (L * (trkR1Ell N) ^ (-(3 : ℝ)) + 1) *
                    (ε' / (L * (trkR1Ell N) ^ (-(3 : ℝ)) + 1)) :=
                  mul_lt_mul_of_pos_left hw' hden
              _ = ε' := by field_simp [hden.ne']
    exact hkcont.comp (continuous_const.sub continuous_id)
  have hg_bound : ∀ y : Pos, ‖g y‖ ≤ Ck * (trkR1Ell N) ^ (-(2 : ℝ)) :=
    fun y => hK_bound' (x0 - y)
  have hweak := trkR3_rho_weak_continuous (hD := hD) hgcont hg_bound
  have htweak := (Metric.continuousWithinAt_iff.mp
    (hweak t0 ht0)) (ε / 2) (by positivity)
  obtain ⟨δ1, hδ1pos, hδ1⟩ := htweak
  let Kc : ℝ := L * (trkR1Ell N) ^ (-(3 : ℝ)) + 1
  have hKcpos : 0 < Kc := by dsimp [Kc]; linarith
  let δ : ℝ := min δ1 (ε / (2 * Kc))
  have hδpos : 0 < δ := lt_min hδ1pos (by positivity)
  refine ⟨δ, hδpos, fun p hp hdist => ?_⟩
  obtain ⟨t, x⟩ := p
  dsimp only at hdist ⊢
  have ht : t ∈ Icc (0 : ℝ) T := hp.1
  have hdist_prod : dist (t, x) (t0, x0) = max (dist t t0) (dist x x0) := Prod.dist_eq
  have hdt : dist t t0 < δ := lt_of_le_of_lt (le_max_left _ _) (by simpa [hdist_prod] using hdist)
  have hdx : dist x x0 < δ := lt_of_le_of_lt (le_max_right _ _) (by simpa [hdist_prod] using hdist)
  have hdt1 : dist t t0 < δ1 := lt_of_lt_of_le hdt (min_le_left _ _)
  have hdx_eps : dist x x0 < ε / (2 * Kc) :=
    lt_of_lt_of_le hdx (min_le_right _ _)
  have hx_norm : ‖x - x0‖ < ε / (2 * Kc) := by simpa [dist_eq_norm] using hdx_eps
  -- Step 1: time difference at fixed x0.
  have htime : ‖(∫ y : Pos, trkR1ConvK φ (trkR1Ell N) (x0 - y) ∂(trkR2Rho fIn W γ t)) -
      (∫ y : Pos, trkR1ConvK φ (trkR1Ell N) (x0 - y) ∂(trkR2Rho fIn W γ t0))‖ < ε / 2 := by
    have h := hδ1 ht hdt1
    simpa [g, dist_eq_norm] using h
  -- Step 2: spatial difference at fixed t.
  have hspace : ‖trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N))
        (trkR2Rho fIn W γ t) x -
      trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) (trkR2Rho fIn W γ t) x0‖ < ε / 2 := by
    haveI hRho : IsProbabilityMeasure (trkR2Rho fIn W γ t) := by
      unfold trkR2Rho
      infer_instance
    have hsub : trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N))
          (trkR2Rho fIn W γ t) x -
        trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) (trkR2Rho fIn W γ t) x0 =
        ∫ y : Pos, (trkR1ConvK φ (trkR1Ell N) (x - y) -
          trkR1ConvK φ (trkR1Ell N) (x0 - y)) ∂(trkR2Rho fIn W γ t) := by
      unfold trkR1ConvMeasure
      rw [← integral_sub (hInt t x) (hInt t x0)]
    rw [hsub]
    have hnorm := norm_integral_le_integral_norm
      (fun y : Pos => trkR1ConvK φ (trkR1Ell N) (x - y) -
        trkR1ConvK φ (trkR1Ell N) (x0 - y)) (μ := trkR2Rho fIn W γ t)
    have hpoint : ∀ y : Pos, ‖trkR1ConvK φ (trkR1Ell N) (x - y) -
        trkR1ConvK φ (trkR1Ell N) (x0 - y)‖ ≤
        (L * (trkR1Ell N) ^ (-(3 : ℝ))) * ‖x - x0‖ := by
      intro y
      have harg : ‖(x - y) - (x0 - y)‖ = ‖x - x0‖ := by
        rw [show (x - y) - (x0 - y) = x - x0 by abel]
      have h := hLip hℓpos (x - y) (x0 - y)
      simpa [harg] using h
    have hdom_int : Integrable (fun _ : Pos =>
        (L * (trkR1Ell N) ^ (-(3 : ℝ))) * ‖x - x0‖) (trkR2Rho fIn W γ t) :=
      integrable_const _
    have hmono := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun y => norm_nonneg _) hdom_int
      (Filter.Eventually.of_forall hpoint)
    have hconst_val : ∫ _ : Pos, (L * (trkR1Ell N) ^ (-(3 : ℝ))) * ‖x - x0‖
        ∂(trkR2Rho fIn W γ t) = (L * (trkR1Ell N) ^ (-(3 : ℝ))) * ‖x - x0‖ := by
      rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have hle : ‖∫ y : Pos, (trkR1ConvK φ (trkR1Ell N) (x - y) -
          trkR1ConvK φ (trkR1Ell N) (x0 - y)) ∂(trkR2Rho fIn W γ t)‖ ≤
        (L * (trkR1Ell N) ^ (-(3 : ℝ))) * ‖x - x0‖ :=
      le_trans hnorm (le_trans hmono (le_of_eq hconst_val))
    have hlt : (L * (trkR1Ell N) ^ (-(3 : ℝ))) * ‖x - x0‖ < ε / 2 := by
      have hcoef_le : L * (trkR1Ell N) ^ (-(3 : ℝ)) < Kc := by
        dsimp [Kc]; linarith
      calc (L * (trkR1Ell N) ^ (-(3 : ℝ))) * ‖x - x0‖
          ≤ L * (trkR1Ell N) ^ (-(3 : ℝ)) * (ε / (2 * Kc)) := by
            exact mul_le_mul_of_nonneg_left hx_norm.le (mul_nonneg hLnonneg
              (Real.rpow_nonneg hℓpos.le _))
        _ < Kc * (ε / (2 * Kc)) := by
            have hposε : 0 < ε / (2 * Kc) := by positivity
            exact mul_lt_mul_of_pos_right hcoef_le hposε
        _ = ε / 2 := by field_simp [hKcpos.ne']
    exact lt_of_le_of_lt hle hlt
  -- Combine the two differences.
  have hsplit : trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N))
        (trkR2Rho fIn W γ t) x -
      trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) (trkR2Rho fIn W γ t0) x0 =
      (trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) (trkR2Rho fIn W γ t) x -
        trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) (trkR2Rho fIn W γ t) x0) +
      ((∫ y : Pos, trkR1ConvK φ (trkR1Ell N) (x0 - y) ∂(trkR2Rho fIn W γ t)) -
        (∫ y : Pos, trkR1ConvK φ (trkR1Ell N) (x0 - y) ∂(trkR2Rho fIn W γ t0))) := by
    unfold trkR1ConvMeasure
    abel
  calc dist (trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) (trkR2Rho fIn W γ t) x)
        (trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) (trkR2Rho fIn W γ t0) x0)
      = ‖(trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) (trkR2Rho fIn W γ t) x -
          trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) (trkR2Rho fIn W γ t) x0) +
        ((∫ y : Pos, trkR1ConvK φ (trkR1Ell N) (x0 - y) ∂(trkR2Rho fIn W γ t)) -
          (∫ y : Pos, trkR1ConvK φ (trkR1Ell N) (x0 - y) ∂(trkR2Rho fIn W γ t0)))‖ := by
            rw [← hsplit]; rfl
    _ ≤ ‖trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) (trkR2Rho fIn W γ t) x -
          trkR1ConvMeasure (trkR1ConvK φ (trkR1Ell N)) (trkR2Rho fIn W γ t) x0‖ +
        ‖(∫ y : Pos, trkR1ConvK φ (trkR1Ell N) (x0 - y) ∂(trkR2Rho fIn W γ t)) -
          (∫ y : Pos, trkR1ConvK φ (trkR1Ell N) (x0 - y) ∂(trkR2Rho fIn W γ t0))‖ :=
          norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hspace htime
    _ = ε := by ring

end VPFPChaos.Tracking.R3

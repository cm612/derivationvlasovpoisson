module
public import RieszChaos.ProofsB.S11DetForce01

public import RieszChaos.ProofsB.S11Defs
public import RieszChaos.ProofsB.S11Scale
public import RieszChaos.ProofsB.N2Deriv.N2DerivMain

/-!
# S11: the deterministic derivative bound on `𝒯 L_{ij}` (TeX 1676--1680)

This file proves the deterministic estimate used in `S11Pair.lean`: for
offsets `u ∈ (0, h]`, on the support of the predicted force, the transport
derivative `predictionLT` of the pair multiplier is bounded by
`C (u k_3 + k_2)` times the variations of the two tested endpoints.
It is derived from `BaseProfile`, `SmoothCutoff`, `IsSignScaleRow` and the
Riesz exponent hypotheses.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Elementary norm comparisons -/

lemma eventually_scale_small (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∀ᶠ N : ℕ in atTop,
      signA row N + 2 * signRstar row N ≤ 1 ∧ 2 * signRstar row N ≤ 1 / 2 := by
  have ha_pos : 0 < (row.a : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hR_pos : 0 < (row.Rstar : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have ha := eventual_const_mul_lengthScale_le (p := (row.a : ℝ)) (q := 0) (C := 4)
    (by norm_num) ha_pos
  have hR := eventual_const_mul_lengthScale_le (p := (row.Rstar : ℝ)) (q := 0) (C := 4)
    (by norm_num) hR_pos
  filter_upwards [ha, hR, eventually_ge_atTop 1] with N haN hRN hN1
  have hz : lengthScale 0 N = 1 := by
    unfold lengthScale
    norm_num
  have haN' : signA row N ≤ 1 / 4 := by
    have h := haN
    rw [hz] at h
    unfold lengthScale at h
    unfold signA lengthScale
    linarith
  have hRN' : signRstar row N ≤ 1 / 4 := by
    have h := hRN
    rw [hz] at h
    unfold lengthScale at h
    unfold signRstar lengthScale
    linarith
  constructor <;> linarith

lemma eventually_signRstar_le_signW (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∀ᶠ N : ℕ in atTop, signRstar row N ≤ signW row N := by
  have hgap : (row.w : ℝ) + 1 / 100 ≤ (row.Rstar : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have h := eventual_const_mul_lengthScale_le_of_gap (C := 1) (ε := 1 / 100)
    (p := (row.Rstar : ℝ)) (q := (row.w : ℝ)) (by norm_num) (by norm_num) hgap
  filter_upwards [h] with N hN
  simpa [signRstar, signW] using hN

/-! ## The Fréchet derivative of `predictionPhi` -/

lemma fderiv_predictionPhi_apply_eq
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    {N : ℕ} (hN : 1 ≤ N) (hrow : IsSignScaleRow row)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu0 : 0 < u) (hu1 : u ≤ signH row N) (p d : Phase × Phase) :
    fderiv ℝ (predictionPhi α f χ row N s u) p d =
      (⟪velocityScore f (s + u) p.1 - velocityScore f (s + u) p.2,
          fderiv ℝ (predictionForce α χ row N) (position p.1 - position p.2)
            (position d.1 - position d.2)⟫_ℝ +
        ⟪fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.1 d.1 -
            fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.2 d.2,
          predictionForce α χ row N (position p.1 - position p.2)⟫_ℝ) *
        (1 - χ (‖velocity p.1 - velocity p.2‖ / signW row N)) +
      ⟪velocityScore f (s + u) p.1 - velocityScore f (s + u) p.2,
        predictionForce α χ row N (position p.1 - position p.2)⟫_ℝ *
        fderiv ℝ (fun W : Pos => 1 - χ (‖W‖ / signW row N))
          (velocity p.1 - velocity p.2) (velocity d.1 - velocity d.2) := by
  haveI : ContinuousSMul ℝ (Phase × Phase) :=
    Prod.continuousSMul (M := ℝ) (X := Phase) (Y := Phase)
  have hsignH1 : signH row N ≤ 1 := signH_le_one'' row hrow hN
  have htime : s + u ∈ profileTimeInterval T := ⟨by linarith [hs.1], by linarith [hs.2, hsignH1]⟩
  have hC2 : ContDiff ℝ 2 (f (s + u)) := (hbase.schwartz.contDiff (s + u) htime).of_le (by simp)
  have hpos : ∀ w : Phase, 0 < f (s + u) w := hbase.positive (s + u) htime
  have hw : 0 < signW row N := lengthScale_pos (row.w : ℝ) hN
  let ψ : Phase → Pos := fun z : Phase => velocityScore f (s + u) z
  have hψ1 : HasFDerivAt ψ (fderiv ℝ ψ p.1) p.1 := by
    have hraw := RieszChaos.Proofs.rk_velocityScore_hasFDerivAt
      (f := f) (t := s + u) hC2 hpos p.1
    have hfd : fderiv ℝ (fun w : Phase => velocityScore f (s + u) w) p.1 =
        RieszChaos.Proofs.rkScoreDeriv f (s + u) p.1 := hraw.fderiv
    simpa [ψ, hfd] using hraw
  have hψ2 : HasFDerivAt ψ (fderiv ℝ ψ p.2) p.2 := by
    have hraw := RieszChaos.Proofs.rk_velocityScore_hasFDerivAt
      (f := f) (t := s + u) hC2 hpos p.2
    have hfd : fderiv ℝ (fun w : Phase => velocityScore f (s + u) w) p.2 =
        RieszChaos.Proofs.rkScoreDeriv f (s + u) p.2 := hraw.fderiv
    simpa [ψ, hfd] using hraw
  let A : Phase × Phase → Pos := fun q => ψ q.1 - ψ q.2
  let A' : (Phase × Phase) →L[ℝ] Pos :=
    (fderiv ℝ ψ p.1).comp (ContinuousLinearMap.fst ℝ Phase Phase) -
      (fderiv ℝ ψ p.2).comp (ContinuousLinearMap.snd ℝ Phase Phase)
  have hA : HasFDerivAt A A' p := by
    have h1 : HasFDerivAt (fun q : Phase × Phase => ψ q.1)
        ((fderiv ℝ ψ p.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) p :=
      hψ1.comp p (ContinuousLinearMap.fst ℝ Phase Phase).hasFDerivAt
    have h2 : HasFDerivAt (fun q : Phase × Phase => ψ q.2)
        ((fderiv ℝ ψ p.2).comp (ContinuousLinearMap.snd ℝ Phase Phase)) p :=
      hψ2.comp p (ContinuousLinearMap.snd ℝ Phase Phase).hasFDerivAt
    have hsub := h1.sub h2
    have hAeq : (fun q : Phase × Phase => ψ q.1) - (fun q : Phase × Phase => ψ q.2) = A := by
      funext q; rfl
    rwa [hAeq] at hsub
  let Lp : (Phase × Phase) →L[ℝ] Pos :=
    (ContinuousLinearMap.fst ℝ Pos Pos).comp (ContinuousLinearMap.fst ℝ Phase Phase) -
      (ContinuousLinearMap.fst ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ Phase Phase)
  let Y : Pos := position p.1 - position p.2
  have hFdiff : DifferentiableAt ℝ (predictionForce α χ row N) Y :=
    differentiableAt_predictionForce hχ hrow hN Y
  let F : Phase × Phase → Pos := fun q => predictionForce α χ row N (position q.1 - position q.2)
  let F' : (Phase × Phase) →L[ℝ] Pos :=
    (fderiv ℝ (predictionForce α χ row N) Y).comp Lp
  have hF : HasFDerivAt F F' p := by
    have hcomp := hFdiff.hasFDerivAt.comp p Lp.hasFDerivAt
    have hLp : (fun q : Phase × Phase => Lp q) =
        fun q : Phase × Phase => position q.1 - position q.2 := by
      funext q; rfl
    simpa [F, F', hLp, Function.comp_def] using hcomp
  let Lv : (Phase × Phase) →L[ℝ] Pos :=
    (ContinuousLinearMap.snd ℝ Pos Pos).comp (ContinuousLinearMap.fst ℝ Phase Phase) -
      (ContinuousLinearMap.snd ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ Phase Phase)
  let W : Pos := velocity p.1 - velocity p.2
  let gain : Pos → ℝ := fun W' : Pos => 1 - χ (‖W'‖ / signW row N)
  have hgain : DifferentiableAt ℝ gain W :=
    (differentiableAt_const (1 : ℝ)).sub
      (RieszChaos.N2.smoothCutoff_differentiableAt_cut_norm hχ hw W)
  let G : Phase × Phase → ℝ := fun q => gain (velocity q.1 - velocity q.2)
  let G' : (Phase × Phase) →L[ℝ] ℝ := (fderiv ℝ gain W).comp Lv
  have hG : HasFDerivAt G G' p := by
    have hcomp := hgain.hasFDerivAt.comp p Lv.hasFDerivAt
    have hLv : (fun q : Phase × Phase => Lv q) =
        fun q : Phase × Phase => velocity q.1 - velocity q.2 := by
      funext q; rfl
    simpa [G, G', hLv, Function.comp_def] using hcomp
  have hφfun : predictionPhi α f χ row N s u =
      fun q : Phase × Phase => ⟪A q, F q⟫_ℝ * G q := by
    funext q
    rfl
  have hφ : HasFDerivAt (predictionPhi α f χ row N s u)
      ((⟪A p, F p⟫_ℝ) • G' +
        G p • ((fderivInnerCLM ℝ (A p, F p)).comp (A'.prod F'))) p := by
    rw [hφfun]
    exact (hA.inner ℝ hF).mul hG
  rw [hφ.fderiv]
  simp [fderivInnerCLM_apply, A', F', G', Lp, Lv, ψ, Y, W, gain, A, F, G,
    ContinuousLinearMap.prod_apply, smul_eq_mul, velocity, position]
  have hgain_fun : (fun W' : Pos => 1 - χ (‖W'‖ / signW row N)) =
      fun W' : Pos => 1 - χ ((signW row N)⁻¹ * ‖W'‖) := by
    funext W'; rw [div_eq_inv_mul]
  simp only [hgain_fun]
  ring



end RieszChaos.ProofsB.S11

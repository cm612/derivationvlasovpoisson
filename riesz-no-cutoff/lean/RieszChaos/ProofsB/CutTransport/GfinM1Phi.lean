module

public import RieszChaos.ProofsB.M7Score.CutDetBound

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-- The prediction multiplier of `predictionPhi` with the score replaced by an
arbitrary time-dependent symbol `sym`. -/
noncomputable def gfm_predictionPhi (α : ℝ) (sym : ℝ → Phase → Pos) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (s u : ℝ) (p : Phase × Phase) : ℝ :=
  ⟪sym (s + u) p.1 - sym (s + u) p.2,
    predictionForce α χ row N (position p.1 - position p.2)⟫_ℝ *
    (1 - χ (‖velocity p.1 - velocity p.2‖ / signW row N))

/-! ## The Fréchet derivative of `gfm_predictionPhi` -/

lemma gfm_fderiv_predictionPhi_apply_eq
    {α T : ℝ} {sym : ℝ → Phase → Pos} {χ : ℝ → ℝ} {row : ScalesRow}
    (hdiff : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, DifferentiableAt ℝ (fun w : Phase => sym t w) z)
    (hχ : SmoothCutoff χ)
    {N : ℕ} (hN : 1 ≤ N) (hrow : IsSignScaleRow row)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu0 : 0 < u) (hu1 : u ≤ signH row N) (p d : Phase × Phase) :
    fderiv ℝ (gfm_predictionPhi α sym χ row N s u) p d =
      (⟪sym (s + u) p.1 - sym (s + u) p.2,
          fderiv ℝ (predictionForce α χ row N) (position p.1 - position p.2)
            (position d.1 - position d.2)⟫_ℝ +
        ⟪fderiv ℝ (fun z : Phase => sym (s + u) z) p.1 d.1 -
            fderiv ℝ (fun z : Phase => sym (s + u) z) p.2 d.2,
          predictionForce α χ row N (position p.1 - position p.2)⟫_ℝ) *
        (1 - χ (‖velocity p.1 - velocity p.2‖ / signW row N)) +
      ⟪sym (s + u) p.1 - sym (s + u) p.2,
        predictionForce α χ row N (position p.1 - position p.2)⟫_ℝ *
        fderiv ℝ (fun W : Pos => 1 - χ (‖W‖ / signW row N))
          (velocity p.1 - velocity p.2) (velocity d.1 - velocity d.2) := by
  haveI : ContinuousSMul ℝ (Phase × Phase) :=
    Prod.continuousSMul (M := ℝ) (X := Phase) (Y := Phase)
  have hsignH1 : signH row N ≤ 1 := signH_le_one'' row hrow hN
  have htime : s + u ∈ profileTimeInterval T := ⟨by linarith [hs.1], by linarith [hs.2, hsignH1]⟩
  have hw : 0 < signW row N := lengthScale_pos (row.w : ℝ) hN
  let ψ : Phase → Pos := fun z : Phase => sym (s + u) z
  have hψ1 : HasFDerivAt ψ (fderiv ℝ ψ p.1) p.1 := (hdiff (s + u) htime p.1).hasFDerivAt
  have hψ2 : HasFDerivAt ψ (fderiv ℝ ψ p.2) p.2 := (hdiff (s + u) htime p.2).hasFDerivAt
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
  have hφfun : gfm_predictionPhi α sym χ row N s u =
      fun q : Phase × Phase => ⟪A q, F q⟫_ℝ * G q := by
    funext q
    rfl
  have hφ : HasFDerivAt (gfm_predictionPhi α sym χ row N s u)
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

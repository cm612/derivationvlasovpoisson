module

public import RieszChaos.ProofsB.CutAssembly.CutTransportDefs
public import RieszChaos.ProofsB.S11DetForce02
public import RieszChaos.ProofsB.CutM1.ProfileCore
public import RieszChaos.ProofsB.CutM1.SymbolGrowth

/-!
# Fréchet derivative of the general-symbol pair multiplier `cutPhi`

The counterpart of `S11.fderiv_predictionPhi_apply_eq` for an arbitrary
symbol `a (s+u)` depending on the base time and offset.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutM1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

/-- The pair multiplier whose derivative in the phase slots is `cut_LT`. -/
noncomputable def cutPhi (α : ℝ) (a : ℝ → Phase → Pos) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (s u : ℝ) (p : Phase × Phase) : ℝ :=
  ⟪a (s + u) p.1 - a (s + u) p.2,
      predictionForce α χ row N (position p.1 - position p.2)⟫_ℝ *
    (1 - χ (‖velocity p.1 - velocity p.2‖ / signW row N))

lemma cut_LT_eq_fderiv_cutPhi
    {α T : ℝ} {g : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T g) (a : ℝ → Phase → Pos) (χ : ℝ → ℝ)
    (row : ScalesRow) (n : ℕ) (s : ℝ) {N : ℕ} (i j : Fin N) (u : ℝ) (Z : Config N) :
    cut_LT flow a χ row n s i j u Z =
      fderiv ℝ (cutPhi α a χ row N s u)
        (predictedPath α χ row flow.Φ n s N i j i u Z,
          predictedPath α χ row flow.Φ n s N i j j u Z)
        (S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j i n u Z,
          S10Corrected.testedVariationTs α T χ row flow.Φ n s N i j j n u Z) := rfl

/-- General-symbol chain rule for the derivative of `cutPhi` in the two
phase slots. -/
lemma fderiv_cutPhi_apply_eq
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hχ : SmoothCutoff χ)
    {N : ℕ} (hN : 1 ≤ N) (hrow : IsSignScaleRow row)
    {a : ℝ → Phase → Pos} {s u : ℝ}
    (p d : Phase × Phase)
    (hψ1 : DifferentiableAt ℝ (a (s + u)) p.1)
    (hψ2 : DifferentiableAt ℝ (a (s + u)) p.2) :
    fderiv ℝ (cutPhi α a χ row N s u) p d =
      (⟪a (s + u) p.1 - a (s + u) p.2,
          fderiv ℝ (predictionForce α χ row N) (position p.1 - position p.2)
            (position d.1 - position d.2)⟫_ℝ +
        ⟪fderiv ℝ (a (s + u)) p.1 d.1 -
            fderiv ℝ (a (s + u)) p.2 d.2,
          predictionForce α χ row N (position p.1 - position p.2)⟫_ℝ) *
        (1 - χ (‖velocity p.1 - velocity p.2‖ / signW row N)) +
      ⟪a (s + u) p.1 - a (s + u) p.2,
        predictionForce α χ row N (position p.1 - position p.2)⟫_ℝ *
        fderiv ℝ (fun W : Pos => 1 - χ (‖W‖ / signW row N))
          (velocity p.1 - velocity p.2) (velocity d.1 - velocity d.2) := by
  haveI : ContinuousSMul ℝ (Phase × Phase) :=
    Prod.continuousSMul (M := ℝ) (X := Phase) (Y := Phase)
  have hw : 0 < signW row N := lengthScale_pos (row.w : ℝ) hN
  let ψ : Phase → Pos := fun z : Phase => a (s + u) z
  have hψ1' : HasFDerivAt ψ (fderiv ℝ ψ p.1) p.1 :=
    (hψ1.hasFDerivAt)
  have hψ2' : HasFDerivAt ψ (fderiv ℝ ψ p.2) p.2 :=
    (hψ2.hasFDerivAt)
  let A : Phase × Phase → Pos := fun q => ψ q.1 - ψ q.2
  let A' : (Phase × Phase) →L[ℝ] Pos :=
    (fderiv ℝ ψ p.1).comp (ContinuousLinearMap.fst ℝ Phase Phase) -
      (fderiv ℝ ψ p.2).comp (ContinuousLinearMap.snd ℝ Phase Phase)
  have hA : HasFDerivAt A A' p := by
    have h1 : HasFDerivAt (fun q : Phase × Phase => ψ q.1)
        ((fderiv ℝ ψ p.1).comp (ContinuousLinearMap.fst ℝ Phase Phase)) p :=
      hψ1'.comp p (ContinuousLinearMap.fst ℝ Phase Phase).hasFDerivAt
    have h2 : HasFDerivAt (fun q : Phase × Phase => ψ q.2)
        ((fderiv ℝ ψ p.2).comp (ContinuousLinearMap.snd ℝ Phase Phase)) p :=
      hψ2'.comp p (ContinuousLinearMap.snd ℝ Phase Phase).hasFDerivAt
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
  have hφfun : cutPhi α a χ row N s u =
      fun q : Phase × Phase => ⟪A q, F q⟫_ℝ * G q := by
    funext q
    rfl
  have hφ : HasFDerivAt (cutPhi α a χ row N s u)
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

/-- Scalar assembly of the derivative bound from separate bounds on the
symbol, force and cutoff factors. -/
lemma fderiv_cutPhi_scalar_bound
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hχ : SmoothCutoff χ)
    {N : ℕ} (hN : 1 ≤ N) (hrow : IsSignScaleRow row)
    {a : ℝ → Phase → Pos} {s u : ℝ}
    (p d : Phase × Phase)
    (hψ1 : DifferentiableAt ℝ (a (s + u)) p.1)
    (hψ2 : DifferentiableAt ℝ (a (s + u)) p.2)
    {Ab Ad Fb Fd Gd : ℝ}
    (hAb : ‖a (s + u) p.1 - a (s + u) p.2‖ ≤ Ab)
    (hAd : ‖fderiv ℝ (a (s + u)) p.1 d.1 -
      fderiv ℝ (a (s + u)) p.2 d.2‖ ≤ Ad)
    (hFb : ‖predictionForce α χ row N (position p.1 - position p.2)‖ ≤ Fb)
    (hFd : ‖fderiv ℝ (predictionForce α χ row N) (position p.1 - position p.2)
      (position d.1 - position d.2)‖ ≤ Fd)
    (hGp : |1 - χ (‖velocity p.1 - velocity p.2‖ / signW row N)| ≤ 1)
    (hGd : |fderiv ℝ (fun W : Pos => 1 - χ (‖W‖ / signW row N))
      (velocity p.1 - velocity p.2) (velocity d.1 - velocity d.2)| ≤ Gd) :
    |fderiv ℝ (cutPhi α a χ row N s u) p d| ≤
      Ab * Fd + Ad * Fb + Ab * Fb * Gd := by
  rw [fderiv_cutPhi_apply_eq (α := α) hχ hN hrow p d hψ1 hψ2]
  set Aexpr : Pos := a (s + u) p.1 - a (s + u) p.2
  set Bexpr : Pos := fderiv ℝ (a (s + u)) p.1 d.1 -
    fderiv ℝ (a (s + u)) p.2 d.2
  set Fexpr : Pos := predictionForce α χ row N (position p.1 - position p.2)
  set DFd : Pos := fderiv ℝ (predictionForce α χ row N) (position p.1 - position p.2)
    (position d.1 - position d.2)
  set Gp : ℝ := 1 - χ (‖velocity p.1 - velocity p.2‖ / signW row N)
  set DGd : ℝ := fderiv ℝ (fun W : Pos => 1 - χ (‖W‖ / signW row N))
    (velocity p.1 - velocity p.2) (velocity d.1 - velocity d.2)
  have hT1 : |⟪Aexpr, DFd⟫_ℝ| ≤ Ab * Fd := by
    calc |⟪Aexpr, DFd⟫_ℝ| ≤ ‖Aexpr‖ * ‖DFd‖ := abs_real_inner_le_norm _ _
      _ ≤ Ab * Fd := mul_le_mul hAb hFd (norm_nonneg _) (le_trans (norm_nonneg _) hAb)
  have hT2 : |⟪Bexpr, Fexpr⟫_ℝ| ≤ Ad * Fb := by
    calc |⟪Bexpr, Fexpr⟫_ℝ| ≤ ‖Bexpr‖ * ‖Fexpr‖ := abs_real_inner_le_norm _ _
      _ ≤ Ad * Fb := mul_le_mul hAd hFb (norm_nonneg _) (le_trans (norm_nonneg _) hAd)
  have hT3 : |⟪Aexpr, Fexpr⟫_ℝ * DGd| ≤ Ab * Fb * Gd := by
    rw [abs_mul]
    have h1 : |⟪Aexpr, Fexpr⟫_ℝ| ≤ Ab * Fb := by
      calc |⟪Aexpr, Fexpr⟫_ℝ| ≤ ‖Aexpr‖ * ‖Fexpr‖ := abs_real_inner_le_norm _ _
        _ ≤ Ab * Fb := mul_le_mul hAb hFb (norm_nonneg _) (le_trans (norm_nonneg _) hAb)
    have hAb0 : 0 ≤ Ab := le_trans (norm_nonneg _) hAb
    have hFb0 : 0 ≤ Fb := le_trans (norm_nonneg _) hFb
    have hGd0 : 0 ≤ Gd := le_trans (abs_nonneg _) hGd
    have h2 : |⟪Aexpr, Fexpr⟫_ℝ| * |DGd| ≤ (Ab * Fb) * Gd :=
      mul_le_mul h1 hGd (abs_nonneg _) (by positivity)
    exact h2
  have hprod : |(⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fexpr⟫_ℝ) * Gp| ≤ Ab * Fd + Ad * Fb := by
    rw [abs_mul]
    have hsum : |⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fexpr⟫_ℝ| ≤ Ab * Fd + Ad * Fb :=
      (abs_add_le _ _).trans (add_le_add hT1 hT2)
    have hsum0 : 0 ≤ Ab * Fd + Ad * Fb := by
      have hAb0 : 0 ≤ Ab := le_trans (norm_nonneg _) hAb
      have hAd0 : 0 ≤ Ad := le_trans (norm_nonneg _) hAd
      have hFd0 : 0 ≤ Fd := le_trans (norm_nonneg _) hFd
      have hFb0 : 0 ≤ Fb := le_trans (norm_nonneg _) hFb
      positivity
    calc |⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fexpr⟫_ℝ| * |Gp|
        ≤ (Ab * Fd + Ad * Fb) * 1 := mul_le_mul hsum hGp (abs_nonneg _) hsum0
      _ = Ab * Fd + Ad * Fb := mul_one _
  have htri := abs_add_le ((⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fexpr⟫_ℝ) * Gp)
    (⟪Aexpr, Fexpr⟫_ℝ * DGd)
  have h12 : |(⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fexpr⟫_ℝ) * Gp + ⟪Aexpr, Fexpr⟫_ℝ * DGd|
      ≤ |(⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fexpr⟫_ℝ) * Gp| + |⟪Aexpr, Fexpr⟫_ℝ * DGd| := htri
  have h23 : |(⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fexpr⟫_ℝ) * Gp| + |⟪Aexpr, Fexpr⟫_ℝ * DGd|
      ≤ (Ab * Fd + Ad * Fb) + Ab * Fb * Gd := add_le_add hprod hT3
  have hfin := h12.trans h23
  exact hfin.trans_eq (by ring)

end RieszChaos.ProofsB.CutM1

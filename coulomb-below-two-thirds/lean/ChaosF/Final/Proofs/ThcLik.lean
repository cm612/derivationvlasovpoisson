module

public import ChaosF.Gen.Defs
public import ChaosF.Section2.Proofs.LikLikelihoodDerivative
public import ChaosF.Section4.Proofs.TestedProb

/-! # Thermal part, item (4a): the derivative of the likelihood along the flow for thermal data.

Copy of `likelihood_derivative_proof` (Section 2) for `ThermalData`: the chain rule for `log f` along a curve with velocity
derivative `F` (`thc_logf_hasDerivAt`, the proof of `RepulsiveChaos.logf_hasDerivAt` with `DensData` in place of
`RepulsiveData`: no bound on the score is used) and the Vlasov equation.  The flow lemmas `lk_ld_*` of Section 2 do not see `f`
and are reused.  Result: `Λ_u(Z) = likelihood K f u Z` has derivative `likelihoodRate K f t (flow K t Z)` at `t` for `K = coreForce`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos
open ChaosF ChaosF.BarrierProofs

/-- The space-time derivative of a thermal datum (its `C^4` smoothness). -/
lemma thc_dens_fderiv {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {u0 : ℝ} (hu0 : u0 ∈ paddedWindow T pad) (z : Phase) :
    HasFDerivAt (fun p : ℝ × Phase => f p.1 p.2)
      (fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (u0, z)) (u0, z) := by
  have hW : IsOpen (paddedWindow T pad) := isOpen_Ioo
  have hopen : paddedWindow T pad ×ˢ (univ : Set Phase) ∈ nhds (u0, z) :=
    (hW.prod isOpen_univ).mem_nhds ⟨hu0, mem_univ _⟩
  have hca : ContDiffAt ℝ 4 (fun p : ℝ × Phase => f p.1 p.2) (u0, z) :=
    hf.toDensData.smooth4.contDiffAt hopen
  exact (hca.differentiableAt (by norm_num)).hasFDerivAt

/-- Chain rule for `log f` along a curve whose velocity derivative is `F` (thermal data). -/
lemma thc_logf_hasDerivAt {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {u0 : ℝ} (hu0 : u0 ∈ paddedWindow T pad) (p : ℝ → Phase) (F : Pos)
    (hp : HasDerivAt p ((p u0).2, F) u0) :
    HasDerivAt (fun u => Real.log (f u (p u)))
      (-inner ℝ (score f u0 (p u0)) (F - E f u0 (p u0).1)) u0 := by
  have hD := thc_dens_fderiv hf hu0 (p u0)
  have hΦ : HasDerivAt (fun u : ℝ => (u, p u)) ((1:ℝ), ((p u0).2, F)) u0 :=
    (hasDerivAt_id' u0).prodMk hp
  have hcomp := hD.comp_hasDerivAt u0 hΦ
  have hne : f u0 (p u0) ≠ 0 := (hf.positive u0 hu0 (p u0)).ne'
  have hlog := hcomp.log hne
  have hEq := hf.equation u0 hu0 (p u0)
  have hsplit : ((1:ℝ), ((p u0).2, F)) = ((1:ℝ), ((p u0).2, E f u0 (p u0).1)) +
      ((0:ℝ), ((0:Pos), F - E f u0 (p u0).1)) := by
    ext <;> simp
  have hD1 : fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (u0, p u0) ((1:ℝ), ((p u0).2, F)) =
      fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (u0, p u0)
        ((0:ℝ), ((0:Pos), F - E f u0 (p u0).1)) := by
    rw [hsplit, map_add, hEq, zero_add]
  have hL : HasFDerivAt (fun y : Pos => ((u0, ((p u0).1, y)) : ℝ × Phase))
      ((0 : Pos →L[ℝ] ℝ).prod (ContinuousLinearMap.inr ℝ Pos Pos)) (p u0).2 :=
    (hasFDerivAt_const u0 (p u0).2).prodMk (hasFDerivAt_prodMk_right (p u0).1 (p u0).2)
  have hh := hD.comp (p u0).2 hL
  have hG : HasFDerivAt (fun y : Pos => Real.log (f u0 ((p u0).1, y)))
      ((f u0 (p u0))⁻¹ • ((fderiv ℝ (fun q : ℝ × Phase => f q.1 q.2) (u0, p u0)).comp
        ((0 : Pos →L[ℝ] ℝ).prod (ContinuousLinearMap.inr ℝ Pos Pos)))) (p u0).2 :=
    hh.log hne
  have hval : fderiv ℝ (fun y : Pos => Real.log (f u0 ((p u0).1, y))) (p u0).2 (F - E f u0 (p u0).1) =
      (f u0 (p u0))⁻¹ * fderiv ℝ (fun q : ℝ × Phase => f q.1 q.2) (u0, p u0)
        ((0:ℝ), ((0:Pos), F - E f u0 (p u0).1)) := by
    rw [hG.fderiv]
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.inr_apply, smul_eq_mul]
  have hscore : -inner ℝ (score f u0 (p u0)) (F - E f u0 (p u0).1) =
      fderiv ℝ (fun y : Pos => Real.log (f u0 ((p u0).1, y))) (p u0).2 (F - E f u0 (p u0).1) := by
    unfold score gradient
    rw [inner_neg_left, InnerProductSpace.toDual_symm_apply]
    simp
  refine hlog.congr_deriv ?_
  rw [hD1, div_eq_inv_mul]
  exact hval.symm.trans hscore.symm

/-- On the good set, `Λ_u(Z) = log ∏ f_0(Z_i) - ∑_i log f_u(X_i(u))` (thermal data). -/
lemma thc_lk_eq {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {N : ℕ}
    {K : Pos → Pos} (hgrp : ∀ s t (Z : Config N), General.flow K s (General.flow K t Z) = General.flow K (s + t) Z)
    {Z : Config N} (hZ : Z ∈ General.goodInitial K) {u : ℝ} (hu : u ∈ paddedWindow T pad) :
    General.likelihood K f u Z =
      Real.log (∏ i, f 0 (Z i)) - ∑ i, Real.log (f u (General.flow K u Z i)) := by
  classical
  have hprod : Real.log (∏ i, f u (General.flow K u Z i)) =
      ∑ i, Real.log (f u (General.flow K u Z i)) :=
    Real.log_prod (fun i _ => (hf.positive u hu _).ne')
  unfold General.likelihood
  rw [if_pos hZ, lk_ld_density_flow hgrp hZ u, RepulsiveChaos.referenceDensity, hprod]

/-- **Item (4a)**: for thermal data and the core force, `Λ` is differentiable along the flow with derivative
`∑_i A_t(Z_i)·(F_i - E_t(X_i))` (the likelihood rate). -/
theorem thc_likelihood_derivative {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {N : ℕ} (hN : 1 ≤ N) :
    (∀ Z : Config N, General.likelihood (coreForce ζ ε) f 0 Z = 0) ∧
    ∀ Z : Config N, Z ∈ General.goodInitial (coreForce ζ ε) → ∀ t ∈ Icc 0 T,
      HasDerivAt (fun u => General.likelihood (coreForce ζ ε) f u Z)
        (General.likelihoodRate (coreForce ζ ε) f t (General.flow (coreForce ζ ε) t Z)) t := by
  have hK := tested_core_flowKernel ζ hζ hε
  have hgrp := (bf_flow_general (coreForce ζ ε) hK N hN).2.2.2.2.1
  refine ⟨fun Z => lk_ld_zero hgrp Z, fun Z hZ t ht => ?_⟩
  have hpad : t ∈ paddedWindow T pad :=
    ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have hsum : HasDerivAt (fun u => ∑ i, Real.log (f u (General.flow (coreForce ζ ε) u Z i)))
      (∑ i, -inner ℝ (score f t (General.flow (coreForce ζ ε) t Z i))
        (CoulombCutoff.particleForce (coreForce ζ ε) (General.flow (coreForce ζ ε) t Z) i
          - E f t (General.flow (coreForce ζ ε) t Z i).1)) t := by
    have h := HasDerivAt.sum (u := (Finset.univ : Finset (Fin N)))
      (A := fun i u => Real.log (f u (General.flow (coreForce ζ ε) u Z i)))
      (A' := fun i => -inner ℝ (score f t (General.flow (coreForce ζ ε) t Z i))
        (CoulombCutoff.particleForce (coreForce ζ ε) (General.flow (coreForce ζ ε) t Z) i
          - E f t (General.flow (coreForce ζ ε) t Z i).1))
      (fun i _ => thc_logf_hasDerivAt hf hpad (fun u => General.flow (coreForce ζ ε) u Z i)
        (CoulombCutoff.particleForce (coreForce ζ ε) (General.flow (coreForce ζ ε) t Z) i)
        (lk_ld_flow_hasDerivAt hZ t i))
    convert h using 1
    funext u
    simp [Finset.sum_apply]
  have hev : (fun u => General.likelihood (coreForce ζ ε) f u Z) =ᶠ[nhds t]
      (fun u => Real.log (∏ i, f 0 (Z i)) - ∑ i, Real.log (f u (General.flow (coreForce ζ ε) u Z i))) := by
    filter_upwards [(show IsOpen (paddedWindow T pad) from isOpen_Ioo).mem_nhds hpad] with u hu
    exact thc_lk_eq hf hgrp hZ hu
  have hfin := ((hasDerivAt_const t (Real.log (∏ i, f 0 (Z i)))).sub hsum).congr_of_eventuallyEq hev
  convert hfin using 1
  unfold General.likelihoodRate
  simp [Finset.sum_neg_distrib]

end ChaosF.Proofs

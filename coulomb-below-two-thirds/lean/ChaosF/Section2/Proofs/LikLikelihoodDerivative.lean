module

public import ChaosF.Section2.LikelihoodDefs
public import ChaosF.Barrier.Flow.Assembly
public import ChaosF.Barrier.Flow.Density

/-! # Part F, Section 2: derivative of the likelihood along the flow (`Coulomb-739.tex` L418)

Proof of `likelihood_derivative` for a general force `K` of the class `General.FlowKernel`.  On the good set the
numerator of the likelihood is constant along the flow (group law), so `Λ_u(Z) = log ∏ f_0(Z_i) - ∑_i log f_u(X_i(u))`,
and the chain rule with the Vlasov equation gives the derivative `∑_i ⟨A_t, F_i - E_t⟩`.  The chain rule is Part D's
`RepulsiveChaos.logf_hasDerivAt`, which does not see the force.  Helper prefix `lk_ld_`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open ChaosF.BarrierProofs

/-- The `i`-th phase of the chosen entire solution is differentiable, with the Newton velocity and force. -/
lemma lk_ld_flow_hasDerivAt {N : ℕ} {K : Pos → Pos} {Z : Config N} (hZ : Z ∈ General.goodInitial K) (u0 : ℝ)
    (i : Fin N) :
    HasDerivAt (fun u => General.flow K u Z i)
      ((General.flow K u0 Z i).2, CoulombCutoff.particleForce K (General.flow K u0 Z) i) u0 := by
  classical
  have hex : ∃ γ : ℝ → Config N, General.IsEntire K Z γ := hZ
  have hfl : ∀ u, General.flow K u Z = Classical.choose hex u := by
    intro u
    simp only [General.flow, dif_pos hZ]
  have hd := (hasDerivAt_pi.1 ((Classical.choose_spec hex).2.2 u0)) i
  simp only [hfl]
  exact hd

/-- The numerator of the likelihood is the initial product density, along the flow. -/
lemma lk_ld_density_flow {N : ℕ} {K : Pos → Pos} {f : ℝ → Phase → ℝ}
    (hgrp : ∀ s t (Z : Config N), General.flow K s (General.flow K t Z) = General.flow K (s + t) Z)
    {Z : Config N} (hZ : Z ∈ General.goodInitial K) (u : ℝ) :
    General.particleDensity K f u (General.flow K u Z) = ∏ i, f 0 (Z i) := by
  classical
  unfold General.particleDensity
  rw [if_pos (bf_flow_good hZ u), hgrp, neg_add_cancel, bf_flow_zero]

/-- On the good set, `Λ_u(Z) = log ∏ f_0(Z_i) - ∑_i log f_u(X_i(u))` for `u` in the padded window. -/
lemma lk_ld_likelihood_eq {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {N : ℕ}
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

/-- The likelihood vanishes at time zero for every initial configuration. -/
lemma lk_ld_zero {N : ℕ} {K : Pos → Pos} {f : ℝ → Phase → ℝ}
    (hgrp : ∀ s t (Z : Config N), General.flow K s (General.flow K t Z) = General.flow K (s + t) Z)
    (Z : Config N) : General.likelihood K f 0 Z = 0 := by
  classical
  by_cases hZ : Z ∈ General.goodInitial K
  · unfold General.likelihood
    rw [if_pos hZ, lk_ld_density_flow hgrp hZ 0, RepulsiveChaos.referenceDensity, bf_flow_zero, sub_self]
  · unfold General.likelihood
    rw [if_neg hZ]

/-- **F-L2, first equality of L418**: `Λ` is differentiable along the flow with derivative `∑_i A_t(Z_i)·(F_i - E_t(X_i))`. -/
theorem likelihood_derivative_proof {K : Pos → Pos} (hK : General.FlowKernel K) {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) {N : ℕ} (hN : 1 ≤ N) :
    (∀ Z : Config N, General.likelihood K f 0 Z = 0) ∧
    ∀ Z : Config N, Z ∈ General.goodInitial K → ∀ t ∈ Icc 0 T,
      HasDerivAt (fun u => General.likelihood K f u Z) (General.likelihoodRate K f t (General.flow K t Z)) t := by
  have hgrp := (bf_flow_general K hK N hN).2.2.2.2.1
  refine ⟨fun Z => lk_ld_zero hgrp Z, fun Z hZ t ht => ?_⟩
  have hpad : t ∈ paddedWindow T pad :=
    ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have hsum : HasDerivAt (fun u => ∑ i, Real.log (f u (General.flow K u Z i)))
      (∑ i, -inner ℝ (score f t (General.flow K t Z i))
        (CoulombCutoff.particleForce K (General.flow K t Z) i - E f t (General.flow K t Z i).1)) t := by
    have h := HasDerivAt.sum (u := (Finset.univ : Finset (Fin N)))
      (A := fun i u => Real.log (f u (General.flow K u Z i)))
      (A' := fun i => -inner ℝ (score f t (General.flow K t Z i))
        (CoulombCutoff.particleForce K (General.flow K t Z) i - E f t (General.flow K t Z i).1))
      (fun i _ => RepulsiveChaos.logf_hasDerivAt hf.toRepulsive hpad (fun u => General.flow K u Z i)
        (CoulombCutoff.particleForce K (General.flow K t Z) i) (lk_ld_flow_hasDerivAt hZ t i))
    convert h using 1
    funext u
    simp [Finset.sum_apply]
  have hev : (fun u => General.likelihood K f u Z) =ᶠ[nhds t]
      (fun u => Real.log (∏ i, f 0 (Z i)) - ∑ i, Real.log (f u (General.flow K u Z i))) := by
    filter_upwards [(show IsOpen (paddedWindow T pad) from isOpen_Ioo).mem_nhds hpad] with u hu
    exact lk_ld_likelihood_eq hf hgrp hZ hu
  have hfin := ((hasDerivAt_const t (Real.log (∏ i, f 0 (Z i)))).sub hsum).congr_of_eventuallyEq hev
  convert hfin using 1
  unfold General.likelihoodRate
  simp [Finset.sum_neg_distrib]

end ChaosF.Proofs

module

public import ChaosF.Section7.Proofs.SignedIncrRestoreProbeMix

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal NNReal

/-- Conditional product integration after shifted, interpolated relative
positions. The shift may depend on the entire conditional array. -/
theorem signed_restore_probe_product {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (ξ : Fin N → Pos)
    (p : Fin n → Prop) [DecidablePred p]
    (u : {e // ¬p e} → Pos) (v : Fin n → Pos)
    (Q₁ Q₂ : {e // p e} → Finset (Fin n)) (t : {e // p e} → ℝ)
    (w : {e // p e} → ℝ) (hw : ∀ e, w e ∈ Icc 0 1)
    (q : ({e // p e} × Fin 3 → ℝ) → ({e // p e} × Fin 3 → ℝ))
    (hq : Measurable q)
    (hqd : ∀ X, (∀ e, ‖probeUnflat X e‖ ≤ 1) →
        ∀ Y, (∀ e, ‖probeUnflat Y e‖ ≤ 1) → ‖q X-q Y‖ ≤ ‖X-Y‖/4)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hsmall : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
    (ht : ∀ e, t e ∈ Icc s F.θ) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (g : {e // p e} → Pos → ℝ≥0∞) (hg : ∀ e, Measurable (g e))
    (hp : ∀ e, IsProbabilityMeasure (volume.withDensity (g e)))
    (B : ℝ≥0∞) (hB : ∀ e x, g e x ≤ B)
    (hu : ∀ e x, 1 < ‖x‖ → g e x = 0)
    (G : {e // p e} → Pos → ℝ≥0∞) (hG : ∀ e, Measurable (G e)) :
    let f₁ := restoreProbeMap (F := F) s Zh M ξ p u v Q₁ t
    let f₂ := restoreProbeMap (F := F) s Zh M ξ p u v Q₂ t
    let H := fun z k => -(scRf N)*((1-w k.1)*f₁ z k+w k.1*f₂ z k+q z k)
    (∫⁻ x : {e // p e} → Pos, ∏ e, G e (probeUnflat (H (probeFlat x)) e)
      ∂(Measure.pi fun e => volume.withDensity (g e))) ≤
      ∏ e, B * (ENNReal.ofReal (4/scRf N))^3 * ∫⁻ y, G e y := by
  let f₁ := restoreProbeMap (F := F) s Zh M ξ p u v Q₁ t
  let f₂ := restoreProbeMap (F := F) s Zh M ξ p u v Q₂ t
  let H₀ := fun (z : {e // p e} × Fin 3 → ℝ) (k : {e // p e} × Fin 3) =>
    (1-w k.1)*f₁ z k+w k.1*f₂ z k+q z k
  let C : ℝ≥0 := ⟨4/scRf N,by positivity⟩
  have hC : (C:ℝ≥0∞) = ENNReal.ofReal (4/scRf N) := (ENNReal.ofReal_coe_nnreal (p := C)).symm
  dsimp only
  rw [←hC]
  have hm₁ := restore_probe_measurable s Zh M ξ p u v Q₁ t P Bs T pad Cf cf h ht
  have hm₂ := restore_probe_measurable s Zh M ξ p u v Q₂ t P Bs T pad Cf cf h ht
  have hm : Measurable (fun (z : {e // p e} × Fin 3 → ℝ) => (-(scRf N)) • H₀ z) := by
    apply measurable_pi_iff.mpr
    intro k
    exact measurable_const.mul
      (((measurable_const.mul ((measurable_pi_apply k).comp hm₁)).add
        (measurable_const.mul ((measurable_pi_apply k).comp hm₂))).add
        ((measurable_pi_apply k).comp hq))
  refine restore_conditional_density_product g hg hp B hB hu _ hm C ?_ G hG
  intro X hx Y hy
  have h₁ := signed_restore_probe_near_identity s Zh M hM ξ p u v Q₁ t P Bs T pad Cf cf
    h hexp hsmall ht hR hτ X Y hx hy
  have h₂ := signed_restore_probe_near_identity s Zh M hM ξ p u v Q₂ t P Bs T pad Cf cf
    h hexp hsmall ht hR hτ X Y hx hy
  refine (signed_restore_anti_mix f₁ f₂ q (fun k => w k.1) (fun k => hw k.1) X Y
     h₁ h₂ (hqd X hx Y hy)).trans_eq ?_
  change 4*dist (H₀ X) (H₀ Y) = (4/scRf N)*dist (-(scRf N) • H₀ X) (-(scRf N) • H₀ Y)
  rw [dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul,norm_neg,Real.norm_of_nonneg hR.le]
  field_simp [hR.ne']

end ChaosF.S7

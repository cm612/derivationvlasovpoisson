module
public import ChaosF.Section6.Proofs.RestoreProbeMap
public import ChaosF.Section6.Proofs.RestoreDensityProduct

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal NNReal

/-- Integrate spatial tests at potentially different times after
freezing an arbitrary class for each receiver. -/
theorem restore_fixed_time {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (ξ : Fin N → Pos)
    (p : Fin n → Prop) [DecidablePred p] (Q : {e // p e} → Finset (Fin n)) (t : {e // p e} → ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hsmall : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
    (ht : ∀ e, t e ∈ Icc s F.θ) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (g : Fin n → Pos → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
    (hp : ∀ i, IsProbabilityMeasure (volume.withDensity (g i)))
    (ν : Fin n → Measure Pos) [∀ i, IsProbabilityMeasure (ν i)] (B : ℝ≥0∞)
    (hB : ∀ i x, g i x ≤ B) (hu : ∀ i x, 1 < ‖x‖ → g i x = 0)
    (G : {e // p e} → Pos → ℝ≥0∞) (hG : ∀ e, Measurable (G e)) :
    let L : ℝ≥0 := ⟨2/scRf N,by positivity⟩
    (∫⁻ ω, ∏ e : {e // p e}, G e ((F.dz s
      (shift Zh (freeze M (Q e) e (glue M ξ ω))) (M e).1 (M e).2 (t e)).1)
      ∂(Measure.pi fun i => (volume.withDensity (g i)).prod (ν i))) ≤
      ∏ e : {e // p e}, B*(L:ℝ≥0∞)^3 * ∫⁻ y, G e y := by
  classical
  let L : ℝ≥0 := ⟨2/scRf N,by positivity⟩
  let Z (e : {e // p e}) (ω : Fin n → Pos × Pos) := shift Zh (freeze M (Q e) e (glue M ξ ω))
  let D (e : {e // p e}) (ω : Fin n → Pos × Pos) := (F.dz s (Z e ω) (M e).1 (M e).2 (t e)).1
  let H (ω : Fin n → Pos × Pos) := ∏ e : {e // p e}, G e (D e ω)
  have hDm (e : {e // p e}) : Measurable (D e) := by
    have hZm : Measurable (Z e) := measurable_frozen_shift M Zh ξ (Q e) e
    have hh := (probe_dz_meas s P Bs T pad Cf cf h (M e).1 (M e).2).comp
      (hZm.prodMk (measurable_const (a := t e)))
    have he : D e = fun ω =>
        (xvPred (F:=F) s (M e).1 (M e).2 (Z e ω,t e) -
         xvPred (F:=F) s (M e).2 (M e).1 (Z e ω,t e)).1 := by
      funext ω
      unfold D Pred.dz
      rw [xv_pred_eq s _ _ (Z e ω,t e) P Bs T pad Cf cf h (ht e),
        xv_pred_eq s _ _ (Z e ω,t e) P Bs T pad Cf cf h (ht e)]
    rw [he]
    exact hh
  have hHm : Measurable H := Finset.measurable_prod _ fun e _ => (hG e).comp (hDm e)
  let C := ∏ e : {e // p e}, B*(L:ℝ≥0∞)^3 * ∫⁻ y, G e y
  change (∫⁻ ω, H ω ∂(Measure.pi fun i => (volume.withDensity (g i)).prod (ν i))) ≤ C
  letI : ∀ i, IsProbabilityMeasure (volume.withDensity (g i)) := hp
  apply probe_condition p _ ν H hHm C
  intro u v
  let f := restoreProbeMap (F:=F) s Zh M ξ p u v Q t
  let A (X : {e // p e} × Fin 3 → ℝ) := -(scRf N) • f X
  have hf : Measurable f := restore_probe_measurable s Zh M ξ p u v Q t P Bs T pad Cf cf h ht
  have hA : Measurable A := by
    change Measurable (fun X => -(scRf N) • f X)
    exact (measurable_const_smul _).comp hf
  have hanti (X) (hX : ∀ i, ‖probeUnflat X i‖ ≤ 1) (Y) (hY : ∀ i, ‖probeUnflat Y i‖ ≤ 1) :
      dist X Y ≤ (L:ℝ)*dist (A X) (A Y) :=
    restore_probe_physical_anti s Zh M hM ξ p u v Q t P Bs T pad Cf cf h hexp hsmall ht hR hτ X Y hX hY
  have hD (x : {e // p e} → Pos) (e : {e // p e}) :
      D e (probeAssemble p x u v) = probeUnflat (A (probeFlat x)) e := by
    apply WithLp.ofLp_injective
    funext k
    change (D e (probeAssemble p x u v)).ofLp k =
      -(scRf N)* (-(scRf N)⁻¹ * (D e (probeAssemble p (probeUnflat (probeFlat x)) u v)).ofLp k)
    rw [probe_unflat_flat]
    field_simp [hR.ne']
  simp_rw [H,hD]
  exact restore_conditional_density_product (ι := {e : Fin n // p e})
    (fun e => g e.1) (fun e => hg e.1) (fun e => hp e.1)
    B (fun e => hB e.1) (fun e => hu e.1) A hA L hanti G hG

end ChaosF.S6

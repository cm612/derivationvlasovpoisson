module

public import ChaosF.Section7.Proofs.SignedIncrRestoreActualLaw
public import ChaosF.Section7.Proofs.SignedIncrRestoreProductEnvelope

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal NNReal

set_option maxHeartbeats 650000 in
/-- Combine the actual simultaneous spatial probe with product
integration of the time and segment parameters. -/
theorem signed_restore_spatial_time_for_law (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (P : Prof) (Bs : ℕ → ℝ) (T pad cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
      {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
      (hτ : 0 < scTau N) (hτs : scTau N ≤ min 1 (pad/2))
      (hR : 0 < scRf N) (hRτ : scRf N ≤ scTau N)
      (hsmall : 2*K*scTau N*T0 L ≤ scRf N)
      (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (hgeom : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
      (Zh : Config N) (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (ξ : Fin N → Pos)
      (p : Fin n → Prop) [DecidablePred p]
      (hrow : ∀ e : {e // p e}, let i := (M e).1; let j := (M e).2
        (4320*max 0 (Bs 1)) *
          (∑ k ∈ (Finset.univ.erase i).erase j,
            (F.Bw L.I.a Zh (Icc L.I.b L.T') i k+F.Bw L.I.a Zh (Icc L.I.b L.T') j k)) ≤ 1/4)
      (g : Fin n → Pos → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
      (hp : ∀ i, IsProbabilityMeasure (volume.withDensity (g i)))
      (μ ν : Fin n → Measure Pos) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
      (hμ : ∀ e : {e // p e}, μ e.1 = volume.withDensity (g e.1)) (B : ℝ≥0∞)
      (hB : ∀ i x, g i x ≤ B) (hu : ∀ i x, 1 < ‖x‖ → g i x = 0)
      {κ : Type} [Fintype κ]
      (Q₁ Q₂ Q₃ : {e // p e} → κ → Finset (Fin n))
      (w a : {e // p e} → κ → ℝ → ℝ) (hwm : ∀ e k, Measurable (w e k)) (ham : ∀ e k, Measurable (a e k))
      (hw : ∀ e k u, u ∈ Icc 0 1 → w e k u ∈ Icc 0 1)
      (ha : ∀ e k u, u ∈ Icc 0 1 → |a e k u| ≤ 1)
      (J : {e // p e} → Set ℝ) (hJ : ∀ e, MeasurableSet (J e))
      (hJt : ∀ e, J e ⊆ Icc L.I.b L.T')
      (G : {e // p e} → κ → Pos → ℝ≥0∞) (hG : ∀ e k, Measurable (G e k))
      (f : {e // p e} → (Fin n → Pos × Pos) → ℝ≥0∞),
      let Z (Q : {e // p e} → κ → Finset (Fin n)) (e : {e // p e}) (k : κ) (ω : Fin n → Pos × Pos) :=
        shift Zh (freeze M (Q e k) e (glue M ξ ω))
      let Y (Q : {e // p e} → κ → Finset (Fin n)) (e : {e // p e}) (k : κ) (ω : Fin n → Pos × Pos) (t : ℝ) :=
        (F.dz L.I.a (Z Q e k ω) (M e).1 (M e).2 t).1
      let D (e : {e // p e}) (k : κ) (ω : Fin n → Pos × Pos) (t u : ℝ) :=
        (1-w e k u) • Y Q₁ e k ω t + w e k u • Y Q₂ e k ω t +
          a e k u • Qhat F L χ Zh (Z Q₃ e k ω) (M e).1 (M e).2 t
      (∀ ω e, f e ω ≤ ∫⁻ t in J e, ∫⁻ u in Icc (0:ℝ) 1, ∑ k, G e k (D e k ω t u)) →
      (∫⁻ ω, ∏ e : {e // p e}, f e ω
        ∂(Measure.pi fun i => (μ i).prod (ν i))) ≤
        ∏ e : {e // p e}, (∑ k, B*(ENNReal.ofReal (4/scRf N))^3 * ∫⁻ y,G e k y) * volume (J e) := by
  obtain ⟨K,hK,hproduct⟩ := signed_restore_actual_product_for_law Cf hCf
  refine ⟨K,hK,?_⟩
  intro F N n L χ P Bs T pad cf h Λ hL hOut hτ hτs hR hRτ hsmall hexp hgeom Zh M hM ξ p _
    hrow g hg hp μ ν _ _ hμ B hB hu κ _ Q₁ Q₂ Q₃ w a hwm ham hw ha J hJ hJt G hG f
  dsimp only
  intro hf
  let Ω := Fin n → Pos × Pos
  let s := L.I.a
  let Z (Q : {e // p e} → κ → Finset (Fin n)) (e : {e // p e}) (k : κ) (ω : Ω) :=
    shift Zh (freeze M (Q e k) e (glue M ξ ω))
  let Y (Q : {e // p e} → κ → Finset (Fin n)) (e : {e // p e}) (k : κ) (ω : Ω) (t : ℝ) :=
    (F.dz s (Z Q e k ω) (M e).1 (M e).2 t).1
  let D (e : {e // p e}) (k : κ) (ω : Ω) (t u : ℝ) :=
    (1-w e k u) • Y Q₁ e k ω t + w e k u • Y Q₂ e k ω t +
      a e k u • Qhat F L χ Zh (Z Q₃ e k ω) (M e).1 (M e).2 t
  let U := Icc (0:ℝ) 1
  let μprod : Measure Ω := Measure.pi fun i => (μ i).prod (ν i)
  let ρ : Measure (ℝ × ℝ) := volume.prod volume
  let S := fun e => J e ×ˢ U
  let C := fun e k => B*(ENNReal.ofReal (4/scRf N))^3 * ∫⁻ y,G e k y
  have hS (e : {e // p e}) : MeasurableSet (S e) := (hJ e).prod measurableSet_Icc
  have hZ Q e k : Measurable (Z Q e k) := measurable_frozen_shift M Zh ξ (Q e k) e
  let Y₀ (Q : {e // p e} → κ → Finset (Fin n)) (e : {e // p e}) (k : κ) (v : Ω × ℝ × ℝ) :=
    (xvPred (F:=F) s (M e).1 (M e).2 (Z Q e k v.1,v.2.1) -
     xvPred (F:=F) s (M e).2 (M e).1 (Z Q e k v.1,v.2.1)).1
  have hYm Q e k : Measurable (Y₀ Q e k) :=
    (probe_dz_meas s P Bs T pad Cf cf h (M e).1 (M e).2).comp
      (((hZ Q e k).comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
  have hYe Q e k (ω : Ω) (t u : ℝ) (ht : t ∈ J e) :
      Y₀ Q e k (ω,t,u) = Y Q e k ω t := by
    have ht' := hJt e ht
    have htm : t∈Icc s F.θ := ⟨hL.order.trans ht'.1,ht'.2.trans hL.stop⟩
    unfold Y₀ Y Pred.dz
    rw [xv_pred_eq s _ _ (Z Q e k ω,t) P Bs T pad Cf cf h htm,
      xv_pred_eq s _ _ (Z Q e k ω,t) P Bs T pad Cf cf h htm]
  classical
  choose V hVm hVe using fun e : {e // p e} =>
    signed_incr_qhat_measurable L χ Zh P Bs T pad Cf cf h hL (M e).1 (M e).2
  let D₀ (e : {e // p e}) (k : κ) (v : Ω × ℝ × ℝ) :=
    (1-w e k v.2.2) • Y₀ Q₁ e k v+w e k v.2.2 • Y₀ Q₂ e k v+
      a e k v.2.2 • V e (Z Q₃ e k v.1,v.2.1)
  have hD₀ e k : Measurable (D₀ e k) := by
    have ha' := (ham e k).comp (measurable_snd.comp measurable_snd :
      Measurable (fun v : Ω × ℝ × ℝ => v.2.2))
    have hw' := (hwm e k).comp (measurable_snd.comp measurable_snd :
      Measurable (fun v : Ω × ℝ × ℝ => v.2.2))
    exact (((measurable_const.sub hw').smul (hYm Q₁ e k)).add (hw'.smul (hYm Q₂ e k))).add
      (ha'.smul ((hVm e).comp (((hZ Q₃ e k).comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))))
  have hDe (e : {e // p e}) k (ω : Ω) (t u : ℝ) (ht : t∈J e) :
      D₀ e k (ω,t,u) = D e k ω t u := by
    unfold D₀ D
    rw [hYe Q₁ e k ω t u ht,hYe Q₂ e k ω t u ht,hVe e _ _ (hJt e ht)]
  letI : ∀ i, IsProbabilityMeasure (volume.withDensity (g i)) := hp
  have hf' (ω : Ω) (e : {e // p e}) :
      f e ω ≤ ∑ k, ∫⁻ v in S e,G e k (D₀ e k (ω,v)) ∂ρ := by
    refine (hf ω e).trans ?_
    let H (k : κ) (v : ℝ × ℝ) := G e k (D₀ e k (ω,v))
    have hHm (k : κ) : Measurable (H k) :=
      ((hG e k).comp (hD₀ e k)).comp (measurable_const.prodMk measurable_id)
    change _ ≤ ∑ k, ∫⁻ v in S e,H k v ∂ρ
    rw [←lintegral_finsetSum _ (fun k _ => hHm k)]
    change _ ≤ ∫⁻ v, (∑ k,H k v) ∂((volume.prod volume).restrict (J e ×ˢ U))
    rw [←Measure.prod_restrict]
    rw [lintegral_prod (fun v : ℝ × ℝ => ∑ k,H k v)
      (Finset.measurable_sum _ (fun k _ => hHm k)).aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (hJ e)] with t ht
    exact lintegral_mono fun u => by
      apply le_of_eq
      exact Finset.sum_congr rfl fun k _ => by unfold H; rw [hDe e k ω t u ht]
  have hc' (b : {e // p e} → κ) (v : {e // p e} → ℝ × ℝ) (hv : ∀ e, v e ∈ S e) :
      (∫⁻ ω, ∏ e, G e (b e) (D₀ e (b e) (ω,v e)) ∂μprod) ≤ ∏ e, C e (b e) := by
    have he (ω : Ω) (e : {e // p e}) :
        D₀ e (b e) (ω,v e)=D e (b e) ω (v e).1 (v e).2 :=
      hDe e (b e) ω _ _ (hv e).1
    simp_rw [he]
    exact hproduct L χ P Bs T pad cf h hL hOut hτ hτs hR hRτ hsmall hexp hgeom
      Zh M hM ξ p (fun e => Q₁ e (b e)) (fun e => Q₂ e (b e)) (fun e => Q₃ e (b e))
      (fun e => (v e).1) (fun e => hJt e (hv e).1)
      (fun e => w e (b e) (v e).2) (fun e => a e (b e) (v e).2)
      (fun e => hw e (b e) (v e).2 (hv e).2) (fun e => ha e (b e) (v e).2 (hv e).2)
      hrow g hg hp μ ν hμ B hB hu (fun e => G e (b e)) (fun e => hG e (b e))
  have hmass (e : {e // p e}) : ρ (S e) = volume (J e) := by
    change (volume.prod volume) (J e ×ˢ U) = volume (J e)
    rw [Measure.prod_prod]
    simp [U,Real.volume_Icc]
  exact (signed_restore_product_envelope ρ μprod S hS f (fun e k v => G e k (D₀ e k v))
    (fun e k => (hG e k).comp (hD₀ e k)) C hf' hc').trans_eq
    (Finset.prod_congr rfl fun e _ => by rw [hmass])

end ChaosF.S7

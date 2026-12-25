module

public import ChaosF.Section7.Proofs.SignedIncrRestoreCondition
public import ChaosF.Section7.Proofs.HatTestsGuardedShift

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7
open scoped ENNReal NNReal

set_option maxHeartbeats 700000 in
/-- The mixed translated and unshifted fixed-time probes use the same
offset law. Only the translated rows require the coarse row guard. -/
theorem hat_tests_guarded_product_for_law (Cf : ℝ) (hCf : 0 ≤ Cf) :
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
      (Q₁ Q₂ Q₃ : {e // p e} → Finset (Fin n)) (t : {e // p e} → ℝ)
      (ht : ∀ e, t e ∈ Icc L.I.b L.T')
      (w a : {e // p e} → ℝ) (hw : ∀ e, w e ∈ Icc 0 1) (ha : ∀ e, |a e| ≤ 1)
      (hrow : ∀ e : {e // p e}, a e ≠ 0 → let i := (M e).1; let j := (M e).2
        (4320*max 0 (Bs 1)) *
          (∑ k ∈ (Finset.univ.erase i).erase j,
            (F.Bw L.I.a Zh (Icc L.I.b L.T') i k+F.Bw L.I.a Zh (Icc L.I.b L.T') j k)) ≤ 1/4)
      (g : Fin n → Pos → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
      (hp : ∀ i, IsProbabilityMeasure (volume.withDensity (g i)))
      (μ ν : Fin n → Measure Pos) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
      (hμ : ∀ e : {e // p e}, μ e.1 = volume.withDensity (g e.1)) (B : ℝ≥0∞)
      (hB : ∀ i x, g i x ≤ B) (hu : ∀ i x, 1 < ‖x‖ → g i x = 0)
      (G : {e // p e} → Pos → ℝ≥0∞) (hG : ∀ e, Measurable (G e)),
      let Z (Q : {e // p e} → Finset (Fin n)) (e : {e // p e}) (ω : Fin n → Pos × Pos) :=
        shift Zh (freeze M (Q e) e (glue M ξ ω))
      let Y (Q : {e // p e} → Finset (Fin n)) (e : {e // p e}) (ω : Fin n → Pos × Pos) :=
        (F.dz L.I.a (Z Q e ω) (M e).1 (M e).2 (t e)).1
      let D (e : {e // p e}) (ω : Fin n → Pos × Pos) :=
        (1-w e) • Y Q₁ e ω + w e • Y Q₂ e ω +
          a e • Qhat F L χ Zh (Z Q₃ e ω) (M e).1 (M e).2 (t e)
      (∫⁻ ω, ∏ e : {e // p e}, G e (D e ω)
        ∂(Measure.pi fun i => (μ i).prod (ν i))) ≤
        ∏ e : {e // p e}, B*(ENNReal.ofReal (4/scRf N))^3 * ∫⁻ y,G e y := by
  obtain ⟨K,hK,hshift⟩ := hat_tests_guarded_probe_shift Cf hCf
  refine ⟨K,hK,?_⟩
  intro F N n L χ P Bs T pad cf h Λ hL hOut hτ hτs hR hRτ hsmall hexp hgeom
    Zh M hM ξ p _ Q₁ Q₂ Q₃ t ht w a hw ha hrow g hg hp μ ν _ _ hμ B hB hu G hG
  let Z (Q : {e // p e} → Finset (Fin n)) (e : {e // p e}) (ω : Fin n → Pos × Pos) :=
    shift Zh (freeze M (Q e) e (glue M ξ ω))
  let Y (Q : {e // p e} → Finset (Fin n)) (e : {e // p e}) (ω : Fin n → Pos × Pos) :=
    (F.dz L.I.a (Z Q e ω) (M e).1 (M e).2 (t e)).1
  let V (e : {e // p e}) (ω : Fin n → Pos × Pos) :=
    Qhat F L χ Zh (Z Q₃ e ω) (M e).1 (M e).2 (t e)
  let D (e : {e // p e}) (ω : Fin n → Pos × Pos) := (1-w e) • Y Q₁ e ω + w e • Y Q₂ e ω + a e • V e ω
  have ht' (e : {e // p e}) : t e ∈ Icc L.I.a F.θ := ⟨hL.order.trans (ht e).1,(ht e).2.trans hL.stop⟩
  have hZ (Q : {e // p e} → Finset (Fin n)) (e : {e // p e}) : Measurable (Z Q e) :=
    measurable_frozen_shift M Zh ξ (Q e) e
  have hY (Q : {e // p e} → Finset (Fin n)) (e : {e // p e}) : Measurable (Y Q e) := by
    have he : Y Q e = fun ω =>
        (xvPred (F:=F) L.I.a (M e).1 (M e).2 (Z Q e ω,t e) -
         xvPred (F:=F) L.I.a (M e).2 (M e).1 (Z Q e ω,t e)).1 := by
      funext ω
      unfold Y Pred.dz
      rw [xv_pred_eq L.I.a _ _ (Z Q e ω,t e) P Bs T pad Cf cf h (ht' e),
        xv_pred_eq L.I.a _ _ (Z Q e ω,t e) P Bs T pad Cf cf h (ht' e)]
    rw [he]
    exact (probe_dz_meas L.I.a P Bs T pad Cf cf h (M e).1 (M e).2).comp
      ((hZ Q e).prodMk measurable_const)
  have hV (e : {e // p e}) : Measurable (V e) := by
    obtain ⟨U,hU,hUe⟩ := signed_incr_qhat_measurable L χ Zh P Bs T pad Cf cf h hL (M e).1 (M e).2
    have he : V e = fun ω => U (Z Q₃ e ω,t e) := by
      funext ω
      exact (hUe _ _ (ht e)).symm
    rw [he]
    exact hU.comp ((hZ Q₃ e).prodMk measurable_const)
  have hD (e : {e // p e}) : Measurable (D e) := by
    exact (((hY Q₁ e).const_smul (1-w e)).add ((hY Q₂ e).const_smul (w e))).add ((hV e).const_smul (a e))
  let I : ℝ≥0∞ := ∏ e : {e // p e}, B*(ENNReal.ofReal (4/scRf N))^3 * ∫⁻ y,G e y
  have hMprod : Measurable (fun ω : Fin n → Pos × Pos => ∏ e : {e // p e}, G e (D e ω)) :=
    Finset.measurable_prod _ (fun e _ => (hG e).comp (hD e))
  apply probe_condition p μ ν _ hMprod I
  intro u v
  simp_rw [hμ]
  dsimp only [I]
  let f₁ := restoreProbeMap (F:=F) L.I.a Zh M ξ p u v Q₁ t
  let f₂ := restoreProbeMap (F:=F) L.I.a Zh M ξ p u v Q₂ t
  let q (X : {e // p e} × Fin 3 → ℝ) (k : {e // p e} × Fin 3) :=
    -(scRf N)⁻¹ * a k.1 * (V k.1 (probeAssemble p (probeUnflat X) u v)).ofLp k.2
  let A (X : {e // p e} × Fin 3 → ℝ) (k : {e // p e} × Fin 3) :=
    -(scRf N)*((1-w k.1)*f₁ X k+w k.1*f₂ X k+q X k)
  obtain ⟨hq,hqd⟩ := hshift L χ P Bs T pad cf h hL hOut hτ hτs hR hRτ hsmall hexp
    Zh M ξ p u v Q₃ t ht a ha hrow
  have he (x : {e // p e} → Pos) (e : {e // p e}) :
      D e (probeAssemble p x u v) = probeUnflat (A (probeFlat x)) e := by
    apply WithLp.ofLp_injective
    funext k
    simp only [D,A,f₁,f₂,q,restoreProbeMap,probeUnflat,WithLp.ofLp_toLp,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    rw [probe_unflat_flat]
    change (1-w e)*(Y Q₁ e (probeAssemble p x u v)).ofLp k+
      w e*(Y Q₂ e (probeAssemble p x u v)).ofLp k + a e*(V e (probeAssemble p x u v)).ofLp k = _
    field_simp [hR.ne']
    ring
  simp_rw [he]
  exact signed_restore_probe_product L.I.a Zh M hM ξ p u v Q₁ Q₂ t w hw q hq hqd P Bs T pad Cf cf
    h hexp hgeom ht' hR hτ (fun e => g e.1) (fun e => hg e.1) (fun e => hp e.1)
    B (fun e => hB e.1) (fun e => hu e.1) G hG

end ChaosF.Proofs

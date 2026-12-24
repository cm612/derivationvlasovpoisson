module
public import ChaosF.Section6.Proofs.ProbeEvent
public import ChaosF.Section6.Proofs.ProbeDensity

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def probeVisit {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (ξ : Fin N → Pos) (e : Fin n) (r : ℝ) (ω : Fin n → Pos × Pos) : Set ℝ :=
  {t ∈ Icc s F.θ | ‖(F.dz s (shift Zh (glue M ξ ω)) (M e).1 (M e).2 t).1‖ ≤ r}

theorem probe_visit_joint_meas {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (ξ : Fin N → Pos) (e : Fin n) (r : ℝ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) :
    MeasurableSet {a : (Fin n → Pos × Pos) × ℝ | a.2 ∈ probeVisit (F := F) s Zh M ξ e r a.1} := by
  let G := fun a : (Fin n → Pos × Pos) × ℝ => (shift Zh (glue M ξ a.1),a.2)
  have hG : Measurable G := ((probe_glue_shift_meas Zh M ξ).comp measurable_fst).prodMk measurable_snd
  have hm := ((probe_dz_meas s P Bs T pad Cf cf h (M e).1 (M e).2).comp hG).norm
  have he : {a : (Fin n → Pos × Pos) × ℝ | a.2 ∈ probeVisit (F := F) s Zh M ξ e r a.1} =
      Prod.snd ⁻¹' Icc s F.θ ∩ {a | ‖(xvPred (F := F) s (M e).1 (M e).2 (G a) -
          xvPred (F := F) s (M e).2 (M e).1 (G a)).1‖ ≤ r} := by
    ext a
    constructor
    · rintro ⟨ht,hd⟩
      refine ⟨ht,?_⟩
      change ‖(xvPred (F := F) s (M e).1 (M e).2 (G a)-xvPred (F := F) s (M e).2 (M e).1 (G a)).1‖ ≤ r
      rw [xv_pred_eq s _ _ (G a) P Bs T pad Cf cf h ht,xv_pred_eq s _ _ (G a) P Bs T pad Cf cf h ht]
      exact hd
    · rintro ⟨ht,hd⟩
      refine ⟨ht,?_⟩
      change ‖(xvPred (F := F) s (M e).1 (M e).2 (G a)-xvPred (F := F) s (M e).2 (M e).1 (G a)).1‖ ≤ r at hd
      rw [xv_pred_eq s _ _ (G a) P Bs T pad Cf cf h ht,xv_pred_eq s _ _ (G a) P Bs T pad Cf cf h ht] at hd
      exact hd
  rw [he]
  exact (measurable_snd measurableSet_Icc).inter (measurableSet_le hm measurable_const)

theorem probe_event_prob {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (ξ : Fin N → Pos) (p : Fin n → Prop) [DecidablePred p]
    (t r : {e // p e} → ℝ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hsmall : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
    (ht : ∀ e, t e ∈ Icc s F.θ) (hr : ∀ e, 0 ≤ r e) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (g : Fin n → Pos → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
    (hp : ∀ i, IsProbabilityMeasure (volume.withDensity (g i)))
    (ν : Fin n → Measure Pos) [∀ i, IsProbabilityMeasure (ν i)] (K : ℝ≥0∞)
    (hK : ∀ i x, g i x ≤ K) (hunit : ∀ i x, 1 < ‖x‖ → g i x = 0) :
    (Measure.pi fun i => (volume.withDensity (g i)).prod (ν i))
      {ω | ∀ e : {e // p e}, t e ∈ probeVisit (F := F) s Zh M ξ e (r e) ω} ≤
      ∏ e : {e // p e}, K * ENNReal.ofReal (4*r e/scRf N)^3 := by
  classical
  let E : Set (Fin n → Pos × Pos) := {ω | ∀ e : {e // p e}, t e ∈ probeVisit (F := F) s Zh M ξ e (r e) ω}
  have hE : MeasurableSet E := by
    unfold E
    rw [show {ω : Fin n → Pos × Pos | ∀ e : {e // p e}, t e ∈ probeVisit (F := F) s Zh M ξ e (r e) ω} =
      ⋂ e : {e // p e}, {ω | t e ∈ probeVisit (F := F) s Zh M ξ e (r e) ω} by ext ω; simp]
    exact MeasurableSet.iInter fun e => (measurable_id.prodMk measurable_const) (probe_visit_joint_meas s Zh M ξ e (r e) P Bs T pad Cf cf h)
  let B := ∏ e : {e // p e}, K * ENNReal.ofReal (4*r e/scRf N)^3
  haveI : ∀ i, IsProbabilityMeasure (volume.withDensity (g i)) := hp
  have hc := probe_condition p (fun i => volume.withDensity (g i)) ν (E.indicator fun _ => 1)
    (measurable_const.indicator hE) B
  rw [←lintegral_indicator_one hE]
  apply hc
  intro u v
  let E' := (fun x => probeAssemble p x u v) ⁻¹' E
  have hE' : MeasurableSet E' := probe_assemble_meas p u v hE
  have he : (fun x : {e // p e} → Pos => E.indicator (fun _ => (1:ℝ≥0∞)) (probeAssemble p x u v)) =
      E'.indicator (fun _ => 1) := by
    funext x
    by_cases hx : probeAssemble p x u v ∈ E <;> simp [E',hx]
  rw [he]
  change (∫⁻ x : {e // p e} → Pos, E'.indicator (1 : ({e // p e} → Pos) → ℝ≥0∞) x ∂(Measure.pi fun e : {e // p e} => volume.withDensity (g e))) ≤ B
  rw [lintegral_indicator_one hE']
  have hsub : E' ∩ {x | ∀ e, ‖x e‖ ≤ 1} ⊆ {x | (∀ e, ‖x e‖ ≤ 1) ∧ ∀ e : {e // p e},
      ‖(F.dz s (shift Zh (glue M ξ (probeAssemble p x u v))) (M e).1 (M e).2 (t e)).1‖ ≤ r e} := by
    intro x hx
    refine ⟨hx.2,?_⟩
    intro e
    exact (hx.1 e).2
  calc
    _ ≤ K^(Fintype.card {e // p e}) * volume (E' ∩ {x | ∀ e, ‖x e‖ ≤ 1}) :=
      probe_density_event (ι := {e // p e}) (fun e => g e) (fun e => hg e) (fun e => hp e) K (fun e => hK e) (fun e => hunit e) E' hE'
    _ ≤ K^(Fintype.card {e // p e}) * ∏ e : {e // p e}, ENNReal.ofReal (4*r e/scRf N)^3 :=
      by
        gcongr
        exact (measure_mono hsub).trans (probe_event_volume s Zh M hM ξ p u v t r P Bs T pad Cf cf h hexp hsmall ht hr hR hτ)
    _ = B := by
      unfold B
      rw [Finset.prod_mul_distrib]
      simp
end ChaosF.Proofs

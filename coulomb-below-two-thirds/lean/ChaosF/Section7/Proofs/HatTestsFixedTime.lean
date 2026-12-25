module

public import ChaosF.Section7.Proofs.HatTestsGuardedLaw

/-! # Fixed-time cubes for mixed translated and unshifted visits -/

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7
open scoped ENNReal

set_option maxHeartbeats 500000 in
/-- Choose the translation branch before varying any offset. Empty
freezes give the full array; the coarse row bound is needed only on
rows with coefficient one. -/
theorem hat_tests_fixed_time (Cf : ℝ) (hCf : 0 ≤ Cf) :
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
      (t r : {e // p e} → ℝ) (ht : ∀ e, t e ∈ Icc L.I.b L.T')
      (b : {e // p e} → Bool)
      (hrow : ∀ e : {e // p e}, b e = true → let i := (M e).1; let j := (M e).2
        (4320*max 0 (Bs 1)) *
          (∑ k ∈ (Finset.univ.erase i).erase j,
            (F.Bw L.I.a Zh (Icc L.I.b L.T') i k+F.Bw L.I.a Zh (Icc L.I.b L.T') j k)) ≤ 1/4)
      (g : Fin n → Pos → ℝ≥0∞) (hg : ∀ i, Measurable (g i))
      (hp : ∀ i, IsProbabilityMeasure (volume.withDensity (g i)))
      (ν : Fin n → Measure Pos) [∀ i, IsProbabilityMeasure (ν i)]
      (B : ℝ≥0∞) (hB : ∀ i x, g i x ≤ B) (hu : ∀ i x, 1 < ‖x‖ → g i x = 0),
      let Z := fun ω => shift Zh (glue M ξ ω)
      let D := fun e : {e // p e} => fun ω =>
        ypos F L false (Z ω) (M e).1 (M e).2 (t e) +
          if b e then Qhat F L χ Zh (Z ω) (M e).1 (M e).2 (t e) else 0
      (Measure.pi fun i => (volume.withDensity (g i)).prod (ν i))
        {ω | ∀ e, D e ω ∈ closedBall 0 (r e)} ≤
      ∏ e : {e // p e}, B*(ENNReal.ofReal (4/scRf N))^3 * volume (closedBall (0:Pos) (r e)) := by
  classical
  obtain ⟨K,hK,hlaw⟩ := hat_tests_guarded_product_for_law Cf hCf
  refine ⟨K,hK,?_⟩
  intro F N n L χ P Bs T pad cf h Λ hL hOut hτ hτs hR hRτ hsmall hexp hgeom
    Zh M hM ξ p _ t r ht b hrow g hg hp ν _ B hB hu
  let Z := fun ω => shift Zh (glue M ξ ω)
  let D := fun e : {e // p e} => fun ω =>
    ypos F L false (Z ω) (M e).1 (M e).2 (t e) +
      if b e then Qhat F L χ Zh (Z ω) (M e).1 (M e).2 (t e) else 0
  let G := fun e : {e // p e} => (closedBall (0:Pos) (r e)).indicator (1 : Pos → ℝ≥0∞)
  have hG (e : {e // p e}) : Measurable (G e) := measurable_const.indicator isClosed_closedBall.measurableSet
  let a : {e // p e} → ℝ := fun e => if b e then 1 else 0
  have ha (e : {e // p e}) : |a e| ≤ 1 := by cases hb : b e <;> simp [a,hb]
  have ha' (e : {e // p e}) (he : a e ≠ 0) : b e = true := by
    cases hb : b e
    · exact False.elim (he (by simp [a,hb]))
    · rfl
  letI : ∀ i, IsProbabilityMeasure (volume.withDensity (g i)) := hp
  have H := hlaw L χ P Bs T pad cf h hL hOut hτ hτs hR hRτ hsmall hexp hgeom
    Zh M hM ξ p (fun _ => ∅) (fun _ => ∅) (fun _ => ∅) t ht
    (fun _ => 0) a (fun _ => ⟨le_rfl,zero_le_one⟩) ha
    (fun e he => hrow e (ha' e he)) g hg hp (fun i => volume.withDensity (g i)) ν (fun _ => rfl) B hB hu G hG
  have hFreeze (ω : Fin n → Pos × Pos) (e : {e // p e}) :
      freeze M ∅ e (glue M ξ ω) = glue M ξ ω := by
    funext k
    simp [freeze]
  have hD (e : {e // p e}) (ω : Fin n → Pos × Pos) :
      D e ω = (F.dz L.I.a (Z ω) (M e).1 (M e).2 (t e)).1 +
        a e • Qhat F L χ Zh (Z ω) (M e).1 (M e).2 (t e) := by
    cases hb : b e <;> simp [D,a,hb,ypos,Step.from']
  dsimp only at H
  dsimp only [Z] at hD
  simp_rw [hFreeze, sub_zero, one_smul, zero_smul, add_zero, ← hD] at H
  let E := {ω | ∀ e, D e ω ∈ closedBall 0 (r e)}
  have he (ω : Fin n → Pos × Pos) : ∏ e, G e (D e ω) = E.indicator 1 ω := by
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]
      apply Finset.prod_eq_one
      intro e _
      exact indicator_of_mem (hω e) _
    · rw [indicator_of_notMem hω]
      have hnot : ∃ e, D e ω ∉ closedBall 0 (r e) := not_forall.mp hω
      obtain ⟨e,he⟩ := hnot
      exact Finset.prod_eq_zero (Finset.mem_univ e) (indicator_of_notMem he _)
  simp_rw [he] at H
  have hvol (e : {e // p e}) : (∫⁻ y, G e y) = volume (closedBall (0:Pos) (r e)) :=
    lintegral_indicator_one isClosed_closedBall.measurableSet
  simp_rw [hvol] at H
  have hZm : Measurable Z := probe_glue_shift_meas Zh M ξ
  have hDm (e : {e // p e}) : Measurable (D e) := by
    have ht' : t e ∈ Icc L.I.a F.θ :=
      ⟨hL.order.trans (ht e).1, (ht e).2.trans hL.stop⟩
    have hbase : Measurable (fun ω => (F.dz L.I.a (Z ω) (M e).1 (M e).2 (t e)).1) := by
      let U := fun ω => (Z ω, t e)
      have hU : Measurable U := hZm.prodMk measurable_const
      have hf := (probe_dz_meas L.I.a P Bs T pad Cf cf h (M e).1 (M e).2).comp hU
      have he : (fun ω => (F.dz L.I.a (Z ω) (M e).1 (M e).2 (t e)).1) =
          fun ω => (xvPred (F:=F) L.I.a (M e).1 (M e).2 (U ω) -
            xvPred (F:=F) L.I.a (M e).2 (M e).1 (U ω)).1 := by
        funext ω
        unfold U Pred.dz
        rw [xv_pred_eq L.I.a _ _ (Z ω,t e) P Bs T pad Cf cf h ht',
          xv_pred_eq L.I.a _ _ (Z ω,t e) P Bs T pad Cf cf h ht']
      rw [he]
      exact hf
    obtain ⟨Q, hQ, hQe⟩ := signed_incr_qhat_measurable L χ Zh P Bs T pad Cf cf h hL (M e).1 (M e).2
    have hshift : Measurable (fun ω => Qhat F L χ Zh (Z ω) (M e).1 (M e).2 (t e)) := by
      have he : (fun ω => Qhat F L χ Zh (Z ω) (M e).1 (M e).2 (t e)) =
          fun ω => Q (Z ω, t e) := funext fun ω => (hQe _ _ (ht e)).symm
      rw [he]
      exact hQ.comp (hZm.prodMk measurable_const)
    have hEq : D e = (fun ω => (F.dz L.I.a (Z ω) (M e).1 (M e).2 (t e)).1 +
        a e • Qhat F L χ Zh (Z ω) (M e).1 (M e).2 (t e)) := funext (hD e)
    rw [hEq]
    exact hbase.add (hshift.const_smul (a e))
  have hE : MeasurableSet E := by
    have hEq : E = ⋂ e : {e // p e}, D e ⁻¹' closedBall 0 (r e) := by
      ext ω
      simp [E]
    rw [hEq]
    exact MeasurableSet.iInter fun e => hDm e isClosed_closedBall.measurableSet
  rwa [lintegral_indicator_one hE] at H

end ChaosF.Proofs

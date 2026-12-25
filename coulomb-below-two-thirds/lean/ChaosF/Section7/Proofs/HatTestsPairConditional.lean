module

public import ChaosF.Section7.Proofs.HatTestsPairOffsets
public import ChaosF.Section7.Proofs.HatTestsPairMean
public import ChaosF.Section7.Proofs.HatTestsPairMeas

/-! # Weighted translated fine-pair bound with a free hatted phase mark -/

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory S6 S7
open scoped ENNReal

set_option maxHeartbeats 750000 in
theorem hat_tests_pair_conditional (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ K : ℝ, 0 < K ∧ ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
      (P : Prof) (Bs : ℕ → ℝ) (T pad cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
      {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
      (hτ : 0 < scTau N) (hτs : scTau N ≤ min 1 (pad/2))
      (hR : 0 < scRf N) (hRτ : scRf N ≤ scTau N)
      (hsmall : 2*K*scTau N*T0 L ≤ scRf N)
      (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (hgeom : 4*scTau N+2*((8748*max 0 (Bs 1)+364)/gz 1 N+6*Cf*scTau N^2) ≤ 1/4)
      (Z₀ : Config N) (i j : Fin N) (hij : i ≠ j) (ξ : Fin N → Pos)
      (r : ℝ) (hr : 0 < r) (hrR : 2*r ≤ scRf N/2)
      (hd : 2*Cf*scTau N ≤ scBf N/8)
      (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hRbf : 16*scRf N ≤ scBf N)
      (hτpad : scTau N ≤ pad/2) (hτsmall : Cf*scTau N^2 ≤ 1/4)
      (U : ℝ) (hU : scBf N/4 ≤ U) (hsize : 20*scRf N ≤ scTau N*(5*U))
      (μ : Measure Phase) [SFinite μ] (A : ℝ) (hA : 0 ≤ A)
      (hμ : μ ≤ ENNReal.ofReal A • RepulsiveChaos.markLaw F.E.f L.I.a)
      (mask : Set Phase),
      let Zh := fun w => Function.update Z₀ i w
      let Q := fun w => ∃ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) ∧ F.mult L.I.a (shift (Zh w) η) i j ≠ 0
      (∀ w ∈ mask, Q w →
        (4320*max 0 (Bs 1)) *
          (∑ k ∈ (Finset.univ.erase i).erase j,
            (F.Bw L.I.a (Zh w) (Icc L.I.b L.T') i k+F.Bw L.I.a (Zh w) (Icc L.I.b L.T') j k)) ≤ 1/4) →
      (∀ w ∈ mask, scBf N/4 ≤ spd F L false (Zh w) i j → Q w → ∀ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) → ∀ t ∈ Icc L.I.b L.T',
          ‖Qhat F L χ (Zh w) (shift (Zh w) η) i j t‖ ≤ scRf N/2 ∧
          ‖deriv (Qhat F L χ (Zh w) (shift (Zh w) η) i j) t‖ ≤ spd F L false (Zh w) i j) →
      ∀ (g : Phase → Pos → ℝ≥0∞) (hg : ∀ w, Measurable (g w))
      (hp : ∀ w, IsProbabilityMeasure (volume.withDensity (g w)))
      (ν : Phase → Measure Pos) (hν : ∀ w, IsProbabilityMeasure (ν w))
      (B : ℝ) (hB : 0 ≤ B) (hgB : ∀ w x, g w x ≤ ENNReal.ofReal B)
      (hu : ∀ w x, 1 < ‖x‖ → g w x = 0) (price : ℝ) (hprice : 0 ≤ price),
      let M : Fin 1 → Fin N × Fin N := fun _ => (i,j)
      let Z := fun w ω => shift (Zh w) (glue M ξ ω)
      let E := fun w => {ω | w ∈ mask ∧ spd F L false (Z w ω) i j ≤ 2*U ∧
        Fine F L false (Z w ω) (fun i j t => ypos F L false (Z w ω) i j t +
          if F.mult L.I.a (Z w ω) i j = 0 then 0 else Qhat F L χ (Zh w) (Z w ω) i j t)
          1 r (Icc L.I.b L.T') i j}
      let C := 1024*B*(volume (ball (0:Pos) 1)).toReal*1001
      let D := 216*A*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*20^2*5^4
      ∫⁻ w, ENNReal.ofReal price *
          (Measure.pi fun _ : Fin 1 => (volume.withDensity (g w)).prod (ν w)) (E w) ∂μ ≤
        ENNReal.ofReal (D*C*(scTau N*r^2*U^4)*price) := by
  classical
  obtain ⟨K,hK,hpair⟩ := hat_tests_pair_offsets Cf hCf
  refine ⟨K,hK,?_⟩
  intro F N L χ P Bs T pad cf h Λ hL hOut hτ hτs hR hRτ hsmall hexp hgeom
    Z₀ i j hij ξ r hr hrR hd hs hRbf hτpad hτsmall U hU hsize μ _ A hA hμ mask Zh Q
    hrow hQ g hg hp ν hν B hB hgB hu price hprice M Z E C D
  let s := L.I.a
  let w₀ := Z₀ j
  let G := {w : Phase | ‖(F.E.φ F.α s w₀ - F.E.φ F.α s w).2‖ ≤ 4*U} ∩
    {w : Phase | ∃ t ∈ Icc F.α F.θ, ‖(F.E.φ t s w₀ - F.E.φ t s w).1‖ ≤ 20*scRf N}
  have hG : MeasurableSet G := by
    have hwin : Icc F.α F.θ ⊆ paddedWindow F.E.T pad := by
      intro t ht
      exact ⟨by linarith [ht.1,h.ok.start,h.env.data.pad_pos],
        by linarith [ht.2,h.ok.stop,h.env.data.pad_pos]⟩
    have hc (t : ℝ) (ht : t ∈ Icc F.α F.θ) : Continuous (fun w : Phase => F.E.φ t s w) :=
      (coarse_reference_transport h.env.data h.env.flow (hwin h.mem) (hwin ht)).1
    have hv : Continuous (fun w : Phase => ‖(F.E.φ F.α s w₀ - F.E.φ F.α s w).2‖) :=
      ((continuous_const (y := F.E.φ F.α s w₀)).sub (hc _ ⟨le_rfl,h.ok.order⟩)).snd.norm
    refine (measurableSet_le hv.measurable (measurable_const (a := 4*U))).inter ?_
    have hct (w : Phase) : ContinuousOn (fun t => F.E.φ t s w) (Icc F.α F.θ) :=
      fun t ht => (h.env.flow.deriv s (hwin h.mem) t (hwin ht) w).continuousAt.continuousWithinAt
    exact hat_tests_time_meas (fun w t => ‖(F.E.φ t s w₀ - F.E.φ t s w).1‖)
      F.α F.θ (20*scRf N) (fun w => ((hct w₀).sub (hct w)).fst.norm)
      (fun t ht => (((continuous_const (y := F.E.φ t s w₀)).sub (hc t ht)).fst.norm).measurable)
  have hU' : 0 < U := by
    have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N from lt_of_lt_of_le (by decide) h.two)
    exact (div_pos (Real.rpow_pos_of_pos hn _) (by norm_num)).trans_le hU
  have hD : 0 ≤ D := by
    unfold D
    positivity [coarseMassK_nonneg Cf cf hCf,hCf]
  have hC : 0 ≤ C := by unfold C; positivity
  let P₀ := fun w => (Measure.pi fun _ : Fin 1 => (volume.withDensity (g w)).prod (ν w))
  let m := fun w => P₀ w (E w)
  have hEfast (w : Phase) (ω : Fin 1 → Pos × Pos) (hω : ω ∈ E w) :
      scBf N/4 ≤ spd F L false (Zh w) i j :=
    (arr_probe_motion L.I.a (Zh w) P Bs T pad Cf cf h hexp hs hRbf
      (glue M ξ ω) (probe_glue_unit M ξ ω) i j hω.2.2.2.1).1
  have hE (w : Phase) (ω : Fin 1 → Pos × Pos) (hω : ω ∈ E w) : w ∈ G := by
    have hfast := hEfast w ω hω
    obtain ⟨hmask,hu',_,_,t,ht,hy⟩ := hω
    have hΔ : ‖(F.rel s (Z w ω) i j F.α).2 - (F.rel s (Zh w) i j F.α).2‖ ≤ 4*scRf N :=
      (norm_snd_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp (Zh w)
        (glue M ξ ω) (probe_glue_unit M ξ ω) i j F.α ⟨le_rfl,h.mem.1.trans h.mem.2⟩)
    have hu'' : ‖(F.rel s (Zh w) i j F.α).2‖ ≤ 4*U := by
      have H := norm_sub_le (F.rel s (Z w ω) i j F.α).2
        ((F.rel s (Z w ω) i j F.α).2 - (F.rel s (Zh w) i j F.α).2)
      rw [sub_sub_cancel] at H
      change ‖(F.rel s (Z w ω) i j F.α).2‖ ≤ _ at hu'
      linarith
    let V := if F.mult s (Z w ω) i j = 0 then 0 else Qhat F L χ (Zh w) (Z w ω) i j t
    have hV : ‖V‖ ≤ scRf N/2 := by
      unfold V
      split_ifs with hv
      · exact (show ‖(0:Pos)‖ ≤ _ by rw [norm_zero]; positivity)
      · exact (hQ w hmask hfast ⟨glue M ξ ω,probe_glue_unit M ξ ω,hv⟩ _ (probe_glue_unit M ξ ω) t ht).1
    have ht' : t ∈ Icc s F.θ := ⟨hL.order.trans ht.1,ht.2.trans hL.stop⟩
    have hy' : ‖(F.dz s (Z w ω) i j t).1 + V‖ ≤ 2*r := by
      rw [one_mul] at hy
      exact hy.trans (by linarith)
    have hcoarse := (hat_tests_time_support s (Zh w) P Bs T pad Cf cf h hexp
      (glue M ξ ω) (probe_glue_unit M ξ ω) i j t ht' V hV r hrR hy').2
    have hflip (t : ℝ) : F.rel s (Zh w) i j t = -(F.E.φ t s w₀ - F.E.φ t s w) := by
      unfold Zh w₀ Pred.rel Pred.path
      rw [Function.update_self,Function.update_of_ne hij.symm,neg_sub]
    rw [hflip F.α, Prod.snd_neg, norm_neg] at hu'' <;> try assumption
    rw [hflip t, Prod.fst_neg, norm_neg] at hcoarse
    exact ⟨hu'',t,⟨h.mem.1.trans ht'.1,ht'.2⟩,hcoarse.trans (by linarith)⟩
  refine hat_tests_weighted_fiber μ G hG m r (scRf N) (scTau N) U D C price hR hr.le hτ.le
    hU'.le hD hC hprice ?_ ?_ ?_
  · intro w _
    by_cases hne : (E w).Nonempty
    · obtain ⟨ω,hω⟩ := hne
      letI := hν w
      let Fw := {ω | Fine F L false (Z w ω) (fun i j t => ypos F L false (Z w ω) i j t +
          if F.mult L.I.a (Z w ω) i j = 0 then 0 else Qhat F L χ (Zh w) (Z w ω) i j t)
          1 r (Icc L.I.b L.T') i j}
      have hsub : E w ⊆ Fw := fun _ h => h.2.2
      exact (measure_mono hsub).trans
        (hpair L χ P Bs T pad cf h hL hOut hτ hτs hR hRτ hsmall hexp hgeom
          (Zh w) i j hij ξ r hr hrR hd hs hRbf (hEfast w ω hω)
          (hrow w hω.1) (hQ w hω.1 (hEfast w ω hω)) (g w) (hg w) (hp w) (ν w) B hB (hgB w) (hu w))
    · change P₀ w (E w) ≤ _
      rw [not_nonempty_iff_eq_empty.mp hne,measure_empty]
      exact bot_le
  · intro w hw
    have he : E w = ∅ := eq_empty_iff_forall_notMem.mpr (fun ω h => hw (hE w ω h))
    change P₀ w (E w) = _
    rw [he, measure_empty]
  · exact hat_tests_pair_coarse_mean s P Bs T pad Cf cf h hτpad hτsmall μ A hA hμ U
      hU' (hd.trans ((show scBf N/8 ≤ scBf N/4 by linarith).trans hU)) hsize w₀

end ChaosF.Proofs

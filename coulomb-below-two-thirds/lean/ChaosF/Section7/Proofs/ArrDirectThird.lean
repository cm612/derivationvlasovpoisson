module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrDirectFactor
public import ChaosF.Section7.Proofs.ArrDirectTw

/-! # The third-coordinate factor for light matrix terms -/

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory S6
open scoped ENNReal

private theorem arr_direct_third_measure (μ : Measure Phase) [IsProbabilityMeasure μ]
    (E : Set (Phase × Phase)) (he : MeasurableSet E)
    (D : ℝ≥0∞) (hD : ∀ x, μ (Prod.mk x ⁻¹' E) ≤ D)
    (V : Set (Fin 2 → Phase)) (hV : MeasurableSet V) :
    (Measure.pi fun _ : Fin 3 => μ) {w | ![w 0,w 1] ∈ V ∧ (w 0,w 2) ∈ E} ≤
      D * (Measure.pi fun _ : Fin 2 => μ) V := by
  let ν := Measure.pi fun _ : Fin 3 => μ
  let U : Set (Fin 3 → Phase) := {w | ![w 0,w 1] ∈ V}
  let B : Set (Fin 3 → Phase) := {w | (w 0,w 2) ∈ E}
  have hB : MeasurableSet B := he.preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply 2))
  change ν (U ∩ B) ≤ _
  rw [inter_comm U B, ← Measure.restrict_apply hB, ← lintegral_indicator_one hB]
  refine arr_repeat_fubini μ V hV (B.indicator 1) (measurable_const.indicator hB) D ?_
  intro x y
  have hx : MeasurableSet (Prod.mk x ⁻¹' E) :=
    he.preimage (measurable_const.prodMk measurable_id)
  have hfun : (fun z => B.indicator (1 : (Fin 3 → Phase) → ℝ≥0∞) ![x,y,z]) =
      (Prod.mk x ⁻¹' E).indicator 1 := by
    funext z
    by_cases hz : (x,z) ∈ E
    · rw [indicator_of_mem (show ![x,y,z] ∈ B from hz),
        indicator_of_mem (show z ∈ Prod.mk x ⁻¹' E from hz)]
      rfl
    · rw [indicator_of_notMem (show ![x,y,z] ∉ B from hz),
        indicator_of_notMem (show z ∉ Prod.mk x ⁻¹' E from hz)]
  rw [hfun, lintegral_indicator_one hx]
  exact hD x

private theorem arr_direct_third_cancel {N : ℕ} (hN : 0 < N) (M : ℝ) :
    (N : ℝ≥0∞) * ENNReal.ofReal (charge N * M) = ENNReal.ofReal M := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul hn.le]
  congr 1
  unfold charge
  field_simp

theorem arr_direct_third (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∃ n : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), n ≤ N →
      F.Setup s P Bs T pad Cf cf N →
      arr_DFactor N (RepulsiveChaos.markLaw F.E.f s) (n:=1)
        (fun w => min 1 (coarseB F N s (w 0) (w 2))) (C*logScale N*scTau N^2) := by
  obtain ⟨C,hC,n,hd⟩ := arr_direct_tw P Bs T pad Cf cf
  refine ⟨C,hC,n,?_⟩
  intro F N s hn h
  let μ := RepulsiveChaos.markLaw F.E.f s
  have hs : s ∈ paddedWindow F.E.T pad := by
    have hp := h.env.data.pad_pos
    exact ⟨by linarith [h.ok.start,h.mem.1], by linarith [h.ok.stop,h.mem.2]⟩
  have : IsProbabilityMeasure μ := (dns_markLaw_facts h.env.data.toDensData s hs).1
  have hlog := (st_logScale_one h.two).trans' zero_le_one
  have hN : 0 < N := (by decide : 0 < 2).trans_le h.two
  refine ⟨by positivity, fun t ht => ?_⟩
  obtain ⟨he, hmass⟩ := hd F N s hn h t ht
  let E : Set (Phase × Phase) := {w | t ≤ coarseB F N s w.1 w.2}
  have hE : MeasurableSet {w : Fin 3 → Phase | (w 0,w 2) ∈ E} :=
    he.preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply 2))
  have hmeas : MeasurableSet {w : Fin 3 → Phase | t ≤ min 1 (coarseB F N s (w 0) (w 2))} := by
    by_cases ht1 : t ≤ 1
    · simpa only [le_min_iff, ht1, true_and, E, mem_setOf_eq] using hE
    · simpa only [le_min_iff, ht1, false_and, setOf_false] using
        (MeasurableSet.empty : MeasurableSet (∅ : Set (Fin 3 → Phase)))
  refine ⟨hmeas, ?_, ?_⟩
  · intro w ξ hw
    simpa only [Function.update_of_ne (by decide : (0:Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2:Fin 3) ≠ 1)] using hw
  · intro V hV
    have hbound := arr_direct_third_measure μ E he _ hmass V hV
    refine (mul_le_mul' le_rfl ((measure_mono ?_).trans hbound)).trans_eq ?_
    · intro w hw
      exact ⟨hw.1, hw.2.trans (min_le_right _ _)⟩
    · let M := C*logScale N*scTau N^2/t
      have hm : C*logScale N*charge N*scTau N^2/t = charge N*M := by dsimp [M]; ring
      rw [hm, show (1+2:ℕ) = 2+1 by decide, pow_succ]
      calc
        _ = ((N:ℝ≥0∞)*ENNReal.ofReal (charge N*M)) *
            ((N:ℝ≥0∞)^2*(Measure.pi fun _ : Fin 2 => μ) V) := by ac_rfl
        _ = _ := by rw [arr_direct_third_cancel hN M]

end ChaosF.Proofs

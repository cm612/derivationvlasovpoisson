module

public import ChaosF.Section7.Proofs.ArrVisitMean
public import ChaosF.Section7.Proofs.ArrVisitProbe
public import ChaosF.Section3.Proofs.SparseCells

/-! # Disjoint fine visits with measurable first-mark restrictions -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

theorem arr_tube_tail (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool),
      N₀ ≤ N → F.Setup (L.I.from' back) P Bs T pad Cf cf N →
      L.I.a ∈ Icc F.α F.θ → L.I.a ≤ L.I.b → L.I.b ≤ L.T' → L.T' ≤ F.θ → 0 ≤ L.I.h →
      ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ (A : Finset (Set Phase)) (B : ℝ), 0 ≤ B →
        (∀ U ∈ A, MeasurableSet U ∧
          RepulsiveChaos.markLaw F.E.f (L.I.from' back) U ≤ ENNReal.ofReal B) →
        ∀ t : ℕ,
          productLaw F.E.f (L.I.from' back) N {Z | ∃ M : Fin t → Fin 2 → Fin N,
            Function.Injective (Function.uncurry M) ∧ ∀ e, ∃ U ∈ A,
              Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (M e 0) (M e 1) ∧
              Z (M e 0) ∈ U ∧ ‖(F.rel (L.I.from' back) Z (M e 0) (M e 1) F.α).2‖ ≤
                4*logScale N^2} ≤
          ENNReal.ofReal ((C*logScale N^m*(A.card:ℝ)*(N:ℝ)^2*scTau N*z^2*B)^t/t.factorial) := by
  obtain ⟨D,hD,N₁,hprobe⟩ := arr_probe_disjoint P hP Bs T pad Cf cf κ hκ 0
  obtain ⟨K,hK,N₂,hmean⟩ := arr_visit_mean_restrict P hP Bs T pad Cf cf
  obtain ⟨N₃,hscales⟩ := arr_probe_scales Cf κ hκ Bs
  refine ⟨16*D*K,by positivity,8,N₁+N₂+N₃,?_⟩
  intro F N L back hN h ha hab hbl hT _ z hz A B hB hA t
  let s := L.I.from' back
  let μ := RepulsiveChaos.markLaw F.E.f s
  let l := logScale N
  let U := 2*l^2
  let V := ⋃ E ∈ A, E
  let W (w : Fin 2 → Phase) := ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖
  let Q (w : Fin 2 → Phase) := w 0 ∈ V ∧ W w ≤ 2*U
  let Q' (w : Fin 2 → Phase) := w 0 ∈ V ∧ W w ≤ 4*U
  have hL := st_logScale_one h.two
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos (zero_lt_one.trans_le hn₁) _
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hBf : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  have hU : scBf N / 4 ≤ U := by dsimp [U,l]; nlinarith [sq_nonneg (logScale N-1)]
  have hV : MeasurableSet V := A.measurableSet_biUnion fun E hE => (hA E hE).1
  have hVm : μ V ≤ ENNReal.ofReal (A.card*B) := by
    calc
      _ ≤ ∑ E ∈ A, μ E := measure_biUnion_finset_le _ _
      _ ≤ ∑ _E ∈ A, ENNReal.ofReal B := Finset.sum_le_sum fun E hE => (hA E hE).2
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  have hp := h.env.data.pad_pos
  have hwin {u : ℝ} (hu : u ∈ Icc F.α F.θ) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start,hu.1],by linarith [h.ok.stop,hu.2]⟩
  have hflow := (coarse_reference_transport h.env.data h.env.flow
    (hwin h.mem) (hwin ⟨le_rfl,h.ok.order⟩)).1
  have hQ' : MeasurableSet {w | Q' w} := by
    have hcut : MeasurableSet {w : Fin 2 → Phase | W w ≤ 4*U} :=
      measurableSet_le (((hflow.comp (continuous_apply 0)).sub
        (hflow.comp (continuous_apply 1))).snd.norm.measurable) measurable_const
    exact (hV.preimage (measurable_pi_apply 0)).inter hcut
  obtain ⟨hexp,_,_,_,_,hr⟩ := hscales N (by omega) h.two
  have hshift : ∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → Q w →
      Q' (Function.update w 1 ((w 1).1 + scRf N • ξ,(w 1).2)) := by
    intro w ξ hξ hw
    refine ⟨?_,arr_visit_speed_shift P Bs T pad Cf cf s h hexp hr U hU w ξ hξ hw.2⟩
    simpa only [Function.update_of_ne (by decide : (0:Fin 2) ≠ 1)] using hw.1
  let q := K*scTau N*scRf N^2*U^4
  let m := (N:ℝ)^2*(q*(A.card*B))
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hM := hmean F N s L.I.b L.T' (by omega) h U hU V hV
  have hMm : (N : ℝ≥0∞) ^ (0+2) *
      (Measure.pi fun _ : Fin 2 => μ) (arr_probe_coarse N F s L.I.b L.T' Q') ≤ ENNReal.ofReal m := by
    refine (mul_le_mul_of_nonneg_left
      (hM.trans (mul_le_mul_of_nonneg_left hVm bot_le)) bot_le).trans_eq ?_
    dsimp [m]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (N:ℝ)^2),ENNReal.ofReal_mul hq,
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hbound := hprobe F N L back (by omega) h ha hab hbl hT Q Q' hQ' hshift m hm hMm z hz t
  refine ((measure_mono ?_).trans hbound).trans_eq ?_
  · rintro Z ⟨M,hM',he⟩
    refine ⟨M,hM',?_⟩
    intro e
    obtain ⟨E,hE,hfine,hpos,hvel⟩ := he e
    exact ⟨hfine,mem_iUnion.mpr ⟨E,mem_iUnion.mpr ⟨hE,hpos⟩⟩,
      hvel.trans_eq (by dsimp [U,l]; ring)⟩
  · congr 3
    dsimp [m,q,U,l]
    field_simp [hR.ne']
    <;> ring

end ChaosF.Proofs

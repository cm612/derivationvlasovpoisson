module

public import ChaosF.Section7.Proofs.ArrSparseMean
public import ChaosF.Section7.Proofs.ArrVisitProbe
public import ChaosF.Section3.Proofs.SparseCells

/-! # Disjoint fine visits with a third-mark tube condition -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

private theorem arr_sparse_tail_hit_meas {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s a b y u : ℝ} (hs : s ∈ paddedWindow T pad) (hab : Icc a b ⊆ paddedWindow T pad) :
    MeasurableSet {w : Fin 3 → Phase | ∃ t ∈ Icc a b,
      ‖(φ t s (w 0) - φ t s (w 2)).1‖ ≤ y ∧ ‖(φ t s (w 0) - φ t s (w 2)).2‖ ≤ u} := by
  let H : Set (Phase × Phase) := {p | ∃ t ∈ Icc a b,
    ‖(φ t s p.1 - φ t s p.2).1‖ ≤ y ∧ ‖(φ t s p.1 - φ t s p.2).2‖ ≤ u}
  have hH : MeasurableSet H := arr_tube_hit_meas hφ hs hab
  have hpair : Measurable (fun w : Fin 3 → Phase => (w 0,w 2)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 2)
  change MeasurableSet ((fun w : Fin 3 → Phase => (w 0,w 2)) ⁻¹' H)
  exact hH.preimage hpair

theorem arr_sparse_tail (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool),
      N₀ ≤ N → F.Setup (L.I.from' back) P Bs T pad Cf cf N →
      L.I.a ∈ Icc F.α F.θ → L.I.a ≤ L.I.b → L.I.b ≤ L.T' → L.T' ≤ F.θ → 0 ≤ L.I.h →
      ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ y u : ℝ,
        scRf N ≤ y → y ≤ scTau N → y / scTau N ≤ u → u ≤ 16 * logScale N ^ 2 →
        ∀ (A : Finset (Set Phase)) (B : ℝ), 0 ≤ B →
        (∀ U ∈ A, MeasurableSet U ∧
          RepulsiveChaos.markLaw F.E.f (L.I.from' back) U ≤ ENNReal.ofReal B) →
        ∀ t : ℕ,
          productLaw F.E.f (L.I.from' back) N {Z | ∃ M : Fin t → Fin 3 → Fin N,
            Function.Injective (Function.uncurry M) ∧ ∀ e, ∃ U ∈ A,
              Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (M e 0) (M e 1) ∧
              Z (M e 2) ∈ U ∧
              (∃ r ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z (M e 0) (M e 2) r).1‖ ≤ y ∧
                ‖(F.rel (L.I.from' back) Z (M e 0) (M e 2) r).2‖ ≤ u) ∧
              ‖(F.rel (L.I.from' back) Z (M e 0) (M e 1) F.α).2‖ ≤
                4*logScale N^2} ≤
          ENNReal.ofReal ((C*logScale N^m*(A.card:ℝ)*(N:ℝ)^3*scTau N*z^2*(scTau N*y^2*min 1 (u^4))*B)^t/t.factorial) := by
  obtain ⟨D,hD,N₁,hprobe⟩ := arr_probe_disjoint P hP Bs T pad Cf cf κ hκ 1
  obtain ⟨K,hK,N₂,hmean⟩ := arr_sparse_mean P Bs T pad Cf cf
  obtain ⟨N₃,hscales⟩ := arr_probe_scales Cf κ hκ Bs
  refine ⟨D*K,by positivity,4,N₁+N₂+N₃,?_⟩
  intro F N L back hN h ha hab hbl hT _ z hz y u hy hy' hyu hu A B hB hA t
  let s := L.I.from' back
  let μ := RepulsiveChaos.markLaw F.E.f s
  let l := logScale N
  let U := 2*l^2
  let V := ⋃ E ∈ A, E
  let H (w : Fin 3 → Phase) := ∃ r ∈ Icc F.α F.θ,
    ‖(F.E.φ r s (w 0) - F.E.φ r s (w 2)).1‖ ≤ y ∧
      ‖(F.E.φ r s (w 0) - F.E.φ r s (w 2)).2‖ ≤ u
  let W (w : Fin 3 → Phase) := ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖
  let Q (w : Fin 3 → Phase) := w 2 ∈ V ∧ H w ∧ W w ≤ 2*U
  let Q' (w : Fin 3 → Phase) := w 2 ∈ V ∧ H w ∧ W w ≤ 4*U
  have hL := st_logScale_one h.two
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos (zero_lt_one.trans_le hn₁) _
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
    have hcut : MeasurableSet {w : Fin 3 → Phase | W w ≤ 4*U} :=
      measurableSet_le (((hflow.comp (continuous_apply 0)).sub
        (hflow.comp (continuous_apply 1))).snd.norm.measurable) measurable_const
    have hhit := arr_sparse_tail_hit_meas (s:=s) (a:=F.α) (b:=F.θ) (y:=y) (u:=u)
      h.env.flow (hwin h.mem) (fun _ ht => hwin ht)
    have hthird : MeasurableSet {w : Fin 3 → Phase | w 2 ∈ V} :=
      hV.preimage (measurable_pi_apply 2)
    exact hthird.inter (hhit.inter hcut)
  obtain ⟨hexp,_,_,_,_,hr⟩ := hscales N (by omega) h.two
  have hshift : ∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → Q w →
      Q' (Function.update w 1 ((w 1).1 + scRf N • ξ,(w 1).2)) := by
    intro w ξ hξ hw
    have h₀ : (0 : Fin 3) ≠ 1 := by decide
    have h₂ : (2 : Fin 3) ≠ 1 := by decide
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Function.update_of_ne h₂] using hw.1
    · simpa only [H, Function.update_of_ne h₀, Function.update_of_ne h₂] using hw.2.1
    · let v : Fin 2 → Phase := ![w 0, w 1]
      have hv := arr_visit_speed_shift P Bs T pad Cf cf s h hexp hr U hU v ξ hξ hw.2.2
      simpa only [W, Function.update_of_ne h₀, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), v,
        Matrix.cons_val_zero, Matrix.cons_val_one] using hv
  let q := K*l^4*scTau N*scRf N^2*(scTau N*y^2*min 1 (u^4))
  let m := (N:ℝ)^3*(q*(A.card*B))
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hM := hmean F N s L.I.b L.T' (by omega) h y u hy hy' hyu hu V hV
  rw [show 8 * logScale N ^ 2 = 4 * U by dsimp [U,l]; ring] at hM
  have hMm : (N : ℝ≥0∞) ^ (1+2) *
      (Measure.pi fun _ : Fin 3 => μ) (arr_probe_coarse N (n:=1) F s L.I.b L.T' Q') ≤ ENNReal.ofReal m := by
    refine (mul_le_mul_of_nonneg_left
      (hM.trans (mul_le_mul_of_nonneg_left hVm bot_le)) bot_le).trans_eq ?_
    dsimp [m]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (N:ℝ)^3),ENNReal.ofReal_mul hq,
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hbound := hprobe F N L back (by omega) h ha hab hbl hT Q Q' hQ' hshift m hm hMm z hz t
  refine ((measure_mono ?_).trans hbound).trans_eq ?_
  · rintro Z ⟨M,hM',he⟩
    refine ⟨M,hM',?_⟩
    intro e
    obtain ⟨E,hE,hfine,hpos,hhit,hvel⟩ := he e
    exact ⟨hfine,mem_iUnion.mpr ⟨E,mem_iUnion.mpr ⟨hE,hpos⟩⟩, hhit,
      hvel.trans_eq (by dsimp [U,l]; ring)⟩
  · congr 3
    dsimp [m,q,U,l]
    field_simp [hR.ne']
    <;> ring

end ChaosF.Proofs

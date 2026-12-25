module

public import ChaosF.Section7.Proofs.ArrVisitBallMean
public import ChaosF.Section7.Proofs.ArrVisitProbe
public import ChaosF.Section3.Proofs.SparseCells

/-! # Disjoint fine visits from a union of receiver balls -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

theorem arr_visit_ball_tail (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool),
      N₀ ≤ N → F.Setup (L.I.from' back) P Bs T pad Cf cf N →
      L.I.a ∈ Icc F.α F.θ → L.I.a ≤ L.I.b → L.I.b ≤ L.T' → L.T' ≤ F.θ → 0 ≤ L.I.h →
      ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ A : Finset Pos, ∀ t : ℕ,
        productLaw F.E.f (L.I.from' back) N {Z | ∃ M : Fin t → Fin 2 → Fin N,
          Function.Injective (Function.uncurry M) ∧ ∀ e, ∃ x ∈ A,
            Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (M e 0) (M e 1) ∧
            ‖(Z (M e 0)).1-x‖ ≤ 2*logScale N^3*L.I.h ∧
            ‖(F.rel (L.I.from' back) Z (M e 0) (M e 1) F.α).2‖ ≤ 4*logScale N^2} ≤
        ENNReal.ofReal ((C*logScale N^17*(A.card:ℝ)*
          (1+N*L.I.h^3*(N*scTau N*z^2)))^t / t.factorial) := by
  obtain ⟨D,hD,N₁,hprobe⟩ := arr_probe_disjoint P hP Bs T pad Cf cf κ hκ 0
  obtain ⟨B,hB,N₂,hmean⟩ := arr_visit_ball_mean P hP Bs T pad Cf cf
  obtain ⟨N₃,hscales⟩ := arr_probe_scales Cf κ hκ Bs
  refine ⟨128*D*B,by positivity,N₁+N₂+N₃,?_⟩
  intro F N L back hN h ha hab hbl hT hh z hz A t
  let s := L.I.from' back
  let l := logScale N
  let U := 2*l^2
  let H := 2*l^3*L.I.h
  let V (w : Fin 2 → Phase) := ∃ x ∈ A, ‖(w 0).1-x‖ ≤ H
  let W (w : Fin 2 → Phase) := ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖
  let Q (w : Fin 2 → Phase) := V w ∧ W w ≤ 2*U
  let Q' (w : Fin 2 → Phase) := V w ∧ W w ≤ 4*U
  have hL := st_logScale_one h.two
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos (zero_lt_one.trans_le hn₁) _
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hBf : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  have hU : scBf N / 4 ≤ U := by dsimp [U,l]; nlinarith [sq_nonneg (logScale N-1)]
  have hH : 0 ≤ H := by dsimp [H,l]; positivity
  have hp := h.env.data.pad_pos
  have hwin {u : ℝ} (hu : u ∈ Icc F.α F.θ) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start,hu.1],by linarith [h.ok.stop,hu.2]⟩
  have hflow := (coarse_reference_transport h.env.data h.env.flow
    (hwin h.mem) (hwin ⟨le_rfl,h.ok.order⟩)).1
  have hQ' : MeasurableSet {w | Q' w} := by
    have hV : MeasurableSet {w | V w} := by
      rw [show {w | V w} = ⋃ x ∈ A, {w : Fin 2 → Phase | ‖(w 0).1-x‖ ≤ H} from by
        ext w; simp [V]]
      exact A.measurableSet_biUnion fun x _ => measurableSet_le
        (((measurable_pi_apply 0).fst.sub measurable_const).norm) measurable_const
    exact hV.inter (measurableSet_le (((hflow.comp (continuous_apply 0)).sub
      (hflow.comp (continuous_apply 1))).snd.norm.measurable) measurable_const)
  obtain ⟨hexp,_,_,_,_,hr⟩ := hscales N (by omega) h.two
  have hshift : ∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → Q w →
      Q' (Function.update w 1 ((w 1).1 + scRf N • ξ,(w 1).2)) := by
    intro w ξ hξ hw
    refine ⟨?_,arr_visit_speed_shift P Bs T pad Cf cf s h hexp hr U hU w ξ hξ hw.2⟩
    simpa only [V,Function.update_of_ne (by decide : (0:Fin 2) ≠ 1)] using hw.1
  let p := B*A.card*H^3*scTau N*scRf N^2*U^4
  let m := (N:ℝ)^2*p
  have hm : 0 ≤ m := by dsimp [m,p]; positivity
  have hM := hmean F N s L.I.b L.T' (by omega) h U H hU hH A
  have hMm : (N : ℝ≥0∞) ^ (0+2) *
      (Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw F.E.f s)
        (arr_probe_coarse N F s L.I.b L.T' Q') ≤ ENNReal.ofReal m := by
    refine (mul_le_mul_of_nonneg_left hM bot_le).trans_eq ?_
    dsimp [m]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (N:ℝ)^2),
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hbound := hprobe F N L back (by omega) h ha hab hbl hT Q Q' hQ' hshift m hm hMm z hz t
  refine ((measure_mono ?_).trans hbound).trans ?_
  · rintro Z ⟨M,hM',he⟩
    refine ⟨M,hM',?_⟩
    intro e
    obtain ⟨x,hx,hfine,hpos,hvel⟩ := he e
    exact ⟨hfine,⟨x,hx,hpos⟩,hvel.trans_eq (by dsimp [U,l]; ring)⟩
  · apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    have he : D*(z/scRf N)^2*m =
        (128*D*B)*l^17*(A.card:ℝ)*(N*L.I.h^3*(N*scTau N*z^2)) := by
      dsimp [m,p,U,H]
      field_simp [hR.ne']
      <;> ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

end ChaosF.Proofs

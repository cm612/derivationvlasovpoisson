module

public import ChaosF.Section7.Proofs.ArrProbeDisjoint
public import ChaosF.Section7.Proofs.ArrVisitMean

/-! # Fine disjoint visit counts at a prescribed speed scale -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6 S7
open scoped ENNReal

private theorem arr_visit_speed_shift {F : Pred} {N : ℕ} (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf s : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2) (hr : 16 * scRf N ≤ scBf N)
    (U : ℝ) (hU : scBf N / 4 ≤ U) (w : Fin 2 → Phase) (ξ : Pos) (hξ : ‖ξ‖ ≤ 3)
    (hw : ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖ ≤ 2*U) :
    let w' := Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2)
    ‖(F.E.φ F.α s (w' 0) - F.E.φ F.α s (w' 1)).2‖ ≤ 4*U := by
  intro w'
  let a := w 1
  let a' : Phase := (a.1+scRf N • ξ,a.2)
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := h.two; omega)
  have hR : 0 ≤ scRf N := (Real.rpow_pos_of_pos hn _).le
  have hα : F.α ∈ Icc 0 T := by rw [← h.time]; exact ⟨h.ok.start,h.ok.order.trans h.ok.stop⟩
  have hs : s ∈ Icc 0 T := by rw [← h.time]; exact ⟨h.ok.start.trans h.mem.1,h.mem.2.trans h.ok.stop⟩
  have hlen : |F.α-s| ≤ scTau N := by
    rw [abs_of_nonpos (sub_nonpos.mpr h.mem.1), neg_sub]
    linarith [h.mem.2,h.ok.length]
  have hinit : ‖a'-a‖ ≤ 3*scRf N := by
    rw [Prod.norm_def]
    simp only [a',Prod.fst_sub,Prod.snd_sub,sub_self,add_sub_cancel_left,norm_zero,
      norm_smul,Real.norm_of_nonneg hR]
    exact max_le ((mul_le_mul_of_nonneg_left hξ hR).trans_eq (mul_comm _ _)) (by positivity)
  have hφ := nc_phase_propagation T pad Cf cf F.E h.env h.time s F.α hs hα a' a
  have hE : Real.exp (max 1 Cf*|F.α-s|) ≤ 2 :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlen (by positivity))).trans hexp
  have hvel : ‖(F.E.φ F.α s a' - F.E.φ F.α s a).2‖ ≤ 6*scRf N :=
    (norm_snd_le _).trans (hφ.trans
      ((mul_le_mul hinit hE (Real.exp_nonneg _) (by positivity)).trans_eq (by ring)))
  have hnew : w' 1 = a' := Function.update_self _ _ _
  have hold : w' 0 = w 0 := Function.update_of_ne (by decide : (0:Fin 2) ≠ 1) _ _
  rw [hold,hnew,Prod.snd_sub]
  let v := (F.E.φ F.α s (w 0)).2
  let u := (F.E.φ F.α s a).2
  let u' := (F.E.φ F.α s a').2
  have he : v-u' = (v-u) - (u'-u) := by abel
  change ‖v-u'‖ ≤ _
  rw [he]
  have hh := (norm_sub_le (v-u) (u'-u)).trans (add_le_add hw hvel)
  exact hh.trans (by linarith)

theorem arr_visit_probe (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (hκ : 1 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool),
      N₀ ≤ N → F.Setup (L.I.from' back) P Bs T pad Cf cf N →
      L.I.a ∈ Icc F.α F.θ → L.I.a ≤ L.I.b → L.I.b ≤ L.T' → L.T' ≤ F.θ →
      ∀ U : ℝ, scBf N / 4 ≤ U →
      ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ k : ℕ,
        productLaw F.E.f (L.I.from' back) N {Z | ∃ M : Fin k → Fin 2 → Fin N,
          Function.Injective (Function.uncurry M) ∧ ∀ e,
          Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') (M e 0) (M e 1) ∧
            spd F L back Z (M e 0) (M e 1) ≤ 2*U} ≤
          ENNReal.ofReal ((C * ((N:ℝ)^2 * scTau N * z^2 * U^4)) ^ k / k.factorial) := by
  have hk₀ := zero_lt_one.trans_le hκ
  obtain ⟨A,hA,N₁,hprobe⟩ := arr_probe_disjoint P hP Bs T pad Cf cf κ hk₀ 0
  obtain ⟨B,hB,N₂,hmean⟩ := arr_visit_mean P hP Bs T pad Cf cf
  obtain ⟨N₃,hscales⟩ := arr_probe_scales Cf κ hk₀ Bs
  refine ⟨A*B,mul_pos hA hB,N₁+N₂+N₃,?_⟩
  intro F N L back hN h ha hab hbl hT U hU z hz k
  let s := L.I.from' back
  let W := fun w : Fin 2 → Phase => ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖
  let Q := fun w => W w ≤ 2*U
  let Q' := fun w => W w ≤ 4*U
  have hp := h.env.data.pad_pos
  have hwin {u : ℝ} (hu : u ∈ Icc F.α F.θ) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start,hu.1],by linarith [h.ok.stop,hu.2]⟩
  have hflow := (coarse_reference_transport h.env.data h.env.flow
    (hwin h.mem) (hwin ⟨le_rfl,h.ok.order⟩)).1
  have hQ' : MeasurableSet {w | Q' w} :=
    measurableSet_le (((hflow.comp (continuous_apply 0)).sub
      (hflow.comp (continuous_apply 1))).snd.norm.measurable) measurable_const
  obtain ⟨hexp,_,_,_,_,hr⟩ := hscales N (by omega) h.two
  have hshift : ∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → Q w →
      Q' (Function.update w 1 ((w 1).1 + scRf N • ξ,(w 1).2)) :=
    fun w ξ hξ hw => arr_visit_speed_shift P Bs T pad Cf cf s h hexp hr U hU w ξ hξ hw
  let p := B*scTau N*scRf N^2*U^4
  let m := (N:ℝ)^2*p
  have ht : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos (by exact_mod_cast
    (show 0 < N by have := h.two; omega)) _
  have hm : 0 ≤ m := by dsimp [m,p]; positivity
  have hM := hmean F N s L.I.b L.T' (by omega) h U hU
  have hMm : (N : ℝ≥0∞) ^ (0+2) *
      (Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw F.E.f s)
        (arr_probe_coarse N F s L.I.b L.T' Q') ≤ ENNReal.ofReal m := by
    refine (mul_le_mul_of_nonneg_left hM bot_le).trans_eq ?_
    dsimp [m]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (N:ℝ)^2),
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hbound := hprobe F N L back (by omega) h ha hab hbl hT Q Q' hQ' hshift m hm hMm z hz k
  change _ ≤ ENNReal.ofReal ((A*(z/scRf N)^2*m)^k/k.factorial) at hbound
  have he : A*(z/scRf N)^2*m = (A*B)*((N:ℝ)^2*scTau N*z^2*U^4) := by
    dsimp [m,p]
    field_simp [hR.ne']
    <;> ring
  rw [he] at hbound
  exact hbound

end ChaosF.Proofs

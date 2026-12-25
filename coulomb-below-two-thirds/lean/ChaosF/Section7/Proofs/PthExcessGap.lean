module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section4.Proofs.RatioVelocity
public import ChaosF.Section3.Proofs.MeetProb
public import RepulsiveChaos.Step.Rest.DwellGap

@[expose] public section

namespace ChaosF.Proofs
open Set S6 S7
set_option backward.isDefEq.respectTransparency false

/-- On the marker support, the elapsed time is controlled by the separation on the step
and the initial relative speed. -/
theorem pth_excess_gap {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hN : 2 ≤ N) (b : Bool)
    (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N) (ho : L.Ok F Λ)
    (hh : L.I.h ≤ L.h') (hh' : 0 < L.h') (hs : L.h' ≤ 1 / 20)
    (hcf : Cf * (4 * L.h') ≤ 1 / 16) (i k : Fin N) (t : ℝ)
    (ht : t ∈ Icc F.α F.θ) (hem : L.Em t ≠ 0) :
    let X := Z (L.I.from' b)
    let x u := (F.rel (L.I.from' b) X i k u).1
    let v := max (scRf N / L.h') ‖(X i).2 - (X k).2‖
    ‖x t‖ ≤ 5 * scRf N →
    ∀ u ∈ Icc L.I.a L.I.b, |t - u| ≤ 48 * max (scRf N) ‖x u‖ / v := by
  intro X x v hxt
  let s := L.I.from' b
  let D := 4 * L.h'
  let R := scRf N
  let l := min L.I.a t
  let m := max L.I.b t
  let J := Icc l m
  let V(u : ℝ) := (F.rel s X i k u).2
  let A(u : ℝ) := ChaosF.E F.E.f u (F.path s X i u).1 - ChaosF.E F.E.f u (F.path s X k u).1
  let U := (X i).2 - (X k).2
  let w := max ‖U‖ (R / D)
  have hR : 0 < R := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  have hD : 0 < D := by unfold D; positivity
  have hw : 0 < w := (div_pos hR hD).trans_le (le_max_right _ _)
  have hstep : Icc L.I.a L.I.b ⊆ J := fun u hu =>
    ⟨(min_le_left _ _).trans hu.1, hu.2.trans (le_max_left _ _)⟩
  have htJ : t ∈ J := ⟨min_le_right _ _, le_max_right _ _⟩
  have hsJ : s ∈ J := hstep (by unfold s; cases b <;> simp [Step.from', ho.order])
  have hlow : L.I.a - 3 * L.h' ≤ t := le_of_not_gt fun hlt => hem (ho.em_zero t (Or.inl hlt))
  have hhigh : t ≤ L.I.b + 3 * L.h' := le_of_not_gt fun hlt => hem (ho.em_zero t (Or.inr hlt))
  have hlen : m - l ≤ D := by
    unfold m l D
    by_cases ha : t ≤ L.I.a
    · rw [min_eq_right ha, max_eq_left (ha.trans ho.order)]
      linarith [ho.len]
    · have ha' := le_of_not_ge ha
      rw [min_eq_left ha']
      by_cases hb : t ≤ L.I.b
      · rw [max_eq_left hb]
        linarith [ho.len]
      · rw [max_eq_right (le_of_not_ge hb)]
        linarith [ho.len]
  have hlen₀ : 0 ≤ m - l := by linarith [hsJ.1, hsJ.2]
  have hlen₁ : m - l ≤ 1 := hlen.trans (by unfold D; linarith)
  have hCf := h.env.data.C_pos.le
  have hL₁ : Cf * (m - l) ≤ 1 / 16 := (mul_le_mul_of_nonneg_left hlen hCf).trans hcf
  have hL₂ : Cf * (m - l) ^ 2 ≤ 1 / 16 := by
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hlen₀ hlen₁) hCf).trans hL₁
  have hwin (u : ℝ) (hu : u ∈ J) : u ∈ paddedWindow F.E.T pad := by
    have ha : F.α ≤ l := le_min ho.start ht.1
    have hb : m ≤ F.θ := max_le (ho.suffix.trans ho.stop) ht.2
    exact ⟨by linarith [hu.1, h.ok.start, h.env.data.pad_pos],
      by linarith [hu.2, h.ok.stop, h.env.data.pad_pos]⟩
  have hX (u : ℝ) (hu : u ∈ J) : HasDerivAt x (V u) u := by
    change HasDerivAt (fun u => (F.E.φ u s (X i)).1 - (F.E.φ u s (X k)).1)
      ((F.E.φ u s (X i)).2 - (F.E.φ u s (X k)).2) u
    exact ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
        (h.env.flow.deriv s (hwin s hsJ) u (hwin u hu) (X i))).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
        (h.env.flow.deriv s (hwin s hsJ) u (hwin u hu) (X k)))
  have hV (u : ℝ) (hu : u ∈ J) : HasDerivAt V (A u) u := by
    change HasDerivAt (fun u => (F.E.φ u s (X i)).2 - (F.E.φ u s (X k)).2)
      (ChaosF.E F.E.f u (F.E.φ u s (X i)).1 - ChaosF.E F.E.f u (F.E.φ u s (X k)).1) u
    exact ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
        (h.env.flow.deriv s (hwin s hsJ) u (hwin u hu) (X i))).sub
      ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
        (h.env.flow.deriv s (hwin s hsJ) u (hwin u hu) (X k)))
  have hA (u : ℝ) (hu : u ∈ J) : ‖A u‖ ≤ Cf * ‖x u‖ :=
    sp_E_lip F.E.T pad Cf cf F.E.f h.env.data u (hwin u hu) _ _
  have hinit : V s = U := by
    unfold V U Pred.rel Pred.path
    rw [h.env.flow.self s (hwin s hsJ), h.env.flow.self s (hwin s hsJ)]
    rfl
  have hRw : 5 * R ≤ w := by
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ hD).mpr
    calc
      _ = R * (20 * L.h') := by unfold D; ring
      _ ≤ R * 1 := mul_le_mul_of_nonneg_left (by linarith) hR.le
      _ = _ := mul_one _
  have hstable := ratio_velocity_stability Cf (5 * R) w hsJ htJ hCf hL₁ hL₂
    (by positivity) hw hRw hX hV hA hxt (by rw [hinit]; exact le_max_left _ _)
  have hgap := RepulsiveChaos.StepRest.time_gap_from_velocity l m D R R hD hR hlen x V U
    (fun u hu => (hX u hu).hasDerivWithinAt)
    (fun u hu => calc
      _ = ‖V u - V s‖ := by rw [hinit]
      _ ≤ w / 4 := hstable u hu
      _ ≤ w / 2 := by linarith)
    (fun _ _ => le_max_left _ _)
  have hv : v ≤ 4 * w := by
    apply max_le
    · have hEq : R / L.h' = 4 * (R / D) := by unfold D; field_simp [hh'.ne']
      rw [hEq]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    · linarith [le_max_left ‖U‖ (R / D)]
  have hv₀ : 0 < v := (div_pos hR hh').trans_le (le_max_left _ _)
  intro u hu
  apply (le_div_iff₀ hv₀).mpr
  have hstepgap := (le_div_iff₀ hw).mp (hgap t htJ u (hstep hu))
  calc
    _ ≤ |t - u| * (4 * w) := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
    _ = 4 * (|t - u| * w) := by ring
    _ ≤ 4 * (2 * (max R ‖x t‖ + max R ‖x u‖)) := mul_le_mul_of_nonneg_left hstepgap (by norm_num)
    _ ≤ _ := by
      have ht' : max R ‖x t‖ ≤ 5 * R := max_le (by linarith [hR.le]) hxt
      linarith [le_max_left R ‖x u‖]

end ChaosF.Proofs

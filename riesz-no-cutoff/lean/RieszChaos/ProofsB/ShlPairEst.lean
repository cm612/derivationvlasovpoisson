module

public import RieszChaos.ProofsB.ShlPairDeriv
public import RieszChaos.ProofsB.ShlVisitDuration

/-!
# Two-sided Grönwall estimates for a pair of characteristics (M1 sup, TeX eq:shell)

For `Y u = pos(Φ (s+u) s zi) - pos(Φ (s+u) s zj)` and `W u` the velocity difference, with the
field Lipschitz constant `Λ`, and a visit time `u0 ∈ [0,h]`, both `E1` and `E2` of
`shl_visit_consequences` hold on `[0,h]`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

lemma shl_path_cont {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (z : Phase)
    {H : ℝ} {c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 H))
    (hcI : ∀ t ∈ Icc 0 H, 0 ≤ s + c t ∧ s + c t < T + 1) :
    ContinuousOn (fun t => Φ (s + c t) s z) (Icc 0 H) := by
  intro t ht
  have hτ := hcI t ht
  have hmem : s + c t ∈ profileTimeInterval T := ⟨hτ.1, hτ.2.le⟩
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hΦ : ContinuousWithinAt (fun r : ℝ => Φ r s z) (profileTimeInterval T) (s + c t) :=
    (hframe.characteristics.deriv (s + c t) hmem s hs' z).continuousWithinAt
  have hcomp : ContinuousWithinAt (fun t' => s + c t') (Icc 0 H) t :=
    continuousWithinAt_const.add (hc t ht)
  have hmaps : MapsTo (fun t' => s + c t') (Icc 0 H) (profileTimeInterval T) :=
    fun t' ht' => ⟨(hcI t' ht').1, (hcI t' ht').2.le⟩
  exact ContinuousWithinAt.comp (f := fun t' => s + c t') (g := fun r : ℝ => Φ r s z) hΦ hcomp hmaps

/-- Two-sided estimates `E1`, `E2` for the pair `(Y, W)` of characteristics, from a visit time
`u0 ∈ [0,h]` with `|Y u0| ≤ 2r`. -/
theorem shl_pair_E {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) {zi zj : Phase} {Λ h r : ℝ} {Y W G : ℝ → Pos}
    (hΛ : 0 ≤ Λ)
    (hlip : ∀ t ∈ profileTimeInterval T, ∀ x x' : Pos,
      ‖rieszField α f t x - rieszField α f t x'‖ ≤ Λ * ‖x - x'‖)
    (hh : 0 ≤ h) (hh14 : h ≤ 1 / 4) (hΛh : Λ * h ≤ 1 / 8) (hΛ1 : (Λ + 1) * h ≤ 1) (hr : 0 ≤ r)
    (hYdef : ∀ u, Y u = position (Φ (s + u) s zi) - position (Φ (s + u) s zj))
    (hWdef : ∀ u, W u = velocity (Φ (s + u) s zi) - velocity (Φ (s + u) s zj))
    (hGdef : ∀ u, G u = rieszField α f (s + u) (position (Φ (s + u) s zi)) -
      rieszField α f (s + u) (position (Φ (s + u) s zj)))
    {u0 : ℝ} (hu0 : u0 ∈ Icc 0 h) (hY0 : ‖Y u0‖ ≤ 2 * r) :
    (∀ u ∈ Icc 0 h, ‖W u - W u0‖ ≤ 2 * Λ * (2 * r + h * ‖W u0‖) * h) ∧
    (∀ u ∈ Icc 0 h, ‖Y u - Y u0 - (u - u0) • W u0‖ ≤
      2 * Λ * (2 * r + h * ‖W u0‖) * |u - u0|) := by
  obtain ⟨hu0a, hu0b⟩ := hu0
  have hs0 : 0 ≤ s := hs.1
  have hsT : s ≤ T := hs.2
  have hb0 : 0 ≤ ‖W u0‖ := norm_nonneg _
  -- the time-range facts used by the derivative helpers
  -- Forward estimate, starting at u0 and running to h
  have hcIf : ∀ t ∈ Icc (0 : ℝ) h, 0 ≤ s + (u0 + t) ∧ s + (u0 + t) < T + 1 := by
    intro t ht
    constructor
    · linarith [ht.1]
    · linarith [ht.2]
  have hcIb : ∀ t ∈ Icc (0 : ℝ) u0, 0 ≤ s + (u0 - t) ∧ s + (u0 - t) < T + 1 := by
    intro t ht
    constructor
    · linarith [ht.2]
    · linarith [ht.1]
  have hfwd : ∀ t ∈ Icc (0 : ℝ) h,
      ‖W (u0 + t) - W (u0 + 0)‖ ≤ 2 * Λ * (2 * r + h * ‖W (u0 + 0)‖) * h ∧
      ‖Y (u0 + t) - Y (u0 + 0) - t • W (u0 + 0)‖ ≤ 2 * Λ * (2 * r + h * ‖W (u0 + 0)‖) * t := by
    have hlin : ContinuousOn (fun t : ℝ => u0 + t) (Icc 0 h) :=
      continuousOn_const.add continuousOn_id
    have hcZ := shl_path_cont hframe hs zi (H := h) (c := fun t => u0 + t) hlin
      (fun t ht => hcIf t ht)
    have hcZj := shl_path_cont hframe hs zj (H := h) (c := fun t => u0 + t) hlin
      (fun t ht => hcIf t ht)
    have hYfun : (fun t : ℝ => Y (u0 + t)) = fun t : ℝ =>
        position (Φ (s + (u0 + t)) s zi) - position (Φ (s + (u0 + t)) s zj) :=
      funext fun t => hYdef _
    have hWfun : (fun t : ℝ => W (u0 + t)) = fun t : ℝ =>
        velocity (Φ (s + (u0 + t)) s zi) - velocity (Φ (s + (u0 + t)) s zj) :=
      funext fun t => hWdef _
    have hYc : ContinuousOn (fun t : ℝ => Y (u0 + t)) (Icc 0 h) := by
      rw [hYfun]
      exact (continuous_fst.comp_continuousOn hcZ).sub (continuous_fst.comp_continuousOn hcZj)
    have hWc : ContinuousOn (fun t : ℝ => W (u0 + t)) (Icc 0 h) := by
      rw [hWfun]
      exact (continuous_snd.comp_continuousOn hcZ).sub (continuous_snd.comp_continuousOn hcZj)
    have hYd : ∀ t ∈ Ico (0 : ℝ) h, HasDerivWithinAt (fun t' : ℝ => Y (u0 + t')) (W (u0 + t))
        (Ici t) t := by
      intro t ht
      have h0 := hcIf t ⟨ht.1, ht.2.le⟩
      have hi := (shl_path_Ici hframe hs zi (u0 := u0) (t := t) h0.1 h0.2).1
      have hj := (shl_path_Ici hframe hs zj (u0 := u0) (t := t) h0.1 h0.2).1
      rw [hYfun, hWdef]
      exact hi.sub hj
    have hWd : ∀ t ∈ Ico (0 : ℝ) h, HasDerivWithinAt (fun t' : ℝ => W (u0 + t')) (G (u0 + t))
        (Ici t) t := by
      intro t ht
      have h0 := hcIf t ⟨ht.1, ht.2.le⟩
      have hi := (shl_path_Ici hframe hs zi (u0 := u0) (t := t) h0.1 h0.2).2
      have hj := (shl_path_Ici hframe hs zj (u0 := u0) (t := t) h0.1 h0.2).2
      rw [hWfun, hGdef]
      exact hi.sub hj
    have hGb' : ∀ t ∈ Icc (0 : ℝ) h, ‖G (u0 + t)‖ ≤ Λ * ‖Y (u0 + t)‖ := by
      intro t ht
      rw [hGdef, hYdef]
      have hmem : s + (u0 + t) ∈ profileTimeInterval T :=
        ⟨(hcIf t ht).1, (hcIf t ht).2.le⟩
      exact hlip _ hmem _ _
    have hY0' : ‖Y (u0 + 0)‖ ≤ 2 * r := by simpa using hY0
    exact shl_pair_forward (E := Pos) hΛ hh hr (by linarith) hYc hWc hYd hWd hGb' hY0'
  -- Backward estimate, starting at u0 and running to 0
  have hbwd : ∀ t ∈ Icc (0 : ℝ) u0,
      ‖-W (u0 - t) - -W (u0 - 0)‖ ≤ 2 * Λ * (2 * r + u0 * ‖-W (u0 - 0)‖) * u0 ∧
      ‖Y (u0 - t) - Y (u0 - 0) - t • (-W (u0 - 0))‖ ≤
        2 * Λ * (2 * r + u0 * ‖-W (u0 - 0)‖) * t := by
    have hlin : ContinuousOn (fun t : ℝ => u0 - t) (Icc 0 u0) :=
      continuousOn_const.sub continuousOn_id
    have hcZ := shl_path_cont hframe hs zi (H := u0) (c := fun t => u0 - t) hlin
      (fun t ht => hcIb t ht)
    have hcZj := shl_path_cont hframe hs zj (H := u0) (c := fun t => u0 - t) hlin
      (fun t ht => hcIb t ht)
    have hYfun : (fun t : ℝ => Y (u0 - t)) = fun t : ℝ =>
        position (Φ (s + (u0 - t)) s zi) - position (Φ (s + (u0 - t)) s zj) :=
      funext fun t => hYdef _
    have hWfun : (fun t : ℝ => -W (u0 - t)) = fun t : ℝ =>
        -(velocity (Φ (s + (u0 - t)) s zi) - velocity (Φ (s + (u0 - t)) s zj)) :=
      funext fun t => by rw [hWdef]
    have hYc : ContinuousOn (fun t : ℝ => Y (u0 - t)) (Icc 0 u0) := by
      rw [hYfun]
      exact (continuous_fst.comp_continuousOn hcZ).sub (continuous_fst.comp_continuousOn hcZj)
    have hWc : ContinuousOn (fun t : ℝ => -W (u0 - t)) (Icc 0 u0) := by
      rw [hWfun]
      exact ((continuous_snd.comp_continuousOn hcZ).sub
        (continuous_snd.comp_continuousOn hcZj)).neg
    have hYd : ∀ t ∈ Ico (0 : ℝ) u0, HasDerivWithinAt (fun t' : ℝ => Y (u0 - t'))
        (-W (u0 - t)) (Ici t) t := by
      intro t ht
      have h0 : 0 < s + (u0 - t) := by linarith [ht.2, hs0]
      have h1 : s + (u0 - t) < T + 1 := (hcIb t ⟨ht.1, ht.2.le⟩).2
      have hi := (shl_path_Iic hframe hs zi (u0 := u0) (t := t) h0 h1).1
      have hj := (shl_path_Iic hframe hs zj (u0 := u0) (t := t) h0 h1).1
      have e : -W (u0 - t) = -velocity (Φ (s + (u0 - t)) s zi) -
          -velocity (Φ (s + (u0 - t)) s zj) := by rw [hWdef]; abel
      rw [hYfun, e]
      exact hi.sub hj
    have hWd : ∀ t ∈ Ico (0 : ℝ) u0, HasDerivWithinAt (fun t' : ℝ => -W (u0 - t'))
        (G (u0 - t)) (Ici t) t := by
      intro t ht
      have h0 : 0 < s + (u0 - t) := by linarith [ht.2, hs0]
      have h1 : s + (u0 - t) < T + 1 := (hcIb t ⟨ht.1, ht.2.le⟩).2
      have hi := (shl_path_Iic hframe hs zi (u0 := u0) (t := t) h0 h1).2
      have hj := (shl_path_Iic hframe hs zj (u0 := u0) (t := t) h0 h1).2
      have e : G (u0 - t) = -(-rieszField α f (s + (u0 - t)) (position (Φ (s + (u0 - t)) s zi)) -
          -rieszField α f (s + (u0 - t)) (position (Φ (s + (u0 - t)) s zj))) := by
        rw [hGdef]; abel
      rw [e, hWfun]
      exact (hi.sub hj).neg
    have hGb' : ∀ t ∈ Icc (0 : ℝ) u0, ‖G (u0 - t)‖ ≤ Λ * ‖Y (u0 - t)‖ := by
      intro t ht
      rw [hGdef, hYdef]
      have hmem : s + (u0 - t) ∈ profileTimeInterval T :=
        ⟨(hcIb t ht).1, (hcIb t ht).2.le⟩
      exact hlip _ hmem _ _
    have hY0' : ‖Y (u0 - 0)‖ ≤ 2 * r := by simpa using hY0
    have hΛ2 : (Λ + 1) * u0 ≤ 1 := by nlinarith
    exact shl_pair_forward (E := Pos) hΛ hu0a hr hΛ2 hYc hWc hYd hWd hGb' hY0'
  -- monotone comparison of the constants
  have hmono : ∀ t' : ℝ, 0 ≤ t' →
      2 * Λ * (2 * r + u0 * ‖W u0‖) * t' ≤ 2 * Λ * (2 * r + h * ‖W u0‖) * t' := by
    intro t' ht'
    apply mul_le_mul_of_nonneg_right _ ht'
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : u0 * ‖W u0‖ ≤ h * ‖W u0‖ := mul_le_mul_of_nonneg_right hu0b hb0
    linarith
  have hmono1 : 2 * Λ * (2 * r + u0 * ‖W u0‖) * u0 ≤ 2 * Λ * (2 * r + h * ‖W u0‖) * h := by
    have h1 := hmono u0 hu0a
    have h2 : 2 * Λ * (2 * r + h * ‖W u0‖) * u0 ≤ 2 * Λ * (2 * r + h * ‖W u0‖) * h := by
      apply mul_le_mul_of_nonneg_left hu0b
      positivity
    linarith
  constructor
  · intro u hu
    rcases le_total u0 u with hle | hle
    · have hfw := hfwd (u - u0) ⟨by linarith, by linarith [hu.2]⟩
      have e : u0 + (u - u0) = u := by ring
      have e0 : u0 + 0 = u0 := by ring
      rw [e, e0] at hfw
      exact hfw.1
    · have hbw := hbwd (u0 - u) ⟨by linarith, by linarith [hu.1]⟩
      have e : u0 - (u0 - u) = u := by ring
      have e0 : u0 - 0 = u0 := by ring
      rw [e, e0] at hbw
      have hbn : ‖-W u0‖ = ‖W u0‖ := norm_neg _
      rw [hbn] at hbw
      have hn : ‖-W u - -W u0‖ = ‖W u - W u0‖ := by
        rw [← norm_neg]; congr 1; abel
      rw [hn] at hbw
      exact hbw.1.trans hmono1
  · intro u hu
    rcases le_total u0 u with hle | hle
    · have hfw := hfwd (u - u0) ⟨by linarith, by linarith [hu.2]⟩
      have e : u0 + (u - u0) = u := by ring
      have e0 : u0 + 0 = u0 := by ring
      rw [e, e0] at hfw
      have habs : |u - u0| = u - u0 := abs_of_nonneg (by linarith)
      rw [habs]
      exact hfw.2
    · have hbw := hbwd (u0 - u) ⟨by linarith, by linarith [hu.1]⟩
      have e : u0 - (u0 - u) = u := by ring
      have e0 : u0 - 0 = u0 := by ring
      rw [e, e0] at hbw
      have habs : |u - u0| = u0 - u := by rw [abs_of_nonpos (by linarith)]; ring
      rw [habs]
      have hvec : (u - u0) • W u0 = (u0 - u) • (-W u0) := by
        rw [smul_neg, ← neg_smul, neg_sub]
      rw [hvec]
      have hbn : ‖-W u0‖ = ‖W u0‖ := norm_neg _
      rw [hbn] at hbw
      exact hbw.2.trans (hmono (u0 - u) (by linarith))

end RieszChaos.ProofsB

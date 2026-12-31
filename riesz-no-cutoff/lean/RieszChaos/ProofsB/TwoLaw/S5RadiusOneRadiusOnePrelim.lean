module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S5.RadiusOne.RadiusOnePrelim
public import RieszChaos.ProofsB.TwoLaw.S5BaseS5IndependentBase
public import RieszChaos.ProofsB.TwoLaw.S5LocalS5IndependentDerivExplicit

/-! Version for two laws of
`RieszChaos.ProofsB.S5.RadiusOne.RadiusOnePrelim`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.M2RadiusOne

open RieszChaos

noncomputable def m2IndependentDerivBound_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : GPath α T f) : ℝ :=
  independentScaledDerivBoundExplicit_gen (α := α) (T := T) (f := f) hf

lemma m2IndependentDerivBound_nonneg_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : GPath α T f) :
    0 ≤ m2IndependentDerivBound_gen (α := α) (T := T) (f := f) hf :=
  independentScaledDerivBoundExplicit_nonneg_gen (α := α) (T := T) (f := f) hf

lemma norm_scaledPath_independent_sub_le_explicit_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hf : GPath α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {b h lval q : ℝ} (hb : 0 < b) (hhpos : 0 < h) (hh1 : h ≤ 1) (hbh : b ≤ h)
    (hl : 0 < lval) (hq : q ∈ Set.Icc (0 : ℝ) h) (z z₀ : Phase) :
    ‖scaledPath b h (fun r z => independentPath Φ s r z) q z -
      scaledPath b h (fun r z => independentPath Φ s r z) q z₀‖ ≤
      m2IndependentDerivBound_gen (α := α) (T := T) (f := f) hf * ‖z - z₀‖ := by
  let src := scaledPathDerivInput_independent_one_gen (α := α) (T := T) (f := f)
    (Φ := Φ) hf hΦ hs (b := b) (h := h) (lval := lval) hh1
  have hdiff : ∀ w ∈ (Set.univ : Set Phase),
      DifferentiableAt ℝ
        (fun y : Phase => scaledPath b h (fun r z => independentPath Φ s r z) q y) w := by
    intro w _
    simpa using (src.contDiff q hq).differentiable (by simp) w
  have hder : ∀ w ∈ (Set.univ : Set Phase),
      ‖fderiv ℝ
        (fun y : Phase => scaledPath b h (fun r z => independentPath Φ s r z) q y) w‖ ≤
        m2IndependentDerivBound_gen (α := α) (T := T) (f := f) hf := by
    intro w _
    simpa [m2IndependentDerivBound_gen] using
      independentScaledDerivBoundExplicit_spec_gen (α := α) (T := T) (f := f) (Φ := Φ)
        hf hΦ hs hT hb hhpos hh1 hbh q hq w
  have hmain := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := fun y : Phase => scaledPath b h (fun r z => independentPath Φ s r z) q y)
    (C := m2IndependentDerivBound_gen (α := α) (T := T) (f := f) hf)
    (s := (Set.univ : Set Phase)) hdiff hder convex_univ
    (Set.mem_univ z₀) (Set.mem_univ z)
  simpa using hmain

lemma predictionHAt_le_two_of_mem_ball_one_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hα : IsRieszExponent α) (hf : GPath α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {start : Fin N} {z : Phase}
    (hz : z ∈ Metric.closedBall (scalePhase (signBPrime row N) (signH row N) (Z start)) 1)
    (hfac : signBPrime row N * m2IndependentDerivBound_gen (α := α) (T := T) (f := f) hf *
      (predictionP row + 1) ≤ signB row N / 5)
    (k : Fin N) :
    predictionHAt row N (signB row N) flow.Φ s
        (unscalePhase (signBPrime row N) (signH row N) z) (Z k) ≤
      2 * predictionHAt row N (signB row N) flow.Φ s (Z start) (Z k) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let lval : ℝ := signB row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  have hbb : b ≤ h := (signBPrime_le_signB_le_signH row hrow hN).1.trans
    (signBPrime_le_signB_le_signH row hrow hN).2
  have hlpos : 0 < lval := signB_pos' row hN
  have hlh : lval ≤ h := (signBPrime_le_signB_le_signH row hrow hN).2
  have hPpos : 0 < predictionP row := predictionP_pos_s1 hd
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let z₀ : Phase := scalePhase b h (Z start)
  let w₂ : Phase := scalePhase b h (Z k)
  let zun : Phase := unscalePhase b h z
  have hzun : scalePhase b h zun = z := scalePhase_unscalePhase hbpos.ne' hhpos.ne' z
  have hwun : unscalePhase b h w₂ = Z k := unscalePhase_scalePhase hbpos.ne' hhpos.ne' (Z k)
  have hz₀un : unscalePhase b h z₀ = Z start :=
    unscalePhase_scalePhase hbpos.ne' hhpos.ne' (Z start)
  have hdist : ‖z - z₀‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_eq_norm, z₀] using hz
  have hind_dist : ∀ u ∈ Set.Icc (0 : ℝ) h,
      ‖scaledPath b h (fun r z => independentPath flow.Φ s r z) u z -
        scaledPath b h (fun r z => independentPath flow.Φ s r z) u z₀‖ ≤
        m2IndependentDerivBound_gen (α := α) (T := T) (f := f) hf := by
    intro u hu
    have h1 := norm_scaledPath_independent_sub_le_explicit_gen (α := α) (T := T) (f := f)
      (Φ := flow.Φ) hf flow.characteristic hs hT hbpos hhpos hhle hbb hlpos hu z z₀
    have hD0 := m2IndependentDerivBound_nonneg_gen (α := α) (T := T) (f := f) hf
    calc ‖scaledPath b h (fun r z => independentPath flow.Φ s r z) u z -
          scaledPath b h (fun r z => independentPath flow.Φ s r z) u z₀‖
        ≤ m2IndependentDerivBound_gen (α := α) (T := T) (f := f) hf * ‖z - z₀‖ := h1
      _ ≤ m2IndependentDerivBound_gen (α := α) (T := T) (f := f) hf * 1 :=
          mul_le_mul_of_nonneg_left hdist hD0
      _ = m2IndependentDerivBound_gen (α := α) (T := T) (f := f) hf := by ring
  let F : ℝ → ℝ := fun u => predictionMAt row N lval flow.Φ s u zun (Z k)
  let G : ℝ → ℝ := fun u => 2 * predictionMAt row N lval flow.Φ s u (Z start) (Z k)
  have hFG : ∀ u ∈ Set.Icc (0 : ℝ) h, F u ≤ G u := by
    intro u hu
    have hp : predictionMAt row N lval flow.Φ s u zun (Z k) =
        predictionMScaled row N lval b h
          (scaledRelativePath b h
            (fun r z => independentPath flow.Φ s r z)
            (fun r z => independentPath flow.Φ s r z) u (z, w₂)) := by
      have h := predictionMAt_eq_scaled_ind row N lval flow.Φ s u b h hbpos.ne' hhpos.ne'
        (z, w₂)
      simpa [zun, hwun] using h
    have hq : predictionMAt row N lval flow.Φ s u (Z start) (Z k) =
        predictionMScaled row N lval b h
          (scaledRelativePath b h
            (fun r z => independentPath flow.Φ s r z)
            (fun r z => independentPath flow.Φ s r z) u (z₀, w₂)) := by
      have h := predictionMAt_eq_scaled_ind row N lval flow.Φ s u b h hbpos.ne' hhpos.ne'
        (z₀, w₂)
      simpa [hz₀un, hwun] using h
    have hclosep : ‖scaledRelativePath b h
          (fun r z => independentPath flow.Φ s r z)
          (fun r z => independentPath flow.Φ s r z) u (z, w₂) -
        scaledRelativePath b h
          (fun r z => independentPath flow.Φ s r z)
          (fun r z => independentPath flow.Φ s r z) u (z₀, w₂)‖ ≤
        m2IndependentDerivBound_gen (α := α) (T := T) (f := f) hf := by
      have hEq : scaledRelativePath b h
          (fun r z => independentPath flow.Φ s r z)
          (fun r z => independentPath flow.Φ s r z) u (z, w₂) -
        scaledRelativePath b h
          (fun r z => independentPath flow.Φ s r z)
          (fun r z => independentPath flow.Φ s r z) u (z₀, w₂) =
        scaledPath b h (fun r z => independentPath flow.Φ s r z) u z -
          scaledPath b h (fun r z => independentPath flow.Φ s r z) u z₀ := by
        simp [scaledRelativePath]
      rw [hEq]
      exact hind_dist u hu
    have hle := predictionMScaled_le_two_of_close row hd hrow hN hlpos hlh
      hclosep (by simpa [b, lval] using hfac)
    dsimp only [F, G]
    rw [hp, hq]
    exact hle
  have hFcont : ContinuousOn F (Set.Icc (0 : ℝ) h) :=
    continuousOn_predictionMAt_all flow.characteristic hs hT hhle row N lval hN hlpos
      zun (Z k)
  have hGcont : ContinuousOn G (Set.Icc (0 : ℝ) h) :=
    (continuousOn_predictionMAt_all flow.characteristic hs hT hhle row N lval hN hlpos
      (Z start) (Z k)).const_mul 2
  have hFint : IntervalIntegrable F volume (0 : ℝ) h := by
    have h' : ContinuousOn F (Set.uIcc (0 : ℝ) h) := by
      rw [Set.uIcc_of_le hhpos.le]; exact hFcont
    exact h'.intervalIntegrable
  have hGint : IntervalIntegrable G volume (0 : ℝ) h := by
    have h' : ContinuousOn G (Set.uIcc (0 : ℝ) h) := by
      rw [Set.uIcc_of_le hhpos.le]; exact hGcont
    exact h'.intervalIntegrable
  have hInt : ∫ u in (0 : ℝ)..h, F u ≤ ∫ u in (0 : ℝ)..h, G u :=
    intervalIntegral.integral_mono_on hhpos.le hFint hGint
      (fun u hu => hFG u hu)
  have hG_integral : ∫ u in (0 : ℝ)..h, G u =
      2 * ∫ u in (0 : ℝ)..h, predictionMAt row N lval flow.Φ s u (Z start) (Z k) := by
    simp only [G, intervalIntegral.integral_const_mul]
  have hHAt : predictionHAt row N lval flow.Φ s zun (Z k) =
      (h / (N : ℝ)) * ∫ u in (0 : ℝ)..h, F u := rfl
  have hHAt0 : predictionHAt row N lval flow.Φ s (Z start) (Z k) =
      (h / (N : ℝ)) *
        ∫ u in (0 : ℝ)..h, predictionMAt row N lval flow.Φ s u (Z start) (Z k) := rfl
  rw [hHAt, hHAt0]
  have hcoef : 0 ≤ h / (N : ℝ) := by positivity
  calc (h / (N : ℝ)) * ∫ u in (0 : ℝ)..h, F u
      ≤ (h / (N : ℝ)) * ∫ u in (0 : ℝ)..h, G u := by
        exact mul_le_mul_of_nonneg_left hInt hcoef
    _ = (h / (N : ℝ)) *
          (2 * ∫ u in (0 : ℝ)..h, predictionMAt row N lval flow.Φ s u (Z start) (Z k)) := by
        rw [hG_integral]
    _ = 2 * ((h / (N : ℝ)) *
          ∫ u in (0 : ℝ)..h, predictionMAt row N lval flow.Φ s u (Z start) (Z k)) := by ring

end RieszChaos.ProofsB.M2RadiusOne

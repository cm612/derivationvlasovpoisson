module
public import RepulsiveChaos.Restart.Repeated.Inner

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Measurability of the clamped visit indicator in the lag variable, for fixed marks. -/
lemma jInd_meas_lag {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {b M ball r : ℝ} (hb : b ∈ paddedWindow T pad)
    (hbM : b + M ∈ paddedWindow T pad) (hbM' : b ≤ b + M) (z z' : Phase) :
    Measurable (fun u' : ℝ => jInd φ b M ball r z z' u') := by
  have h : Measurable (Function.uncurry (fun (u' : ℝ) (z'' : Phase) => jInd φ b M ball r z z'' u')) :=
    jInd_meas (ball := ball) (r := r) hφ hb hbM hbM' z
  exact Measurable.of_uncurry_right h

/-- Pointwise bound of the shell visit: `0 ≤ I ≤ L r² + 2 r⁻¹ ∫_{[ls,L]} 1[…] du`. -/
lemma shellVisit_bounds {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : TransportsReference T pad f φ) (δ : ℝ) (N : ℕ) (late : Bool) {r ball b M : ℝ}
    (hN : 0 < (N:ℝ)) (hr : 0 < r) (hrL : r ≤ lagEnd δ N late) (hL : 0 < lagEnd δ N late)
    (hb : b ∈ paddedWindow T pad) (hbM : b + M ∈ paddedWindow T pad)
    (hls : 0 ≤ lagStart δ N late) (hsl : lagStart δ N late ≤ lagEnd δ N late)
    (hLM : lagEnd δ N late ≤ M) (z z' : Phase) :
    0 ≤ shellVisit δ N late r ball φ b z z' ∧
    shellVisit δ N late r ball φ b z z' ≤
      lagEnd δ N late * r^2 + 2 * r⁻¹ *
        ∫ u' in Icc (lagStart δ N late) (lagEnd δ N late), jInd φ b M ball r z z' u' := by
  have hbM' : b ≤ b + M := by linarith
  have hri : 0 ≤ r⁻¹ := (inv_pos.2 hr).le
  have hell1 : shellEll δ N late r ≤ 1 := by
    unfold shellEll; exact (div_le_one hL).2 hrL
  have hell0 : 0 ≤ shellEll δ N late r := by
    unfold shellEll; exact div_nonneg hr.le hL.le
  have hmass : shellMass δ N late r / N = lagEnd δ N late * r^2 := by
    unfold shellMass
    rw [div_eq_iff hN.ne']
    ring
  have hg0 : ∀ u : ℝ, 0 ≤ (if ‖relRefPos φ b u z z'‖ ≤ ball*r then
      shellEll δ N late r + min 1 (r + ‖relRefVel φ b u z z'‖) else 0) := by
    intro u
    by_cases h : ‖relRefPos φ b u z z'‖ ≤ ball*r
    · rw [if_pos h]
      exact add_nonneg hell0 (le_min zero_le_one (by positivity))
    · rw [if_neg h]
  have hgle : ∀ u ∈ Icc (lagStart δ N late) (lagEnd δ N late),
      (if ‖relRefPos φ b u z z'‖ ≤ ball*r then
        shellEll δ N late r + min 1 (r + ‖relRefVel φ b u z z'‖) else 0)
        ≤ 2 * jInd φ b M ball r z z' u := by
    intro u hu
    have hu0 : u ∈ Icc 0 M := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [jInd_eq_of_mem hu0]
    by_cases h : ‖(φ (b+u) b z).1 - (φ (b+u) b z').1‖ ≤ ball*r
    · rw [if_pos (show ‖relRefPos φ b u z z'‖ ≤ ball*r from h), if_pos h]
      have : min 1 (r + ‖relRefVel φ b u z z'‖) ≤ 1 := min_le_left _ _
      linarith
    · rw [if_neg (show ¬ ‖relRefPos φ b u z z'‖ ≤ ball*r from h), if_neg h]
      simp
  have hgint : Integrable (fun u => 2 * jInd φ b M ball r z z' u)
      (volume.restrict (Icc (lagStart δ N late) (lagEnd δ N late))) := by
    refine Integrable.const_mul ?_ 2
    refine Integrable.of_bound (C := 1)
      (jInd_meas_lag hφ.1 hb hbM hbM' z z').aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Icc).mono fun u _ => ?_)
    rw [Real.norm_eq_abs]; exact jInd_le_one z z' u
  have hmono : ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
      (if ‖relRefPos φ b u z z'‖ ≤ ball*r then
        shellEll δ N late r + min 1 (r + ‖relRefVel φ b u z z'‖) else 0)
      ≤ ∫ u in Icc (lagStart δ N late) (lagEnd δ N late), 2 * jInd φ b M ball r z z' u :=
    integral_mono_of_nonneg (ae_of_all _ hg0) hgint
      ((ae_restrict_mem measurableSet_Icc).mono fun u hu => hgle u hu)
  have hJ : ∫ u in Icc (lagStart δ N late) (lagEnd δ N late), 2 * jInd φ b M ball r z z' u =
      2 * ∫ u' in Icc (lagStart δ N late) (lagEnd δ N late), jInd φ b M ball r z z' u' :=
    integral_const_mul _ _
  have hgnn : 0 ≤ ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
      (if ‖relRefPos φ b u z z'‖ ≤ ball*r then
        shellEll δ N late r + min 1 (r + ‖relRefVel φ b u z z'‖) else 0) :=
    setIntegral_nonneg measurableSet_Icc (fun u _ => hg0 u)
  have hvis : shellVisit δ N late r ball φ b z z' = lagEnd δ N late * r^2 + r⁻¹ *
      ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
      (if ‖relRefPos φ b u z z'‖ ≤ ball*r then
        shellEll δ N late r + min 1 (r + ‖relRefVel φ b u z z'‖) else 0) := by
    unfold shellVisit
    rw [hmass]
  rw [hvis]
  constructor
  · exact add_nonneg (mul_nonneg hL.le (sq_nonneg r)) (mul_nonneg hri hgnn)
  · have h1 := mul_le_mul_of_nonneg_left (hmono.trans (le_of_eq hJ)) hri
    have e : 2 * r⁻¹ * ∫ u' in Icc (lagStart δ N late) (lagEnd δ N late), jInd φ b M ball r z z' u'
        = r⁻¹ * (2 * ∫ u' in Icc (lagStart δ N late) (lagEnd δ N late), jInd φ b M ball r z z' u') := by
      ring
    rw [e]
    linarith

end RepulsiveChaos

module

public import RieszChaos.ProofsB.VarSup.EncounterFlow

@[expose] public section

open Set

namespace RieszChaos.ProofsB

set_option maxHeartbeats 100000 in
/-- An encounter whose position and velocity at time `σ` are close to the model
remains within the stated position and velocity error bounds on `[0,t]`. -/
theorem varSup_encounter_stability {α t E : ℝ} {f : ℝ → Phase → ℝ}
    {X : ℝ → Phase → Phase}
    (hX : ∀ z, ∀ u ∈ Icc 0 t, HasDerivWithinAt (fun s => X s z)
      (vlasovField α f u (X u z)) (Icc 0 t) u)
    (hE : 0 ≤ E) (hb : ∀ s ∈ Icc 0 t, ∀ x : Pos, ‖rieszField α f s x‖ ≤ E)
    {θ δ r σ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hd : δ ≤ θ / 16) (hr : 0 < r)
    (hEt : E * t ≤ δ) (hσ : σ ∈ Icc 0 t) (z z' : Phase) (v v' e w : Pos)
    (hw : ‖v - v' - w‖ ≤ θ / 4) (hv : ‖(X σ z).2 - v‖ ≤ 2 * δ)
    (hv' : ‖(X σ z').2 - v'‖ ≤ 2 * δ)
    (hy : ‖(X σ z).1 - (X σ z').1 - r • e‖ ≤ 2 * δ * r)
    (s : ℝ) (hs : s ∈ Icc 0 t) :
    ‖(X s z).1 - (X s z').1 - (r • e + (s - σ) • w)‖ ≤ θ * (r + |s - σ|) ∧
      ‖(X s z).2 - v‖ ≤ 4 * δ ∧ ‖(X s z').2 - v'‖ ≤ 4 * δ := by
  obtain ⟨hVel, hPos⟩ := varSup_encounter_flow hX hE hb hs hσ z
  obtain ⟨hVel', hPos'⟩ := varSup_encounter_flow hX hE hb hs hσ z'
  have velocity_bound (q : Phase) (a : Pos)
      (hDrift : ‖(X s q).2 - (X σ q).2‖ ≤ E * t)
      (hMark : ‖(X σ q).2 - a‖ ≤ 2 * δ) : ‖(X s q).2 - a‖ ≤ 4 * δ := by
    have hTriangle : ‖(X s q).2 - a‖ ≤ ‖(X s q).2 - (X σ q).2‖ + ‖(X σ q).2 - a‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le ((X s q).2 - (X σ q).2) ((X σ q).2 - a)
    linarith
  refine ⟨?_, velocity_bound z v hVel hv, velocity_bound z' v' hVel' hv'⟩
  let err (q : Phase) := (X s q).1 - ((X σ q).1 + (s - σ) • (X σ q).2)
  let y := (X σ z).1 - (X σ z').1 - r • e
  let d := (X σ z).2 - (X σ z').2 - w
  have hRelative : ‖d‖ ≤ 4 * δ + θ / 4 := by
    have hSplit : d = ((X σ z).2 - v - ((X σ z').2 - v')) + (v - v' - w) := by
      dsimp [d]
      abel
    rw [hSplit]
    have hFirst := norm_sub_le ((X σ z).2 - v) ((X σ z').2 - v')
    have hSum := norm_add_le ((X σ z).2 - v - ((X σ z').2 - v')) (v - v' - w)
    linarith
  have hSplit : (X s z).1 - (X s z').1 - (r • e + (s - σ) • w) =
      (err z - err z' + y) + (s - σ) • d := by
    dsimp [err, y, d]
    simp only [smul_sub]
    abel
  have hErr : ‖err z - err z'‖ ≤ 2 * δ * |s - σ| := by
    have hTriangle := norm_sub_le (err z) (err z')
    have hBound := mul_le_mul_of_nonneg_right hEt (abs_nonneg (s - σ))
    change ‖err z‖ ≤ E * t * |s - σ| at hPos
    change ‖err z'‖ ≤ E * t * |s - σ| at hPos'
    linarith
  have hTime : ‖(s - σ) • d‖ ≤ |s - σ| * (4 * δ + θ / 4) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hRelative (abs_nonneg _)
  rw [hSplit]
  have hTriangle := norm_add_le (err z - err z' + y) ((s - σ) • d)
  have hTriangle' := norm_add_le (err z - err z') y
  change ‖y‖ ≤ 2 * δ * r at hy
  have hRadius := mul_le_mul_of_nonneg_right (show 2 * δ ≤ θ by linarith) hr.le
  have hSlope := mul_le_mul_of_nonneg_right
    (show 6 * δ + θ / 4 ≤ θ by linarith only [hd, hθ]) (abs_nonneg (s - σ))
  rw [mul_add]
  linarith

end RieszChaos.ProofsB

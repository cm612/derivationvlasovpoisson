module

public import RieszChaos.ProofsB.VarSup.EncounterStability
public import RieszChaos.ProofsB.VarSup.EncounterPullback

@[expose] public section

open Set

namespace RieszChaos.ProofsB

set_option maxHeartbeats 100000 in
/-- Membership in a crossing controls the two velocity errors and the separation error. -/
lemma varSup_crossing_bounds {X : ℝ → Phase → Phase} {v v' e : Pos} {δ r σ : ℝ}
    {p : Phase × Phase} (hp : p ∈ varSupCrossing X v v' e δ r σ) :
    ‖(X σ p.1).2 - v‖ ≤ δ ∧ ‖(X σ p.2).2 - v'‖ ≤ δ ∧
      ‖(X σ p.1).1 - (X σ p.2).1 - r • e‖ ≤ δ * r := by
  obtain ⟨_, hv, hy, hv'⟩ := hp
  refine ⟨hv, hv', ?_⟩
  change ‖(X σ p.2).1 - ((X σ p.1).1 - r • e)‖ ≤ δ * r at hy
  rw [show (X σ p.1).1 - (X σ p.2).1 - r • e =
    -((X σ p.2).1 - ((X σ p.1).1 - r • e)) by abel, norm_neg]
  exact hy

set_option maxHeartbeats 100000 in
/-- The same pair cannot belong to crossings whose times are separated by `20 * r`. -/
theorem varSup_crossing_disjoint {α t E : ℝ} {f : ℝ → Phase → ℝ}
    {X : ℝ → Phase → Phase}
    (hX : ∀ z, ∀ u ∈ Icc 0 t, HasDerivWithinAt (fun s => X s z)
      (vlasovField α f u (X u z)) (Icc 0 t) u)
    (hE : 0 ≤ E) (hb : ∀ s ∈ Icc 0 t, ∀ x : Pos, ‖rieszField α f s x‖ ≤ E)
    {θ δ r : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1 / 100) (hδ : 0 < δ) (hd : δ ≤ θ / 16)
    (hr : 0 < r) (hEt : E * t ≤ δ) (v v' e w : Pos) (hw : ‖v - v' - w‖ ≤ θ / 4)
    (hn : ‖w‖ = 2) :
    ∀ σ ∈ Icc 0 t, ∀ σ' ∈ Icc 0 t, 20 * r ≤ |σ - σ'| →
      Disjoint (varSupCrossing X v v' e δ r σ) (varSupCrossing X v v' e δ r σ') := by
  intro σ hσ σ' hσ' hSep
  rw [Set.disjoint_left]
  intro p hp hp'
  obtain ⟨hv, hv', hy⟩ := varSup_crossing_bounds hp
  obtain ⟨_, _, hy'⟩ := varSup_crossing_bounds hp'
  have hδle : δ ≤ 2 * δ := by linarith
  have hModel := (varSup_encounter_stability hX hE hb hθ hδ hd hr hEt hσ p.1 p.2 v v' e w hw
    (hv.trans hδle) (hv'.trans hδle) (hy.trans (mul_le_mul_of_nonneg_right hδle hr.le)) σ' hσ').1
  let y := (X σ' p.1).1 - (X σ' p.2).1
  let drift := (σ' - σ) • w
  change ‖y - r • e‖ ≤ δ * r at hy'
  change ‖y - (r • e + drift)‖ ≤ θ * (r + |σ' - σ|) at hModel
  have hTri := norm_sub_le (y - r • e) (y - (r • e + drift))
  rw [show (y - r • e) - (y - (r • e + drift)) = drift by abel] at hTri
  have hDrift : ‖drift‖ = 2 * |σ' - σ| := by
    rw [show drift = (σ' - σ) • w by rfl, norm_smul, Real.norm_eq_abs, hn, mul_comm]
  rw [hDrift] at hTri
  rw [abs_sub_comm σ σ'] at hSep
  have hδr := mul_le_mul_of_nonneg_right (show δ ≤ 1 by linarith) hr.le
  have hθtime := mul_le_mul_of_nonneg_right ht (add_nonneg hr.le (abs_nonneg (σ' - σ)))
  linarith

end RieszChaos.ProofsB

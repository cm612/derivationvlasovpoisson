module

public import RieszChaos.ProofsB.VarSup.EncounterWindow
public import RieszChaos.ProofsB.VarSup.EncounterSeparated

@[expose] public section

open Set

namespace RieszChaos.ProofsB

set_option maxHeartbeats 100000 in
/-- Perturbing both initial phases by at most `ε` preserves the encounter estimates
when their combined displacement at the crossing is at most `δ * r`. -/
theorem varSup_crossing_perturb {d : VarSupDirections} {α t E S B c F : ℝ}
    {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (H : VarSupWindow d α t E S B c F f Φ) {r σ ε : ℝ} (hr : r ∈ Ioc 0 1)
    (hσ : σ ∈ Icc 0 t) (hε : 2 * B * ε ≤ d.δ * r) {p : Phase × Phase}
    (hp : p ∈ varSupCrossing (fun s => Φ s 0) d.v d.v' d.e d.δ r σ)
    {z z' : Phase} (hz : dist z p.1 ≤ ε) (hz' : dist z' p.2 ≤ ε) :
    ∀ s ∈ Icc 0 t,
      ‖(Φ s 0 z).1 - (Φ s 0 z').1 - (r • d.e + (s - σ) • d.w)‖ ≤ d.θ * (r + |s - σ|) ∧
        ‖(Φ s 0 z).2 - d.v‖ ≤ 4 * d.δ ∧ ‖(Φ s 0 z').2 - d.v'‖ ≤ 4 * d.δ := by
  obtain ⟨hv, hv', hy⟩ := varSup_crossing_bounds hp
  have hB : 0 ≤ B := zero_le_one.trans H.hB
  have hMove (q a : Phase) (hq : dist q a ≤ ε) :
      ‖(Φ σ 0 q).1 - (Φ σ 0 a).1‖ ≤ B * ε ∧
        ‖(Φ σ 0 q).2 - (Φ σ 0 a).2‖ ≤ B * ε := by
    have hDist := (H.lip σ hσ q a).trans (mul_le_mul_of_nonneg_left hq hB)
    rw [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_le_iff] at hDist
    exact hDist
  obtain ⟨hx, hu⟩ := hMove z p.1 hz
  obtain ⟨hx', hu'⟩ := hMove z' p.2 hz'
  have hScale : d.δ * r ≤ d.δ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hr.2 d.hδ.le
  have hVelocity (q a : Phase) (v : Pos)
      (hu : ‖(Φ σ 0 q).2 - (Φ σ 0 a).2‖ ≤ B * ε)
      (hv : ‖(Φ σ 0 a).2 - v‖ ≤ d.δ) : ‖(Φ σ 0 q).2 - v‖ ≤ 2 * d.δ := by
    have hTri := norm_add_le ((Φ σ 0 q).2 - (Φ σ 0 a).2) ((Φ σ 0 a).2 - v)
    rw [sub_add_sub_cancel] at hTri
    linarith only [hTri, hu, hv, hε, hScale, d.hδ]
  have hPosition : ‖(Φ σ 0 z).1 - (Φ σ 0 z').1 - r • d.e‖ ≤ 2 * d.δ * r := by
    let a := (Φ σ 0 z).1 - (Φ σ 0 p.1).1
    let b := (Φ σ 0 z').1 - (Φ σ 0 p.2).1
    let y := (Φ σ 0 p.1).1 - (Φ σ 0 p.2).1 - r • d.e
    have hSplit : (Φ σ 0 z).1 - (Φ σ 0 z').1 - r • d.e = (a - b) + y := by
      dsimp [a, b, y]
      abel
    rw [hSplit]
    have hTri := norm_add_le (a - b) y
    have hDiff := norm_sub_le a b
    change ‖a‖ ≤ B * ε at hx
    change ‖b‖ ≤ B * ε at hx'
    change ‖y‖ ≤ d.δ * r at hy
    linarith
  exact varSup_encounter_stability (X := fun s => Φ s 0) H.deriv H.hE H.field
    d.hθ d.hδ d.hd hr.1 H.hEt hσ z z' d.v d.v' d.e d.w d.hdiff
    (hVelocity z p.1 d.v hu hv) (hVelocity z' p.2 d.v' hu' hv') hPosition

end RieszChaos.ProofsB

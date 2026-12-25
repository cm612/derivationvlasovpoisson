module
public import ChaosF.Section7.Proofs.CurShiftFrozenProbe
public import ChaosF.Section7.Proofs.ArrProbeMesh

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- A tube visit on a frozen-shift path has quadratic offset volume.
The time set depends only on the coarse marks, and the time modulus
is imposed on the selected offset, not on nearby arbitrary curves. -/
theorem cur_shift_frozen_grid {F : Pred} {N : ℕ} (s b : ℝ) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2) (hτ : 2*scTau N≤1/2)
    (hb : b≤F.θ) (z : Phase) (u : ℝ→Pos) (r w K κ : ℝ)
    (hr : 0<r) (hrR : r≤scRf N) (hw : 0<w) (hK : 0≤K) (hκ : 0≤κ)
    (S : Set ℝ) (hS : S⊆Icc s b) (hdiam : ∀ t∈S,∀ v∈S,|t-v|≤100*scRf N/w) :
    let X := fun (x : Pos) t=>(F.E.φ t s (z.1-scRf N • x,z.2)).1+u t
    volume {x : Pos | (∀ t∈Icc s b,∀ t'∈Icc s b,‖X x t-X x t'‖≤K*w*|t-t'|) ∧
      ∃ t∈S,‖X x t‖≤κ*r}≤ENNReal.ofReal ((202*(4*Real.pi/3)*(4*(K+κ))^3)*(r/scRf N)^2) := by
  intro X
  have hR : 0<scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N from by have := hF.two; omega)) _
  obtain ⟨G,hcard,hG,hcover⟩ := arr_probe_time_mesh hw hR hr hrR S hS hdiam
  let A := fun t : ℝ=>{x : Pos | ‖X x t‖≤(K+κ)*r}
  have hsub : {x : Pos | (∀ t∈Icc s b,∀ t'∈Icc s b,‖X x t-X x t'‖≤K*w*|t-t'|) ∧
      ∃ t∈S,‖X x t‖≤κ*r}⊆⋃ t∈G,A t := by
    rintro x ⟨hm,hv⟩
    obtain ⟨t,ht,hx⟩ := arr_probe_mesh_cover hw hK S hS G hG hcover (X x) hm hv
    exact mem_iUnion₂.mpr ⟨t,ht,hx⟩
  let C := (4*Real.pi/3)*(4*(K+κ))^3
  have hC : 0≤C := by unfold C; positivity [Real.pi_pos]
  have hcap (t : ℝ) (ht : t∈G) : volume (A t)≤ENNReal.ofReal (C*(r/scRf N)^3) :=
    (cur_shift_frozen_probe_volume s t P Bs T pad Cf cf hF hexp hτ
      ⟨(hG t ht).1,(hG t ht).2.trans hb⟩ z (u t) ((K+κ)*r) (by positivity)).trans_eq (by congr 1; unfold C; ring)
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le G A).trans ?_)
  calc
    _ ≤ ∑ t∈G,ENNReal.ofReal (C*(r/scRf N)^3) := Finset.sum_le_sum hcap
    _ = ENNReal.ofReal ((G.card:ℝ)*(C*(r/scRf N)^3)) := by
      rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((202*scRf N/r)*(C*(r/scRf N)^3)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (by positivity))
    _ = _ := by congr 1; unfold C; field_simp

end ChaosF.Proofs

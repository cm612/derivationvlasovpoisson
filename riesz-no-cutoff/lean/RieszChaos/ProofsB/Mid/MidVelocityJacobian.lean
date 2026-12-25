module

public import RieszChaos.ProofsB.Mid.MidVariation
public import RieszChaos.ProofsB.MshPairPhi

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Actual single characteristic derivatives in the starting velocity:
position costs O(u), velocity O(1), uniformly even for unbounded
absolute velocities. Derived from the checked co-moving variation. -/
theorem mid_velocity_jacobian {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈profileTimeInterval T,∀ u : ℝ,0≤u→u≤1→s+u≤T+1→∀ x v : Pos,
      ‖fderiv ℝ (fun v : Pos=>(Φ (s+u) s (x,v)).1) v‖≤C*u ∧
      ‖fderiv ℝ (fun v : Pos=>(Φ (s+u) s (x,v)).2) v‖≤C := by
  obtain ⟨K,hK,H⟩ := mid_single_velocity_variation hbase hframe
  let C := 1+K
  have hC : 0≤C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro s hs u hu hu1 hT x v
  let X (v : Pos) := (Φ (s+u) s (x,v)).1
  let V (v : Pos) := (Φ (s+u) s (x,v)).2
  have ht : s+u∈Icc s (T+1) := ⟨by linarith,hT⟩
  let Kx : ℝ≥0 := (C*u).toNNReal
  let Kv : ℝ≥0 := C.toNNReal
  have hx : (Kx:ℝ)=C*u := Real.coe_toNNReal _ (by positivity)
  have hv : (Kv:ℝ)=C := Real.coe_toNNReal _ hC
  have hux3 : u^3≤u := by nlinarith [sq_nonneg u,mul_nonneg hu (sub_nonneg.mpr hu1)]
  have hux2 : u^2≤1 := by nlinarith
  have hX : LipschitzWith Kx X := LipschitzWith.of_dist_le_mul (fun v' v=>by
    rw [hx,dist_eq_norm,dist_eq_norm]
    have H' := (H s hs (s+u) ht x v (v'-v)).1
    rw [add_sub_cancel_left,show v+(v'-v)=v' by abel] at H'
    change ‖X v'-X v-u•(v'-v)‖≤K*u^3*‖v'-v‖ at H'
    have H'' := norm_add_le (X v'-X v-u•(v'-v)) (u•(v'-v))
    rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg hu] at H''
    calc ‖X v'-X v‖≤K*u^3*‖v'-v‖+u*‖v'-v‖ := H''.trans (add_le_add H' le_rfl)
      _ ≤ K*u*‖v'-v‖+u*‖v'-v‖ := add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hux3 hK)  (norm_nonneg _)) le_rfl
      _ = C*u*‖v'-v‖ := by unfold C; ring)
  have hV : LipschitzWith Kv V := LipschitzWith.of_dist_le_mul (fun v' v=>by
    rw [hv,dist_eq_norm,dist_eq_norm]
    have H' := (H s hs (s+u) ht x v (v'-v)).2
    rw [add_sub_cancel_left,show v+(v'-v)=v' by abel] at H'
    change ‖V v'-V v-(v'-v)‖≤K*u^2*‖v'-v‖ at H'
    have H'' := norm_add_le (V v'-V v-(v'-v)) (v'-v)
    rw [sub_add_cancel] at H''
    calc ‖V v'-V v‖≤K*u^2*‖v'-v‖+‖v'-v‖ := H''.trans (add_le_add H' le_rfl)
      _ ≤ K*1*‖v'-v‖+‖v'-v‖ := add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hux2 hK)  (norm_nonneg _)) le_rfl
      _ = C*‖v'-v‖ := by unfold C; ring)
  exact ⟨(norm_fderiv_le_of_lipschitz ℝ hX).trans_eq hx,(norm_fderiv_le_of_lipschitz ℝ hV).trans_eq hv⟩

end RieszChaos.ProofsB

module
public import RieszChaos.ProofsB.Cut.TriBallistic
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped NNReal

/- A velocity change at the initial point matches the target position at
a short positive time, with a quantitative bound for that change. -/
set_option maxHeartbeats 550000 in
theorem cut_sym_endpoint {u : ℝ} (hu : 0 < u) (X : Pos → Pos)
    (hX : ∀ v w, ‖X v - X w - u • (v-w)‖ ≤ (u/2)*‖v-w‖)
    (v y : Pos) : ∃ w : Pos, X w = y ∧ ‖w-v‖ ≤ (2/u)*‖X v-y‖ := by
  let G := fun w => w - u⁻¹ • (X w - y)
  have hg (a b : Pos) : ‖G a-G b‖ ≤ (1/2:ℝ)*‖a-b‖ := by
    have he : G a-G b = - (u⁻¹ • (X a-X b-u • (a-b))) := by
      unfold G
      rw [smul_sub,smul_sub,smul_sub,inv_smul_smul₀ hu.ne',smul_sub]
      abel
    rw [he,norm_neg,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ u⁻¹)]
    refine (mul_le_mul_of_nonneg_left (hX a b) (by positivity : 0 ≤ u⁻¹)).trans_eq ?_
    field_simp
  have hG : ContractingWith (1/2 : ℝ≥0) G := by
    refine ⟨by norm_num,lipschitzWith_iff_norm_sub_le.mpr ?_⟩
    intro a b
    simpa using hg a b
  let w := ContractingWith.fixedPoint G hG
  have hw : G w = w := hG.fixedPoint_isFixedPt
  have he : X w = y := by
    have h : u⁻¹ • (X w-y) = 0 := sub_eq_self.mp hw
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left (inv_ne_zero hu.ne'))
  refine ⟨w,he,?_⟩
  have hd := dist_triangle (G w) (G v) v
  simp only [dist_eq_norm] at hd
  rw [hw] at hd
  have ht : ‖G v-v‖ = u⁻¹ * ‖X v-y‖ := by
    unfold G
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ u⁻¹)]
  rw [ht] at hd
  have hg' := hg w v
  rw [hw] at hg'
  rw [div_eq_mul_inv]
  linarith

end RieszChaos.ProofsB

module

public import RieszChaos.ProofsB.VarSup.TiltMass
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology Metric

set_option maxHeartbeats 150000 in
/-- The normalization and the pointwise tilt each contribute at most the
supremum distance between the two perturbations. -/
theorem varSup_log_distance (L : ℝ) (u v : BoundedContinuousFunction Phase ℝ) (z : Phase) :
    |Real.log (varSupDatum L u z) - Real.log (varSupDatum L v z)| ≤ 2 * ‖u - v‖ := by
  let Z (w : BoundedContinuousFunction Phase ℝ) := ∫ x, varSupTilt L w x
  have hmass (w : BoundedContinuousFunction Phase ℝ) :
      Integrable (varSupTilt L w) ∧ 0 < Z w := by
    obtain ⟨hi, hp, _⟩ := varSup_tilt_mass L w.continuous (fun x => by
      simpa only [Real.norm_eq_abs] using w.norm_coe_le_norm x)
    exact ⟨hi, hp⟩
  have hpoint (w₁ w₂ : BoundedContinuousFunction Phase ℝ) (x : Phase) :
      |w₁ x - w₂ x| ≤ ‖w₁ - w₂‖ := by
    simpa only [BoundedContinuousFunction.sub_apply, Real.norm_eq_abs] using
      (w₁ - w₂).norm_coe_le_norm x
  have hZ (w₁ w₂ : BoundedContinuousFunction Phase ℝ) :
      Real.log (Z w₁) ≤ ‖w₁ - w₂‖ + Real.log (Z w₂) := by
    have hbound : Z w₁ ≤ Real.exp ‖w₁ - w₂‖ * Z w₂ := by
      unfold Z
      rw [← integral_const_mul]
      refine integral_mono (hmass w₁).1 ((hmass w₂).1.const_mul _) fun x => ?_
      rw [varSupTilt, varSupTilt, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [(le_abs_self _).trans (hpoint w₁ w₂ x)])
    have hlog := Real.log_le_log (hmass w₁).2 hbound
    simpa only [Real.log_mul (Real.exp_ne_zero _) (hmass w₂).2.ne', Real.log_exp] using hlog
  have hZdist : |Real.log (Z u) - Real.log (Z v)| ≤ ‖u - v‖ := by
    have hvu := hZ v u
    rw [norm_sub_rev v u] at hvu
    exact abs_le.mpr ⟨by linarith, by linarith [hZ u v]⟩
  have hformula (w : BoundedContinuousFunction Phase ℝ) :
      Real.log (varSupDatum L w z) =
        -japaneseBracket z + Real.sin (L * (velocity z) 0) + w z - Real.log (Z w) := by
    change Real.log (Real.exp _ / Z w) = _
    rw [Real.log_div (Real.exp_ne_zero _) (hmass w).2.ne', Real.log_exp]
  rw [hformula u, hformula v]
  have he : -japaneseBracket z + Real.sin (L * (velocity z) 0) + u z - Real.log (Z u) -
      (-japaneseBracket z + Real.sin (L * (velocity z) 0) + v z - Real.log (Z v)) =
      (u z - v z) - (Real.log (Z u) - Real.log (Z v)) := by ring
  rw [he]
  have htri := abs_sub_le (u z - v z) 0 (Real.log (Z u) - Real.log (Z v))
  simp only [sub_zero, zero_sub, abs_neg] at htri
  linarith [hpoint u v z, hZdist]

set_option maxHeartbeats 150000 in
/-- Uniform log stability transfers continuity of the total bounded
initial perturbation to joint parameter/phase continuity of any
selected genuine profile. This avoids a measurable-choice theorem. -/
theorem varSup_joint_family_continuity {Ω : Type*} [TopologicalSpace Ω]
    (u : Ω→BoundedContinuousFunction Phase ℝ) (hu : Continuous u)
    (f : Ω→Phase→ℝ) (hp : ∀ ω z,0<f ω z) (hf : ∀ ω,Continuous (f ω))
    {C : ℝ} (hC : 0≤C)
    (hLip : ∀ ω ω' z,|Real.log (f ω z)-Real.log (f ω' z)|≤C*‖u ω-u ω'‖) :
    Continuous (fun p : Ω×Phase=>f p.1 p.2) := by
  have hlog : Continuous (fun p : Ω×Phase=>Real.log (f p.1 p.2)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hU : Tendsto (fun q : Ω×Phase=>‖u q.1-u p.1‖) (𝓝 p) (𝓝 0) := by
      have H : Tendsto (fun q : Ω×Phase=>u q.1-u p.1) (𝓝 p) (𝓝 (u p.1-u p.1)) :=
        ((hu.comp continuous_fst).continuousAt (x:=p)).sub (tendsto_const_nhds : Tendsto (fun _ : Ω×Phase=>u p.1) (𝓝 p) (𝓝 (u p.1)))
      simpa using H.norm
    have hZ : ContinuousAt (fun q : Ω×Phase=>Real.log (f p.1 q.2)) p :=
      (((hf p.1).log (fun z=>(hp p.1 z).ne')).comp continuous_snd).continuousAt
    rw [ContinuousAt,Metric.tendsto_nhds]
    intro ε hε
    have hε' : 0<ε/(2*(C+1)) := by positivity
    filter_upwards [hU.eventually (gt_mem_nhds hε'),(Metric.tendsto_nhds.mp hZ (ε/2) (by positivity))] with q hq hz
    rw [dist_eq_norm,Real.norm_eq_abs] at hz ⊢
    have h1 : C*‖u q.1-u p.1‖<ε/2 := by
      have H := (lt_div_iff₀ (by positivity : 0<2*(C+1))).mp hq
      nlinarith [norm_nonneg (u q.1-u p.1)]
    exact (abs_sub_le (Real.log (f q.1 q.2)) (Real.log (f p.1 q.2)) (Real.log (f p.1 p.2))).trans_lt
      (by linarith [hLip q.1 p.1 q.2])
  exact (Real.continuous_exp.comp hlog).congr fun p=>Real.exp_log (hp p.1 p.2)

end RieszChaos.ProofsB

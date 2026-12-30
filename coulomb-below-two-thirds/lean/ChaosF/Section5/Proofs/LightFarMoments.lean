module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.LightFarShells

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal

/-- The first and second conditional moments of each compact
shell response at an arbitrary spatial point. This uses the
transported reference law, not a free-flight approximation. -/
theorem light_far_shell_moments {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) {N : ℕ} (hε : 0 < E.ε N) {h b u : ℝ} (hh : 0 < h)
    (hb : b∈paddedWindow E.T pad) (hu : u∈paddedWindow E.T pad)
    (k : ℕ) (hy : h ≤ lightFarRadius k) (x : Pos) :
    let y := lightFarRadius k
    let A := fun z : Phase=>charge N • lightFarShell χ (E.K N) h k (x-(E.φ u b z).1)
    let C := (Cf*∫ v : Pos,Real.exp (-(cf*‖v‖)))*RepulsiveChaos.spatialBallConstant
    Measurable A ∧ (∀ z,‖A z‖ ≤ 4*charge N/y^2) ∧
      (∫ z,‖A z‖ ∂(RepulsiveChaos.markLaw E.f b)) ≤ 32*C*charge N*y ∧
      (∫ z,‖A z‖^2 ∂(RepulsiveChaos.markLaw E.f b)) ≤ 128*C*charge N^2/y := by
  intro y A C
  have hy0 : 0 < y := light_far_radius_pos k
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hK := pointwise_core_cont hE.cut hε
  have hKr (r : ℝ) : Continuous (radialForce χ (E.K N) r) := (hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hK
  have hShell : Continuous (lightFarShell χ (E.K N) h k) := (hKr _).sub (hKr _)
  have hF : Measurable A := by
    have he : Continuous (fun z : Phase=>charge N • lightFarShell χ (E.K N) h k (x-(E.φ u b z).1)) :=
      ((hShell.comp ((continuous_const : Continuous (fun _ : Phase=>x)).sub (im_slice_cont hE.flow hb hu).fst)).const_smul (charge N))
    exact he.measurable
  have hAb (z : Phase) : ‖A z‖ ≤ 4*charge N/y^2 := by
    unfold A
    rw [norm_smul,Real.norm_of_nonneg hq]
    exact (mul_le_mul_of_nonneg_left (light_far_shell_bound hχ hE.cut hε hh k hy _).1 hq).trans_eq (by ring)
  let W := fun z : Phase=>charge N • lightFarShell χ (E.K N) h k (x-z.1)
  have hW : Measurable W := by
    have he : Continuous (fun z : Phase=>charge N • lightFarShell χ (E.K N) h k (x-z.1)) :=
      ((hShell.comp ((continuous_const : Continuous (fun _ : Phase=>x)).sub continuous_fst)).const_smul (charge N))
    exact he.measurable
  let μ := RepulsiveChaos.markLaw E.f u
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData u hu).1
  let S := {z : Phase|‖x-z.1‖ ≤ 2*y}
  have hSm : MeasurableSet S := measurableSet_le (continuous_const.sub continuous_fst).norm.measurable measurable_const
  have hS : μ.real S ≤ C*(2*y)^3 := by
    have he := dns_repulsive_position_mass hE.data.toDensData hu x (2*y) (by positivity)
    unfold Measure.real
    have hC0 : 0 ≤ C := by unfold C; exact mul_nonneg (mul_nonneg hE.data.C_pos.le (integral_nonneg fun _=>Real.exp_nonneg _)) (by unfold RepulsiveChaos.spatialBallConstant; positivity)
    change μ S ≤ ENNReal.ofReal (C*(2*y)^3) at he
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal (by positivity : 0 ≤ C*(2*y)^3))
  have hWnorm (z : Phase) : ‖W z‖ ≤ S.indicator (fun _=>4*charge N/y^2) z := by
    by_cases hz : z∈S
    · rw [indicator_of_mem hz]
      unfold W
      rw [norm_smul,Real.norm_of_nonneg hq]
      exact (mul_le_mul_of_nonneg_left (light_far_shell_bound hχ hE.cut hε hh k hy _).1 hq).trans_eq (by ring)
    · rw [indicator_of_notMem hz]
      have hz' : 2*y ≤ ‖x-z.1‖ := (not_le.mp hz).le
      unfold W Env.K
      rw [(light_far_shell_bound hχ hE.cut hε hh k hy (x-z.1)).2 hz',smul_zero,norm_zero]
  have hWsq (z : Phase) : ‖W z‖^2 ≤ S.indicator (fun _=>(4*charge N/y^2)^2) z := by
    by_cases hz : z∈S
    · rw [indicator_of_mem hz]
      have he := hWnorm z
      rw [indicator_of_mem hz] at he
      exact pow_le_pow_left₀ (norm_nonneg _) he 2
    · rw [indicator_of_notMem hz]
      have he := hWnorm z
      rw [indicator_of_notMem hz] at he
      have h0 := le_antisymm he (norm_nonneg _)
      simp [h0]
  have hL1 : (∫ z,‖W z‖ ∂μ) ≤ 32*C*charge N*y := by
    calc
      _ ≤ ∫ z,S.indicator (fun _=>4*charge N/y^2) z ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _=>norm_nonneg _) ((integrable_const _).indicator hSm) (ae_of_all _ hWnorm)
      _ = μ.real S*(4*charge N/y^2) := by rw [integral_indicator hSm,setIntegral_const,smul_eq_mul]
      _ ≤ C*(2*y)^3*(4*charge N/y^2) := mul_le_mul_of_nonneg_right hS (by positivity)
      _ = _ := by field_simp [hy0.ne']; ring
  have hL2 : (∫ z,‖W z‖^2 ∂μ) ≤ 128*C*charge N^2/y := by
    calc
      _ ≤ ∫ z,S.indicator (fun _=>(4*charge N/y^2)^2) z ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _) ((integrable_const _).indicator hSm) (ae_of_all _ hWsq)
      _ = μ.real S*(4*charge N/y^2)^2 := by rw [integral_indicator hSm,setIntegral_const,smul_eq_mul]
      _ ≤ C*(2*y)^3*(4*charge N/y^2)^2 := mul_le_mul_of_nonneg_right hS (sq_nonneg _)
      _ = _ := by field_simp [hy0.ne']; ring
  refine ⟨hF,hAb,?_,?_⟩
  · change (∫ z,‖W (E.φ u b z)‖ ∂(RepulsiveChaos.markLaw E.f b)) ≤ _
    rw [im_transport hE.data hE.flow hb hu hW.norm]
    exact hL1
  · change (∫ z,‖W (E.φ u b z)‖^2 ∂(RepulsiveChaos.markLaw E.f b)) ≤ _
    rw [im_transport hE.data hE.flow hb hu (hW.norm.pow_const 2)]
    exact hL2

end ChaosF.Proofs

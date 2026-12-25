module

public import ChaosF.Section7.Proofs.OutImpDiscard
public import ChaosF.Section2.Proofs.ImpRow

/-! # Individual large impulses and their total on an isolated row -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset S7

theorem out_imp_pair (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (pad Cf cf : ℝ) (hCf : 0<Cf) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2≤N → ∀ I : Step N, I.Scales → ∀ E : Env, E.Good pad Cf cf →
      I.InTime E.T → ∀ b : Bool, ∀ c ∈ Icc I.a I.b, ∀ e ∈ Icc I.a I.b, c ≤ e →
      ∀ z w : Phase,
                    let y := max (scD N) (I.pr E b z w)
                    let u := max (y / I.h) ‖z.2-w.2‖
                    ‖im_UI χ E.ζ (E.ε N) (scD N) (charge N) E.φ (I.from' b) c e z w‖ ≤
                      512 * (charge N / (y*u)) := by
  obtain ⟨n,h⟩ := out_imp_dwell pad Cf cf hCf
  refine ⟨n,?_⟩
  intro N hn hN I hs E hE ht b c hc e he hce z w y u
  obtain ⟨_,_,hd,_,hdD⟩ := miss_step_scales I hN hs
  have hD := hd.trans_le hdD
  have hε : 0<E.ε N := by unfold Env.ε coreRadius; positivity
  have hq : 0≤charge N := by unfold charge; positivity
  let X := fun v => (I.path E b v z).1 - (I.path E b v w).1
  let g := fun v => charge N / (max (scD N) ‖X v‖)^2
  have hw := miss_padded hE ht
  have hint := ir_int_kernel hχ hE.cut hE.flow (hw (miss_from_mem ht b)) (hw ⟨le_rfl,ht.order⟩)
    (hw ⟨ht.order,le_rfl⟩) hε hD (charge N) z w
  have hg : ContinuousOn g (Icc I.a I.b) := by
    have hcX : ContinuousOn X (Icc I.a I.b) :=
      (ratio_path_cont I E hE ht b z).fst.sub (ratio_path_cont I E hE ht b w).fst
    exact continuousOn_const.div ((continuousOn_const.sup' hcX.norm).pow 2)
      (fun v _ => (pow_pos (hD.trans_le (le_max_left _ _)) 2).ne')
  unfold im_UI
  refine (intervalIntegral.norm_integral_le_integral_norm hce).trans
    ((intervalIntegral.integral_mono_interval hc.1 hce he.2
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) hint.norm).trans ?_)
  refine (intervalIntegral.integral_mono_on ht.order hint.norm
    ((continuousOn_const.mul hg).intervalIntegrable_of_Icc ht.order) (g:=fun v => 16 * g v) ?_).trans ?_
  · intro v hv
    rw [norm_smul,Real.norm_of_nonneg hq]
    change charge N * ‖outForce χ E.ζ (E.ε N) (scD N) (X v)‖ ≤ 16 * g v
    have hxt := xt_out_le hχ hE.cut hε hD (X v)
    unfold g
    rcases le_total ‖X v‖ (scD N) with hx|hx
    · rw [max_eq_left hx]
      exact (mul_le_mul_of_nonneg_left hxt.2 hq).trans_eq (by ring)
    · rw [max_eq_right hx]
      exact (mul_le_mul_of_nonneg_left hxt.1 hq).trans
        (by rw [← div_eq_mul_inv]; exact le_mul_of_one_le_left (by positivity) (by norm_num))
  · rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (h N hn hN I hs _ hdD E hE ht b z w)
      (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by unfold u y; ring)
end ChaosF.Proofs

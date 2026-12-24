module
public import ChaosF.Section6.Proofs.InitialWorkMoments
public import ChaosF.Section6.Proofs.InitialConditional
public import ChaosF.Section6.Proofs.PriceSelected

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def initialAbs {N n : ℕ} (F : Pred) (s a b : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) : ℝ :=
  ∑ e, |F.mult s (shift Zh ξ) (M e).1 (M e).2 * F.work s (shift Zh ξ) (Icc a b) (M e).1 (M e).2|

theorem initial_J_nonneg {F : Pred} {N : ℕ} (s A : ℝ) (Z : Config N) (J : Set ℝ) (i j : Fin N) :
    0 ≤ F.Jw s Z A J i j := by
  unfold Pred.Jw
  apply mul_nonneg
  · unfold charge scRho scRf powScale
    positivity
  · apply integral_nonneg
    intro t
    change 0 ≤ (if ‖(F.rel s Z i j t).1‖ ≤ A*scRf N then min 1 ‖(F.rel s Z i j F.α).2‖ else 0)
    split_ifs <;> positivity

set_option maxHeartbeats 800000 in
theorem initial_abs_tail (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N →
      F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (n : ℕ) (M : Fin n → Fin N × Fin N),
      IsMatching M → (∀ e, F.Cand s Zh A (Icc F.α F.θ) (M e).1 (M e).2) →
      (∀ e, ‖(Zh (M e).1).2‖ ≤ logScale N^2 ∧ ‖(Zh (M e).2).2‖ ≤ logScale N^2) →
      ∀ (a b : ℝ), s ≤ a → a ≤ b → b ≤ F.θ → ∀ t : ℝ,
      (Measure.pi fun l => F.offLaw N s (Zh l))
        {ξ | K*sStar2 F.E N*t + 2*C*logScale N^2*∑ e, F.Jw s Zh (A+1) (F.hor N) (M e).1 (M e).2 ≤
          initialAbs F s a b Zh M ξ} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  obtain ⟨C,hC,N₁,hmom⟩ := initial_work_moments P hP Bs T pad Cf cf A hA
  obtain ⟨K,hK,N₂,hcap⟩ := not_candidate_proof P hP Bs T pad Cf cf A hA
  obtain ⟨_,_,N₃,hdens⟩ := offset_density_proof P hP Bs T pad Cf cf
  refine ⟨C,K,hC,hK,max N₁ (max N₂ N₃),?_⟩
  intro F N s hN h Zh n M hM hCand hspeed a b ha hab hb t
  have hp : F.P.Ok := h.prof ▸ hP
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := h.two; omega)
  have hv : 0 < K*sStar2 F.E N := by unfold sStar2 charge Env.ε coreRadius; positivity
  obtain ⟨_,hpOff,hunit,_⟩ := hdens F N s (by omega) h
  letI (l : Fin N) : IsProbabilityMeasure (F.offLaw N s (Zh l)) := hpOff _
  let v := K*sStar2 F.E N
  let r := fun e => C*logScale N^2*F.Jw s Zh (A+1) (F.hor N) (M e).1 (M e).2
  have hr (e : Fin n) : 0 ≤ r e := by unfold r; exact mul_nonneg (by positivity) (initial_J_nonneg ..)
  let B : Set (Fin N → Pos) := {ξ | v*t+2*(∑ e, r e) ≤ initialAbs F s a b Zh M ξ}
  have hshift : Measurable (shift Zh) := by
    apply Measurable.of_eval
    intro l
    exact (measurable_const.sub ((measurable_const (a := scRf N)).smul (measurable_pi_apply l))).prodMk measurable_const
  have hmeas (e : Fin n) : Measurable (fun Z : Config N =>
      |F.mult s Z (M e).1 (M e).2*F.work s Z (Icc a b) (M e).1 (M e).2|) :=
    ((xv_mult_meas s (M e).1 (M e).2 P Bs T pad Cf cf h hp).mul
      (xv_work_meas s (M e).1 (M e).2 P Bs T pad Cf cf h hp a b ha hb)).abs
  have hB : MeasurableSet B := measurableSet_le measurable_const (Finset.measurable_sum _ (fun e _ => (hmeas e).comp hshift))
  have hbound : (Measure.pi fun l => F.offLaw N s (Zh l)) B ≤ ENNReal.ofReal (Real.exp (-t)) := by
    apply initial_conditional_tail M hM _ (fun l => hunit (Zh l)) B hB
    intro ξ
    let μ := Measure.pi (F.pairLaw s Zh M)
    letI (e : Fin n) : IsProbabilityMeasure (F.pairLaw s Zh M e) := by unfold Pred.pairLaw; infer_instance
    letI : IsProbabilityMeasure μ := by unfold μ; infer_instance
    let Y := initialWork F s a b Zh M ξ
    have hYm (e : Fin n) : Measurable (Y e) := (hmeas e).comp (probe_glue_shift_meas Zh M ξ)
    have hy0 (e : Fin n) (ω : Fin n → Pos × Pos) : 0 ≤ Y e ω := abs_nonneg _
    have hyv (e : Fin n) (ω : Fin n → Pos × Pos) : Y e ω ≤ v := by
      let Z := shift Zh (glue M ξ ω)
      have hh := (hcap F N s (by omega) h Z (M e).1 (M e).2 (hCand e).1 a b ha hab hb).1
      have hm := cap_mult_unit s Z hp (M e).1 (M e).2
      change |F.mult s Z (M e).1 (M e).2*F.work s Z (Icc a b) (M e).1 (M e).2| ≤ _
      rw [abs_mul,abs_of_nonneg hm.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hm.2).trans hh
    have hprod (S : Finset (Fin n)) : ∫ ω, ∏ e ∈ S, Y e ω ∂μ ≤ ∏ e ∈ S, r e := by
      have hi : Integrable (fun ω => ∏ e ∈ S, Y e ω) μ := by
        apply Integrable.of_bound (Finset.measurable_prod _ (fun e _ => hYm e)).aestronglyMeasurable (v^S.card)
        exact ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs,abs_of_nonneg (prod_nonneg fun e _ => hy0 e ω),←Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun e _ => hy0 e ω) (fun e _ => hyv e ω)
      have hnn : 0 ≤ᵐ[μ] (fun ω => ∏ e ∈ S, Y e ω) := ae_of_all _ (fun ω => prod_nonneg (fun e _ => hy0 e ω))
      have hh := hmom F N s (by omega) h Zh n M hM hCand hspeed a b ha hab hb ξ S
      change (∫⁻ ω, ∏ e ∈ S, ENNReal.ofReal (Y e ω) ∂μ) ≤ ∏ e ∈ S, ENNReal.ofReal (r e) at hh
      simp_rw [←ENNReal.ofReal_prod_of_nonneg (fun e _ => hy0 e _)] at hh
      rw [←ENNReal.ofReal_prod_of_nonneg (fun e _ => hr e),←ofReal_integral_eq_lintegral_ofReal hi hnn] at hh
      exact (ENNReal.ofReal_le_ofReal_iff (prod_nonneg fun e _ => hr e)).mp hh
    exact staged_terminal_tail μ Y v hv hYm hy0 hyv r hr hprod t
  simpa only [B,v,r,←Finset.mul_sum,←mul_assoc] using hbound
end ChaosF.Proofs

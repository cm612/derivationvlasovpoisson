module
public import ChaosF.Section4.StepDefs
public import ChaosF.Section6.Proofs.CoarseHitOccupation

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
set_option backward.isDefEq.respectTransparency false

theorem miss_step_scales {N : ℕ} (I : Step N) (hN : 2 ≤ N) (hI : I.Scales) :
    0 < I.h ∧ I.h ≤ 1 ∧ 0 < I.d ∧ I.d ≤ I.h ∧ I.d ≤ scD N := by
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  rcases hI with h|h|h <;>
    obtain ⟨hh,hd⟩ := h <;>
    rw [hh,hd] <;>
    simp only [scD,scH,scd,sch1,scd1,powScale] <;>
    refine ⟨Real.rpow_pos_of_pos hn _,Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta]),
      Real.rpow_pos_of_pos hn _,Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta]),
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])⟩

theorem miss_core_small : ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ β, BetaRange β →
    ∀ I : Step N, I.Scales → coreRadius β N ≤ I.d/16 := by
  obtain ⟨N₀,hN₀⟩ := cap_small_power (0.309731:ℝ) (1/16:ℝ) (by norm_num) (by norm_num)
  refine ⟨N₀,?_⟩
  intro N hN hN2 β hβ I hI
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hβ' : coreRadius β N ≤ (N:ℝ)^(-0.7:ℝ) := by
    unfold coreRadius
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hβ.1])
  refine hβ'.trans ?_
  have hmin : (N:ℝ)^(-0.390269:ℝ) ≤ I.d := by
    rcases hI with h|h|h <;> rw [h.2] <;> simp only [scd,scd1,powScale] <;>
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  calc
    _ = (N:ℝ)^(-0.309731:ℝ)*(N:ℝ)^(-0.390269:ℝ) := by rw [←Real.rpow_add hn]; norm_num
    _ ≤ (1/16:ℝ)*(N:ℝ)^(-0.390269:ℝ) := mul_le_mul_of_nonneg_right (hN₀ N hN) (by positivity)
    _ ≤ (1/16:ℝ)*I.d := mul_le_mul_of_nonneg_left hmin (by norm_num)
    _ = _ := by ring

theorem miss_from_mem {N : ℕ} {I : Step N} {T : ℝ} (ht : I.InTime T) (back : Bool) :
    I.from' back ∈ Icc I.a I.b := by cases back <;> simp [Step.from',ht.order]

theorem miss_padded {N : ℕ} {I : Step N} {E : Env} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (ht : I.InTime E.T) :
    Icc I.a I.b ⊆ paddedWindow E.T pad := by
  intro t hu
  exact ⟨by linarith [hE.data.pad_pos,ht.start,hu.1],by linarith [hE.data.pad_pos,ht.stop,hu.2]⟩

/-- Displacement of a physical position on the step is bounded by the
integral of its speed over the full step, valid in both directions. -/
theorem miss_physical_move {N : ℕ} (E : Env) (Z : ℝ → Config N) (hZ : E.Solution Z)
    (a b s t : ℝ) (hs : s∈Icc a b) (ht : t∈Icc a b) (k : Fin N) :
    ‖(Z t k).1-(Z s k).1‖ ≤ ∫ u in a..b, ‖(Z u k).2‖ := by
  have hzc : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hZ.2 t).continuousAt
  have hvc : Continuous (fun t => (Z t k).2) := continuous_snd.comp ((continuous_apply k).comp hzc)
  have hder (u : ℝ) : HasDerivAt (fun t => (Z t k).1) ((Z u k).2) u := by
    exact (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
      ((ContinuousLinearMap.proj k).hasFDerivAt.comp_hasDerivAt u (hZ.2 u))
  have hFTC : (∫ u in s..t, (Z u k).2) = (Z t k).1-(Z s k).1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hder u) (hvc.intervalIntegrable _ _)
  rw [←hFTC]
  refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
  rw [intervalIntegral.integral_of_le (hs.1.trans hs.2),←integral_Icc_eq_integral_Ioc]
  exact setIntegral_mono_set (hvc.norm.continuousOn.integrableOn_Icc) (ae_of_all _ fun _ => norm_nonneg _)
    (ae_of_all _ (Set.uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht)))

theorem miss_reference_move {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (ht : I.InTime E.T)
    (hh : 0<I.h) (back : Bool) (k : Fin N) (u : ℝ) (hu : u∈Icc I.a I.b) :
    ‖(I.ref E Z back u k).1-(Z (I.from' back) k).1‖ ≤ I.h*(‖(Z (I.from' back) k).2‖+Cf*I.h) := by
  let s := I.from' back
  let z := Z s k
  have hs := miss_from_mem ht back
  have hwin := miss_padded hE ht
  have hvc (w : ℝ) (hw : w ∈ Icc I.a I.b) :
      ‖(E.φ w s z).2‖ ≤ ‖z.2‖+Cf*I.h := by
    have hh' : s ∈ Icc I.a (I.a+(I.b-I.a)) := by simpa using hs
    have hw' : w ∈ Icc I.a (I.a+(I.b-I.a)) := by simpa using hw
    have hwin' : Icc I.a (I.a+(I.b-I.a)) ⊆ paddedWindow E.T pad := by simpa using hwin
    have hvel := coarse_abs_velocity_drift hE.data hE.flow hh' hwin' z w hw'
    have hnorm := norm_add_le ((E.φ w s z).2-z.2) z.2
    rw [sub_add_cancel] at hnorm
    exact hnorm.trans (add_le_add (hvel.trans (mul_le_mul_of_nonneg_left ht.length hE.data.C_pos.le)) le_rfl) |>.trans_eq (add_comm _ _)
  have hd (w : ℝ) (hw : w∈Icc I.a I.b) :
      HasDerivWithinAt (fun w => (E.φ w s z).1) ((E.φ w s z).2) (Icc I.a I.b) w :=
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt w (hE.flow.deriv s (hwin hs) w (hwin hw) z)).hasDerivWithinAt
  have hbound := (convex_Icc I.a I.b).norm_image_sub_le_of_norm_hasDerivWithin_le hd hvc hs hu
  rw [hE.flow.self s (hwin hs) z,Real.norm_eq_abs] at hbound
  have hlag : |u-s|≤I.h := by
    dsimp [s]
    exact abs_le.mpr ⟨by linarith [hu.1,hs.2,ht.length],by linarith [hu.2,hs.1,ht.length]⟩
  have hnn : 0 ≤ ‖z.2‖+Cf*I.h := by have := hE.data.C_pos; positivity
  exact hbound.trans ((mul_le_mul_of_nonneg_left hlag hnn).trans_eq (mul_comm _ _))
end ChaosF.Proofs

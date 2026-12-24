module
public import ChaosF.Section6.Proofs.RestoreCubeVolume
public import ChaosF.Section6.Proofs.RestoreSubcriticalVolume
public import ChaosF.Section6.Proofs.RestoreTranslationPointwise

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory Metric
open scoped ENNReal

private theorem restore_far_integral (ε ρ : ℝ) (hε : 0 < ε) (heρ : ε ≤ ρ) :
    (∫⁻ x : Pos, ENNReal.ofReal ((closedBall (0:Pos) (2*ρ)).indicator
      (fun y => ((max ε ‖y‖)^3)⁻¹*(1+2*ε/‖y‖)) x)) ≤
      ENNReal.ofReal (256*Real.pi*(Real.logb 2 ((2*ρ)/ε)+2)+16*Real.pi) := by
  classical
  have hρ := hε.trans_le heρ
  let a (x : Pos) := (closedBall (0:Pos) (2*ρ)).indicator (fun y => 3*((max ε ‖y‖)^3)⁻¹) x
  let b (x : Pos) := (closedBall (0:Pos) ε).indicator (fun y => (2/ε^2)*‖y‖⁻¹) x
  let g (x : Pos) := (closedBall (0:Pos) (2*ρ)).indicator
    (fun y => ((max ε ‖y‖)^3)⁻¹*(1+2*ε/‖y‖)) x
  have hAm : Measurable a := by unfold a; exact Measurable.indicator (by fun_prop) measurableSet_closedBall
  have hBm : Measurable b := by unfold b; exact Measurable.indicator (by fun_prop) measurableSet_closedBall
  have hA₀ (x : Pos) : 0 ≤ a x := by unfold a; rw [indicator_apply]; split_ifs <;> positivity
  have hB₀ (x : Pos) : 0 ≤ b x := by unfold b; rw [indicator_apply]; split_ifs <;> positivity
  have hp (x : Pos) : g x ≤ a x+b x := by
    by_cases h₁ : x ∈ closedBall (0:Pos) (2*ρ)
    · unfold g a
      rw [indicator_of_mem h₁,indicator_of_mem h₁]
      by_cases h₂ : x ∈ closedBall (0:Pos) ε
      · have hx : ‖x‖ ≤ ε := by simpa [Metric.mem_closedBall,dist_zero_right] using h₂
        rw [max_eq_left hx,show b x = (2/ε^2)*‖x‖⁻¹ from indicator_of_mem h₂ _]
        have he : ((ε^3)⁻¹)*(1+2*ε/‖x‖) = (ε^3)⁻¹+(2/ε^2)*‖x‖⁻¹ := by
          rw [div_eq_mul_inv (2*ε)]; field_simp [hε.ne'] <;> ring
        rw [he]
        linarith [show 0 ≤ (ε^3)⁻¹ by positivity]
      · have hx : ε < ‖x‖ := by simpa [Metric.mem_closedBall,dist_zero_right,not_le] using h₂
        have ht : 2*ε/‖x‖ ≤ 2 := (div_le_iff₀ (hε.trans hx)).mpr (by linarith)
        rw [show b x = 0 from indicator_of_notMem h₂ _,add_zero]
        exact (mul_le_mul_of_nonneg_left (show 1+2*ε/‖x‖ ≤ 3 by linarith) (by positivity)).trans_eq (by ring)
    · rw [show g x = 0 from indicator_of_notMem h₁ _]
      exact add_nonneg (hA₀ x) (hB₀ x)
  have hA : (∫⁻ x, ENNReal.ofReal (a x)) ≤
      ENNReal.ofReal (256*Real.pi*(Real.logb 2 ((2*ρ)/ε)+2)) := by
    let u (x : Pos) := (closedBall (0:Pos) (2*ρ)).indicator (fun y => ((max ε ‖y‖)^3)⁻¹) x
    have hm : Measurable u := by unfold u; exact Measurable.indicator (by fun_prop) measurableSet_closedBall
    have he (x : Pos) : a x = 3*u x := by
      unfold a u
      by_cases hx : x ∈ closedBall (0:Pos) (2*ρ) <;> simp [hx]
    have hh := restore_capped_cube_mass ε (2*ρ) hε (by linarith)
    simp_rw [he,ENNReal.ofReal_mul (by norm_num : 0 ≤ (3:ℝ))]
    rw [lintegral_const_mul _ hm.ennreal_ofReal]
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by
      rw [←ENNReal.ofReal_mul (by norm_num : 0 ≤ (3:ℝ))]
      congr 1
      ring)
  have hB : (∫⁻ x, ENNReal.ofReal (b x)) ≤ ENNReal.ofReal (16*Real.pi) := by
    have hh := restore_subcritical_ball ε (2*ε) 1 (2/ε^2) (by positivity) (by linarith)
      (by norm_num) (by positivity)
    simp only [neg_one_mul,Real.rpow_neg_one] at hh
    refine hh.trans_eq ?_
    have he : (2/ε^2)*(4*Real.pi*(2*ε)^(3-(1:ℝ))/(3-1)) = 16*Real.pi := by
      rw [show (3-(1:ℝ)) = 2 by norm_num,Real.rpow_two]
      field_simp [hε.ne'] <;> ring
    exact congrArg ENNReal.ofReal he
  have hlog : 0 ≤ 256*Real.pi*(Real.logb 2 (2*ρ/ε)+2) := by
    have hn : 1 ≤ 2*ρ/ε := (le_div_iff₀ hε).mpr (by linarith)
    have hl := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hn
    positivity
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (a x+b x) :=
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hp x)
    _ = (∫⁻ x, ENNReal.ofReal (a x))+(∫⁻ x, ENNReal.ofReal (b x)) := by
      simp_rw [ENNReal.ofReal_add (hA₀ _) (hB₀ _)]
      exact lintegral_add_left hAm.ennreal_ofReal _
    _ ≤ _ := (add_le_add hA hB).trans_eq (by rw [ENNReal.ofReal_add hlog (by positivity)])

theorem restore_translation_mass (D : Pos → Pos) (hD : Measurable D)
    (C B ε ρ d : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hε : 0 < ε) (heρ : ε ≤ ρ) (hd : 0 ≤ d)
    (hsize : ∀ x : Pos, ‖D x‖ ≤ B*(‖x‖^2)⁻¹) :
    (∫⁻ x : Pos, ENNReal.ofReal (restoreTranslationKernel D C ε ρ d x)) ≤
      ENNReal.ofReal (16*Real.pi*B*d +
        8*C*d*(256*Real.pi*(Real.logb 2 ((2*ρ)/ε)+2)+16*Real.pi)) := by
  classical
  let a (x : Pos) := (closedBall (0:Pos) (3*d)).indicator (fun y => ‖D y‖) x
  let g (x : Pos) := (closedBall (0:Pos) (2*ρ)).indicator
    (fun y => ((max ε ‖y‖)^3)⁻¹*(1+2*ε/‖y‖)) x
  let K := 8*C*d
  let W := 256*Real.pi*(Real.logb 2 ((2*ρ)/ε)+2)+16*Real.pi
  have hK : 0 ≤ K := by unfold K; positivity
  have hW : 0 ≤ W := by
    have hρ := hε.trans_le heρ
    have hn : 1 ≤ 2*ρ/ε := (le_div_iff₀ hε).mpr (by linarith)
    have hl := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hn
    unfold W
    positivity
  have ha₀ (x : Pos) : 0 ≤ a x := by unfold a; rw [indicator_apply]; split_ifs <;> positivity
  have hg₀ (x : Pos) : 0 ≤ g x := by unfold g; rw [indicator_apply]; split_ifs <;> positivity
  have ha : Measurable a := hD.norm.indicator measurableSet_closedBall
  have hg : Measurable g := by unfold g; exact Measurable.indicator (by fun_prop) measurableSet_closedBall
  have hA : (∫⁻ x, ENNReal.ofReal (a x)) ≤ ENNReal.ofReal (16*Real.pi*B*d) := by
    by_cases hd₀ : d = 0
    · have hzero : ∀ x, a x = 0 := by
        intro x
        by_cases hx : x ∈ closedBall (0:Pos) (3*d)
        · have he : x = 0 := by
            simpa [hd₀,Metric.mem_closedBall,dist_zero_right, norm_le_zero_iff] using hx
          have hz : ‖D x‖ = 0 := by
            have hb := hsize x
            rw [he,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),inv_zero,mul_zero] at hb
            subst x
            exact le_antisymm hb (norm_nonneg _)
          simp [a,hx,hz]
        · simp [a,hx]
      simp [hzero,hd₀]
    · have hp : 0 < d := lt_of_le_of_ne hd (Ne.symm hd₀)
      calc
        _ ≤ ∫⁻ x : Pos, ENNReal.ofReal ((closedBall (0:Pos) (3*d)).indicator
              (fun y => B*‖y‖^(-(2:ℝ))) x) := by
          apply lintegral_mono
          intro x
          apply ENNReal.ofReal_le_ofReal
          by_cases hx : x ∈ closedBall (0:Pos) (3*d)
          · simpa [a,hx,Real.rpow_neg (norm_nonneg x),Real.rpow_two] using hsize x
          · simp [a,hx]
        _ ≤ _ := (restore_subcritical_ball (3*d) (4*d) 2 B (by positivity) (by linarith)
          (by norm_num) hB).trans_eq (by congr 1; norm_num; ring)
  have he (x : Pos) : restoreTranslationKernel D C ε ρ d x = a x+K*g x := by
    unfold restoreTranslationKernel a g K
    by_cases hx : x ∈ closedBall (0:Pos) (2*ρ)
    · simp only [indicator_of_mem hx]; ring
    · simp [hx]
  simp_rw [he,ENNReal.ofReal_add (ha₀ _) (mul_nonneg hK (hg₀ _)),ENNReal.ofReal_mul hK]
  rw [lintegral_add_left ha.ennreal_ofReal,lintegral_const_mul _ hg.ennreal_ofReal]
  have hG : (∫⁻ x : Pos, ENNReal.ofReal (g x)) ≤ ENNReal.ofReal W :=
    restore_far_integral ε ρ hε heρ
  exact (add_le_add hA (mul_le_mul_of_nonneg_left hG (by positivity))).trans_eq (by
    rw [←ENNReal.ofReal_mul hK,←ENNReal.ofReal_add (by positivity) (mul_nonneg hK hW)])

end ChaosF.S6

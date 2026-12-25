module

public import RieszChaos.ProofsB.VarSup.Velocity
public import RieszChaos.Setting.Linearised
public import RieszChaos.ProofsB.VarSup.Weight

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped ENNReal

noncomputable def varSupSing (α : ℝ) (x y : Pos) :=
  1 + ENNReal.ofReal (‖x-y‖ ^ (-α))

theorem varSupSing_meas (α : ℝ) : Measurable (Function.uncurry (varSupSing α)) := by
  unfold Function.uncurry varSupSing
  fun_prop

set_option maxHeartbeats 650000 in
theorem varSup_physical_bound (α : ℝ) (hα : 2<α ∧ α<3) {D : ℝ≥0∞} (hD : D < ⊤)
    (g : Pos → ℝ≥0∞) (hg : Measurable g) (hg1 : ∀ x, g x ≤ 1) (hgm : (∫⁻ x, g x) ≤ 1) :
    ∃ R : ℝ≥0∞, R < ⊤ ∧ 0 < R ∧ ∀ (f : ℝ → Phase → ℝ) (s : ℝ),
      (∀ x v, ENNReal.ofReal (f s (x,v)) ≤ D * (g x * g v)) →
      (∀ x, (∫⁻ z, varSupSing α x z.1 ∂vlasovMeasure f s) ≤ R) ∧
      ∀ (h : ℝ), 0<h → h≤1 → ∀ (Y : Phase → Pos), Measurable Y →
        (∀ y v w, h/2 * ‖v-w‖ ≤ ‖Y (y,v) - Y (y,w)‖) → ∀ x a,
        (∫⁻ z, varSupSing α x z.1 * varSupSing α a (Y z) ∂vlasovMeasure f s) ≤
          R * (ENNReal.ofReal h) ^ (-α) := by
  obtain ⟨C,hC,hvel⟩ := varSup_velocity α hα
  let R := 1 + D*C + D*C*C
  have hR₁ : D*C ≤ R := (le_add_left (le_refl _)).trans (le_add_right (le_refl _))
  have hR₂ : D*C*C ≤ R := le_add_left (le_refl _)
  refine ⟨R, ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
    ENNReal.mul_lt_top hD hC⟩, ENNReal.mul_lt_top (ENNReal.mul_lt_top hD hC) hC⟩,
    zero_lt_one.trans_le (by unfold R; exact (le_add_right (le_refl _)).trans (le_add_right (le_refl _))), ?_⟩
  intro f s hf
  have hspace (x : Pos) : (∫⁻ y, g y * varSupSing α x y) ≤ C := by
    have hm := hvel 1 zero_lt_one le_rfl id measurable_id (fun v w => by
      change 1/2 * ‖v-w‖ ≤ ‖v-w‖
      exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)) x g hg hg1 hgm
    simpa only [id_eq, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one, varSupSing] using hm
  let G : Phase → ℝ≥0∞ := fun z => D * (g z.1 * g z.2)
  have hG : Measurable G := (hg.comp measurable_fst |>.mul (hg.comp measurable_snd)).const_mul D
  have hμ : vlasovMeasure f s ≤ volume.withDensity G :=
    withDensity_mono (ae_of_all _ fun z => hf z.1 z.2)
  have hrow (x : Pos) (K : Phase → ℝ≥0∞) (hK : Measurable K) (B : ℝ≥0∞)
      (hB : ∀ y, (∫⁻ v, g v * K (y,v)) ≤ B) :
      (∫⁻ z, varSupSing α x z.1 * K z ∂vlasovMeasure f s) ≤ D*C*B := by
    let P : Pos → ℝ≥0∞ := varSupSing α x
    have hP : Measurable P := by
      unfold P varSupSing
      exact measurable_const.add (((continuous_const.sub continuous_id).norm.measurable).pow_const _).ennreal_ofReal
    have hI : Measurable (fun z : Phase => P z.1 * K z) := (hP.comp measurable_fst).mul hK
    refine (lintegral_mono' (f := fun z => P z.1 * K z) hμ le_rfl).trans ?_
    rw [lintegral_withDensity_eq_lintegral_mul _ hG hI]
    change (∫⁻ z : Phase, G z * (P z.1 * K z)) ≤ _
    rw [Measure.volume_eq_prod]
    have hGI : Measurable (fun z : Phase => G z * (P z.1 * K z)) := hG.mul hI
    rw [lintegral_prod (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos))
      (fun z : Phase => G z * (P z.1 * K z)) hGI.aemeasurable]
    calc
      _ = ∫⁻ y, (D * (g y * P y)) * (∫⁻ v, g v * K (y,v)) := by
        apply lintegral_congr
        intro y
        have hm : Measurable (fun v : Pos => g v * K (y,v)) :=
          hg.mul (hK.comp (measurable_const.prodMk measurable_id))
        rw [← lintegral_const_mul _ hm]
        apply lintegral_congr
        intro v
        unfold G
        ac_rfl
      _ ≤ ∫⁻ y, (D * (g y * P y)) * B :=
        lintegral_mono fun y => mul_le_mul_right (hB y) _
      _ = (D*B) * (∫⁻ y, g y * P y) := by
        have hm : Measurable (fun y : Pos => g y * P y) := hg.mul hP
        rw [← lintegral_const_mul _ hm]
        exact lintegral_congr fun y => by ac_rfl
      _ ≤ D*C*B := (mul_le_mul_right (hspace x) _).trans_eq (by ac_rfl)
  refine ⟨fun x => ?_, ?_⟩
  · have hx := hrow x (fun _ => 1) measurable_const 1 (fun _ => by simpa only [mul_one] using hgm)
    simp only [mul_one] at hx
    exact hx.trans hR₁
  · intro h hh hh₁ Y hYm hY x a
    have hK : Measurable (fun z => varSupSing α a (Y z)) := by
      unfold varSupSing
      exact measurable_const.add (((measurable_const.sub hYm).norm).pow_const _).ennreal_ofReal
    have hhB (y : Pos) : (∫⁻ v, g v * varSupSing α a (Y (y,v))) ≤
        C * (ENNReal.ofReal h) ^ (-α) :=
      hvel h hh hh₁ (fun v => Y (y,v)) (hYm.comp (measurable_const.prodMk measurable_id))
        (hY y) a g hg hg1 hgm
    exact (hrow x _ hK _ hhB).trans
      ((by rw [← mul_assoc]; exact mul_le_mul_left hR₂ _))

end RieszChaos.ProofsB

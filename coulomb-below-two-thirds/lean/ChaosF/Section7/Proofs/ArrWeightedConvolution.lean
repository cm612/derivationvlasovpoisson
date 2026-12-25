module

public import ChaosF.Setting.Basic
public import ChaosF.Section7.Proofs.TwoVisitTime
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic.FunProp

/-! # Two-center convolution for the regularized inverse-square kernel -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Metric Set

private theorem arr_weighted_radial (d D : ℝ) (hd : 0 < d) (hD : 0 < D) :
    let g := fun s : ℝ => (1 / (d + s) ^ 2) * (1 / (D + s) ^ 2)
    Integrable (fun z : Pos => g ‖z‖) ∧
      (∫ z : Pos, g ‖z‖) ≤ 3 * volume.real (ball (0 : Pos) 1) / D := by
  intro g
  have hdim : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
  let f := fun s : ℝ => s ^ 2 * g s
  let u := fun s : ℝ => 1 / (D + s) ^ 2
  have hu (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : (D + s) ^ (-2 : ℝ) = u s := by
    have hs' : 0 < D + s := add_pos hD hs
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hs'.le, Real.rpow_two]
    exact (one_div _).symm
  have huI : IntegrableOn u (Ioi 0) := by
    have hbase := integrableOn_add_rpow_Ioi_of_lt (a := (-2 : ℝ)) (m := D) (c := 0)
      (by norm_num) (by simpa using hD)
    have hbase' : IntegrableOn (fun s : ℝ => (D+s)^(-2:ℝ)) (Ioi 0) := by
      simpa only [add_comm] using hbase
    exact hbase'.congr_fun hu measurableSet_Ioi
  have huV : (∫ s in Ioi (0 : ℝ), u s) = 1 / D := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hu,
      S7.visit_integral_add_rpow D (-2) hD (by norm_num)]
    norm_num [Real.rpow_neg_one, one_div]
  have hf_le (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : 0 ≤ f s ∧ f s ≤ u s := by
    have hs' : 0 ≤ s := (mem_Ioi.mp hs).le
    have hpow : s ^ 2 ≤ (d + s) ^ 2 :=
      pow_le_pow_left₀ hs' (by linarith) 2
    have hden : 0 < (d + s)^2 := by positivity
    refine ⟨by dsimp [f,g]; positivity, ?_⟩
    change s ^ 2 * ((1 / (d + s) ^ 2) * u s) ≤ u s
    rw [← mul_assoc, mul_one_div (s ^ 2) ((d + s) ^ 2)]
    have hu₀ : 0 ≤ u s := by dsimp [u]; positivity
    exact mul_le_of_le_one_left hu₀ ((div_le_one hden).mpr hpow)
  have hfI : IntegrableOn f (Ioi 0) := by
    refine huI.mono' (by dsimp [f,g]; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with s hs
    rw [Real.norm_of_nonneg (hf_le s hs).1]
    exact (hf_le s hs).2
  have hfV : (∫ s in Ioi (0 : ℝ), f s) ≤ 1 / D := by
    rw [← huV]
    exact setIntegral_mono_on hfI huI measurableSet_Ioi fun s hs => (hf_le s hs).2
  constructor
  · rw [integrable_fun_norm_addHaar (E := Pos) volume, hdim]
    simpa only [show 3 - 1 = (2 : ℕ) by decide, smul_eq_mul] using hfI
  · rw [integral_fun_norm_addHaar (E := Pos) volume g, hdim]
    simp only [show 3 - 1 = (2 : ℕ) by decide, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    rw [← mul_assoc, div_eq_mul_inv, ← one_div]
    have hconst : 0 ≤ 3 * (volume : Measure Pos).real (ball (0 : Pos) 1) :=
      mul_nonneg (by norm_num) ENNReal.toReal_nonneg
    exact mul_le_mul_of_nonneg_left hfV hconst

private theorem arr_weighted_nearer (d a b c : ℝ) (hd : 0 < d) (ha : 0 ≤ a)
    (hab : a ≤ b) (hc : 0 ≤ c) (htri : c ≤ a+b) :
    (1 / (d+a)^2) * (1 / (d+b)^2) ≤ 9 * ((1 / (d+a)^2) * (1 / (d+c+a)^2)) := by
  have hb : 0 ≤ b := ha.trans hab
  have hden : d+c+a ≤ 3*(d+b) := by linarith
  have hsq : (d+c+a)^2 ≤ (3*(d+b))^2 := pow_le_pow_left₀ (by positivity) hden 2
  have hinv : 1 / (d+b)^2 ≤ 9 * (1 / (d+c+a)^2) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    simpa only [mul_pow, show (3 : ℝ)^2 = 9 by norm_num] using hsq
  calc
    _ ≤ (1 / (d+a)^2) * (9 * (1 / (d+c+a)^2)) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by ring

theorem arr_weighted_convolution :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → ∀ x y : Pos,
      let F := fun z : Pos => (1 / (d + ‖x-z‖)^2) * (1 / (d + ‖y-z‖)^2)
      Integrable F ∧ (∫ z, F z) ≤ C / (d + ‖y-x‖) := by
  let V := (volume : Measure Pos).real (ball (0 : Pos) 1)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨54 * V + 1, by positivity, ?_⟩
  intro d hd x y F
  let D := d + ‖y-x‖
  have hD : 0 < D := by dsimp [D]; positivity
  let g := fun z : Pos => (1 / (d + ‖z‖)^2) * (1 / (D + ‖z‖)^2)
  have hg : Integrable g ∧ (∫ z, g z) ≤ 3 * V / D := arr_weighted_radial d D hd hD
  have htI (a : Pos) : Integrable (fun z => g (z-a)) :=
    (measurePreserving_sub_right volume a).integrable_comp_of_integrable hg.1
  have htV (a : Pos) : (∫ z, g (z-a)) ≤ 3 * V / D := by
    rw [integral_sub_right_eq_self]
    exact hg.2
  let G := fun z : Pos => (9 : ℝ) * (g (z-x) + g (z-y))
  have hG : Integrable G := ((htI x).add (htI y)).const_mul _
  have hpoint (z : Pos) : 0 ≤ F z ∧ F z ≤ G z := by
    have hg₀ (v : Pos) : 0 ≤ g v := by dsimp [g]; positivity
    have htri : ‖y-x‖ ≤ ‖x-z‖ + ‖y-z‖ := by
      rw [add_comm, norm_sub_rev x z]
      simpa only [dist_eq_norm] using dist_triangle y z x
    refine ⟨by dsimp [F]; positivity, ?_⟩
    rcases le_total ‖x-z‖ ‖y-z‖ with hab | hab
    · have hb := arr_weighted_nearer d ‖x-z‖ ‖y-z‖ ‖y-x‖ hd
        (norm_nonneg _) hab (norm_nonneg _) htri
      refine hb.trans ?_
      rw [← norm_sub_rev z x]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hg₀ _)) (by norm_num)
    · have hb := arr_weighted_nearer d ‖y-z‖ ‖x-z‖ ‖y-x‖ hd
        (norm_nonneg _) hab (norm_nonneg _) (by linarith)
      have hb' : F z ≤ 9 * g (z-y) := by
        simpa only [F, g, D, norm_sub_rev z y, mul_comm (1 / (d + ‖y-z‖)^2)
          (1 / (d + ‖x-z‖)^2)] using hb
      exact hb'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hg₀ _)) (by norm_num))
  have hF : Integrable F := by
    refine hG.mono' (by dsimp [F]; fun_prop) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (hpoint z).1]
    exact (hpoint z).2
  refine ⟨hF, (integral_mono hF hG fun z => (hpoint z).2).trans ?_⟩
  change (∫ z : Pos, 9 * (g (z-x) + g (z-y))) ≤ _
  rw [integral_const_mul, integral_add (htI x) (htI y)]
  calc
    _ ≤ 9 * (3 * V / D + 3 * V / D) :=
      mul_le_mul_of_nonneg_left (add_le_add (htV x) (htV y)) (by norm_num)
    _ = (54 * V) / D := by ring
    _ ≤ (54 * V + 1) / D := div_le_div_of_nonneg_right (by linarith) hD.le

end ChaosF.Proofs

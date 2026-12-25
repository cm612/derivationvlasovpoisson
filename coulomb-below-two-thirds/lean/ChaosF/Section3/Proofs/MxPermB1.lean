module

public import ChaosF.Section3.Proofs.MxG1EA
public import ChaosF.Section3.Proofs.MxG1A
public import ChaosF.Section3.Proofs.MxJ
public import ChaosF.Section2.Virial
public import ChaosF.Section3.Scales

/-! # Part F, Section 3: generic lemmas for the spatial part of the permanent test (FILE MxPermB1, prefix `mxb_`)

* `mxb_force`: the pair force `c • coreForce d` is `φ • d` with `φ ≥ 0`, `φ‖d‖² ≤ 8c/ε`;
* `mxb_cpw`: `c/pw ≤ 1/(hh W²)` under `100 hh W^{3/2} ≤ bb`;
* `mxb_ite_int`, `mxb_seg_sum`: the segment integral of `mx_Tq` summed over sources;
* `mxb_Tq_nonneg`, `mxb_Ag_pair`: nonnegativity and the expansion of `Work.Ag` of a family. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

/-- The pair force is a nonnegative multiple of its direction, with `φ‖d‖² ≤ 8c/ε`. -/
lemma mxb_force (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {c : ℝ} (hc : 0 ≤ c) (d : Pos) :
    ∃ φ : ℝ, 0 ≤ φ ∧ c • coreForce ζ ε d = φ • d ∧ φ * ‖d‖ ^ 2 ≤ 8 * c / ε := by
  by_cases hd : d = 0
  · refine ⟨0, le_rfl, ?_, ?_⟩
    · simp [hd, coreForce]
    · have : 0 ≤ 8 * c / ε := by positivity
      simpa [hd] using this
  have hr0 : 0 < ‖d‖ := norm_pos_iff.2 hd
  set r := ‖d‖ with hr
  have hg : 0 ≤ coreProfile ζ (r / ε) := by
    have hz := hζ.mem_Icc (r / ε) (by positivity)
    have h1 : 0 ≤ (r / ε) ^ (1 - sigmaStar) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ (r / ε) ^ (-2 : ℝ) := Real.rpow_nonneg (by positivity) _
    unfold coreProfile
    nlinarith [hz.1, hz.2, mul_nonneg hz.1 h1, mul_nonneg (sub_nonneg.2 hz.2) h2]
  set φ₀ := ε ^ (-2 : ℝ) * coreProfile ζ (r / ε) * r⁻¹ with hφ₀
  have hφ₀0 : 0 ≤ φ₀ := by
    rw [hφ₀]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hε.le _) hg) (inv_nonneg.2 hr0.le)
  have hcf : coreForce ζ ε d = φ₀ • d := by
    unfold coreForce
    rw [if_neg hd, smul_smul]
  have hnorm : ‖coreForce ζ ε d‖ = φ₀ * r := by
    rw [hcf, norm_smul, Real.norm_of_nonneg hφ₀0]
  have hsoft := coreForce_le_softened ζ hζ hε d
  rw [hnorm] at hsoft
  have h2 : 8 / (ε + r) ^ 2 * r ≤ 8 / ε := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hε]
    nlinarith [mul_pos hε hr0, sq_nonneg (ε - r), sq_nonneg (ε + r)]
  refine ⟨c * φ₀, mul_nonneg hc hφ₀0, ?_, ?_⟩
  · rw [hcf, smul_smul]
  · have h3 : φ₀ * r ^ 2 ≤ 8 / ε := by
      have := mul_le_mul_of_nonneg_right hsoft hr0.le
      nlinarith [this, h2]
    have h4 : c * φ₀ * ‖d‖ ^ 2 = c * (φ₀ * r ^ 2) := by rw [hr]; ring
    rw [h4, show 8 * c / ε = c * (8 / ε) by ring]
    exact mul_le_mul_of_nonneg_left h3 hc

/-- `c/pw ≤ 1/(hh W²)` for the velocity cut-off, from `pw = 4(hh⁻²+X⁻²)^{-1/2}` and `bb ≥ 100 hh W^{3/2}`. -/
lemma mxb_cpw (hh A0 bb W : ℝ) (hh0 : 0 < hh) (hW : 0 < W) (hA : 0 ≤ A0) (hb : 0 < bb)
    (hbb : 100 * hh * W ^ ((3 : ℝ) / 2) ≤ bb) (v : Pos) :
    mx_c W v / mx_pw hh A0 bb W v ≤ 1 / (hh * W ^ 2) := by
  have hpw := mx_pw_form hh A0 bb W hA hb hW hh0 v
  unfold mx_c
  set r := ‖v‖ ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  set s := W ^ 2 + r with hs
  have hs0 : 0 < s := by positivity
  have hW2s : W ^ 2 ≤ s := by linarith
  set q := (1 + r) / s with hq
  have hq0 : 0 ≤ q := by positivity
  set X := A0 + bb * q ^ ((3 : ℝ) / 4) with hX
  have hqX : 0 ≤ q ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hq0 _
  have hX0 : 0 < X := by
    have : 0 < bb * q ^ ((3 : ℝ) / 4) := by
      refine mul_pos hb (Real.rpow_pos_of_pos ?_ _)
      rw [hq]; positivity
    linarith
  have e1 : (W ^ ((3 : ℝ) / 2)) ^ 4 = W ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hW.le]; norm_num
  have e2 : (q ^ ((3 : ℝ) / 4)) ^ 4 = q ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0]; norm_num
  have hkey : W ^ 2 / s ≤ W ^ ((3 : ℝ) / 2) * q ^ ((3 : ℝ) / 4) := by
    have hfac : W ^ 2 / (s * (1 + r) ^ 3) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1r : 1 ≤ (1 + r) ^ 3 := one_le_pow₀ (by linarith)
      nlinarith
    have heq : (W ^ 2 / s) ^ 4 = W ^ 6 * q ^ 3 * (W ^ 2 / (s * (1 + r) ^ 3)) := by
      rw [hq]; field_simp
    have h4 : (W ^ 2 / s) ^ 4 ≤ (W ^ ((3 : ℝ) / 2) * q ^ ((3 : ℝ) / 4)) ^ 4 := by
      rw [mul_pow, e1, e2, heq]
      exact mul_le_of_le_one_right (by positivity) hfac
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h4
  have hX100 : 100 * hh * W ^ 2 / s ≤ X := by
    have h1 : 100 * hh * W ^ 2 / s ≤ 100 * hh * (W ^ ((3 : ℝ) / 2) * q ^ ((3 : ℝ) / 4)) := by
      rw [show 100 * hh * W ^ 2 / s = 100 * hh * (W ^ 2 / s) by ring]
      exact mul_le_mul_of_nonneg_left hkey (by positivity)
    have h2 : 100 * hh * (W ^ ((3 : ℝ) / 2) * q ^ ((3 : ℝ) / 4)) ≤ bb * q ^ ((3 : ℝ) / 4) := by
      rw [show 100 * hh * (W ^ ((3 : ℝ) / 2) * q ^ ((3 : ℝ) / 4)) = (100 * hh * W ^ ((3 : ℝ) / 2)) * q ^ ((3 : ℝ) / 4) by ring]
      exact mul_le_mul_of_nonneg_right hbb hqX
    linarith
  have hX' : 100 * hh * W ^ 2 ≤ s * X := by
    rw [div_le_iff₀ hs0] at hX100
    linarith
  have hsq : √(hh⁻¹ ^ 2 + X⁻¹ ^ 2) ≤ hh⁻¹ + X⁻¹ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [inv_pos.2 hh0, inv_pos.2 hX0]
  have hsqpos : 0 < √(hh⁻¹ ^ 2 + X⁻¹ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hpw' : (mx_pw hh A0 bb W v)⁻¹ = √(hh⁻¹ ^ 2 + X⁻¹ ^ 2) / 4 := by
    rw [hpw, mul_inv, inv_inv]; ring
  have ha : s⁻¹ * hh⁻¹ ≤ 1 / (hh * W ^ 2) := by
    rw [show s⁻¹ * hh⁻¹ = 1 / (hh * s) by rw [one_div, mul_inv, mul_comm]]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hb2 : s⁻¹ * X⁻¹ ≤ 1 / (100 * hh * W ^ 2) := by
    rw [show s⁻¹ * X⁻¹ = 1 / (s * X) by rw [one_div, mul_inv]]
    exact one_div_le_one_div_of_le (by positivity) hX'
  have hb3 : 1 / (100 * hh * W ^ 2) = (1 / (hh * W ^ 2)) / 100 := by
    field_simp
  rw [div_eq_mul_inv, hpw']
  have hsi : s⁻¹ * (√(hh⁻¹ ^ 2 + X⁻¹ ^ 2) / 4) ≤ s⁻¹ * ((hh⁻¹ + X⁻¹) / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hfin : s⁻¹ * ((hh⁻¹ + X⁻¹) / 4) = (s⁻¹ * hh⁻¹ + s⁻¹ * X⁻¹) / 4 := by ring
  have hpos : 0 < 1 / (hh * W ^ 2) := by positivity
  linarith [hsi, hfin, ha, hb2, hb3]

/-- The interpolation of `mx_Tq` is nonnegative. -/
lemma mxb_Tq_nonneg {hh A0 bb W ε : ℝ} (hε : 0 < ε) (x x' v : Pos) : 0 ≤ mx_Tq hh A0 bb W ε x x' v := by
  unfold mx_Tq
  have hpw : 0 ≤ mx_pw hh A0 bb W v := by unfold mx_pw; positivity
  have hc : 0 ≤ mx_c W v := by unfold mx_c; positivity
  have hI : 0 ≤ ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) :=
    intervalIntegral.integral_nonneg zero_le_one (fun s _ => by split_ifs <;> norm_num)
  have h1 : 0 ≤ ‖v‖ ^ 2 * mx_c W v ^ 2 / (ε + ‖x‖) * (if ‖x‖ ≤ mx_pw hh A0 bb W v then (1:ℝ) else 0) := by
    apply mul_nonneg
    · exact div_nonneg (by positivity) (by positivity)
    · split_ifs <;> norm_num
  have h2 : 0 ≤ mx_c W v / mx_pw hh A0 bb W v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) := by
    apply mul_nonneg (div_nonneg hc hpw)
    split_ifs <;> norm_num
  have h3 : 0 ≤ mx_c W v / mx_pw hh A0 bb W v *
      ∫ s in (0:ℝ)..(1:ℝ), (if ‖x' + s • (x - x')‖ ≤ 2 * mx_pw hh A0 bb W v then (1:ℝ) else 0) :=
    mul_nonneg (div_nonneg hc hpw) hI
  linarith

/-- The indicator of a closed condition along a segment is interval integrable. -/
lemma mxb_ite_int (a b : Pos) (R : ℝ) :
    IntervalIntegrable (fun s : ℝ => if ‖a + s • b‖ ≤ R then (1:ℝ) else 0) volume 0 1 := by
  have hm : Measurable (fun s : ℝ => if ‖a + s • b‖ ≤ R then (1:ℝ) else 0) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le (by fun_prop) measurable_const
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1:ℝ))) hm.aestronglyMeasurable ?_
  exact ae_of_all _ fun s => by dsimp only; split_ifs <;> norm_num

/-- A sum over finitely many sources of bounded integrands: the integral of the sum is bounded. -/
lemma mxb_seg_sum {ι : Type*} (S : Finset ι) (a : ι → ℝ) (f : ι → ℝ → ℝ) (K : ℝ)
    (hf : ∀ j, IntervalIntegrable (f j) volume 0 1)
    (hK : ∀ s ∈ Icc (0:ℝ) 1, ∑ j ∈ S, a j * f j s ≤ K) :
    ∑ j ∈ S, a j * ∫ s in (0:ℝ)..1, f j s ≤ K := by
  have h1 : ∑ j ∈ S, a j * ∫ s in (0:ℝ)..1, f j s = ∫ s in (0:ℝ)..1, ∑ j ∈ S, a j * f j s := by
    rw [intervalIntegral.integral_finsetSum (f := fun j s => a j * f j s) (s := S)
      (fun j _ => (hf j).const_mul (a j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul]
  rw [h1]
  have hint : IntervalIntegrable (fun s => ∑ j ∈ S, a j * f j s) volume 0 1 := by
    have h := IntervalIntegrable.sum S (fun j _ => (hf j).const_mul (a j))
    simpa only [Finset.sum_fn] using h
  calc ∫ s in (0:ℝ)..1, ∑ j ∈ S, a j * f j s ≤ ∫ _ in (0:ℝ)..1, K :=
        intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const hK
    _ = K := by simp

end ChaosF.Proofs

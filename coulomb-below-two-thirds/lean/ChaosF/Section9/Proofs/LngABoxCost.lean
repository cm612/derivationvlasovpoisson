module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section3.Proofs.MeetProb

/-! # Part F, Section 9: probability of the launch box of a bounded group -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 MeasureTheory Set
open scoped ENNReal

lemma lngA_box_measurable (r V : ℝ) :
    MeasurableSet {q : Phase × Phase | ‖q.1.1 - q.2.1‖ ≤ r ∧ ‖q.1.2 - q.2.2‖ ≤ V} := by
  have hx : Continuous (fun q : Phase × Phase => ‖q.1.1 - q.2.1‖) :=
    ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)).norm
  have hv : Continuous (fun q : Phase × Phase => ‖q.1.2 - q.2.2‖) :=
    ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)).norm
  exact ((isClosed_le hx continuous_const).inter (isClosed_le hv continuous_const)).measurableSet

theorem lngA_box_cost_sharp (T pad Cf cf : ℝ) (m₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → Phase → ℝ), ChaosData T pad Cf cf f →
      ∀ (φ : ℝ → ℝ → Phase → Phase), ReferenceFlow T pad f φ →
      ∀ N : ℕ, 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ z' : Phase,
        RepulsiveChaos.markLaw f t₀ {z |
          ‖z.1 - z'.1‖ ≤ (m₀ : ℝ) * (200 * sc (xT + xr) N) ∧
          ‖z.2 - z'.2‖ ≤ (m₀ : ℝ) * (100 * sc xr N)} ≤ ENNReal.ofReal (C * sc (-1 - 62 * eta) N) := by
  let B := |Cf| * ((sp_C0 * ((m₀ : ℝ) * 200) ^ 3) * (sp_C0 * ((m₀ : ℝ) * 100) ^ 3))
  have hC0 := sp_C0_nonneg
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B + 1, by linarith, ?_⟩
  intro f hf φ hφ N hN t₀ ht z'
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let r := (m₀ : ℝ) * (200 * sc (xT + xr) N)
  let V := (m₀ : ℝ) * (100 * sc xr N)
  have hr : 0 ≤ r := by dsimp [r, sc]; positivity
  have hV : 0 ≤ V := by dsimp [V, sc]; positivity
  have htpad : t₀ ∈ paddedWindow T pad := by
    exact ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have htbox : t₀ + (0 : ℝ) ∈ Icc (-pad / 2) (T + pad / 2) :=
    ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have href (z : Phase) : ref φ t₀ 0 z = z := by
    unfold ref
    rw [add_zero]
    exact hφ.self t₀ htpad z
  have hbox := sp_box T pad Cf cf f hf φ hφ hf.pad_pos hf.T_pos t₀ ht 0 htbox z' r V hr hV
  simp only [href] at hbox
  refine hbox.trans (ENNReal.ofReal_le_ofReal ?_)
  have he : Cf * ((sp_C0 * r ^ 3) * (sp_C0 * V ^ 3)) =
      B * (N : ℝ) ^ (3 * xT + 6 * xr) := by
    dsimp only [B, r, V, sc]
    rw [abs_of_nonneg hf.C_pos.le]
    have hrpow := (Real.rpow_mul_natCast hn.le (xT + xr) 3).symm
    have hVpow := (Real.rpow_mul_natCast hn.le xr 3).symm
    simp only [mul_pow, hrpow, hVpow]
    have he' : (N : ℝ) ^ (3 * xT + 6 * xr) =
        (N : ℝ) ^ ((xT + xr) * (3 : ℕ)) * (N : ℝ) ^ (xr * (3 : ℕ)) := by
      rw [← Real.rpow_add hn]
      congr 1
      push_cast
      ring
    rw [he']
    ring
  have hrate : 3 * xT + 6 * xr = -1 - 62 * eta := by norm_num [xT, xr, eta]
  rw [he, hrate]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn.le _)

theorem lngA_box_cost (T pad Cf cf : ℝ) (m₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → Phase → ℝ), ChaosData T pad Cf cf f →
      ∀ (φ : ℝ → ℝ → Phase → Phase), ReferenceFlow T pad f φ →
      ∀ N : ℕ, 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ z' : Phase,
        RepulsiveChaos.markLaw f t₀ {z |
          ‖z.1 - z'.1‖ ≤ (m₀ : ℝ) * (200 * sc (xT + xr) N) ∧
          ‖z.2 - z'.2‖ ≤ (m₀ : ℝ) * (100 * sc xr N)} ≤ ENNReal.ofReal (C / N) := by
  obtain ⟨C, hC, hcost⟩ := lngA_box_cost_sharp T pad Cf cf m₀
  refine ⟨C, hC, ?_⟩
  intro f hf φ hφ N hN t₀ ht z'
  refine (hcost f hf φ hφ N hN t₀ ht z').trans (ENNReal.ofReal_le_ofReal ?_)
  have hn1 : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hrate : -1 - 62 * eta ≤ (-1 : ℝ) := by norm_num [eta]
  unfold sc
  rw [div_eq_mul_inv, ← Real.rpow_neg_one]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hrate) hC.le

/-- The launch box in the orientation of the ordered-pair witness relation. -/
theorem lngA_launch_box (T pad Cf cf : ℝ) (m₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → Phase → ℝ), ChaosData T pad Cf cf f →
      ∀ (φ : ℝ → ℝ → Phase → Phase), ReferenceFlow T pad f φ →
      ∀ N : ℕ, 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ z : Phase,
        RepulsiveChaos.markLaw f t₀ {y |
          ‖z.1 - y.1‖ ≤ (m₀ : ℝ) * (200 * sc (xT + xr) N) ∧
          ‖z.2 - y.2‖ ≤ (m₀ : ℝ) * (100 * sc xr N)} ≤
          ENNReal.ofReal (C * sc (-1 - 62 * eta) N) := by
  obtain ⟨C, hC, hcost⟩ := lngA_box_cost_sharp T pad Cf cf m₀
  refine ⟨C, hC, ?_⟩
  intro f hf φ hφ N hN t₀ ht z
  simpa only [norm_sub_rev] using hcost f hf φ hφ N hN t₀ ht z

end ChaosF.Proofs

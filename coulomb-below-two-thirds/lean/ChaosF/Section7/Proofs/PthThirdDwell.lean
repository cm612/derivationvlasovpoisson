module

public import ChaosF.Section7.Proofs.PthMultDwell

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory S6 S7

private theorem pth_third_kernel {R d r : ℝ} (hR : 0 < R) (hd : 0 ≤ d)
    (hr : 0 < r) (hm : r ≤ max R d) :
    ((R + d) ^ 3)⁻¹ ≤ r⁻¹ * ((max R d) ^ 2)⁻¹ := by
  have hρ : 0 < max R d := hR.trans_le (le_max_left _ _)
  have hρ' : max R d ≤ R + d :=
    max_le (le_add_of_nonneg_right hd) (le_add_of_nonneg_left hR.le)
  calc
    _ ≤ (r * (max R d) ^ 2)⁻¹ := by
      apply inv_anti₀ (mul_pos hr (pow_pos hρ _))
      calc
        _ ≤ (R + d) * (R + d) ^ 2 :=
          mul_le_mul (hm.trans hρ') (pow_le_pow_left₀ hρ.le hρ' _)
            (sq_nonneg _) (add_nonneg hR.le hd)
        _ = _ := by ring
    _ = _ := mul_inv _ _

/-- A third-label kernel entry above the omission threshold forces a close encounter. -/
theorem pth_third_detect {N : ℕ} (F : Pred) (s : ℝ) (X : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hR : 0 < scRf N)
    (hτ : 0 < scTau N) (hsmall : Cf * scTau N ^ 2 ≤ 1 / 16) (i k : Fin N)
    (hl : scTau N ^ 2 / powScale 19000 N < min 1 (F.Bw s X (Icc F.α F.θ) i k)) :
    ∃ t ∈ Icc F.α F.θ, let r := max (scRf N) ‖(F.rel s X i k t).1‖
      r ^ 2 * max (r / scTau N) ‖(F.rel s X i k F.α).2‖ ≤
        32 * charge N * powScale 19000 N / scTau N := by
  let d := fun u => ‖(F.rel s X i k u).1‖
  let ρ := fun u => max (scRf N) (d u)
  have hd : ContinuousOn d (Icc F.α F.θ) :=
    (guard_rel_cont s X P Bs T pad Cf cf h i k).fst.norm
  have hρ : ContinuousOn ρ (Icc F.α F.θ) := continuousOn_const.sup' hd
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨s, h.mem⟩ hρ
  let r := ρ t
  let v := max (r / scTau N) ‖(F.rel s X i k F.α).2‖
  have hr : 0 < r := hR.trans_le (le_max_left _ _)
  have hv : 0 < v := (div_pos hr hτ).trans_le (le_max_left _ _)
  have hm : ∀ u ∈ Icc F.α F.θ, r ≤ ρ u := fun _ hu => hmin hu
  have hi := pair_far_integral h.ok.order ht r v hr hv ρ hρ hm
    (pth_mult_gap F s X P Bs T pad Cf cf h hτ hsmall i k t ht r hr rfl hm)
  have hf : IntegrableOn (fun u => ((scRf N + d u) ^ 3)⁻¹) (Icc F.α F.θ) :=
    (((continuousOn_const.add hd).pow 3).inv₀ fun u _ =>
      pow_ne_zero _ (add_pos_of_pos_of_nonneg hR (norm_nonneg _)).ne').integrableOn_compact isCompact_Icc
  have hg : IntegrableOn (fun u => r⁻¹ * ((ρ u) ^ 2)⁻¹) (Icc F.α F.θ) :=
    (continuousOn_const.mul ((hρ.pow 2).inv₀ fun u hu =>
      pow_ne_zero _ (hr.trans_le (hm u hu)).ne')).integrableOn_compact isCompact_Icc
  have hb : (∫ u in Icc F.α F.θ, ((scRf N + d u) ^ 3)⁻¹) ≤ r⁻¹ * (32 / (r * v)) := by
    calc
      _ ≤ ∫ u in Icc F.α F.θ, r⁻¹ * ((ρ u) ^ 2)⁻¹ :=
        setIntegral_mono_on hf hg measurableSet_Icc fun u hu =>
          pth_third_kernel hR (norm_nonneg _) hr (hm u hu)
      _ = r⁻¹ * ∫ u in F.α..F.θ, ((ρ u) ^ 2)⁻¹ := by
        rw [integral_const_mul, intervalIntegral.integral_of_le h.ok.order, integral_Icc_eq_integral_Ioc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hr.le)
  have hq : 0 ≤ charge N := by rw [charge]; positivity
  have hp : 0 < powScale 19000 N :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by have := h.two; omega)) _
  have hthreshold : scTau N ^ 2 / powScale 19000 N ≤ (32 * charge N * scTau N) / (r ^ 2 * v) := by
    calc
      _ ≤ F.Bw s X (Icc F.α F.θ) i k := hl.le.trans (min_le_right _ _)
      _ ≤ charge N * scTau N * (r⁻¹ * (32 / (r * v))) :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg hq hτ.le)
      _ = _ := by field_simp [hr.ne', hv.ne']
  have hh := (le_div_iff₀ (mul_pos (pow_pos hr _) hv)).mp hthreshold
  rw [div_mul_eq_mul_div] at hh
  have hh' := (div_le_iff₀ hp).mp hh
  refine ⟨t, ht, ?_⟩
  change r ^ 2 * v ≤ _
  apply (le_div_iff₀ hτ).mpr
  apply le_of_mul_le_mul_right _ hτ
  calc
    _ = scTau N ^ 2 * (r ^ 2 * v) := by ring
    _ ≤ _ := hh'.trans_eq (by ring)

end ChaosF.Proofs

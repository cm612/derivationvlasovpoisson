module

public import ChaosF.Section7.Proofs.PthMultKernel
public import ChaosF.Section7.Proofs.PthMultVelocity
public import ChaosF.Section4.Proofs.PairFarIntegral
public import RepulsiveChaos.Step.Rest.DwellGap

/-! # Detecting encounters from a large multiplier entry -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory Classical

variable {N : ℕ} (F : Pred) (s : ℝ) (X : Config N) (P : Prof) (Bs : ℕ → ℝ)
  (T pad Cf cf : ℝ)

theorem pth_mult_gap (h : F.Setup s P Bs T pad Cf cf N) (hτ : 0 < scTau N)
    (hsmall : Cf * scTau N ^ 2 ≤ 1/16) (i k : Fin N) (t : ℝ) (ht : t ∈ Icc F.α F.θ)
    (r : ℝ) (hr : 0 < r) (he : r = max (scRf N) ‖(F.rel s X i k t).1‖)
    (hm : ∀ u ∈ Icc F.α F.θ, r ≤ max (scRf N) ‖(F.rel s X i k u).1‖)
    (u : ℝ) (hu : u ∈ Icc F.α F.θ) :
    |u-t| ≤ 4 * max (scRf N) ‖(F.rel s X i k u).1‖ /
      max (r / scTau N) ‖(F.rel s X i k F.α).2‖ := by
  let v := (F.rel s X i k F.α).2
  have hpos := div_pos hr hτ
  have hru := hm u hu
  rcases le_total (r / scTau N) ‖v‖ with hl|hl
  · have hv := pth_mult_velocity F s X P Bs T pad Cf cf h hτ hsmall i k t ht r
      ((le_max_right _ _).trans_eq he.symm) hl
    have hg := RepulsiveChaos.StepRest.time_gap_from_velocity F.α F.θ (scTau N) r (scRf N)
      hτ hr h.ok.length (fun w => (F.rel s X i k w).1) (fun w => (F.rel s X i k w).2) v
      (fun w hw => (hv w hw).1) (fun w hw => (hv w hw).2.trans (by
        rw [max_eq_left hl]
        change ‖v‖ / 4 ≤ ‖v‖ / 2
        linarith [norm_nonneg v])) hm u hu t ht
    rw [max_comm (r / scTau N)]
    refine hg.trans (div_le_div_of_nonneg_right ?_ (hpos.le.trans (le_max_right _ _)))
    linarith
  · rw [max_eq_left hl, div_div_eq_mul_div]
    apply (le_div_iff₀ hr).mpr
    have hl' : |u-t| ≤ scTau N := abs_le.mpr
      ⟨by linarith [h.ok.length,hu.1,ht.2],by linarith [h.ok.length,hu.2,ht.1]⟩
    calc
      _ ≤ scTau N * r := mul_le_mul_of_nonneg_right hl' hr.le
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hru hτ.le]


theorem pth_mult_detect (h : F.Setup s P Bs T pad Cf cf N) (hp : F.P.Ok)
    (hR : 0 < scRf N) (hτ : 0 < scTau N) (hsmall : Cf * scTau N ^ 2 ≤ 1/16)
    (i k : Fin N) (hl : 1 ≤ gz 2 N * F.Lrow s X i k) :
    ∃ t ∈ Icc F.α F.θ, let r := max (scRf N) ‖(F.rel s X i k t).1‖
      r * max (r/scTau N) ‖(F.rel s X i k F.α).2‖ ≤ 64 * scRf N * GG N ∧
      max (r/scTau N) ‖(F.rel s X i k F.α).2‖ ≤ 64 * GG N := by
  let ρ := fun t => max (scRf N) ‖(F.rel s X i k t).1‖
  have hc : ContinuousOn ρ (Icc F.α F.θ) :=
    continuousOn_const.sup' (guard_rel_cont s X P Bs T pad Cf cf h i k).fst.norm
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨s,h.mem⟩ hc
  let r := ρ t
  let u := max (r/scTau N) ‖(F.rel s X i k F.α).2‖
  have hr : 0 < r := hR.trans_le (le_max_left _ _)
  have hu : 0 < u := (div_pos hr hτ).trans_le (le_max_left _ _)
  have hm : ∀ v ∈ Icc F.α F.θ, r ≤ ρ v := fun _ hv => hmin hv
  have hi := pair_far_integral h.ok.order ht r u hr hu ρ hc hm
    (pth_mult_gap F s X P Bs T pad Cf cf h hτ hsmall i k t ht r hr rfl hm)
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hg : 0 ≤ gz 2 N := by unfold gz; positivity
  have hru : r * u ≤ 64 * scRf N * GG N := by
    rw [← one_mul (r*u), ← le_div_iff₀ (mul_pos hr hu)]
    calc
      _ ≤ gz 2 N * F.Lrow s X i k := hl
      _ ≤ gz 2 N * (charge N * scTau N * (2 / scRf N * (32 / (r*u)))) := by
        exact mul_le_mul_of_nonneg_left ((pth_mult_integral F s X P Bs T pad Cf cf h hp
          hR hτ i k).trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hi (by positivity)) (by positivity))) hg
      _ = _ := by unfold GG gg; field_simp; ring
  refine ⟨t,ht,hru,?_⟩
  change u ≤ _
  apply le_of_mul_le_mul_left _ hR
  exact (mul_le_mul_of_nonneg_right (show scRf N ≤ r from le_max_left _ _) hu.le).trans
    (hru.trans_eq (by ring))

end ChaosF.Proofs

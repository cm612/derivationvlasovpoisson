module
public import ChaosF.Section4.Proofs.PriceExteriorRow
public import ChaosF.Section2.Proofs.ImpDet

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical Filter
set_option backward.isDefEq.respectTransparency false

/-- The explicit dyadic envelope is stable under an integrated absolute
row error: each level costs at most the full error. -/
theorem price_dyad_compare {N : ℕ} (Y Z : ℝ → Fin N → Pos) (M a b : ℝ) (n : ℕ)
    (i : Fin N) (hYm : Measurable (fun t => Y t i)) (hZm : Measurable (fun t => Z t i))
    (hY : ∀ t,‖Y t i‖≤M) (hZ : ∀ t,‖Z t i‖≤M)
    (Q : ℝ) (hQ : ∫ t in uIoc a b,‖Y t i-Z t i‖≤Q) :
    priceDyadS Y M a b n i≤priceDyadS Z M a b n i+(n:ℝ)*Q := by
  have hdiffm := hYm.sub hZm
  have hdiff (t : ℝ) : ‖Y t i-Z t i‖≤2*M := (norm_sub_le _ _).trans (by linarith [hY t,hZ t])
  have hInt : IntegrableOn (fun t => ‖Y t i-Z t i‖) (uIoc a b) volume := by
    exact Measure.integrableOn_of_bounded (M:=2*M) measure_Ioc_lt_top.ne hdiffm.norm.aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdiff t)
  have hpiece (m k : ℕ) (hk : k<2^m) :
      ‖id_int (fun t => Y t i) a b m k‖≤‖id_int (fun t => Z t i) a b m k‖+Q := by
    let l := a+(k:ℝ)*(1/2:ℝ)^m*(b-a)
    let r := a+((k:ℝ)+1)*(1/2:ℝ)^m*(b-a)
    have hw := iu_w_le hk
    have h0 : (0:ℝ)≤(k:ℝ)*(1/2:ℝ)^m := by positivity
    have hl : l∈uIcc a b := eib_pt_uIcc h0 (by nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤1/2) m])
    have hr : r∈uIcc a b := eib_pt_uIcc (by positivity) hw
    have hsub := uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc hl hr)
    have hyi : IntervalIntegrable (fun t => Y t i) volume l r := ig_ii hYm fun t _ => hY t
    have hzi : IntervalIntegrable (fun t => Z t i) volume l r := ig_ii hZm fun t _ => hZ t
    change ‖∫ t in l..r,Y t i‖≤‖∫ t in l..r,Z t i‖+Q
    have hnorm : ‖(∫ t in l..r,Y t i)-(∫ t in l..r,Z t i)‖≤Q := by
      rw [←intervalIntegral.integral_sub hyi hzi]
      exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
        ((setIntegral_mono_set hInt (Eventually.of_forall fun t => norm_nonneg _) hsub.eventuallySubset).trans hQ)
    have h := norm_sub_norm_le (∫ t in l..r,Y t i) (∫ t in l..r,Z t i)
    linarith
  unfold priceDyadS
  have hlev (m : ℕ) : (range (2^(m+1))).sup' ⟨0,mem_range.mpr (by positivity)⟩
        (fun k => ‖id_int (fun t => Y t i) a b (m+1) k‖) ≤
      (range (2^(m+1))).sup' ⟨0,mem_range.mpr (by positivity)⟩
        (fun k => ‖id_int (fun t => Z t i) a b (m+1) k‖)+Q := by
    apply Finset.sup'_le
    intro k hk
    exact (hpiece (m+1) k (mem_range.mp hk)).trans (add_le_add (Finset.le_sup' (fun k => ‖id_int (fun t => Z t i) a b (m+1) k‖) hk) le_rfl)
  have hsum := sum_le_sum (s:=range n) (fun m _ => hlev m)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hsum
  linarith
end ChaosF.Proofs

module

public import ChaosF.Section7.Proofs.PthWorkMajorant
public import ChaosF.Section7.Proofs.PthWorkProfile
public import ChaosF.Section7.Proofs.PthWorkVisit

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Filter
open scoped RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false

/-- A trajectory in the near-constant velocity regime spends at most `16*z/‖v‖`
in the ball of radius `2*z`. -/
theorem pth_work_projected_duration {X V : ℝ → Pos} {a b : ℝ}
    (hab : a ≤ b) (v : Pos) (hv : 0 < ‖v‖)
    (hX : ∀ t ∈ Icc a b, HasDerivWithinAt X (V t) (Icc a b) t)
    (hclose : ∀ t ∈ Icc a b, ‖V t - v‖ ≤ ‖v‖ / 4) (z : ℝ) (hz : 0 < z) :
    volume.real {t ∈ Icc a b | ‖X t‖ ≤ 2*z} ≤ 16*z/‖v‖ := by
  let e := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hv.ne']
  have hev : inner ℝ e v = ‖v‖ := by
    unfold e
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hv.ne']
  let g := fun t => inner ℝ e (V t)
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun u => inner ℝ e (X u)) (g t) (Icc a b) t := by
    have hc : HasDerivWithinAt (fun _ : ℝ => e) 0 (Icc a b) t := hasDerivWithinAt_const t _ e
    simpa only [g, inner_zero_left, add_zero] using (hc.inner ℝ (hX t ht))
  have hm (t : ℝ) (ht : t ∈ Icc a b) : ‖v‖ / 4 ≤ g t := by
    have h := abs_real_inner_le_norm e (V t - v)
    rw [he, one_mul, inner_sub_right, hev] at h
    have hlow := (abs_le.mp (h.trans (hclose t ht))).1
    dsimp [g]
    linarith
  exact (pth_work_visit ‖v‖ a b hv hab X e he g hd hm (2*z) (by positivity)).trans_eq (by ring)

/-- The geometric visit duration and the core majorant control the full profile on each shell. -/
theorem pth_work_occupation {X V : ℝ → Pos} {a b : ℝ}
    (hab : a ≤ b) (ε : ℝ) (hε : 0 < ε) (v : Pos) (hv : 0 < ‖v‖)
    (hX : ∀ t ∈ Icc a b, HasDerivWithinAt X (V t) (Icc a b) t)
    (hV : ContinuousOn V (Icc a b))
    (hclose : ∀ t ∈ Icc a b, ‖V t - v‖ ≤ ‖v‖ / 4) :
    ∃ G : ℝ → ℝ, IntervalIntegrable G volume a b ∧ (∀ t ∈ Icc a b, 0 ≤ G t) ∧
      (∀ᵐ t ∂volume.restrict (Ioc a b), X t ≠ 0 ∧ pth_work_profile ε ‖X t‖ ≤ G t) ∧
      ∀ z ≥ ε, IntervalIntegrable (fun t => if ‖X t‖ ≤ 2*z then G t else 0) volume a b ∧
        (∫ t in a..b, if ‖X t‖ ≤ 2*z then G t else 0) ≤ 28*z/‖v‖ := by
  obtain ⟨g, hgi, hgn, hgb, hga⟩ := pth_work_majorant hab ε hε v hv hX hV hclose
  let G := fun t => 1 + g t
  have hGi : IntervalIntegrable G volume a b := (intervalIntegrable_const (c := (1 : ℝ))).add hgi
  have hGn (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ G t := add_nonneg zero_le_one (hgn t ht)
  refine ⟨G, hGi, hGn, ?_, ?_⟩
  · filter_upwards [hga, ae_restrict_mem measurableSet_Ioc] with t hgt ht
    refine ⟨hgt.1, ?_⟩
    unfold pth_work_profile G
    refine add_le_add le_rfl ?_
    split
    · exact hgt.2 ‹_›
    · exact hgn t (Ioc_subset_Icc_self ht)
  · intro z hz
    let S := {t ∈ Icc a b | ‖X t‖ ≤ 2*z}
    let J := Ioc a b
    have hXc : ContinuousOn X (Icc a b) := fun t ht => (hX t ht).continuousWithinAt
    have hSm : MeasurableSet S := (isClosed_Icc.isClosed_le hXc.norm continuousOn_const).measurableSet
    have hS : S ⊆ Icc a b := fun _ hu => hu.1
    have hEq (t : ℝ) (ht : t ∈ J) :
        (if ‖X t‖ ≤ 2*z then G t else 0) = S.indicator G t := by
      by_cases h : ‖X t‖ ≤ 2*z
      · rw [if_pos h, indicator_of_mem (show t ∈ S from ⟨Ioc_subset_Icc_self ht, h⟩)]
      · rw [if_neg h, indicator_of_notMem (show t ∉ S from fun hs => h hs.2)]
    have hi : IntervalIntegrable (fun t => if ‖X t‖ ≤ 2*z then G t else 0) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        ((hGi.1.indicator hSm).congr_fun (fun t ht => (hEq t ht).symm) measurableSet_Ioc)
    refine ⟨hi, ?_⟩
    have hSJ : J ∩ S ⊆ J := Set.inter_subset_left
    have hsJ : MeasureTheory.volume.real (J ∩ S) ≤ MeasureTheory.volume.real S :=
      measureReal_mono Set.inter_subset_right (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hS))
    have hgc : ∫ t in J ∩ S, g t ≤ ∫ t in J, g t :=
      setIntegral_mono_set hgi.1 ((ae_restrict_iff' measurableSet_Ioc).mpr
        (ae_of_all _ fun t ht => hgn t (Ioc_subset_Icc_self ht))) hSJ.eventuallySubset
    have hdur := pth_work_projected_duration hab v hv hX hclose z (hε.trans_le hz)
    have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (J ∩ S) volume :=
      (integrableOn_const measure_Ioc_lt_top.ne).mono_set hSJ
    have hgt : ∫ t in J, g t ≤ 12 * ε / ‖v‖ := by
      simpa only [intervalIntegral.integral_of_le hab, J] using hgb
    rw [intervalIntegral.integral_of_le hab]
    calc
      _ = ∫ t in J, S.indicator G t := setIntegral_congr_fun measurableSet_Ioc hEq
      _ = ∫ t in J ∩ S, G t := setIntegral_indicator hSm
      _ = volume.real (J ∩ S) + ∫ t in J ∩ S, g t := by
        unfold G
        rw [integral_add hconst (hgi.1.mono_set hSJ), setIntegral_const]
        simp
      _ ≤ 16*z/‖v‖ + 12*z/‖v‖ := add_le_add (hsJ.trans hdur)
        (hgc.trans (hgt.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num)) hv.le)))
      _ = _ := by ring

end ChaosF.Proofs

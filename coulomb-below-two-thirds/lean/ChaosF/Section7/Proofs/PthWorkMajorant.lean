module

public import ChaosF.Section4.Proofs.PairProjectionIntegral
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Filter
set_option backward.isDefEq.respectTransparency false

/-- Extend the path by integrating the velocity clamped to the interval. -/
private theorem pth_velocity_extension {X V : ℝ → Pos} {a b : ℝ} (hab : a ≤ b)
    (hX : ∀ t ∈ Icc a b, HasDerivWithinAt X (V t) (Icc a b) t)
    (hV : ContinuousOn V (Icc a b)) :
    ∃ Y : ℝ → Pos, (∀ t ∈ Icc a b, HasDerivAt Y (V t) t) ∧ EqOn Y X (Icc a b) := by
  let W := IccExtend hab (fun t : Icc a b => V t)
  have hW : Continuous W := hV.domRestrict.Icc_extend'
  have hWV (t : ℝ) (ht : t ∈ Icc a b) : W t = V t := IccExtend_of_mem _ _ ht
  let Y := fun t => X a + ∫ u in a..t, W u
  refine ⟨Y, ?_, ?_⟩
  · intro t ht
    have hD := intervalIntegral.integral_hasDerivAt_right (hW.intervalIntegrable a t)
      hW.stronglyMeasurable.stronglyMeasurableAtFilter hW.continuousAt
    simpa only [Y, hWV t ht] using hD.const_add (X a)
  · intro t ht
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
    have hXc : ContinuousOn X (Icc a b) := fun u hu => (hX u hu).continuousWithinAt
    have hFTC : (∫ u in a..t, V u) = X t - X a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hXc.mono hsub)
        (fun u hu => (hX u (hsub (Ioo_subset_Icc_self hu))).hasDerivAt
          (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2)))
        ((hV.mono hsub).intervalIntegrable_of_Icc ht.1)
    have he : (∫ u in a..t, W u) = ∫ u in a..t, V u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht.1] at hu
      exact hWV u (hsub hu)
    change X a + (∫ u in a..t, W u) = X t
    rw [he, hFTC, add_sub_cancel]

/-- The projection majorant only requires the path derivative within its forecast interval. -/
theorem pth_work_majorant {X V : ℝ → Pos} {a b : ℝ}
    (hab : a ≤ b) (ε : ℝ) (hε : 0 < ε) (v : Pos) (hv : 0 < ‖v‖)
    (hX : ∀ t ∈ Icc a b, HasDerivWithinAt X (V t) (Icc a b) t)
    (hV : ContinuousOn V (Icc a b))
    (hclose : ∀ t ∈ Icc a b, ‖V t - v‖ ≤ ‖v‖ / 4) :
    ∃ G : ℝ → ℝ, IntervalIntegrable G volume a b ∧
      (∀ t ∈ Icc a b, 0 ≤ G t) ∧ (∫ t in a..b, G t) ≤ 12 * ε / ‖v‖ ∧
      ∀ᵐ t ∂volume.restrict (Ioc a b), X t ≠ 0 ∧
        (‖X t‖ ≤ 2 * ε → Real.sqrt (ε / ‖X t‖) ≤ G t) := by
  obtain ⟨Y, hY, he⟩ := pth_velocity_extension hab hX hV
  obtain ⟨G, hGi, hGn, hGb, hGa⟩ := pair_projection_majorant hab ε hε v hv hY hV hclose
  refine ⟨G, hGi, hGn, hGb, ?_⟩
  filter_upwards [hGa, ae_restrict_mem measurableSet_Ioc] with t hGt ht
  rwa [he (Ioc_subset_Icc_self ht)] at hGt

end ChaosF.Proofs

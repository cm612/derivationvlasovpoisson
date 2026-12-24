module

public import ChaosF.Section6.Proofs.PairCapOccupation

@[expose] public section

namespace ChaosF.S6

open MeasureTheory Set

/-- A time set where a monotone projection lies in a radius-`z` interval
has duration at most a constant times `z / w`. The softer occupation
kernel avoids any need to describe the visit set as an interval. -/
theorem projection_visit_measure (z w a b : ℝ) (hz : 0 < z) (hw : 0 < w)
    (hab : a ≤ b) (g g' : ℝ → ℝ) (hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hc : ContinuousOn g' (Icc a b)) (hm : ∀ t ∈ Icc a b, w ≤ g' t) :
    volume.real {t ∈ Icc a b | |g t| ≤ z} ≤ 8 * z / w := by
  let K (t : ℝ) : ℝ := (1 + |g t|/z) ^ (-(2:ℝ))
  let V : Set ℝ := {t ∈ Icc a b | |g t| ≤ z}
  have hgc : ContinuousOn g (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hV : IsClosed V := isClosed_Icc.isClosed_le hgc.abs continuousOn_const
  have hVsub : V ⊆ Icc a b := fun _ ht => ht.1
  let I := Icc a b
  have hK : ContinuousOn K I := by
    apply ContinuousOn.rpow_const
    · exact continuousOn_const.add (hgc.abs.div_const z)
    · intro t ht
      left
      positivity
  have hiK : IntegrableOn K I := hK.integrableOn_Icc
  have hiV : IntegrableOn (V.indicator (fun _ => (1/4:ℝ))) I := by
    have hconst : IntegrableOn (fun _ : ℝ => (1/4:ℝ)) I :=
      continuousOn_const.integrableOn_Icc
    exact hconst.indicator hV.measurableSet
  have hle (t : ℝ) (ht : t ∈ I) :
      V.indicator (fun _ => (1/4:ℝ)) t ≤ K t := by
    by_cases htV : t ∈ V
    · rw [indicator_of_mem htV]
      have hn : 1 + |g t|/z ≤ 2 := by
        have h' : |g t|/z ≤ 1 := (div_le_iff₀ hz).2 (by simpa using htV.2)
        linarith
      have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + |g t|/z) hn
        (by norm_num : -(2:ℝ) ≤ 0)
      dsimp only [K]
      norm_num [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast] at hh ⊢
      exact hh
    · rw [indicator_of_notMem htV]
      exact Real.rpow_nonneg (by positivity) _
  have hint := setIntegral_mono_on hiV hiK measurableSet_Icc hle
  rw [integral_indicator hV.measurableSet,Measure.restrict_restrict hV.measurableSet,
    inter_eq_left.mpr hVsub,integral_const,measureReal_restrict_apply_univ] at hint
  have hbound := ChaosF.Proofs.pi_projection_occupation z w a b hz hw hab g g' hd hc hm
  change volume.real V • (1/4:ℝ) ≤ _ at hint
  rw [smul_eq_mul] at hint
  linarith [hint.trans hbound,show 8*z/w = 4*(2*z/w) by ring]

end ChaosF.S6

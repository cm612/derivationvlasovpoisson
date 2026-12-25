module

public import ChaosF.Section7.Proofs.HatTestsClock
public import ChaosF.Section7.Proofs.HatTestsClockGain

/-! # A conditioned, fixed-branch translated hitting estimate -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set
open scoped ENNReal

/-- The only hypotheses about the trajectories are a speed bound and
containment of the doubled ball hits in a fixed coarse clock support.
The coarse support is needed only on the event being estimated. -/
theorem hat_tests_branch_occupation {ι Ω E : Type*} [Fintype ι] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [SFinite μ] (Y : ι → Ω × ℝ → E)
    (hY : ∀ i, Measurable (Y i)) (a b : ℝ) (J : ι → Set ℝ)
    (hJ : ∀ i, MeasurableSet (J i)) (hJsub : ∀ i, J i ⊆ Icc a b)
    (B : Set Ω) (z u : ι → ℝ) (R C D : ℝ)
    (hR : 0 < R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hz : ∀ i, 0 < z i) (hzR : ∀ i, z i ≤ R) (hu : ∀ i, 0 < u i)
    (hJvol : ∀ i, volume (J i) ≤ ENNReal.ofReal (D * R / u i))
    (hhit : ∀ x ∈ B, ∀ i, ∃ t ∈ Icc a b, ‖Y i (x,t)‖ ≤ z i)
    (hspeed : ∀ x ∈ B, ∀ i, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖Y i (x,t) - Y i (x,s)‖ ≤ u i * (t - s))
    (hsupport : ∀ x ∈ B, ∀ i, ∀ t ∈ Icc a b, ‖Y i (x,t)‖ ≤ 2*z i → t ∈ J i)
    (hK : ∀ t : ι → ℝ, (∀ i, t i ∈ Icc a b) →
      μ {x | ∀ i, ‖Y i (x,t i)‖ ≤ 2*z i} ≤ ∏ i, ENNReal.ofReal (C * (z i / R)^3)) :
    μ B ≤ ∏ i, ENNReal.ofReal ((C * (D+1)) * (z i / R)^2) := by
  let δ := fun i => z i / u i
  let ν : ι → Measure ℝ :=
    fun i => volume.restrict (Icc a b) + ENNReal.ofReal (δ i) • Measure.dirac b
  letI (i : ι) : IsFiniteMeasure (ENNReal.ofReal (δ i) • Measure.dirac b) := ⟨by simp⟩
  letI (i : ι) : IsFiniteMeasure (ν i) := by unfold ν; infer_instance
  let W (i : ι) (x : Ω) := {t | ‖Y i (x,t)‖ ≤ 2*z i}
  let V (i : ι) (x : Ω) := W i x ∩ J i
  have hW (i : ι) : MeasurableSet {p : Ω × ℝ | p.2 ∈ W i p.1} :=
    measurableSet_le (hY i).norm measurable_const
  have hV (i : ι) : MeasurableSet {p : Ω × ℝ | p.2 ∈ V i p.1} :=
    (hW i).inter (measurable_snd (hJ i))
  refine hat_tests_clock_gain μ ν V hV J hJ (fun _ _ => inter_subset_right)
    B z u R C (D+1) hR hC (by positivity) hz hu ?_ ?_ ?_
  · intro x hx i
    have hm : MeasurableSet (W i x) := by
      exact (measurable_const.prodMk measurable_id) (hW i)
    obtain ⟨t₀,ht₀,ht⟩ := hhit x hx i
    have he : u i * δ i = z i := mul_div_cancel₀ _ (ne_of_gt (hu i))
    have hd := hat_tests_atomic_dwell (fun t => Y i (x,t)) a b (δ i) (u i) (z i)
      (div_nonneg (hz i).le (hu i).le) (hu i).le he.le (hspeed x hx i) hm ht₀ ht
    have hloc : W i x ∩ Icc a b = V i x ∩ Icc a b := by
      ext t
      exact ⟨fun h => ⟨⟨h.1, hsupport x hx i t h.2 h.1⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
    have hatom : b ∈ W i x ↔ b ∈ V i x :=
      ⟨fun h => ⟨h, hsupport x hx i b ⟨ht₀.1.trans ht₀.2, le_rfl⟩ h⟩, fun h => h.1⟩
    refine hd.trans_eq ?_
    have hv := hm.inter (hJ i)
    unfold ν
    rw [add_apply, add_apply, Measure.restrict_apply hm, Measure.restrict_apply hv, hloc,
      smul_apply, smul_apply, Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hv]
    by_cases hb : b ∈ W i x
    · have hb' : b ∈ W i x ∩ J i := hatom.mp hb
      simp [V, hb, hb']
    · have hb' : b ∉ W i x ∩ J i := mt hatom.mpr hb
      simp [V, hb, hb']
  · intro i
    refine (hat_tests_atomic_clock_le a b (δ i) (J i) (hJ i)).trans ?_
    refine (add_le_add (hJvol i) (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (hzR i) (hu i).le))).trans_eq ?_
    rw [← ENNReal.ofReal_add (div_nonneg (mul_nonneg hD hR.le) (hu i).le) (div_nonneg hR.le (hu i).le)]
    congr 1
    ring
  · intro t ht
    have hsub : {x | ∀ i, t i ∈ V i x} ⊆ {x | ∀ i, ‖Y i (x,t i)‖ ≤ 2*z i} := by
      intro x hx i
      exact (hx i).1
    exact (measure_mono hsub).trans (hK t (fun i => hJsub i (ht i)))

end ChaosF.Proofs

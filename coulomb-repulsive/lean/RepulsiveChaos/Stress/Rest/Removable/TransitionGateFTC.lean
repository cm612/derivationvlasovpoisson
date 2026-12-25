module
public import RepulsiveChaos.Stress.Rest.Growing.TransitionInterval

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal

/-- Cut a single absolutely continuous function off at its removal time.
The value at the removal is the right-hand value, zero. -/
theorem gated_single_ftc {x y ρ : ℝ} (hxy : x ≤ y) (f d : ℝ → ℝ)
    (hftc : ∀ s ∈ Icc x y, f s - f x = ∫ t in Icc x s,d t) :
    (Iio ρ).indicator f y - (Iio ρ).indicator f x =
      (∫ t in Ioo x y,(Iio ρ).indicator d t) -
        (if x < ρ ∧ ρ ≤ y then f ρ else 0) := by
  by_cases h1 : ρ ≤ x
  · have h2 : ρ ≤ y := h1.trans hxy
    have hempty : Ioo x y ∩ Iio ρ = ∅ := by
      ext t
      simp only [mem_inter_iff,mem_Ioo,mem_Iio,mem_empty_iff_false,iff_false]
      rintro ⟨ht,ht'⟩
      linarith [ht.1]
    rw [setIntegral_indicator measurableSet_Iio,hempty]
    simp [indicator_of_notMem,not_lt.mpr h1,not_lt.mpr h2]
  · have hxρ : x < ρ := lt_of_not_ge h1
    by_cases h2 : ρ ≤ y
    · have hset : Ioo x y ∩ Iio ρ = Ioo x ρ := by
        ext t
        simp only [mem_inter_iff,mem_Ioo,mem_Iio]
        constructor
        · rintro ⟨ht,ht'⟩
          exact ⟨ht.1,ht'⟩
        · intro ht
          exact ⟨⟨ht.1,ht.2.trans_le h2⟩,ht.2⟩
      rw [setIntegral_indicator measurableSet_Iio,hset,← integral_Icc_eq_integral_Ioo,
        ← hftc ρ ⟨hxρ.le,h2⟩]
      simp only [indicator_of_notMem (show y ∉ Iio ρ from not_lt.mpr h2),
        indicator_of_mem (show x ∈ Iio ρ from hxρ),hxρ,h2,and_self,if_true]
      ring
    · have hyρ : y < ρ := lt_of_not_ge h2
      have hset : Ioo x y ∩ Iio ρ = Ioo x y := by
        apply inter_eq_left.2
        exact fun t ht => ht.2.trans hyρ
      rw [setIntegral_indicator measurableSet_Iio,hset,← integral_Icc_eq_integral_Ioo,
        ← hftc y ⟨hxy,le_rfl⟩]
      simp [indicator_of_mem (show y ∈ Iio ρ from hyρ),
        indicator_of_mem (show x ∈ Iio ρ from hxρ),h2]

/-- Exact FTC for a finite family of gates, with coincident removal times allowed. -/
theorem gated_sum_ftc {m : ℕ} {x y : ℝ} (hxy : x ≤ y) (ρ : Fin m → ℝ)
    (f d : Fin m → ℝ → ℝ)
    (hd : ∀ α, IntegrableOn (d α) (Ioo x y))
    (hftc : ∀ α, ∀ s ∈ Icc x y, f α s - f α x = ∫ t in Icc x s,d α t) :
    (∑ α,(Iio (ρ α)).indicator (f α) y) - (∑ α,(Iio (ρ α)).indicator (f α) x) =
      (∫ t in Ioo x y,∑ α,(Iio (ρ α)).indicator (d α) t) -
        ∑ α, if x < ρ α ∧ ρ α ≤ y then f α (ρ α) else 0 := by
  rw [← Finset.sum_sub_distrib,integral_finsetSum _
    (fun α _ => (hd α).indicator measurableSet_Iio),← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun α _ => gated_single_ftc hxy (f α) (d α) (hftc α))

/-- A useful one-line consequence: replace the jump values by any nonnegative
upper bounds, without charging the regular-time majorant more than once. -/
theorem gated_sum_variation_le {m : ℕ} {x y : ℝ} (hxy : x ≤ y) (ρ : Fin m → ℝ)
    (f d : Fin m → ℝ → ℝ)
    (hd : ∀ α, IntegrableOn (d α) (Ioo x y))
    (hftc : ∀ α, ∀ s ∈ Icc x y, f α s - f α x = ∫ t in Icc x s,d α t)
    (D : ℝ → ℝ) (hD : IntegrableOn D (Ioo x y))
    (hbound : ∀ᵐ t ∂volume.restrict (Ioo x y), |∑ α,(Iio (ρ α)).indicator (d α) t| ≤ D t) :
    |(∑ α,(Iio (ρ α)).indicator (f α) y) - (∑ α,(Iio (ρ α)).indicator (f α) x)| ≤
      (∫ t in Ioo x y,D t) + ∑ α, if x < ρ α ∧ ρ α ≤ y then |f α (ρ α)| else 0 := by
  rw [gated_sum_ftc hxy ρ f d hd hftc]
  apply (abs_sub _ _).trans
  apply add_le_add
  · have hbound' : ∀ᵐ t ∂volume.restrict (Ioo x y), ‖∑ α,(Iio (ρ α)).indicator (d α) t‖ ≤ D t := by
      simpa only [Real.norm_eq_abs] using hbound
    simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le hD hbound' 
  · refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro α _
    split_ifs <;> simp

end RepulsiveChaos.StressRest

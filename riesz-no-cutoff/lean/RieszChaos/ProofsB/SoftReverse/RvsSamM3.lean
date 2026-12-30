module

public import RieszChaos.ProofsB.SoftReverse.RvsSamM2b

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory

namespace RieszChaos.ProofsB

/-- The case where all marks are observed (`l = 0`, `p = 1`): the truncated density is itself a
function of the observed marks, so the conditional error of `rvs_sam_cond` vanishes. -/
theorem rvs_sam_cond_full {m k : ℕ} (hk : 1 ≤ k) (h hp : RvsV m →L[ℝ] RvsV m)
    (P : Measure (RvsV m)) [IsProbabilityMeasure P] {A : ℝ} (hA : 1 ≤ A)
    (hhp : hp.comp ((1 : RvsV m →L[ℝ] RvsV m)
      + (1 - (k : ℝ) / ((k : ℝ) + ((0 : ℕ) : ℝ))) • h) = ((k : ℝ) / ((k : ℝ) + ((0 : ℕ) : ℝ))) • h) :
    ∫ x : Fin (k + 0) → RvsV m,
        (condExp (MeasurableSpace.comap
            (fun x : Fin (k + 0) → RvsV m => fun i : Fin k => x (Fin.castAdd 0 i)) inferInstance)
            (Measure.pi fun _ : Fin (k + 0) => P)
            (fun x : Fin (k + 0) → RvsV m => rvsTruncGA A (-rvsM h - rvsForm h Finset.univ x)) x
          - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
              (fun i : Fin k => x (Fin.castAdd 0 i)))) ^ 2 ∂(Measure.pi fun _ : Fin (k + 0) => P) = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hpe : hp = h := by
    have h1 : (k : ℝ) / ((k : ℝ) + ((0 : ℕ) : ℝ)) = 1 := by simp [hk0]
    rw [h1] at hhp
    ext x : 1
    have := congrArg (fun T : RvsV m →L[ℝ] RvsV m => T x) hhp
    simpa using this
  subst hpe
  have hmF : Measurable (fun x : Fin (k + 0) → RvsV m =>
      rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ x)) :=
    tr_meas_form A (-rvsM hp) hp (Finset.univ : Finset (Fin (k + 0)))
  have hid : (fun x : Fin (k + 0) → RvsV m => fun i : Fin k => x (Fin.castAdd 0 i)) = id := by
    funext x i
    rfl
  have hle : MeasurableSpace.comap
      (fun x : Fin (k + 0) → RvsV m => fun i : Fin k => x (Fin.castAdd 0 i)) inferInstance
      = (inferInstance : MeasurableSpace (Fin (k + 0) → RvsV m)) := by
    rw [hid]
    exact MeasurableSpace.comap_id
  have hce : condExp (MeasurableSpace.comap
            (fun x : Fin (k + 0) → RvsV m => fun i : Fin k => x (Fin.castAdd 0 i)) inferInstance)
            (Measure.pi fun _ : Fin (k + 0) => P)
            (fun x : Fin (k + 0) → RvsV m => rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ x))
      = fun x : Fin (k + 0) → RvsV m => rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ x) := by
    rw [hle]
    refine condExp_of_stronglyMeasurable le_rfl hmF.stronglyMeasurable ?_
    refine Integrable.of_bound hmF.aestronglyMeasurable (2 * A) (Filter.Eventually.of_forall fun x => ?_)
    have h2 := (rvsTruncScale_spec hA).2.2.2.1 (-rvsM hp - rvsForm hp Finset.univ x)
    rw [Real.norm_eq_abs, abs_of_nonneg h2.1]
    exact h2.2.trans (min_le_right _ _)
  have hz : ∀ x : Fin (k + 0) → RvsV m,
      (rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ x)
        - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
              (fun i : Fin k => x (Fin.castAdd 0 i)))) ^ 2 = 0 := by
    intro x
    have : (rvsForm hp Finset.univ (fun i : Fin k => x (Fin.castAdd 0 i)) : ℝ)
        = rvsForm hp (Finset.univ : Finset (Fin (k + 0))) x := rfl
    rw [this, sub_self]
    norm_num
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans
    (integral_zero (Fin (k + 0) → RvsV m) ℝ)
  refine Eq.trans ?_ (hz x)
  exact congrArg (fun u : ℝ => (u - rvsTruncGA A (-rvsM hp - rvsForm hp Finset.univ
              (fun i : Fin k => x (Fin.castAdd 0 i)))) ^ 2) (congrFun hce x)

end RieszChaos.ProofsB

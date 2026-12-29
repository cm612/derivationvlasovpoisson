module

public import RieszChaos.Infra.TV
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

/-- A uniform eventwise approximation to a probability measure controls the
difference between the total variation distance and the density's positive excess. -/
theorem varSup_projection_excess {Ω : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (d : Ω → ℝ)
    (hd : Measurable d) (hi : Integrable d ν) (δ : ℝ)
    (h : ∀ A : Set Ω, MeasurableSet A →
      |μ.real A - ∫ z in A, d z ∂ν| ≤ δ) :
    |tvDistPaper μ ν - ∫ z, max (d z - 1) 0 ∂ν| ≤ δ := by
  let g (z : Ω) := d z - 1
  let p (z : Ω) := max (g z) 0
  have hgi : Integrable g ν := hi.sub (integrable_const _)
  have hpi : Integrable p ν := hgi.pos_part
  have hgint (A : Set Ω) : (∫ z in A, g z ∂ν) = (∫ z in A, d z ∂ν) - ν.real A := by
    change (∫ z in A, d z - 1 ∂ν) = _
    rw [integral_sub hi.integrableOn (integrable_const _), setIntegral_const, smul_eq_mul,
      mul_one]
  have hpg (A : Set Ω) (hA : MeasurableSet A) : (∫ z in A, g z ∂ν) ≤ ∫ z, p z ∂ν :=
    (integral_mono hgi.integrableOn hpi.integrableOn (fun z => le_max_left (g z) 0)).trans
      (setIntegral_le_integral hpi (Filter.Eventually.of_forall fun z => le_max_right (g z) 0))
  have hmax : ∃ A : Set Ω, MeasurableSet A ∧ μ.real A - ν.real A = tvDistPaper μ ν := by
    obtain ⟨A, hA, heq⟩ := exists_measurableSet_abs_measureReal_sub_eq_tvDistPaper μ ν
    rcases le_total (ν.real A) (μ.real A) with hle | hle
    · exact ⟨A, hA, (abs_of_nonneg (sub_nonneg.mpr hle)).symm.trans heq⟩
    · refine ⟨Aᶜ, hA.compl, ?_⟩
      rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA,
        ← heq, abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
  change |tvDistPaper μ ν - ∫ z, p z ∂ν| ≤ δ
  rw [abs_le]
  constructor
  · let A := {z | 1 < d z}
    have hA : MeasurableSet A := measurableSet_lt measurable_const hd
    have hpos : p = A.indicator g := by
      funext z
      by_cases hz : 1 < d z
      · exact (max_eq_left (sub_nonneg.mpr hz.le)).trans
          (indicator_of_mem (show z ∈ A from hz) g).symm
      · exact (max_eq_right (sub_nonpos.mpr (le_of_not_gt hz))).trans
          (indicator_of_notMem (show z ∉ A from hz) g).symm
    have hpint : (∫ z, p z ∂ν) = (∫ z in A, d z ∂ν) - ν.real A := by
      rw [hpos, integral_indicator hA, hgint A]
    have htv := (le_abs_self (μ.real A - ν.real A)).trans
      (abs_measureReal_sub_le_tvDistPaper μ ν A hA)
    have herror := (abs_le.mp (h A hA)).1
    linarith
  · obtain ⟨A, hA, heq⟩ := hmax
    have herror := (abs_le.mp (h A hA)).2
    have hbound := hpg A hA
    rw [hgint A] at hbound
    linarith

end RieszChaos.ProofsB

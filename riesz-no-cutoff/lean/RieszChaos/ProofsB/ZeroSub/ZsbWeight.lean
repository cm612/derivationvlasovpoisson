module

public import RieszChaos.ProofsB.ZeroSub.ZsbSource

/-! # Uniform second norm for the endpoint weight -/
@[expose] public section

open MeasureTheory Filter

namespace RieszChaos.ProofsB

theorem zsb_weight_norm {α T : ℝ} {f : ℝ → Phase → ℝ}
    {F : ℕ → ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    (H : ZsbFamily α T f F E) {l : ℝ} (hl : 0 < l) (hu : l < 1/8) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ n : ℕ, 1 ≤ n → ∀ t ∈ profileTimeInterval T,
      let w := fun z => F n t z ^ (-(2*l))
      ∃ hw : MemLp w 2 (vlasovMeasure (F n) t), ‖hw.toLp w‖ ≤ W := by
  obtain ⟨A,hA,h⟩ := H.decay 28
  refine ⟨Real.sqrt (max A 1 * Zmo.zmoI14), Real.sqrt_nonneg _, fun n hn t ht => ?_⟩
  let w := fun z => F n t z ^ (-(2*l))
  have hm := H.meas n t ht
  have hp := (H.trans n hn).positive t ht
  have hi := Zmo.zmo_int hm hp hA (h n hn t ht) (q := 4*l) (by linarith) (by linarith)
  have he : (fun z => F n t z * w z ^ 2) = fun z => F n t z ^ (1-4*l) := by
    funext z
    unfold w
    rw [zlg_rpow_sq (hp z), show 1 - 4*l = 1 + 2 * -(2*l) by ring,
      Real.rpow_add (hp z), Real.rpow_one]
  have hw : MemLp w 2 (vlasovMeasure (F n) t) := by
    have hw' : Measurable w := hm.pow_const _
    apply (memLp_two_iff_integrable_sq hw'.aestronglyMeasurable).mpr
    exact zov_withDensity_integrable hm (fun z => (hp z).le) (he.symm ▸ hi.1)
  refine ⟨hw, Real.le_sqrt_of_sq_le ?_⟩
  have hsq : (∫ z, w z ^ 2 ∂oneParticleMeasure (F n t)) = ‖hw.toLp w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp] with z hz
    rw [RCLike.inner_apply, hz]
    simp [sq]
  rw [← hsq, zov_withDensity_integral hm (fun z => (hp z).le), he]
  exact hi.2

#print axioms zsb_weight_norm

end RieszChaos.ProofsB

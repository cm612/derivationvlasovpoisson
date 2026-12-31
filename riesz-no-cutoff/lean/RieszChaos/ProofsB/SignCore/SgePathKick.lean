module

public import RieszChaos.ProofsB.SignCore.SgePathPrimitive
public import RieszChaos.ProofsB.SignCore.SgePathKickDefs

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Interval

namespace RieszChaos.ProofsB

/-- The integrated phase kick preserves the directional link bound, with
the velocity factor (h/b) and no further factor from the position integral. -/
theorem sge_path_kick_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ → Pos} {m : ℕ} {b h u : ℝ} {B : ℕ → ℝ}
    (hb : 0 < b) (hh : 0 < h) (hu : 0 ≤ u) (huh : u ≤ h)
    (hB : ∀ j ≤ m, 0 ≤ B j) (hF : SgePathTimeJets F m u B)
    (x : E) (d : Fin m → E) {H : ℝ → ℝ} (hH : IntervalIntegrable H volume 0 u)
    (hH0 : ∀ r ∈ Icc (0 : ℝ) u, 0 ≤ H r)
    (hdir : ∀ r ∈ Icc (0 : ℝ) u, ‖iteratedFDeriv ℝ m (fun y => F y r) x d‖ ≤ H r) :
    ‖iteratedFDeriv ℝ m (fun y => sgePathKick b h u (F y)) x d‖ ≤
      (h / b) * ∫ r in (0 : ℝ)..u, H r := by
  let A : E → ℝ → Pos := fun y t => ∫ r in (0 : ℝ)..t, F y r
  have hA := sge_path_timeJets_primitive hu hB hF
  have hAA := sge_path_timeJets_primitive hu
    (fun j hj => mul_nonneg (hB j hj) hu) hA
  have hconst (c r : ℝ) : IntegrableOn (fun _ : ℝ => c) (Ioc 0 r) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hmono (r : ℝ) (hr : r ∈ Icc (0 : ℝ) u) : Icc (0 : ℝ) r ⊆ Icc 0 u :=
    Icc_subset_Icc_right hr.2
  let J : ℝ := ∫ r in (0 : ℝ)..u, H r
  have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg hu hH0
  have hv (r : ℝ) (hr : r ∈ Icc (0 : ℝ) u) :
      ‖iteratedFDeriv ℝ m (fun y => A y r) x d‖ ≤ J := by
    have hHi := hH.mono_set (by rw [uIcc_of_le hr.1, uIcc_of_le hu]; exact hmono r hr)
    have hbnd := sge_path_integral_direction hr.1 m x d
      (fun t ht => hF.smooth t (hmono r hr ht))
      (fun j hj y => (hF.time j hj y).mono (hmono r hr))
      (fun j _ => B j)
      (fun j hj t ht y => hF.bound j hj t (hmono r hr ht) y)
      (fun j _ => hconst (B j) r) hHi.1
      (fun t ht => hdir t (hmono r hr ht))
    refine hbnd.trans ?_
    rw [← intervalIntegral.integral_of_le hr.1]
    exact intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => hH0 t ⟨ht.1.le, ht.2⟩)) hH
  have hp : ‖iteratedFDeriv ℝ m (fun y => ∫ r in (0 : ℝ)..u, A y r) x d‖ ≤ u * J := by
    refine (sge_path_integral_direction hu m x d hA.smooth hA.time
      (fun j _ => B j * u) hA.bound (fun j _ => hconst (B j * u) u) (hconst J u) hv).trans_eq ?_
    rw [← intervalIntegral.integral_of_le hu, intervalIntegral.integral_const]
    simp [smul_eq_mul]
  have hcu : u ∈ Icc (0 : ℝ) u := ⟨hu, le_rfl⟩
  have hc₁ : ContDiff ℝ (m : ℕ∞) (fun y => ∫ r in (0 : ℝ)..u, A y r) :=
    hAA.smooth u hcu
  have hc₂ : ContDiff ℝ (m : ℕ∞) (fun y => A y u) := hA.smooth u hcu
  change ‖iteratedFDeriv ℝ m (fun y =>
    ((b⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u, A y r, (h / b : ℝ) • A y u)) x d‖ ≤
      (h / b) * J
  rw [iteratedFDeriv_prodMk (hc₁.const_smul (b⁻¹ : ℝ)).contDiffAt
    (hc₂.const_smul (h / b : ℝ)).contDiffAt le_rfl, ContinuousMultilinearMap.prod_apply, Prod.norm_def]
  simp only [iteratedFDeriv_const_smul_apply' hc₁.contDiffAt,
    iteratedFDeriv_const_smul_apply' hc₂.contDiffAt, ContinuousMultilinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hb.le), abs_of_nonneg (div_nonneg hh.le hb.le)]
  apply max_le
  · calc
      _ ≤ b⁻¹ * (u * J) := mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hb.le)
      _ ≤ b⁻¹ * (h * J) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right huh hJ0) (inv_nonneg.mpr hb.le)
      _ = h / b * J := by ring
  · exact mul_le_mul_of_nonneg_left (hv u hcu) (div_nonneg hh.le hb.le)

#print axioms sge_path_kick_direction

end RieszChaos.ProofsB

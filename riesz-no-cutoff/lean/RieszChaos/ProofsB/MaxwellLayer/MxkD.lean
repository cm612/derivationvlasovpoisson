module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.KernelGeometry

/-! # Pointwise bounds for the velocity kernel `L = K + ∇Y` -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

lemma mxk_chi_range {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ χ u ∧ χ u ≤ 1 := by
  constructor
  · by_cases h2 : 2 ≤ u
    · rw [hχ.eq_zero u h2]
    · have hle : χ 2 ≤ χ u := hχ.antitoneOn (show u ∈ Ici (0:ℝ) from hu)
        (show (2:ℝ) ∈ Ici (0:ℝ) by norm_num) (by linarith)
      rw [hχ.eq_zero 2 le_rfl] at hle
      exact hle
  · by_cases h1 : u ≤ 1
    · rw [hχ.eq_one u hu h1]
    · have hle : χ u ≤ χ 0 :=
        hχ.antitoneOn (show (0:ℝ) ∈ Ici (0:ℝ) from le_rfl) (show u ∈ Ici (0:ℝ) from hu)
          (by linarith)
      rw [hχ.eq_one 0 le_rfl (by norm_num)] at hle
      exact hle

lemma mxk_chi_deriv_zero_lt {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    deriv χ u = 0 := by
  have hev : χ =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhds h0 h1] with v hv
    exact hχ.eq_one v (le_of_lt hv.1) (le_of_lt hv.2)
  rw [hev.deriv_eq, deriv_const]

lemma mxk_chi_deriv_zero_gt {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {u : ℝ} (h2 : 2 < u) :
    deriv χ u = 0 := by
  have hev : χ =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds h2] with v hv
    exact hχ.eq_zero v (le_of_lt hv)
  rw [hev.deriv_eq, deriv_const]

lemma mxk_chi_deriv_bound {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc (1 : ℝ) 2, |deriv χ u| ≤ M := by
  have hcd : ContinuousOn (deriv χ) (Ioi 0) :=
    (hχ.contDiffOn.mono Ioi_subset_Ici_self).continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)
  have hK : IsCompact (Icc (1 : ℝ) 2) := isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hcd.mono (fun u hu => show (0:ℝ) < u from lt_of_lt_of_le (by norm_num) hu.1))
  refine ⟨max M 0, le_max_right _ _, fun u hu => ?_⟩
  exact (hM u hu).trans (le_max_left _ _)

end RieszChaos.ProofsB.Mxw

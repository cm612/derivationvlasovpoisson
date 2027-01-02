module

public import VPFPChaos.Tracking.Core.Kolm.Backward
public import VPFPChaos.Tracking.Core.Kolm.Ftc
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Time derivative of the backward test on the closed interval `[0,t]`

For a fixed `z`, the map `s ↦ U s z = trkCK_U … t s z` satisfies, at every `s ∈ [0,t]` (endpoints
included), `HasDerivWithinAt` with derivative `-(L_s U s)(z)` within `Icc 0 t`.  Consequently
`U s z = U t z + ∫_s^t L_r U(z) dr`.

The right-derivative argument `trkCL_hdr` is the internal step of `trkCK_pde_of_hyps`
(`Kolm/Backward.lean`), copied because that step is not a separate declaration.

Main declarations: `trkCL_hdr`, `trkCL_hasDerivAt_Ioo`, `trkCL_hasDerivWithinAt_Icc`,
`trkCL_integral_identity`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set Filter Topology
open VPFPChaos.Tracking.S2 VPFPChaos.Tracking.Interface VPFPChaos.Tracking.P3
open scoped NNReal ENNReal InnerProductSpace

variable {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}

/-- The right derivative of `s ↦ U s z` on `[0,t)` (copy of the internal step of
`trkCK_pde_of_hyps`). -/
theorem trkCL_hdr {φ : Pos → ℝ} {a : ℝ} {y : Pos} {jc : Fin 3}
    {W : Measure C(ℝ≥0, Pos)} {t : ℝ} (hT : 0 < T) (hν0 : 0 ≤ ν) (htT : t ≤ T)
    (hField : trkS2_FieldData T C₀ E)
    (hM : trkCK_MarkovProp hField hT hν0 φ a y jc W t) (hG : trkCK_GenProp hField hT hν0 W)
    (hB : trkCK_BoundProp hField hT hν0 φ a y jc W t) (hC : trkCK_ContProp hField hT hν0 φ a y jc W t)
    (z : Phase) :
    ∀ r ∈ Ico (0 : ℝ) t, HasDerivWithinAt (fun q => trkCK_U hField hT.le hν0 φ a y jc W t q z)
      (-(trkCK_Lop E ν r (trkCK_U hField hT.le hν0 φ a y jc W t r) z)) (Ici r) r := by
  unfold trkCK_MarkovProp at hM
  unfold trkCK_GenProp at hG
  unfold trkCK_BoundProp at hB
  unfold trkCK_ContProp at hC
  obtain ⟨K, hK⟩ := hB 3
  set U : ℝ → Phase → ℝ := trkCK_U hField hT.le hν0 φ a y jc W t with hUdef
  have hFD : ∀ r ∈ Icc (0 : ℝ) t, ContDiff ℝ 2 (U r) := fun r hr =>
    (hK r hr).1.of_le (by exact_mod_cast (show (2 : ℕ) ≤ 3 by norm_num))
  intro r hr
  have hrI : r ∈ Icc (0 : ℝ) t := ⟨hr.1, hr.2.le⟩
  apply trkCK_hasDerivWithinAt_of_expansion
  intro ε hε
  obtain ⟨δ1, hδ1, hL7⟩ := hG (max K 0) (le_max_right _ _) z (ε / 2) (by positivity)
  have hcont : ContinuousWithinAt (fun x => trkCK_Lop E ν r (U x) z) (Icc 0 t) r :=
    (trkCK_Lop_contOn_arg U hFD hC r z).continuousWithinAt hrI
  obtain ⟨δ2, hδ2, hc2⟩ := Metric.continuousWithinAt_iff.1 hcont (ε / 2) (by positivity)
  have hm1 : min δ2 (t - r) ≤ t - r := min_le_right _ _
  have hm2 : min δ1 (min δ2 (t - r)) ≤ t - r := le_trans (min_le_right _ _) hm1
  refine ⟨min δ1 (min δ2 (t - r)), lt_min hδ1 (lt_min hδ2 (by linarith [hr.2])),
    fun x hrx hxδ => ?_⟩
  rcases eq_or_lt_of_le hrx with hxr | hxr
  · subst hxr
    simp
  · have hxt : x < t := by linarith [hr.2]
    have hxI : x ∈ Icc (0 : ℝ) t := ⟨by linarith [hr.1], hxt.le⟩
    have hδ1' : x - r ≤ δ1 := by linarith [min_le_left δ1 (min δ2 (t - r))]
    have hδ2' : dist x r < δ2 := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith [min_le_left δ2 (t - r), min_le_right δ1 (min δ2 (t - r)),
        min_le_right δ2 (t - r)]
    have hMr : U r z = ∫ w : C(ℝ≥0, Pos), U x (trkS2_flowMap hField hT.le hν0 w r x z) ∂W :=
      hM r x z hr.1 hrx hxt.le htT
    have hK' : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ y : Phase,
        ‖iteratedFDeriv ℝ j (U x) y‖ ≤ max K 0 := fun j _ hj y =>
      le_trans ((hK x hxI).2 j hj y) (le_max_left _ _)
    have hK0 : ∀ y : Phase, |U x y| ≤ max K 0 := fun y => by
      have h := (hK x hxI).2 0 (Nat.zero_le _) y
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      exact le_trans h (le_max_left _ _)
    have hcg : ContDiff ℝ 3 (U x) := by exact_mod_cast (hK x hxI).1
    have hL := hL7 (U x) hcg hK' hK0 r (x - r) hr.1 (sub_pos.mpr hxr) hδ1'
      (by linarith [htT])
    rw [show r + (x - r) = x by ring, ← hMr] at hL
    have H1 := hL
    have H2 : |trkCK_Lop E ν r (U x) z - trkCK_Lop E ν r (U r) z| ≤ ε / 2 := by
      have := hc2 hxI hδ2'
      rw [Real.dist_eq] at this
      exact this.le
    have hxr0 : 0 ≤ x - r := by linarith
    have key : U x z - U r z - (x - r) * -(trkCK_Lop E ν r (U r) z)
        = (x - r) * (trkCK_Lop E ν r (U r) z - trkCK_Lop E ν r (U x) z)
          - (U r z - U x z - (x - r) * trkCK_Lop E ν r (U x) z) := by ring
    rw [key]
    calc _ ≤ |(x - r) * (trkCK_Lop E ν r (U r) z - trkCK_Lop E ν r (U x) z)|
          + |U r z - U x z - (x - r) * trkCK_Lop E ν r (U x) z| := abs_sub _ _
      _ ≤ (x - r) * (ε / 2) + ε / 2 * (x - r) := by
          apply add_le_add
          · rw [abs_mul, abs_of_nonneg hxr0]
            exact mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact H2) hxr0
          · exact H1
      _ = ε * (x - r) := by ring

/-- Continuity of `s ↦ U s z` on `[0,t]` for the backward test. -/
theorem trkCL_U_contOn {φ : Pos → ℝ} {a : ℝ} {y : Pos} {jc : Fin 3}
    {W : Measure C(ℝ≥0, Pos)} {t : ℝ} (hT : 0 < T) (hν0 : 0 ≤ ν)
    (hField : trkS2_FieldData T C₀ E)
    (hC : trkCK_ContProp hField hT hν0 φ a y jc W t) (z : Phase) :
    ContinuousOn (fun r => trkCK_U hField hT.le hν0 φ a y jc W t r z) (Icc 0 t) := by
  have := (continuous_eval_const (0 : Fin 0 → Phase)).comp_continuousOn
    ((hC 0).comp (continuousOn_id.prodMk continuousOn_const) (fun r hr => mk_mem_prod hr (mem_univ z)))
  exact this.congr fun r _ => by simp [iteratedFDeriv_zero_apply]


/-- `U r` is `C²` for `r ∈ [0,t]`, from the uniform bounds. -/
theorem trkCL_contDiff2 {φ : Pos → ℝ} {a : ℝ} {y : Pos} {jc : Fin 3}
    {W : Measure C(ℝ≥0, Pos)} {t : ℝ} (hT : 0 < T) (hν0 : 0 ≤ ν)
    (hField : trkS2_FieldData T C₀ E)
    (hB : trkCK_BoundProp hField hT hν0 φ a y jc W t) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) t) :
    ContDiff ℝ 2 (trkCK_U hField hT.le hν0 φ a y jc W t r) := by
  unfold trkCK_BoundProp at hB
  obtain ⟨K, hK⟩ := hB 3
  exact ((hK r hr).1).of_le (by exact_mod_cast (show (2 : ℕ) ≤ 3 by norm_num))

/-- Continuity in `r` of the generator `L_r U_r (z)` on `[0,t]`. -/
theorem trkCL_Lop_contOn {φ : Pos → ℝ} {a : ℝ} {y : Pos} {jc : Fin 3}
    {W : Measure C(ℝ≥0, Pos)} {t : ℝ} (hT : 0 < T) (hν0 : 0 ≤ ν)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hField : trkS2_FieldData T C₀ E)
    (hB : trkCK_BoundProp hField hT hν0 φ a y jc W t)
    (hC : trkCK_ContProp hField hT hν0 φ a y jc W t) (z : Phase) :
    ContinuousOn (fun r => trkCK_Lop E ν r (trkCK_U hField hT.le hν0 φ a y jc W t r) z)
      (Icc 0 t) :=
  trkCK_Lop_contOn_diag hEc (trkCK_U hField hT.le hν0 φ a y jc W t)
    (fun _ hx => trkCL_contDiff2 hT hν0 hField hB hx)
    (fun j => hC j) z

/-- The time derivative on the open interval. -/
theorem trkCL_hasDerivAt_Ioo {φ : Pos → ℝ} {a : ℝ} {y : Pos} {jc : Fin 3}
    {W : Measure C(ℝ≥0, Pos)} {t : ℝ} (hT : 0 < T) (hν0 : 0 ≤ ν) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hField : trkS2_FieldData T C₀ E)
    (hM : trkCK_MarkovProp hField hT hν0 φ a y jc W t) (hG : trkCK_GenProp hField hT hν0 W)
    (hB : trkCK_BoundProp hField hT hν0 φ a y jc W t)
    (hC : trkCK_ContProp hField hT hν0 φ a y jc W t) (z : Phase) {s : ℝ} (hs : s ∈ Ioo 0 t) :
    HasDerivAt (fun q => trkCK_U hField hT.le hν0 φ a y jc W t q z)
      (-(trkCK_Lop E ν s (trkCK_U hField hT.le hν0 φ a y jc W t s) z)) s :=
  trkCK_ftc_right ht0 (trkCL_U_contOn hT hν0 hField hC z)
    (trkCL_Lop_contOn hT hν0 hEc hField hB hC z)
    (fun r hr => trkCL_hdr hT hν0 htT hField hM hG hB hC z r hr) s hs

/-- The left derivative at the right endpoint `t`. -/
theorem trkCL_hasDerivWithinAt_left_end {φ : Pos → ℝ} {a : ℝ} {y : Pos} {jc : Fin 3}
    {W : Measure C(ℝ≥0, Pos)} {t : ℝ} (hT : 0 < T) (hν0 : 0 ≤ ν) (ht : 0 < t) (htT : t ≤ T)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hField : trkS2_FieldData T C₀ E)
    (hM : trkCK_MarkovProp hField hT hν0 φ a y jc W t) (hG : trkCK_GenProp hField hT hν0 W)
    (hB : trkCK_BoundProp hField hT hν0 φ a y jc W t)
    (hC : trkCK_ContProp hField hT hν0 φ a y jc W t) (z : Phase) :
    HasDerivWithinAt (fun q => trkCK_U hField hT.le hν0 φ a y jc W t q z)
      (-(trkCK_Lop E ν t (trkCK_U hField hT.le hν0 φ a y jc W t t) z)) (Iic t) t := by
  have hu := trkCL_U_contOn hT hν0 hField hC z
  have hψc := trkCL_Lop_contOn hT hν0 hEc hField hB hC z
  have hmem : Ioo 0 t ∈ 𝓝[<] t := Ioo_mem_nhdsLT ht
  have hcg : ContinuousWithinAt
      (fun r => -(trkCK_Lop E ν r (trkCK_U hField hT.le hν0 φ a y jc W t r) z)) (Iio t) t :=
    ContinuousWithinAt.mono_of_mem_nhdsWithin ((hψc t ⟨ht.le, le_rfl⟩).neg)
      (mem_of_superset hmem (fun x hx => ⟨hx.1.le, hx.2.le⟩))
  have hd : DifferentiableOn ℝ (fun q => trkCK_U hField hT.le hν0 φ a y jc W t q z) (Ioo 0 t) :=
    fun x hx => (trkCL_hasDerivAt_Ioo hT hν0 ht.le htT hEc hField hM hG hB hC z hx).differentiableAt.differentiableWithinAt
  have hcont : ContinuousWithinAt (fun q => trkCK_U hField hT.le hν0 φ a y jc W t q z) (Ioo 0 t) t :=
    (hu t ⟨ht.le, le_rfl⟩).mono Ioo_subset_Icc_self
  have hEq : ∀ᶠ x in 𝓝[<] t, -(trkCK_Lop E ν x (trkCK_U hField hT.le hν0 φ a y jc W t x) z)
      = deriv (fun q => trkCK_U hField hT.le hν0 φ a y jc W t q z) x := by
    filter_upwards [hmem] with x hx
    rw [(trkCL_hasDerivAt_Ioo hT hν0 ht.le htT hEc hField hM hG hB hC z hx).deriv]
  have hlim : Tendsto (deriv (fun q => trkCK_U hField hT.le hν0 φ a y jc W t q z)) (𝓝[<] t)
      (𝓝 (-(trkCK_Lop E ν t (trkCK_U hField hT.le hν0 φ a y jc W t t) z))) :=
    Tendsto.congr' hEq hcg.tendsto
  exact hasDerivWithinAt_Iic_of_tendsto_deriv hd hcont hmem hlim

/-- The time derivative on the closed interval `[0,t]`, endpoints included. -/
theorem trkCL_hasDerivWithinAt_Icc {φ : Pos → ℝ} {a : ℝ} {y : Pos} {jc : Fin 3}
    {W : Measure C(ℝ≥0, Pos)} {t : ℝ} (hT : 0 < T) (hν0 : 0 ≤ ν) (ht : 0 < t) (htT : t ≤ T)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hField : trkS2_FieldData T C₀ E)
    (hM : trkCK_MarkovProp hField hT hν0 φ a y jc W t) (hG : trkCK_GenProp hField hT hν0 W)
    (hB : trkCK_BoundProp hField hT hν0 φ a y jc W t)
    (hC : trkCK_ContProp hField hT hν0 φ a y jc W t) (z : Phase) {s : ℝ} (hs : s ∈ Icc 0 t) :
    HasDerivWithinAt (fun q => trkCK_U hField hT.le hν0 φ a y jc W t q z)
      (-(trkCK_Lop E ν s (trkCK_U hField hT.le hν0 φ a y jc W t s) z)) (Icc 0 t) s := by
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · rw [← h0]
    exact (trkCL_hdr hT hν0 htT hField hM hG hB hC z 0 ⟨le_rfl, ht⟩).mono
      Icc_subset_Ici_self
  rcases eq_or_lt_of_le hs.2 with ht' | ht'
  · rw [ht']
    exact (trkCL_hasDerivWithinAt_left_end hT hν0 ht htT hEc hField hM hG hB hC z).mono
      Icc_subset_Iic_self
  · exact (trkCL_hasDerivAt_Ioo hT hν0 ht.le htT hEc hField hM hG hB hC z ⟨h0, ht'⟩).hasDerivWithinAt

/-- The integral identity `U s z = U t z + ∫_s^t L_r U_r(z) dr` on `[0,t]`. -/
theorem trkCL_integral_identity {φ : Pos → ℝ} {a : ℝ} {y : Pos} {jc : Fin 3}
    {W : Measure C(ℝ≥0, Pos)} {t : ℝ} (hT : 0 < T) (hν0 : 0 ≤ ν) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hField : trkS2_FieldData T C₀ E)
    (hM : trkCK_MarkovProp hField hT hν0 φ a y jc W t) (hG : trkCK_GenProp hField hT hν0 W)
    (hB : trkCK_BoundProp hField hT hν0 φ a y jc W t)
    (hC : trkCK_ContProp hField hT hν0 φ a y jc W t) (z : Phase) {s : ℝ} (hs : s ∈ Icc 0 t) :
    trkCK_U hField hT.le hν0 φ a y jc W t s z =
      trkCK_U hField hT.le hν0 φ a y jc W t t z
        + ∫ r in s..t, trkCK_Lop E ν r (trkCK_U hField hT.le hν0 φ a y jc W t r) z := by
  have hu := trkCL_U_contOn hT hν0 hField hC z
  have hψc := trkCL_Lop_contOn hT hν0 hEc hField hB hC z
  have hst : s ≤ t := hs.2
  have hcont : ContinuousOn (fun q => trkCK_U hField hT.le hν0 φ a y jc W t q z) (Icc s t) :=
    hu.mono (Icc_subset_Icc hs.1 le_rfl)
  have hderiv : ∀ x ∈ Ioo s t, HasDerivAt (fun q => trkCK_U hField hT.le hν0 φ a y jc W t q z)
      (-(trkCK_Lop E ν x (trkCK_U hField hT.le hν0 φ a y jc W t x) z)) x := fun x hx =>
    trkCL_hasDerivAt_Ioo hT hν0 ht0 htT hEc hField hM hG hB hC z ⟨lt_of_le_of_lt hs.1 hx.1,
      hx.2.trans_le le_rfl⟩
  have hint : IntervalIntegrable
      (fun r => -(trkCK_Lop E ν r (trkCK_U hField hT.le hν0 φ a y jc W t r) z)) volume s t :=
    ((hψc.mono (Icc_subset_Icc hs.1 le_rfl)).neg).intervalIntegrable_of_Icc hst
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hcont hderiv hint
  rw [intervalIntegral.integral_neg] at key
  linarith

end VPFPChaos.Tracking.Core

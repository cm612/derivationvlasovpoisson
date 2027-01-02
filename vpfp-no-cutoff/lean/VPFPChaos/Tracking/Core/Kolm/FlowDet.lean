module

public import VPFPChaos.Tracking.Core.Kolm.Indep
public import VPFPChaos.Tracking.S2.SpatialDensityBasic

/-!
# Determinism of the fixed-noise flow on sub-intervals

The flow map `Φ^w_{s,t} z` depends on the noise path `w` only through the velocity noise
`trkS2_noise ν w s u` for `u ∈ [s,t]`.  Two paths with the same noise increments on `[s,t]` give the
same reference flow on `[s,t]` (uniqueness of the solution of the integral equation).

* `trkCK_refFlow_congr_noise`: equal noise increments on `[s,t]` give equal reference flows there.
* `trkCK_flowMap_stop`: `Φ^w_{s,ρ} = Φ^{stop_ρ w}_{s,ρ}` for `ρ` a time of `ℝ≥0`.
* `trkCK_flowMap_incr`: `Φ^w_{ρ,t} = Φ^{incr_ρ w}_{ρ,t}` for `t ≥ ρ`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set Filter Topology
open VPFPChaos.Tracking.S2 VPFPChaos.Dynkin
open scoped NNReal ENNReal

/-- A solution on `[s,T]` of the field `F` is a solution on `[s,t] ⊆ [s,T]` of any field `G`
agreeing with `F` on `[s,t]`. -/
lemma trkCK_isSolOn_congr_field {T : ℝ} {F G : ℝ → Phase → Phase} {s t : ℝ} {γ : ℝ → Phase}
    (h : trkS2_IsSolOn F s T γ) (hst : s ≤ t) (htT : t ≤ T)
    (hFG : ∀ r ∈ Icc s t, ∀ x : Phase, G r x = F r x) :
    trkS2_IsSolOn G s t γ := by
  obtain ⟨-, hcont, hint, heq⟩ := h
  have hsub : uIcc s t ⊆ uIcc s T := by
    rw [uIcc_of_le hst, uIcc_of_le (hst.trans htT)]
    exact Icc_subset_Icc le_rfl htT
  refine ⟨hst, hcont.mono (Icc_subset_Icc le_rfl htT), ?_, ?_⟩
  · have h1 : IntervalIntegrable (fun r => F r (γ r)) volume s t := hint.mono_set hsub
    refine IntervalIntegrable.congr_ae h1 ?_
    refine ae_restrict_of_forall_mem (by rw [uIoc_of_le hst]; exact measurableSet_Ioc)
      fun r hr => ?_
    rw [uIoc_of_le hst] at hr
    exact (hFG r ⟨hr.1.le, hr.2⟩ (γ r)).symm
  · intro u hu
    rw [heq u ⟨hu.1, hu.2.trans htT⟩]
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hu.1] at hr
    exact (hFG r ⟨hr.1, hr.2.trans hu.2⟩ (γ r)).symm

/-- Equal velocity noise increments on `[s,t]` give equal reference flows on `[s,t]`. -/
lemma trkCK_refFlow_congr_noise {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν)
    (p q : C(ℝ≥0, Pos)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hnoise : ∀ u ∈ Icc s t, trkS2_noise ν p s u = trkS2_noise ν q s u) (z : Phase) :
    ∀ u ∈ Icc s t, trkS2_refFlow hE hT hν0 p s z u = trkS2_refFlow hE hT hν0 q s z u := by
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs, hst.trans htT⟩
  obtain ⟨hsp, hzp, -⟩ := trkS2_refFlow_spec hE hT hν0 p hsT z
  obtain ⟨hsq, hzq, -⟩ := trkS2_refFlow_spec hE hT hν0 q hsT z
  obtain ⟨L, M, hFB⟩ := trkS2_refField_fieldBound hT hν0 hE p hs (hst.trans htT)
  have hfield : ∀ r ∈ Icc s t, ∀ x : Phase,
      trkS2_refField T ν E p s r x = trkS2_refField T ν E q s r x := by
    intro r hr x
    have hr0 : r ∈ Icc (0 : ℝ) T := ⟨hs.trans hr.1, hr.2.trans htT⟩
    simp only [trkS2_refField, trkS2_clamp_eq hT hr0, hnoise r hr]
  have h₁ := trkCK_isSolOn_congr_field (G := trkS2_refField T ν E p s) hsp hst htT
    (fun _ _ _ => rfl)
  have h₂ := trkCK_isSolOn_congr_field (G := trkS2_refField T ν E p s) hsq hst htT
    (fun r hr x => hfield r hr x)
  exact trkS2_sol_unique_on hFB hs hst htT h₁ h₂ z hzp hzq

/-- The velocity noise of the stopped path agrees with that of the path on `[s,ρ]`. -/
lemma trkCK_noise_stopPath_eq (ν : ℝ) (w : C(ℝ≥0, Pos)) (ρ : ℝ≥0) {s u : ℝ}
    (hsρ : s ≤ ρ) (hu : u ≤ ρ) :
    trkS2_noise ν (stopPath ρ w) s u = trkS2_noise ν w s u := by
  have key : ∀ x : ℝ, x ≤ ρ → noiseAt (stopPath ρ w) x = noiseAt w x := by
    intro x hx
    unfold noiseAt stopPath
    simp only [ContinuousMap.coe_mk]
    rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hx)]
  unfold trkS2_noise
  rw [key u hu, key s hsρ]

/-- Stopping the noise at `ρ` does not change the flow on `[s,ρ]`. -/
lemma trkCK_flowMap_stop {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν) (w : C(ℝ≥0, Pos))
    (ρ : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) (hsρ : s ≤ ρ) (hρT : (ρ : ℝ) ≤ T) (z : Phase) :
    trkS2_flowMap hE hT hν0 w s ρ z = trkS2_flowMap hE hT hν0 (stopPath ρ w) s ρ z := by
  have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs, hsρ.trans hρT⟩
  have hρmem : (ρ : ℝ) ∈ Icc s T := ⟨hsρ, hρT⟩
  have hcond : s ∈ Icc (0 : ℝ) T ∧ (ρ : ℝ) ∈ Icc s T := ⟨hsT, hρmem⟩
  unfold trkS2_flowMap
  rw [dite_cond_eq_true (eq_true hcond), dite_cond_eq_true (eq_true hcond)]
  have hy := trkCK_refFlow_congr_noise hE hT hν0 w (stopPath ρ w) hs hsρ hρT
    (fun u hu => (trkCK_noise_stopPath_eq ν w ρ (hu.1.trans hu.2) hu.2).symm) z (ρ : ℝ)
    ⟨hsρ, le_rfl⟩
  have hn := trkCK_noise_stopPath_eq ν w ρ hsρ le_rfl
  simp only [hy, hn]

/-- The noise increments of the future increment path agree with those of the path on `[ρ,∞)`. -/
lemma trkCK_noise_incrPath_eq (ν : ℝ) (w : C(ℝ≥0, Pos)) (ρ : ℝ≥0) {u : ℝ}
    (hu : (ρ : ℝ) ≤ u) :
    trkS2_noise ν (trkCK_incrPath ρ w) (ρ : ℝ) u = trkS2_noise ν w (ρ : ℝ) u := by
  have hu0 : 0 ≤ u := (NNReal.coe_nonneg ρ).trans hu
  have hmax : max u.toNNReal ρ = u.toNNReal :=
    max_eq_left (Real.le_toNNReal_iff_coe_le hu0 |>.2 hu)
  have hI : noiseAt (trkCK_incrPath ρ w) u = w u.toNNReal - w ρ := by
    unfold noiseAt trkCK_incrPath
    simp only [ContinuousMap.coe_mk, hmax]
  have hI0 : noiseAt (trkCK_incrPath ρ w) (ρ : ℝ) = 0 := by
    unfold noiseAt
    rw [Real.toNNReal_coe]
    show w (max ρ ρ) - w ρ = 0
    rw [max_self, sub_self]
  unfold trkS2_noise
  rw [hI, hI0]
  unfold noiseAt
  simp

/-- Restarting the noise at `ρ` with the future increments does not change the flow on `[ρ,t]`. -/
lemma trkCK_flowMap_incr {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : trkS2_FieldData T C₀ E) (hT : 0 ≤ T) (hν0 : 0 ≤ ν) (w : C(ℝ≥0, Pos))
    (ρ : ℝ≥0) {t : ℝ} (htρ : (ρ : ℝ) ≤ t) (htT : t ≤ T) (x : Phase) :
    trkS2_flowMap hE hT hν0 w (ρ : ℝ) t x = trkS2_flowMap hE hT hν0 (trkCK_incrPath ρ w) (ρ : ℝ) t x := by
  have hρT : (ρ : ℝ) ∈ Icc (0 : ℝ) T := ⟨NNReal.coe_nonneg ρ, htρ.trans htT⟩
  have hcond : (ρ : ℝ) ∈ Icc (0 : ℝ) T ∧ t ∈ Icc (ρ : ℝ) T := ⟨hρT, htρ, htT⟩
  unfold trkS2_flowMap
  rw [dite_cond_eq_true (eq_true hcond), dite_cond_eq_true (eq_true hcond)]
  have hy := trkCK_refFlow_congr_noise hE hT hν0 w (trkCK_incrPath ρ w) (NNReal.coe_nonneg ρ)
    htρ htT (fun u hu => (trkCK_noise_incrPath_eq ν w ρ hu.1).symm) x t ⟨htρ, le_rfl⟩
  simp only [hy, trkCK_noise_incrPath_eq ν w ρ htρ]

end VPFPChaos.Tracking.Core

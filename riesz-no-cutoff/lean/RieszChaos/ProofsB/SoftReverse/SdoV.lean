module

public import RieszChaos.ProofsB.SoftReverse.SdoP
public import RieszChaos.Proofs.BeInitialCore

/-! # The Volterra identity for `P = kp10P` (prefix `sdo_`, step S4)

`P s t z z' = ∫_s^t ((W u z z' + W u z' z) - ∫ w, (W u w z * P u t w z' + P u t z w * W u w z')) du`
from the backward core identity `bi_core`, applied with the kernel clamped in time. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

set_option linter.unusedSectionVars false

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- A continuous function on the phase space bounded by `B` is integrable. -/
lemma sdo_int_bdd_cont {f : Phase → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ w, |f w| ≤ B) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs]; exact hB w)

/-- The clamped kernel `P`: continuity in `(r, z, z')` and the uniform bound. -/
theorem sdo_P_clamp_cont {Kx : ℝ → Phase → Phase → ℝ} {Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {T : ℝ} (_hT0 : 0 ≤ T) (hK : WKernel μ Kx) (hTc : Continuous Tt) {M : ℝ}
    (hM : ∀ r, ‖Tt r‖ ≤ M) (t : ℝ) :
    Continuous (fun q : ℝ × (Phase × Phase) =>
      M6.kp10P hK Tt (kpProj 0 T q.1) t q.2.1 q.2.2) := by
  have hj := kp10_joint_cont hK hTc hM
  have hmap : Continuous (fun q : ℝ × (Phase × Phase) =>
      ((kpProj 0 T q.1, t), q.2)) :=
    (((kpProj_continuous 0 T).comp continuous_fst).prodMk continuous_const).prodMk continuous_snd
  exact hj.comp hmap

/-- The operator `bi_Pg` is continuous in its time variable. -/
theorem sdo_bi_Pg_cont {Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous Tt) {M : ℝ}
    (hM : ∀ r, ‖Tt r‖ ≤ M) (t : ℝ) : Continuous (fun u : ℝ => bi_Pg Tt t u) := by
  have hV : Continuous fun u => pr_U Tt t u :=
    (kp_pr_U_cont hTc hM).comp (continuous_const.prodMk continuous_id)
  have hA : Continuous fun u => (pr_U Tt t u)† :=
    ContinuousLinearMap.adjoint.isometry.continuous.comp hV
  unfold bi_Pg
  exact continuous_const.sub (hA.mul hV)

/-- **Volterra identity** for `P = kp10P` of the kernel `W` (TeX 501-505, `bi_core`). -/
theorem sdo_P_volterra {C' d T : ℝ} {W : ℝ → Phase → Phase → ℝ}
    [MeasureTheory.Measure.IsOpenPosMeasure μ]
    (h : SdoKer C' d T μ W) {Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous Tt)
    (hM : ∀ r, ‖Tt r‖ ≤ C')
    (hrep : ∀ r, RepresentsIntegralOperator (fun z z' => W (kpProj 0 T r) z z') (Tt r)) :
    ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
      M6.kp10P h.wk Tt s t z z' = ∫ u in s..t, ((W u z z' + W u z' z)
        - ∫ w, (W u w z * M6.kp10P h.wk Tt u t w z' + M6.kp10P h.wk Tt u t z w * W u w z') ∂μ) := by
  intro s hs t ht z z'
  have hT0 : 0 ≤ T := h.T_pos.le
  obtain ⟨CP, hCP0, hCP⟩ := kp10_bdd_R (μ := μ) h.wk hTc hM (R := T) hT0
  have hmemT : ∀ r : ℝ, kpProj 0 T r ∈ Icc (-T) T := fun r =>
    ⟨by linarith [(kpProj_mem hT0 r).1], (kpProj_mem hT0 r).2⟩
  have htT : ∀ v ∈ softTimeInterval T, v ∈ Icc (-T) T := fun v hv =>
    ⟨by linarith [hv.1], hv.2⟩
  have hPb : ∀ r z0 z1, |M6.kp10P h.wk Tt (kpProj 0 T r) t z0 z1| ≤ CP := fun r z0 z1 =>
    hCP _ (hmemT r) t (htT t ht) z0 z1
  have hKb : ∀ r z0 z1, |W (kpProj 0 T r) z0 z1| ≤ C' / d ^ 2 := fun r z0 z1 =>
    h.sup _ (kpProj_mem hT0 r) z0 z1
  have hPcc : Continuous (fun r : ℝ => bi_Pg Tt t (kpProj 0 T r)) :=
    (sdo_bi_Pg_cont hTc hM t).comp (kpProj_continuous 0 T)
  have hPrep : ∀ r, RepresentsIntegralOperator (M6.kp10P h.wk Tt (kpProj 0 T r) t)
      (bi_Pg Tt t (kpProj 0 T r)) := by
    intro r
    have h1 := kp10_represents h.wk hTc hM hrep (kpProj 0 T r) t
    have hop : P_R (fun a b => pr_U Tt a b) (kpProj 0 T r) t
        = bi_Pg Tt t (kpProj 0 T r) := by
      simp only [P_R, bi_Pg, ContinuousLinearMap.mul_def]
    rw [← hop]
    exact h1
  have hPcI : ∀ r ∈ Icc 0 T, bi_Pg Tt t (kpProj 0 T r) = bi_Pg Tt t r := by
    intro r hr
    rw [kpProj_of_mem hr]
  have hcore := bi_core (μ := μ) (a := 0) (b := T) (t := t) (Tx := Tt) hTc hM
    (Kc := fun r z0 z1 => W (kpProj 0 T r) z0 z1)
    (Pk := fun r z0 z1 => M6.kp10P h.wk Tt (kpProj 0 T r) t z0 z1)
    (Pc := fun r => bi_Pg Tt t (kpProj 0 T r))
    h.wk.cont hKb hrep (sdo_P_clamp_cont hT0 h.wk hTc hM t) hPb hPcc hPrep hPcI
    ⟨hs.1, hs.2⟩ ⟨ht.1, ht.2⟩ z z'
  have hPt : M6.kp10P h.wk Tt (kpProj 0 T t) t z z' = 0 := by
    rw [kpProj_of_mem ⟨ht.1, ht.2⟩]
    exact sdo_P_diag h.wk t z z'
  have hPs : M6.kp10P h.wk Tt (kpProj 0 T s) t z z' = M6.kp10P h.wk Tt s t z z' := by
    rw [kpProj_of_mem ⟨hs.1, hs.2⟩]
  have key : M6.kp10P h.wk Tt s t z z' = ∫ u in s..t, -(bi_Gk μ (fun r z0 z1 => W (kpProj 0 T r) z0 z1)
      (fun r z0 z1 => M6.kp10P h.wk Tt (kpProj 0 T r) t z0 z1) u z z') := by
    rw [intervalIntegral.integral_neg]
    simp only at hcore
    linarith [hcore, hPt, hPs]
  rw [key]
  refine intervalIntegral.integral_congr fun u hu => ?_
  have hu' : u ∈ softTimeInterval T := uIcc_subset_Icc hs ht hu
  have hqu : kpProj 0 T u = u := kpProj_of_mem hu'
  have hC0 : 0 ≤ C' := by linarith [h.C'_one]
  have hWc : ∀ z0 : Phase, Continuous (fun w : Phase => W u w z0) := fun z0 => by
    have hc : Continuous (fun w : Phase => W (kpProj 0 T u) w z0) :=
      h.wk.cont.comp (f := fun w : Phase => (u, (w, z0)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    simpa only [hqu] using hc
  have hPc1 : Continuous (fun w : Phase => M6.kp10P h.wk Tt u t w z') :=
    (kp10_joint_cont h.wk hTc hM).comp (f := fun w : Phase => ((u, t), (w, z')))
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hPc2 : Continuous (fun w : Phase => M6.kp10P h.wk Tt u t z w) :=
    (kp10_joint_cont h.wk hTc hM).comp (f := fun w : Phase => ((u, t), (z, w)))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hA : Integrable (fun w : Phase => W u w z * M6.kp10P h.wk Tt u t w z') μ :=
    sdo_int_bdd_cont ((hWc z).mul hPc1) (B := C' / d ^ 2 * CP) (fun w => by
      rw [abs_mul]
      exact mul_le_mul (h.sup u hu' w z) (hCP u (htT u hu') t (htT t ht) w z') (abs_nonneg _)
        (div_nonneg hC0 (sq_nonneg _)))
  have hB : Integrable (fun w : Phase => M6.kp10P h.wk Tt u t z w * W u w z') μ :=
    sdo_int_bdd_cont (hPc2.mul (hWc z')) (B := CP * (C' / d ^ 2)) (fun w => by
      rw [abs_mul]
      exact mul_le_mul (hCP u (htT u hu') t (htT t ht) z w) (h.sup u hu' w z') (abs_nonneg _)
        hCP0)
  simp only [bi_Gk, kernelComposition, transposedKernel, hqu]
  rw [integral_add hA hB]
  ring

end RieszChaos.ProofsB

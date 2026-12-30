module

public import RieszChaos.ProofsB.SoftReverse.SdgGradA

/-! # The differentiated Volterra identity and its `L²(μ⊗μ)` bound (prefix `sdg_`) -/

set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

attribute [local irreducible] sdx_D1 sdx_D2

/-- The first derivative term: derivative of the source `b`. -/
noncomputable def sdgV1 (Wf : ℝ → Phase → Phase → ℝ) (q : ℝ × Phase × Phase) : Phase →L[ℝ] ℝ :=
  sdx_D1 (Wf q.1) q.2.1 q.2.2 + sdx_D2 (Wf q.1) q.2.2 q.2.1

/-- The second term: derivative falls on `W`. -/
noncomputable def sdgV2 (μ : Measure Phase) (Wf Pf : ℝ → Phase → Phase → ℝ)
    (q : ℝ × Phase × Phase) : Phase →L[ℝ] ℝ :=
  ∫ w, Pf q.1 w q.2.2 • sdx_D2 (Wf q.1) w q.2.1 ∂μ

/-- The third term: derivative falls on `P`. -/
noncomputable def sdgV3 (μ : Measure Phase) (Wf Pf : ℝ → Phase → Phase → ℝ)
    (q : ℝ × Phase × Phase) : Phase →L[ℝ] ℝ :=
  ∫ w, Wf q.1 w q.2.2 • sdx_D1 (Pf q.1) q.2.1 w ∂μ

/-- Data for the generic step: continuous, `C¹`, bounded kernels with bounded derivatives. -/
structure SdgKer (F : ℝ → Phase → Phase → ℝ) (B D : ℝ) : Prop where
  cont : Continuous (fun p : ℝ × Phase × Phase => F p.1 p.2.1 p.2.2)
  c1 : ∀ u, ContDiff ℝ 1 (fun p : Phase × Phase => F u p.1 p.2)
  bd : ∀ u a b, |F u a b| ≤ B
  bd1 : ∀ u a b, ‖sdx_D1 (F u) a b‖ ≤ D
  bd2 : ∀ u a b, ‖sdx_D2 (F u) a b‖ ≤ D

lemma sdg_V1_meas {Wf : ℝ → Phase → Phase → ℝ} {B D : ℝ} (hW : SdgKer Wf B D) :
    StronglyMeasurable (sdgV1 Wf) := by
  have h2 := (sdg_D2_meas hW.cont hW.c1).comp_measurable
    (g := fun q : ℝ × Phase × Phase => (q.1, q.2.2, q.2.1))
    (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.comp measurable_snd)))
  exact (sdg_D1_meas hW.cont hW.c1).add h2

lemma sdg_V2_meas {Wf Pf : ℝ → Phase → Phase → ℝ} {B D B' D' : ℝ} (hW : SdgKer Wf B D)
    (hP : SdgKer Pf B' D') : StronglyMeasurable (sdgV2 μ Wf Pf) := by
  have hp : StronglyMeasurable (fun r : (ℝ × Phase × Phase) × Phase => Pf r.1.1 r.2 r.1.2.2) :=
    (hP.cont.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.prodMk (continuous_snd.comp (continuous_snd.comp continuous_fst))))).stronglyMeasurable
  have hg : Measurable (fun r : (ℝ × Phase × Phase) × Phase =>
      ((r.1.1, r.2, r.1.2.1) : ℝ × Phase × Phase)) := by fun_prop
  have hd : StronglyMeasurable (fun r : (ℝ × Phase × Phase) × Phase => sdx_D2 (Wf r.1.1) r.2 r.1.2.1) :=
    (sdg_D2_meas hW.cont hW.c1).comp_measurable hg
  exact (hp.smul hd).integral_prod_right' (ν := μ)

lemma sdg_V3_meas {Wf Pf : ℝ → Phase → Phase → ℝ} {B D B' D' : ℝ} (hW : SdgKer Wf B D)
    (hP : SdgKer Pf B' D') : StronglyMeasurable (sdgV3 μ Wf Pf) := by
  have hp : StronglyMeasurable (fun r : (ℝ × Phase × Phase) × Phase => Wf r.1.1 r.2 r.1.2.2) :=
    (hW.cont.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.prodMk (continuous_snd.comp (continuous_snd.comp continuous_fst))))).stronglyMeasurable
  have hg : Measurable (fun r : (ℝ × Phase × Phase) × Phase =>
      ((r.1.1, r.1.2.1, r.2) : ℝ × Phase × Phase)) := by fun_prop
  have hd : StronglyMeasurable (fun r : (ℝ × Phase × Phase) × Phase => sdx_D1 (Pf r.1.1) r.1.2.1 r.2) :=
    (sdg_D1_meas hP.cont hP.c1).comp_measurable hg
  exact (hp.smul hd).integral_prod_right' (ν := μ)

lemma sdg_V1_bd {Wf : ℝ → Phase → Phase → ℝ} {B D : ℝ} (hW : SdgKer Wf B D)
    (q : ℝ × Phase × Phase) : ‖sdgV1 Wf q‖ ≤ 2 * D := by
  refine (norm_add_le _ _).trans ?_
  linarith [hW.bd1 q.1 q.2.1 q.2.2, hW.bd2 q.1 q.2.2 q.2.1]

lemma sdg_smul_int_bd {c : Phase → ℝ} {V : Phase → (Phase →L[ℝ] ℝ)} {B D : ℝ}
    (hc : ∀ w, |c w| ≤ B) (hV : ∀ w, ‖V w‖ ≤ D) : ‖∫ w, c w • V w ∂μ‖ ≤ B * D := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun w => c w • V w) (C := B * D)
    (ae_of_all _ fun w => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hc w) (hV w) (norm_nonneg _) ((abs_nonneg _).trans (hc w)))
  simpa using h

/-- The derivative of the Volterra identity in the first mark. -/
lemma sdg_grad_formula {Wf Pf : ℝ → Phase → Phase → ℝ} {B D B' D' : ℝ} (hW : SdgKer Wf B D)
    (hP : SdgKer Pf B' D') {s t : ℝ} (hst : s ≤ t) {P0 : Phase → Phase → ℝ}
    (hvol : ∀ z z', P0 z z' = ∫ u in s..t, ((Wf u z z' + Wf u z' z)
      - ∫ w, (Wf u w z * Pf u w z' + Pf u z w * Wf u w z') ∂μ))
    (z z' : Phase) :
    fderiv ℝ (fun a => P0 a z') z
      = (∫ u in Ioc s t, sdgV1 Wf (u, z, z'))
        - (∫ u in Ioc s t, sdgV2 μ Wf Pf (u, z, z'))
        - ∫ u in Ioc s t, sdgV3 μ Wf Pf (u, z, z') := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hW.bd 0 0 0)
  have hB'0 : 0 ≤ B' := (abs_nonneg _).trans (hP.bd 0 0 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hW.bd1 0 0 0)
  have hD'0 : 0 ≤ D' := (norm_nonneg _).trans (hP.bd1 0 0 0)
  -- slices
  have sW : ∀ a b : Phase, Continuous (fun u => Wf u a b) := fun a b =>
    hW.cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have sWw : ∀ (u : ℝ) (b : Phase), Continuous (fun w => Wf u w b) := fun u b =>
    hW.cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have sPw : ∀ (u : ℝ) (b : Phase), Continuous (fun w => Pf u w b) := fun u b =>
    hP.cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have sPz : ∀ (u : ℝ) (a : Phase), Continuous (fun w => Pf u a w) := fun u a =>
    hP.cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  set f : Phase → ℝ → ℝ := fun a u => (Wf u a z' + Wf u z' a)
    - ((∫ w, Wf u w a * Pf u w z' ∂μ) + ∫ w, Pf u a w * Wf u w z' ∂μ) with hfdef
  set f' : Phase → ℝ → (Phase →L[ℝ] ℝ) := fun a u =>
    sdgV1 Wf (u, a, z') - sdgV2 μ Wf Pf (u, a, z') - sdgV3 μ Wf Pf (u, a, z') with hf'def
  have hfun : (fun a => P0 a z') = fun a => ∫ u in Ioc s t, f a u := by
    funext a
    rw [hvol a z', intervalIntegral.integral_of_le hst]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [hfdef]
    rw [integral_add]
    · exact sdx_bdd_int ((sWw u a).mul (sPw u z')).measurable (D := B * B') (fun w => by
        rw [abs_mul]; exact mul_le_mul (hW.bd _ _ _) (hP.bd _ _ _) (abs_nonneg _) hB0)
    · exact sdx_bdd_int ((sPz u a).mul (sWw u z')).measurable (D := B' * B) (fun w => by
        rw [abs_mul]; exact mul_le_mul (hP.bd _ _ _) (hW.bd _ _ _) (abs_nonneg _) hB'0)
  have hder : ∀ (u : ℝ) (a : Phase), HasFDerivAt (fun b => f b u) (f' a u) a := by
    intro u a
    have h1 := sdx_D1_has (hW.c1 u) a z'
    have h2 := sdx_D2_has (hW.c1 u) z' a
    have h3 := sdx_deriv_int (μ := μ) (G := fun w b => Wf u w b) (Gd := fun w b => sdx_D2 (Wf u) w b)
      (c := fun w => Pf u w z') ((hW.c1 u).continuous) (sdx_D2_cont (hW.c1 u))
      (sdx_D2_has (hW.c1 u)) (sPw u z') (B := B) (E := D) (C := B') (hW.bd u) (hW.bd2 u)
      (fun w => hP.bd _ _ _) a
    have h4 := sdx_deriv_int (μ := μ) (G := fun w b => Pf u b w) (Gd := fun w b => sdx_D1 (Pf u) b w)
      (c := fun w => Wf u w z') ((hP.c1 u).continuous.comp continuous_swap)
      ((sdx_D1_cont (hP.c1 u)).comp continuous_swap)
      (fun w b => sdx_D1_has (hP.c1 u) b w) (sWw u z') (B := B') (E := D') (C := B)
      (fun w b => hP.bd u b w) (fun w b => hP.bd1 u b w) (fun w => hW.bd _ _ _) a
    have h := (h1.add h2).sub (h3.add h4)
    have e : f' a u = sdx_D1 (Wf u) a z' + sdx_D2 (Wf u) z' a
        - ((∫ w, Pf u w z' • sdx_D2 (Wf u) w a ∂μ) + ∫ w, Wf u w z' • sdx_D1 (Pf u) a w ∂μ) := by
      simp only [hf'def, sdgV1, sdgV2, sdgV3]
      abel
    rw [e]
    exact h
  have m1 : ∀ a : Phase, Measurable (fun u : ℝ => f a u) := by
    intro a
    have i1 : Measurable (fun u : ℝ => ∫ w, Wf u w a * Pf u w z' ∂μ) :=
      sdx_meas_int (f := fun (u : ℝ) (w : Phase) => Wf u w a * Pf u w z')
        ((hW.cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).mul
          (hP.cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))).measurable
    have i2 : Measurable (fun u : ℝ => ∫ w, Pf u a w * Wf u w z' ∂μ) :=
      sdx_meas_int (f := fun (u : ℝ) (w : Phase) => Pf u a w * Wf u w z')
        ((hP.cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).mul
          (hW.cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))).measurable
    exact ((sW a z').measurable.add (sW z' a).measurable).sub (i1.add i2)
  have msl : Measurable (fun u : ℝ => ((u, z, z') : ℝ × Phase × Phase)) :=
    measurable_id.prodMk measurable_const
  have v1 : StronglyMeasurable (fun u : ℝ => sdgV1 Wf (u, z, z')) :=
    (sdg_V1_meas hW).comp_measurable msl
  have v2 : StronglyMeasurable (fun u : ℝ => sdgV2 μ Wf Pf (u, z, z')) :=
    (sdg_V2_meas hW hP).comp_measurable msl
  have v3 : StronglyMeasurable (fun u : ℝ => sdgV3 μ Wf Pf (u, z, z')) :=
    (sdg_V3_meas hW hP).comp_measurable msl
  have b1 : ∀ u a, ‖sdgV1 Wf (u, a, z')‖ ≤ 2 * D := fun u a => sdg_V1_bd hW _
  have b2 : ∀ u a, ‖sdgV2 μ Wf Pf (u, a, z')‖ ≤ B' * D := fun u a =>
    sdg_smul_int_bd (fun w => hP.bd _ _ _) (fun w => hW.bd2 _ _ _)
  have b3 : ∀ u a, ‖sdgV3 μ Wf Pf (u, a, z')‖ ≤ B * D' := fun u a =>
    sdg_smul_int_bd (fun w => hW.bd _ _ _) (fun w => hP.bd1 _ _ _)
  have hfb : ∀ u, |f z u| ≤ (B + B) + (B * B' + B' * B) := by
    intro u
    have q1 : |∫ w, Wf u w z * Pf u w z' ∂μ| ≤ B * B' := sdg_int_const_bound (fun w => by
      rw [abs_mul]; exact mul_le_mul (hW.bd _ _ _) (hP.bd _ _ _) (abs_nonneg _) hB0)
    have q2 : |∫ w, Pf u z w * Wf u w z' ∂μ| ≤ B' * B := sdg_int_const_bound (fun w => by
      rw [abs_mul]; exact mul_le_mul (hP.bd _ _ _) (hW.bd _ _ _) (abs_nonneg _) hB'0)
    simp only [hfdef]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact (abs_add_le _ _).trans (add_le_add (hW.bd _ _ _) (hW.bd _ _ _))
    · exact (abs_add_le _ _).trans (add_le_add q1 q2)
  have H : HasFDerivAt (fun a => ∫ u in Ioc s t, f a u) (∫ u in Ioc s t, f' z u) z := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := f) (F' := f') (bound := fun _ => 2 * D + B' * D + B * D') (s := univ)
      Filter.univ_mem ?_ ?_ ?_ ?_ (integrable_const _) ?_
    · exact Filter.Eventually.of_forall fun a => (m1 a).aestronglyMeasurable
    · exact Integrable.of_bound (m1 z).aestronglyMeasurable _
        (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hfb u)
    · exact ((v1.sub v2).sub v3).aestronglyMeasurable
    · refine ae_of_all _ fun u a _ => ?_
      refine (norm_sub_le _ _).trans (add_le_add ?_ (b3 u a))
      exact (norm_sub_le _ _).trans (add_le_add (b1 u a) (b2 u a))
    · exact ae_of_all _ fun u a _ => hder u a
  rw [hfun, H.fderiv]
  have j1 : Integrable (fun u => sdgV1 Wf (u, z, z')) (volume.restrict (Ioc s t)) :=
    Integrable.of_bound v1.aestronglyMeasurable _ (ae_of_all _ fun u => b1 u z)
  have j2 : Integrable (fun u => sdgV2 μ Wf Pf (u, z, z')) (volume.restrict (Ioc s t)) :=
    Integrable.of_bound v2.aestronglyMeasurable _ (ae_of_all _ fun u => b2 u z)
  have j3 : Integrable (fun u => sdgV3 μ Wf Pf (u, z, z')) (volume.restrict (Ioc s t)) :=
    Integrable.of_bound v3.aestronglyMeasurable _ (ae_of_all _ fun u => b3 u z)
  have j12 : Integrable (fun u => sdgV1 Wf (u, z, z') - sdgV2 μ Wf Pf (u, z, z'))
      (volume.restrict (Ioc s t)) := j1.sub j2
  simp only [hf'def]
  rw [integral_sub j12 j3, integral_sub j1 j2]

/-- `L²` bound of the second term at fixed time. -/
lemma sdg_V2_L2 {Wf Pf : ℝ → Phase → Phase → ℝ} {B D B' D' : ℝ} (hW : SdgKer Wf B D)
    (hP : SdgKer Pf B' D') (u : ℝ) {Λ N0 : ℝ} (hΛ0 : 0 ≤ Λ)
    (h₁ : ∀ z, ∫ w, ‖sdx_D2 (Wf u) w z‖ ∂μ ≤ Λ) (h₂ : ∀ w, ∫ z, ‖sdx_D2 (Wf u) w z‖ ∂μ ≤ Λ)
    (hN : ∫ z, ∫ z', (Pf u z z') ^ 2 ∂μ ∂μ ≤ N0) :
    ∫ z, ∫ z', ‖sdgV2 μ Wf Pf (u, z, z')‖ ^ 2 ∂μ ∂μ ≤ Λ ^ 2 * N0 := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hW.bd1 0 0 0)
  have hB'0 : 0 ≤ B' := (abs_nonneg _).trans (hP.bd 0 0 0)
  set k : Phase → Phase → ℝ := fun w z => ‖sdx_D2 (Wf u) w z‖ with hkdef
  set F : Phase → Phase → ℝ := fun w z' => |Pf u w z'| with hFdef
  have hkm : Measurable (fun p : Phase × Phase => k p.1 p.2) :=
    (sdx_D2_cont (hW.c1 u)).norm.measurable
  have hFm : Measurable (fun p : Phase × Phase => F p.1 p.2) :=
    continuous_abs.measurable.comp (hP.c1 u).continuous.measurable
  have hkB : ∀ w z, |k w z| ≤ D := fun w z => by
    simp only [hkdef]; rw [abs_of_nonneg (norm_nonneg _)]; exact hW.bd2 u w z
  have hFB : ∀ w z, |F w z| ≤ B' := fun w z => by
    simp only [hFdef, abs_abs]; exact hP.bd u w z
  have hS := sdx_schur_L2 (μ := μ) (k := k) (F := F) (fun _ _ => norm_nonneg _) hkm hkB hFm hFB
    (a₁ := Λ) (a₂ := Λ) h₁ h₂
  have hpt : ∀ z z', ‖sdgV2 μ Wf Pf (u, z, z')‖ ^ 2 ≤ (∫ w, k w z * F w z' ∂μ) ^ 2 := by
    intro z z'
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have hi : Integrable (fun w => k w z * F w z') μ :=
      sdx_bdd_int ((hkm.comp (measurable_id.prodMk measurable_const)).mul
        (hFm.comp (measurable_id.prodMk measurable_const))) (D := D * B') (fun w => by
        rw [abs_mul]; exact mul_le_mul (hkB _ _) (hFB _ _) (abs_nonneg _) hD0)
    refine norm_integral_le_of_norm_le hi (ae_of_all _ fun w => ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
  have hm : Measurable (fun p : Phase × Phase => ∫ w, k w p.1 * F w p.2 ∂μ) :=
    sdx_meas_int (f := fun (q : Phase × Phase) (w : Phase) => k w q.1 * F w q.2)
      ((hkm.comp (measurable_snd.prodMk (measurable_fst.fst))).mul
        (hFm.comp (measurable_snd.prodMk (measurable_fst.snd))))
  have hmb : ∀ z z', |(∫ w, k w z * F w z' ∂μ) ^ 2| ≤ (D * B') ^ 2 := fun z z' => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (sdg_int_const_bound (fun w => by
      rw [abs_mul]; exact mul_le_mul (hkB _ _) (hFB _ _) (abs_nonneg _) hD0)) 2
  have i1 : ∀ z, Integrable (fun z' => (∫ w, k w z * F w z' ∂μ) ^ 2) μ := fun z =>
    sdx_bdd_int ((hm.comp (measurable_const.prodMk measurable_id)).pow_const 2) (hmb z)
  have i2 : Integrable (fun z => ∫ z', (∫ w, k w z * F w z' ∂μ) ^ 2 ∂μ) μ :=
    sdx_bdd_int (sdx_meas_int (f := fun z z' : Phase => (∫ w, k w z * F w z' ∂μ) ^ 2)
      (hm.pow_const 2)) (D := (D * B') ^ 2) (fun z => sdg_int_const_bound (hmb z))
  have s1 : ∫ z, ∫ z', ‖sdgV2 μ Wf Pf (u, z, z')‖ ^ 2 ∂μ ∂μ
      ≤ ∫ z, ∫ z', (∫ w, k w z * F w z' ∂μ) ^ 2 ∂μ ∂μ :=
    integral_mono_of_nonneg (ae_of_all _ fun z => integral_nonneg fun z' => sq_nonneg _) i2
      (ae_of_all _ fun z => integral_mono_of_nonneg (ae_of_all _ fun z' => sq_nonneg _) (i1 z)
        (ae_of_all _ fun z' => hpt z z'))
  refine s1.trans (hS.trans ?_)
  have e : ∫ w, ∫ z', (F w z') ^ 2 ∂μ ∂μ = ∫ z, ∫ z', (Pf u z z') ^ 2 ∂μ ∂μ := by
    simp only [hFdef, sq_abs]
  rw [e, sq]
  exact mul_le_mul_of_nonneg_left hN (mul_nonneg hΛ0 hΛ0)

set_option maxHeartbeats 800000 in
-- Schur bound after swapping the marks
/-- `L²` bound of the third term at fixed time. -/
lemma sdg_V3_L2 {Wf Pf : ℝ → Phase → Phase → ℝ} {B D B' D' : ℝ} (hW : SdgKer Wf B D)
    (hP : SdgKer Pf B' D') (u : ℝ) {L : ℝ} (hL0 : 0 ≤ L)
    (h₁ : ∀ z', ∫ w, |Wf u w z'| ∂μ ≤ L) (h₂ : ∀ w, ∫ z', |Wf u w z'| ∂μ ≤ L) :
    ∫ z, ∫ z', ‖sdgV3 μ Wf Pf (u, z, z')‖ ^ 2 ∂μ ∂μ
      ≤ L ^ 2 * ∫ z, ∫ z', ‖sdx_D1 (Pf u) z z'‖ ^ 2 ∂μ ∂μ := by
  have hD'0 : 0 ≤ D' := (norm_nonneg _).trans (hP.bd1 0 0 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hW.bd 0 0 0)
  set k : Phase → Phase → ℝ := fun w z' => |Wf u w z'| with hkdef
  set F : Phase → Phase → ℝ := fun w z => ‖sdx_D1 (Pf u) z w‖ with hFdef
  have hkm : Measurable (fun p : Phase × Phase => k p.1 p.2) :=
    continuous_abs.measurable.comp (hW.c1 u).continuous.measurable
  have hFm : Measurable (fun p : Phase × Phase => F p.1 p.2) :=
    ((sdx_D1_cont (hP.c1 u)).norm.measurable).comp measurable_swap
  have hkB : ∀ w z, |k w z| ≤ B := fun w z => by
    simp only [hkdef, abs_abs]; exact hW.bd u w z
  have hFB : ∀ w z, |F w z| ≤ D' := fun w z => by
    simp only [hFdef]; rw [abs_of_nonneg (norm_nonneg _)]; exact hP.bd1 u z w
  have hS := sdx_schur_L2 (μ := μ) (k := k) (F := F) (fun _ _ => abs_nonneg _) hkm hkB hFm hFB
    (a₁ := L) (a₂ := L) h₁ h₂
  have hpt : ∀ z z', ‖sdgV3 μ Wf Pf (u, z, z')‖ ^ 2 ≤ (∫ w, k w z' * F w z ∂μ) ^ 2 := by
    intro z z'
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have hi : Integrable (fun w => k w z' * F w z) μ :=
      sdx_bdd_int ((hkm.comp (measurable_id.prodMk measurable_const)).mul
        (hFm.comp (measurable_id.prodMk measurable_const))) (D := B * D') (fun w => by
        rw [abs_mul]; exact mul_le_mul (hkB _ _) (hFB _ _) (abs_nonneg _) hB0)
    refine norm_integral_le_of_norm_le hi (ae_of_all _ fun w => ?_)
    rw [norm_smul, Real.norm_eq_abs]
  have hm : Measurable (fun p : Phase × Phase => ∫ w, k w p.2 * F w p.1 ∂μ) :=
    sdx_meas_int (f := fun (q : Phase × Phase) (w : Phase) => k w q.2 * F w q.1)
      ((hkm.comp (measurable_snd.prodMk (measurable_fst.snd))).mul
        (hFm.comp (measurable_snd.prodMk (measurable_fst.fst))))
  have hmb : ∀ z z', |(∫ w, k w z' * F w z ∂μ) ^ 2| ≤ (B * D') ^ 2 := fun z z' => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (sdg_int_const_bound (fun w => by
      rw [abs_mul]; exact mul_le_mul (hkB _ _) (hFB _ _) (abs_nonneg _) hB0)) 2
  have i1 : ∀ z, Integrable (fun z' => (∫ w, k w z' * F w z ∂μ) ^ 2) μ := fun z =>
    sdx_bdd_int ((hm.comp (measurable_const.prodMk measurable_id)).pow_const 2) (hmb z)
  have i2 : Integrable (fun z => ∫ z', (∫ w, k w z' * F w z ∂μ) ^ 2 ∂μ) μ :=
    sdx_bdd_int (sdx_meas_int (f := fun z z' : Phase => (∫ w, k w z' * F w z ∂μ) ^ 2)
      (hm.pow_const 2)) (D := (B * D') ^ 2) (fun z => sdg_int_const_bound (hmb z))
  have s1 : ∫ z, ∫ z', ‖sdgV3 μ Wf Pf (u, z, z')‖ ^ 2 ∂μ ∂μ
      ≤ ∫ z, ∫ z', (∫ w, k w z' * F w z ∂μ) ^ 2 ∂μ ∂μ :=
    integral_mono_of_nonneg (ae_of_all _ fun z => integral_nonneg fun z' => sq_nonneg _) i2
      (ae_of_all _ fun z => integral_mono_of_nonneg (ae_of_all _ fun z' => sq_nonneg _) (i1 z)
        (ae_of_all _ fun z' => hpt z z'))
  have sw : ∫ z, ∫ z', (∫ w, k w z' * F w z ∂μ) ^ 2 ∂μ ∂μ
      = ∫ z', ∫ z, (∫ w, k w z' * F w z ∂μ) ^ 2 ∂μ ∂μ :=
    integral_integral_swap (f := fun z z' => (∫ w, k w z' * F w z ∂μ) ^ 2)
      (sdx_bdd_int2 (hm.pow_const 2) (D := (B * D') ^ 2) (fun p => hmb p.1 p.2))
  refine s1.trans (sw.le.trans (hS.trans ?_))
  have e : ∫ w, ∫ z, (F w z) ^ 2 ∂μ ∂μ = ∫ z, ∫ z', ‖sdx_D1 (Pf u) z z'‖ ^ 2 ∂μ ∂μ := by
    refine integral_integral_swap (f := fun w z => (F w z) ^ 2) ?_
    exact sdx_bdd_int2 (hFm.pow_const 2) (D := D' ^ 2) (fun p =>
      (abs_pow (F p.1 p.2) 2).le.trans (pow_le_pow_left₀ (abs_nonneg _) (hFB p.1 p.2) 2))
  rw [e, sq]

end RieszChaos.ProofsB

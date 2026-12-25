module

public import ChaosF.Final.Proofs.WpoG
public import ChaosF.Final.ExtrasDefs

/-! # Job WPO, step W3d (E3, time, smooth, cont, jets): the mollified test as a `PotData` field.

For a test `φ` (`WeakTest T pad K φ`) and a kernel `η`, `h t = wpo_mol (φ t) η`, `s t = velocityGrad h t`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology
open scoped ContDiff
open ChaosF
open InnerProductSpace (toDual)

theorem wpo_slice_fderiv (f : Phase → ℝ) (hf : Differentiable ℝ f) (z : Phase) :
    fderiv ℝ (fun v : Pos => f (z.1, v)) z.2 = (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ Pos Pos) := by
  have h1 : HasFDerivAt (fun v : Pos => (z.1, v)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2)
    exact h.congr_fderiv (ContinuousLinearMap.ext fun v => by simp)
  exact ((hf (z.1, z.2)).hasFDerivAt.comp z.2 h1).fderiv

/-- The restriction of a linear form on `Phase` to the velocity directions. -/
noncomputable def wpoRestrL : (Phase →L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ Pos Phase ℝ).flip (ContinuousLinearMap.inr ℝ Pos Pos)

theorem wpoRestrL_apply (L : Phase →L[ℝ] ℝ) : wpoRestrL L = L.comp (ContinuousLinearMap.inr ℝ Pos Pos) := rfl

/-- The velocity gradient of a differentiable `f` is the Riesz map of the restricted differential. -/
theorem wpo_velGrad_eq (f : Phase → ℝ) (hf : Differentiable ℝ f) (z : Phase) :
    gradient (fun v : Pos => f (z.1, v)) z.2 = (InnerProductSpace.toDual ℝ Pos).symm (wpoRestrL (fderiv ℝ f z)) := by
  unfold gradient
  rw [wpo_slice_fderiv f hf z, wpoRestrL_apply]

/-- Time regularity of the mollified derivatives: `C^1` jointly on the window. -/
theorem wpo_conv_C1 {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {W : Set ℝ}
    (hW : IsOpen W) {φ : ℝ → Phase → ℝ} (hφ1 : ContDiffOn ℝ 1 (fun p : ℝ × Phase => φ p.1 p.2) (W ×ˢ univ))
    {G : Phase → X} (hG : Continuous G) (hGc : HasCompactSupport G) :
    ContDiffOn ℝ 1 (fun q : ℝ × Phase => wpo_convK G (φ q.1) q.2) (W ×ˢ univ) := by
  refine (wpo_param_contDiffOn hW hφ1 (wpoSmul X) hG hGc).congr fun q _ => ?_
  simp [wpo_convK, wpoSmul_apply']

/-- Smoothness of the mollification of a locally integrable test by a smooth compact kernel. -/
theorem wpo_mol_contDiff {η ψ : Phase → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hψ : Continuous ψ) : ContDiff ℝ (⊤ : ℕ∞) (wpo_mol ψ η) := by
  rw [wpo_mol_eq_convK, wpo_convK_eq_conv]
  exact hηc.contDiff_convolution_right (L := wpoSmul ℝ) hψ.locallyIntegrable hη

theorem wpo_mol_fderiv {η ψ : Phase → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hψ : Continuous ψ) (z : Phase) : fderiv ℝ (wpo_mol ψ η) z = wpo_convK (fderiv ℝ η) ψ z := by
  rw [wpo_mol_eq_convK]
  exact (wpo_convK_hasFDerivAt hη hηc hψ z).fderiv

/-- Jet bound of the velocity gradient of the mollified test (orders `j ≤ 3`). -/
theorem wpo_jets {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hT : WeakTest T pad K φ) {η : Phase → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) (hη0 : ∀ y, 0 ≤ η y) (hint : ∫ y : Phase, η y = 1)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) (j : ℕ) (hj : j ≤ 3) :
    ‖iteratedFDeriv ℝ j (fun z : Phase => (InnerProductSpace.toDual ℝ Pos).symm
      (wpoRestrL (fderiv ℝ (wpo_mol (φ t) η) z))) z‖ ≤ ‖wpoRestrL‖ * K := by
  have hφ4 : ContDiff ℝ 4 (φ t) := hT.smooth_phase t ht
  have hφc : Continuous (φ t) := hφ4.continuous
  have hsm := wpo_mol_contDiff hη hηc hφc
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (wpo_mol (φ t) η)) := (contDiff_infty_iff_fderiv.mp hsm).2
  have key : ‖iteratedFDeriv ℝ j (fun z : Phase => (InnerProductSpace.toDual ℝ Pos).symm
      (wpoRestrL (fderiv ℝ (wpo_mol (φ t) η) z))) z‖ =
      ‖iteratedFDeriv ℝ j (fun z : Phase => wpoRestrL (fderiv ℝ (wpo_mol (φ t) η) z)) z‖ :=
    LinearIsometryEquiv.norm_iteratedFDeriv_comp_left _ _ _ _
  rw [key]
  have h1 : ‖iteratedFDeriv ℝ j (fun z : Phase => wpoRestrL (fderiv ℝ (wpo_mol (φ t) η) z)) z‖ ≤
      ‖wpoRestrL‖ * ‖iteratedFDeriv ℝ j (fun z : Phase => fderiv ℝ (wpo_mol (φ t) η) z) z‖ :=
    ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ (hfd.contDiffAt) (by simp)
  refine h1.trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  have hmolF : wpo_mol (φ t) η = wpo_molF (φ t) η := funext fun w => (wpo_molF_real _ _ w).symm
  have hb := wpo_iter_norm_le η hη0 hη.continuous hηc hint (j + 1) ℝ (φ t) K
    (hφ4.of_le (by norm_cast; omega)) (fun i hi w => hT.bounded t ht w i (by omega)) z
  rw [← hmolF] at hb
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg wpoRestrL)

/-- The velocity gradient of the mollified test is continuous on the window. -/
theorem wpo_velGrad_cont {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hT : WeakTest T pad K φ) {η : Phase → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) :
    ContinuousOn (fun p : ℝ × Phase => gradient (fun v : Pos => wpo_mol (φ p.1) η (p.2.1, v)) p.2.2)
      (paddedWindow T pad ×ˢ (univ : Set Phase)) := by
  have hWo : IsOpen (paddedWindow T pad) := isOpen_Ioo
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_cast)
  have hC1 := wpo_conv_C1 hWo hT.time_C1 (G := fderiv ℝ η) (hη1.continuous_fderiv (by norm_num))
    (hηc.fderiv (𝕜 := ℝ))
  have hcomp : ContinuousOn (fun p : ℝ × Phase => (InnerProductSpace.toDual ℝ Pos).symm
      (wpoRestrL (wpo_convK (fderiv ℝ η) (φ p.1) p.2)))
      (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    ((InnerProductSpace.toDual ℝ Pos).symm.continuous.comp wpoRestrL.continuous).comp_continuousOn
      hC1.continuousOn
  refine hcomp.congr fun p hp => ?_
  have hφc : Continuous (φ p.1) := (hT.smooth_phase p.1 hp.1).continuous
  have hdiff : Differentiable ℝ (wpo_mol (φ p.1) η) :=
    (wpo_mol_contDiff hη hηc hφc).differentiable (by simp)
  rw [wpo_velGrad_eq _ hdiff p.2, wpo_mol_fderiv hη1 hηc hφc p.2]

/-- The time clause of `PotData` for the mollified test (`i` any order). -/
theorem wpo_time_clause {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hT : WeakTest T pad K φ) {η : Phase → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) (i : ℕ) :
    ContDiffOn ℝ 1 (fun p : ℝ × Phase => iteratedFDeriv ℝ i (wpo_mol (φ p.1) η) p.2)
      (paddedWindow T pad ×ˢ (univ : Set Phase)) := by
  have hWo : IsOpen (paddedWindow T pad) := isOpen_Ioo
  have hG := hη.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)
  have hC := wpo_conv_C1 hWo hT.time_C1 (G := iteratedFDeriv ℝ i η) hG (hηc.iteratedFDeriv i)
  refine hC.congr fun q hq => ?_
  rw [wpo_mol_eq_convK]
  exact wpo_convK_iter i ℝ η hη hηc (φ q.1) (hT.smooth_phase q.1 hq.1).continuous q.2

/-- The slice regularity `ContDiff ℝ 3` of the velocity gradient of the mollified test. -/
theorem wpo_slice_clause {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hT : WeakTest T pad K φ) {η : Phase → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    ContDiff ℝ 3 (fun z : Phase => gradient (fun v : Pos => wpo_mol (φ t) η (z.1, v)) z.2) := by
  have hφc : Continuous (φ t) := (hT.smooth_phase t ht).continuous
  have hsm := wpo_mol_contDiff hη hηc hφc
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (wpo_mol (φ t) η)) := (contDiff_infty_iff_fderiv.mp hsm).2
  have hfun : (fun z : Phase => gradient (fun v : Pos => wpo_mol (φ t) η (z.1, v)) z.2) =
      fun z : Phase => (InnerProductSpace.toDual ℝ Pos).symm (wpoRestrL (fderiv ℝ (wpo_mol (φ t) η) z)) := by
    funext z
    exact wpo_velGrad_eq _ (hsm.differentiable (by simp)) z
  rw [hfun]
  have he : ContDiff ℝ (⊤ : ℕ∞) (fun L : Pos →L[ℝ] ℝ => (InnerProductSpace.toDual ℝ Pos).symm L) :=
    (InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  exact (he.comp (wpoRestrL.contDiff.comp hfd)).of_le (by norm_cast)

/-- Derivatives of the mollification fall on the test function (induction on the order). -/
theorem wpo_molF_iter (η : Phase → ℝ) (hη : Continuous η) (hηc : HasCompactSupport η) (k : ℕ) :
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (ψ : Phase → F) (M : ℝ),
      ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) ψ → (∀ j ≤ k + 1, ∀ w, ‖iteratedFDeriv ℝ j ψ w‖ ≤ M) →
      ∀ z, iteratedFDeriv ℝ k (wpo_molF ψ η) z = wpo_molF (iteratedFDeriv ℝ k ψ) η z := by
  induction k with
  | zero =>
    intro F _ _ _ ψ M hψ hb z
    have hψc : Continuous ψ := hψ.continuous
    have key := wpo_integral_isoLin (continuousMultilinearCurryFin0 ℝ Phase F).symm (fun y => η y)
      (fun y => ψ (z - y)) (wpo_integrable_smulF hψc hη hηc z)
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    unfold wpo_molF
    exact key.symm
  | succ k ih =>
    intro F _ _ _ ψ M hψ hb z
    have hψc1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1 + 1))
    have hb1 : ∀ w, ‖fderiv ℝ ψ w‖ ≤ M := fun w => by
      have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 0) (f := ψ) (x := w)
      simp only [norm_iteratedFDeriv_zero] at h
      rw [h]
      exact hb 1 (by omega) w
    have hfd : fderiv ℝ (wpo_molF ψ η) = fun w => wpo_molF (fderiv ℝ ψ) η w := by
      funext w
      exact (wpo_hasFDerivAt_molF hψc1 hb1 hη hηc w).fderiv
    have hψ' : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (fderiv ℝ ψ) := by
      have h := (contDiff_succ_iff_fderiv (𝕜 := ℝ) (f := ψ) (n := ((k + 1 : ℕ) : ℕ∞))).mp
        (by simpa [Nat.cast_succ] using hψ)
      exact h.2.2
    have hb' : ∀ j ≤ k + 1, ∀ w, ‖iteratedFDeriv ℝ j (fderiv ℝ ψ) w‖ ≤ M := fun j hj w => by
      rw [norm_iteratedFDeriv_fderiv]
      exact hb (j + 1) (by omega) w
    have hIH := ih (Phase →L[ℝ] F) (fderiv ℝ ψ) M hψ' hb'
    have hcomm : ∀ y, iteratedFDeriv ℝ k (fderiv ℝ ψ) y =
        (continuousMultilinearCurryRightEquiv' ℝ k Phase F) (iteratedFDeriv ℝ (k + 1) ψ y) := by
      intro y
      rw [iteratedFDeriv_succ_eq_comp_right]
      simp
    rw [iteratedFDeriv_succ_eq_comp_right]
    simp only [Function.comp_apply, hfd]
    rw [hIH z]
    unfold wpo_molF
    simp only [hcomm]
    have key := wpo_integral_isoLin (Y := ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => Phase) F)
      (Y' := ContinuousMultilinearMap ℝ (fun _ : Fin k => Phase) (Phase →L[ℝ] F))
      (continuousMultilinearCurryRightEquiv' ℝ k Phase F)
      (fun y => η y) (fun y => iteratedFDeriv ℝ (k + 1) ψ (z - y))
      (wpo_integrable_smulF (hψ.continuous_iteratedFDeriv (m := k + 1) (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + 1))) hη hηc z)
    erw [key]
    simp

/-- Restriction of a bilinear form on `Phase` to the velocity slot. -/
noncomputable def wpoRestrH : (Phase [×2]→L[ℝ] ℝ) →L[ℝ] (Pos [×2]→L[ℝ] ℝ) :=
  ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin 2 => ContinuousLinearMap.inr ℝ Pos Pos)

theorem wpo_slice_iter {F : Phase → ℝ} (hF : ContDiff ℝ 2 F) (a b : Pos) :
    iteratedFDeriv ℝ 2 (fun v : Pos => F (a, v)) b = wpoRestrH (iteratedFDeriv ℝ 2 F (a, b)) := by
  have h1 : (fun v : Pos => F (a, v)) =
      (fun u : Phase => F ((a, 0) + u)) ∘ (ContinuousLinearMap.inr ℝ Pos Pos) := by
    funext v
    simp
  have h2 : ∀ x : Phase, iteratedFDeriv ℝ 2 (fun u : Phase => F ((a, 0) + u)) x =
      iteratedFDeriv ℝ 2 F ((a, 0) + x) := fun x => iteratedFDeriv_comp_add_left 2 (a, 0) x
  have hfc : ContDiff ℝ 2 (fun u : Phase => F ((a, 0) + u)) := hF.comp (contDiff_const.add contDiff_id)
  rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right (f := fun u : Phase => F ((a, 0) + u))
    (ContinuousLinearMap.inr ℝ Pos Pos) hfc b (le_refl _), h2]
  have hc : (a, (0 : Pos)) + ContinuousLinearMap.inr ℝ Pos Pos b = (a, b) := by
    ext <;> simp
  rw [hc]
  rfl

theorem wpo_velHess_restr {G : Phase → ℝ} (hG : ContDiff ℝ 2 G) (w : Phase) :
    iteratedFDeriv ℝ 2 (fun v : Pos => G (w.1, v)) w.2 = wpoRestrH (iteratedFDeriv ℝ 2 G w) := by
  have h := wpo_slice_iter hG w.1 w.2
  rwa [Prod.mk.eta] at h

/-- Hessian of the mollified slice: the velocity Hessian of `wpo_mol` is the mollified velocity Hessian. -/
theorem wpo_VH_mol {φ : ℝ → Phase → ℝ} {η : Phase → ℝ} {K : ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηc : HasCompactSupport η) (t : ℝ) (hφ : ContDiff ℝ 4 (φ t)) (hb : ∀ j ≤ 4, ∀ w, ‖iteratedFDeriv ℝ j (φ t) w‖ ≤ K)
    (z : Phase) :
    velocityHessian (fun t => wpo_mol (φ t) η) t z = ∫ y : Phase, η y • velocityHessian φ t (z - y) := by
  have hφ2 : ContDiff ℝ 2 (φ t) := hφ.of_le (by norm_num)
  have hsm : ContDiff ℝ ((2 : ℕ) : ℕ∞) (wpo_mol (φ t) η) :=
    (wpo_mol_contDiff hη hηc hφ.continuous).of_le (by exact_mod_cast le_top)
  have hmol : wpo_mol (φ t) η = wpo_molF (φ t) η := funext fun w => (wpo_molF_real _ _ w).symm
  unfold velocityHessian
  rw [wpo_velHess_restr hsm z, hmol, wpo_molF_iter η hη.continuous hηc 2 ℝ (φ t) K
    (hφ.of_le (by norm_cast)) (fun j hj w => hb j (by omega) w) z]
  simp only [wpo_velHess_restr hφ2]
  unfold wpo_molF
  have hcont2 : Continuous (iteratedFDeriv ℝ 2 (φ t)) :=
    hφ.continuous_iteratedFDeriv (m := 2) (by exact_mod_cast (show 2 ≤ 4 by norm_num))
  rw [← ContinuousLinearMap.integral_comp_comm wpoRestrH
    (wpo_integrable_smulF (ψ := iteratedFDeriv ℝ 2 (φ t)) hcont2 hη.continuous hηc z)]
  simp only [map_smul]

end ChaosF.Proofs

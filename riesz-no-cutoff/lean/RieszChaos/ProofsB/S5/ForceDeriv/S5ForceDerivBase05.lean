module
public import RieszChaos.ProofsB.S1.RadiusDeriv
public import RieszChaos.ProofsB.S1.Scale
public import RieszChaos.ProofsB.S4.S4Faa
public import RieszChaos.ProofsB.S4.S4Scales
public import RieszChaos.ProofsB.S1.CurlExplicit
public import RieszChaos.ProofsB.S1.Results
public import RieszChaos.ProofsB.S4.S4S1First
public import Mathlib.Analysis.Calculus.IteratedDeriv.WithinZpow
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.InnerProductSpace.LinearMap

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivBase04

/-!
# Recovered auxiliary estimates for the scaled force derivative layer

Compiled auxiliary development recovered from the exhausted S5 higher-order
force member (`smy3c5f10/m1`: `TestScalar3.lean` and `TestForce.lean`):
derivative bounds for `predictionRadius`, `predictionQGamma`,
`predictionQAlpha`, `predictionQL`, the weighted `WB` calculus, the explicit
formula `predictionQ_eq_explicit`, and the kernel/cross-product identities.
It is copied with provenance and mechanical deprecation renames only.
-/

@[expose] public section
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma homogeneous_iteratedFDeriv_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Pos → F) (q : ℝ)
    (hf : ∀ Y : Pos, Y ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) f Y)
    (hhom : ∀ t : ℝ, 0 < t → ∀ Y : Pos, f (t • Y) = t ^ q • f Y)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : Pos, Y ≠ 0 →
      ‖iteratedFDeriv ℝ m f Y‖ ≤ C * ‖Y‖ ^ (q - (m : ℝ)) := by
  have hfsmooth : ContDiffOn ℝ (⊤ : ℕ∞) f UPos := by
    intro Y hY
    exact (hf Y hY).contDiffWithinAt
  have hcont : ContinuousOn (fun Y : Pos => ‖iteratedFDeriv ℝ m f Y‖) (Metric.sphere (0 : Pos) 1) := by
    intro u hu
    have hu0 : u ≠ 0 := by
      intro h
      have : ‖u‖ = 0 := by rw [h, norm_zero]
      rw [Metric.mem_sphere, dist_zero_right] at hu
      linarith
    have hca : ContDiffAt ℝ (⊤ : ℕ∞) f u := hf u hu0
    have hcontAt : ContinuousAt (fun Y : Pos => ‖iteratedFDeriv ℝ m f Y‖) u :=
      (hca.continuousAt_iteratedFDeriv (by simp)).norm
    exact hcontAt.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Pos) 1).exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro Y hY
  have hYpos : 0 < ‖Y‖ := norm_pos_iff.mpr hY
  set t : ℝ := ‖Y‖
  let u : Pos := t⁻¹ • Y
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hYpos), t]
    field_simp [hYpos.ne']
  have hu_mem : u ∈ Metric.sphere (0 : Pos) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hu_norm
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu_norm
    norm_num at hu_norm
  have htu : t • u = Y := by
    simp only [u, t, smul_smul, mul_inv_cancel₀ hYpos.ne', one_smul]
  let L : Pos →L[ℝ] Pos := t • ContinuousLinearMap.id ℝ Pos
  let Li : Pos →L[ℝ] Pos := t⁻¹ • ContinuousLinearMap.id ℝ Pos
  have hLz : ∀ z : Pos, L z = t • z := fun z => rfl
  have hLiz : ∀ z : Pos, Li z = t⁻¹ • z := fun z => rfl
  have hLiY : Li Y = u := rfl
  have hpre : L ⁻¹' UPos = UPos := by
    ext z
    simp only [Set.mem_preimage, UPos, Set.mem_ofPred_eq]
    constructor
    · intro h hz
      apply h
      rw [hz, map_zero]
    · intro hz hL0
      have := congrArg (fun w : Pos => t⁻¹ • w) hL0
      simp only [hLz z, smul_smul, inv_mul_cancel₀ hYpos.ne', one_smul,
        smul_zero] at this
      exact hz this
  have hprei : Li ⁻¹' UPos = UPos := by
    ext z
    simp only [Set.mem_preimage, UPos, Set.mem_ofPred_eq]
    constructor
    · intro h hz
      apply h
      rw [hz, map_zero]
    · intro hz hL0
      have := congrArg (fun w : Pos => t • w) hL0
      simp only [hLiz z, smul_smul, mul_inv_cancel₀ hYpos.ne', one_smul,
        smul_zero] at this
      exact hz this
  have hfL_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ L) UPos := by
    have h := hfsmooth.comp_continuousLinearMap L
    rwa [hpre] at h
  have hcomp2 := ContinuousLinearMap.iteratedFDerivWithin_comp_right
    (𝕜 := ℝ) (f := f ∘ L) (g := Li) (s := UPos) hfL_smooth uniqueDiffOn_UPos
    (by rw [hprei]; exact uniqueDiffOn_UPos) (x := Y)
    (by rw [hLiY]; exact hu0)
    (i := m) (by exact_mod_cast le_top : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hcomp_fun : (f ∘ L) ∘ Li = f := by
    funext z
    change f (L (Li z)) = f z
    rw [hLz, hLiz, smul_smul, mul_inv_cancel₀ hYpos.ne', one_smul]
  rw [hcomp_fun, hprei] at hcomp2
  have hLi_norm : ‖Li‖ = t⁻¹ := by
    change ‖t⁻¹ • (ContinuousLinearMap.id ℝ Pos : Pos →L[ℝ] Pos)‖ = t⁻¹
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hYpos)]
    simp
  have hwi_f : iteratedFDerivWithin ℝ m f UPos Y = iteratedFDeriv ℝ m f Y :=
    (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (E := Pos) (F := F) (f := f) m isOpen_UPos) hY
  have hwi_fL : iteratedFDerivWithin ℝ m (f ∘ L) UPos u =
      iteratedFDeriv ℝ m (f ∘ L) u :=
    (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (E := Pos) (F := F) (f := f ∘ L) m isOpen_UPos) hu0
  have hnorm2 : ‖iteratedFDerivWithin ℝ m f UPos Y‖ ≤
      ‖iteratedFDerivWithin ℝ m (f ∘ L) UPos u‖ * (t⁻¹) ^ m := by
    rw [hcomp2]
    calc ‖(iteratedFDerivWithin ℝ m (f ∘ L) UPos u).compContinuousLinearMap
            (fun _ : Fin m => Li)‖
        ≤ ‖iteratedFDerivWithin ℝ m (f ∘ L) UPos u‖ *
            ∏ _ : Fin m, ‖Li‖ := ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDerivWithin ℝ m (f ∘ L) UPos u‖ * (t⁻¹) ^ m := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hLi_norm]
  have hnormL : ‖iteratedFDerivWithin ℝ m (f ∘ L) UPos u‖ =
      t ^ q * ‖iteratedFDerivWithin ℝ m f UPos u‖ := by
    have hcongr : Set.EqOn (f ∘ L) (fun z : Pos => t ^ q • f z) UPos := by
      intro z hz
      change f (L z) = t ^ q • f z
      rw [hLz z]
      exact hhom t hYpos z
    rw [iteratedFDerivWithin_congr hcongr hu0 m]
    have hfu_cd : ContDiffWithinAt ℝ (m : WithTop ℕ∞) f UPos u :=
      (hfsmooth.contDiffWithinAt hu0).of_le (by exact_mod_cast le_top)
    change ‖iteratedFDerivWithin ℝ m (t ^ q • f) UPos u‖ =
      t ^ q * ‖iteratedFDerivWithin ℝ m f UPos u‖
    rw [iteratedFDerivWithin_const_smul_apply (f := f) (s := UPos) (x := u)
      (a := t ^ q) hfu_cd uniqueDiffOn_UPos hu0]
    rw [norm_smul]
    have hqpos : 0 < t ^ q := Real.rpow_pos_of_pos hYpos q
    rw [Real.norm_eq_abs, abs_of_pos hqpos]
  have hpow : (t⁻¹) ^ m * t ^ q = t ^ (q - (m : ℝ)) := by
    have h1 : (t⁻¹) ^ m = t ^ (-(m : ℝ)) := by
      rw [_root_.inv_pow, show t ^ (-(m : ℝ)) = (t ^ (m : ℝ))⁻¹ by
        rw [Real.rpow_neg hYpos.le]]
      rw [Real.rpow_natCast]
    rw [h1, ← Real.rpow_add hYpos]
    congr 1
    ring
  have hwi_fu : iteratedFDerivWithin ℝ m f UPos u = iteratedFDeriv ℝ m f u :=
    (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (E := Pos) (F := F) (f := f) m isOpen_UPos) hu0
  have hu_bound : ‖iteratedFDerivWithin ℝ m f UPos u‖ ≤ max M 0 := by
    rw [hwi_fu]
    simpa using (hM u hu_mem).trans (le_max_left M 0)
  calc ‖iteratedFDeriv ℝ m f Y‖
      = ‖iteratedFDerivWithin ℝ m f UPos Y‖ := by rw [← hwi_f]
    _ ≤ ‖iteratedFDerivWithin ℝ m (f ∘ L) UPos u‖ * (t⁻¹) ^ m := hnorm2
    _ = (t ^ q * ‖iteratedFDerivWithin ℝ m f UPos u‖) * (t⁻¹) ^ m := by rw [hnormL]
    _ = ‖iteratedFDerivWithin ℝ m f UPos u‖ * ((t⁻¹) ^ m * t ^ q) := by ring
    _ ≤ (max M 0) * (t ^ (q - (m : ℝ))) := by
        rw [hpow]
        exact mul_le_mul_of_nonneg_right hu_bound (Real.rpow_nonneg hYpos.le _)
end RieszChaos

namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma WB.of_fst {p : Phase} {B h e : ℝ} {g : Pos → F} {C : ℕ → ℝ}
    (hp : p.1 ≠ 0) (hh : 0 < h) (hB0 : 0 < B) (hB1 : B ≤ 1)
    (hg_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g UPos)
    (hg_bound : ∀ k : ℕ, ‖iteratedFDeriv ℝ k g p.1‖ ≤ C k * B ^ (-e - (k : ℝ)))
    (hC0 : ∀ k, 0 ≤ C k) :
    WB p B h e (fun q : Phase => g q.1) := by
  have hpre : (ContinuousLinearMap.fst ℝ Pos Pos) ⁻¹' UPos = WBSet := by
    ext q
    simp [UPos, WBSet]
  have htrans : (fun q : Phase => (fun z : Phase => g z.1) (wunscale h q)) =
      fun q : Phase => g q.1 := rfl
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Phase => (fun z : Phase => g z.1) (wunscale h q)) WBSet := by
    rw [htrans]
    have hfst : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Phase => q.1) WBSet := by
      simpa [Function.comp_def] using
        (contDiff_fst (𝕜 := ℝ) (n := (⊤ : ℕ∞)) (E := Pos) (F := Pos)).comp_contDiffOn
          (show ContDiffOn ℝ (⊤ : ℕ∞) (id : Phase → Phase) WBSet from contDiffOn_id)
    exact hg_smooth.comp hfst (fun q hq => hq)
  refine ⟨hp, hh, hB0, hB1, hsmooth, C, hC0, ?_⟩
  · intro k
    have hxU : wscale h p ∈ WBSet := wscale_mem_WBSet (h := h) hp
    have hcomp := ContinuousLinearMap.iteratedFDerivWithin_comp_right
      (𝕜 := ℝ) (f := g) (g := ContinuousLinearMap.fst ℝ Pos Pos) (s := UPos)
      hg_smooth uniqueDiffOn_UPos (by rw [hpre]; exact uniqueDiffOn_WBSet)
      (x := wscale h p) (by simpa [UPos, wscale_fst] using hp)
      (i := k) (by exact_mod_cast le_top : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
    rw [hpre] at hcomp
    have hfcongr : (fun q : Phase => g q.1) =
        g ∘ (ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos) := rfl
    rw [htrans]
    have hwi1 : iteratedFDerivWithin ℝ k (fun q : Phase => g q.1) WBSet (wscale h p) =
        iteratedFDeriv ℝ k (fun q : Phase => g q.1) (wscale h p) :=
      (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (E := Phase) (F := F)
        (f := fun q : Phase => g q.1) k isOpen_WBSet) hxU
    rw [← hwi1, hfcongr, hcomp]
    have hwi2 : iteratedFDerivWithin ℝ k g UPos p.1 = iteratedFDeriv ℝ k g p.1 :=
      (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (E := Pos) (F := F)
        (f := g) k isOpen_UPos) hp
    change ‖(iteratedFDerivWithin ℝ k g UPos p.1).compContinuousLinearMap
          (fun _ : Fin k => (ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos))‖ ≤ _
    rw [hwi2]
    calc ‖(iteratedFDeriv ℝ k g p.1).compContinuousLinearMap
            (fun _ : Fin k => (ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos))‖
        ≤ ‖iteratedFDeriv ℝ k g p.1‖ *
            ∏ _ : Fin k, ‖(ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos)‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ k g p.1‖ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hfst_norm : ‖(ContinuousLinearMap.fst ℝ Pos Pos : Phase →L[ℝ] Pos)‖ = 1 := by
            simp
          rw [hfst_norm, one_pow, mul_one]
      _ ≤ C k * B ^ (-e - (k : ℝ)) := hg_bound k

lemma WB.of_snd_smooth {p : Phase} {B h e : ℝ} {g : Pos → F} {C : ℕ → ℝ}
    (hp : p.1 ≠ 0) (hh : 0 < h) (hB0 : 0 < B) (hB1 : B ≤ 1)
    (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg_bound : ∀ k : ℕ, ‖iteratedFDeriv ℝ k g p.2‖ ≤ C k * h ^ k * B ^ (-e - (k : ℝ)))
    (hC0 : ∀ k, 0 ≤ C k) :
    WB p B h e (fun q : Phase => g q.2) := by
  let L : Phase →L[ℝ] Pos := h⁻¹ • ContinuousLinearMap.snd ℝ Pos Pos
  have hLz : ∀ q : Phase, L q = h⁻¹ • q.2 := fun q => rfl
  have htrans : (fun q : Phase => (fun z : Phase => g z.2) (wunscale h q)) =
      g ∘ L := by
    funext q
    change g ((wunscale h q).2) = g (L q)
    rw [hLz q]
    rfl
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Phase => (fun z : Phase => g z.2) (wunscale h q)) WBSet := by
    rw [htrans]
    exact (hg_smooth.comp L.contDiff).contDiffOn
  refine ⟨hp, hh, hB0, hB1, hsmooth, C, hC0, ?_⟩
  · intro k
    have hx : wscale h p = (wscale h p) := rfl
    rw [htrans]
    have hLx : L (wscale h p) = p.2 := by
      rw [hLz, wscale_apply]
      simp [smul_smul, inv_mul_cancel₀ hh.ne']
    have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right
      (𝕜 := ℝ) (f := g) (g := L) (n := (k : WithTop ℕ∞))
      (hg_smooth.of_le (by exact_mod_cast le_top)) (wscale h p) (i := k) le_rfl
    rw [hcomp]
    have hLnorm : ‖L‖ = h⁻¹ := by
      change ‖h⁻¹ • (ContinuousLinearMap.snd ℝ Pos Pos : Phase →L[ℝ] Pos)‖ = h⁻¹
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
      have hsnd_norm : ‖(ContinuousLinearMap.snd ℝ Pos Pos : Phase →L[ℝ] Pos)‖ = 1 := by
        simp
      rw [hsnd_norm, mul_one]
    calc ‖(iteratedFDeriv ℝ k g (L (wscale h p))).compContinuousLinearMap
            (fun _ : Fin k => L)‖
        ≤ ‖iteratedFDeriv ℝ k g (L (wscale h p))‖ * ∏ _ : Fin k, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ k g p.2‖ * (h⁻¹) ^ k := by
          rw [hLx, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hLnorm]
      _ ≤ (C k * h ^ k * B ^ (-e - (k : ℝ))) * (h⁻¹) ^ k := by
          exact mul_le_mul_of_nonneg_right (hg_bound k) (by positivity)
      _ = C k * B ^ (-e - (k : ℝ)) := by
          have hcancel : h ^ k * (h⁻¹) ^ k = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ hh.ne', one_pow]
          calc (C k * h ^ k * B ^ (-e - (k : ℝ))) * (h⁻¹) ^ k
              = C k * B ^ (-e - (k : ℝ)) * (h ^ k * (h⁻¹) ^ k) := by ring
            _ = C k * B ^ (-e - (k : ℝ)) := by rw [hcancel, mul_one]

end RieszChaos

namespace RieszChaos
open Finset Filter MeasureTheory Set
open scoped Real Topology BigOperators ContDiff
open scoped Real Topology BigOperators ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]


lemma rieszKernel_homogeneous (α : ℝ) {t : ℝ} (ht : 0 < t) (Y : Pos) :
    rieszKernel α (t • Y) = t ^ (-α) • rieszKernel α Y := by
  by_cases hY : Y = 0
  · subst hY
    simp [rieszKernel_zero]
  · have htY : t • Y ≠ 0 := smul_ne_zero ht.ne' hY
    rw [rieszKernel_of_ne_zero α htY, rieszKernel_of_ne_zero α hY, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht, Real.mul_rpow ht.le (norm_nonneg Y)]
    have hpow : t ^ (-(1 + α)) * t = t ^ (-α) := by
      have h := Real.rpow_add ht (-(1 + α)) 1
      rw [show -(1 + α) + 1 = -α by ring, Real.rpow_one] at h
      exact h.symm
    calc (t ^ (-(1 + α)) * ‖Y‖ ^ (-(1 + α)) : ℝ) • (t • Y)
        = ((t ^ (-(1 + α)) * ‖Y‖ ^ (-(1 + α))) * t) • Y := by rw [smul_smul]
      _ = ((t ^ (-(1 + α)) * t) * ‖Y‖ ^ (-(1 + α))) • Y := by
          congr 1
          ring
      _ = (t ^ (-α) * ‖Y‖ ^ (-(1 + α))) • Y := by rw [hpow]
      _ = t ^ (-α) • (‖Y‖ ^ (-(1 + α)) • Y) := by rw [smul_smul]

lemma rieszKernel_iteratedFDeriv_le (α : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : Pos, Y ≠ 0 →
      ‖iteratedFDeriv ℝ m (rieszKernel α) Y‖ ≤ C * ‖Y‖ ^ (-α - (m : ℝ)) :=
  homogeneous_iteratedFDeriv_bound (fun Y : Pos => rieszKernel α Y) (-α)
    (fun Y hY => contDiffAt_rieszKernel α hY) (fun t ht Y => rieszKernel_homogeneous α ht Y) m

lemma norm_pos_homogeneous {t : ℝ} (ht : 0 < t) (Y : Pos) :
    ‖t • Y‖ = t ^ (1 : ℝ) • ‖Y‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, Real.rpow_one]
  rfl

lemma norm_pos_iteratedFDeriv_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : Pos, Y ≠ 0 →
      ‖iteratedFDeriv ℝ m (fun Y : Pos => ‖Y‖) Y‖ ≤ C * ‖Y‖ ^ ((1 : ℝ) - (m : ℝ)) :=
  homogeneous_iteratedFDeriv_bound (fun Y : Pos => ‖Y‖) (1 : ℝ)
    (fun Y hY => contDiffAt_norm ℝ hY) (fun t ht Y => norm_pos_homogeneous ht Y) m

lemma contDiffOn_rieszKernel_UPos (α : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun Y : Pos => rieszKernel α Y) UPos := by
  intro Y hY
  exact (contDiffAt_rieszKernel α hY).contDiffWithinAt

lemma contDiffOn_norm_UPos :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun Y : Pos => ‖Y‖) UPos := by
  intro Y hY
  exact (contDiffAt_norm ℝ hY).contDiffWithinAt

lemma WB.fst_coord {p : Phase} {B h : ℝ}
    (hp : p.1 ≠ 0) (hh : 0 < h) (hB0 : 0 < B) (hB1 : B ≤ 1)
    (hBY : B ≤ ‖p.1‖) (hY2B : ‖p.1‖ ≤ 2 * B) :
    WB p B h (-1) (fun q : Phase => q.1) := by
  let C : ℕ → ℝ := fun k => if k = 0 then 2 else if k = 1 then 1 else 0
  have hC0 : ∀ k, 0 ≤ C k := by
    intro k; unfold C
    split_ifs <;> norm_num
  refine WB.of_fst (g := fun Y : Pos => Y) (C := C) hp hh hB0 hB1
    contDiffOn_id ?_ hC0
  intro k
  cases k with
  | zero =>
    simp only [C, ↓reduceIte]
    rw [norm_iteratedFDeriv_zero]
    change ‖p.1‖ ≤ 2 * B ^ (-(-1 : ℝ) - ((0 : ℕ) : ℝ))
    have hpow : B ^ (-(-1 : ℝ) - ((0 : ℕ) : ℝ)) = B := by norm_num
    rw [hpow]
    linarith
  | succ k =>
    cases k with
    | zero =>
      simp only [C, Nat.succ_ne_zero, ↓reduceIte]
      rw [norm_iteratedFDeriv_one]
      change ‖fderiv ℝ (id : Pos → Pos) p.1‖ ≤
        1 * B ^ (-(-1 : ℝ) - ((1 : ℕ) : ℝ))
      rw [fderiv_id]
      change ‖(ContinuousLinearMap.id ℝ Pos : Pos →L[ℝ] Pos)‖ ≤
        1 * B ^ (-(-1 : ℝ) - ((1 : ℕ) : ℝ))
      have hpow : B ^ (-(-1 : ℝ) - ((1 : ℕ) : ℝ)) = 1 := by norm_num
      rw [hpow, mul_one, ContinuousLinearMap.norm_id]
    | succ k =>
      have hzero : ‖iteratedFDeriv ℝ (k + 2) (fun Y : Pos => Y) p.1‖ = 0 :=
        norm_iteratedFDeriv_id_eq_zero_of_two_le (by omega) p.1
      rw [hzero]
      simp [C]


end RieszChaos

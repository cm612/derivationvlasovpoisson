module

public import VPFPChaos.Tracking.F1.EnergyZero
public import VPFPChaos.Infra.Dynkin.GenK
public import VPFPChaos.Infra.Dynkin.StepAlg
public import VPFPChaos.Infra.ODE.RegKernel
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Block F1: calculus of the scaled energy for the positive-diffusivity maximal estimate

This file collects pointwise calculus for the `1/N`-scaled energy
`trkF1_energyReal N`.  It proves the velocity-slice update formula, local smoothness away
from collisions, the directional derivative along an arbitrary displacement, and the
generator identity
`genK ν trkF1_energyReal z (trkF1_forceN N z) = 6 ν n / N`.
These are the analytic inputs for the killed-Dynkin localization of the energy.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open InnerProductSpace

/-- The three-dimensional Laplacian of `v ↦ ‖v‖²` is six. -/
theorem trkF1_laplacian_norm_sq (u : Pos) :
    Laplacian.laplacian (fun v : Pos => ‖v‖ ^ 2) u = 6 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    fderiv_norm_sq]
  let M : Pos →L[ℝ] Pos →L[ℝ] ℝ := innerSL ℝ
  have hm : (2 • (⇑M : Pos → Pos →L[ℝ] ℝ)) = ⇑((2 : ℝ) • M) := by
    funext v
    simp [two_smul]
  have he : fderiv ℝ (2 • (⇑M : Pos → Pos →L[ℝ] ℝ)) u = (2 : ℝ) • M := by
    rw [hm]
    exact ((2 : ℝ) • M).hasFDerivAt.fderiv
  change ∑ i : Fin (Module.finrank ℝ Pos),
    (((fderiv ℝ (2 • (⇑M : Pos → Pos →L[ℝ] ℝ)) u : Pos →L[ℝ] Pos →L[ℝ] ℝ)
      (stdOrthonormalBasis ℝ Pos i)) : Pos →L[ℝ] ℝ) (stdOrthonormalBasis ℝ Pos i) = 6
  rw [he]
  have hp (i : Fin (Module.finrank ℝ Pos)) :
      ((2 : ℝ) • M) (stdOrthonormalBasis ℝ Pos i)
        (stdOrthonormalBasis ℝ Pos i) = 2 := by
    change (2 : ℝ) * inner ℝ (stdOrthonormalBasis ℝ Pos i)
      (stdOrthonormalBasis ℝ Pos i) = 2
    rw [real_inner_self_eq_norm_sq, (stdOrthonormalBasis ℝ Pos).orthonormal.1 i,
      one_pow, mul_one]
  simp_rw [hp]
  norm_num [Pos, finrank_euclideanSpace]

/-- Updating one velocity slot changes the scaled energy only by its kinetic term. -/
theorem trkF1_energyReal_update_self (N : ℕ) {n : ℕ} (z : Config n) (i : Fin n) (v : Pos) :
    trkF1_energyReal N (Function.update z i ((z i).1, v))
      = trkF1_energyReal N z + (N : ℝ)⁻¹ * (‖v‖ ^ 2 - ‖(z i).2‖ ^ 2) := by
  have hpos : ∀ k : Fin n,
      (Function.update z i ((z i).1, v) k).1 = (z k).1 := by
    intro k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [Function.update, hk]
  have hvel : ∀ k : Fin n,
      (Function.update z i ((z i).1, v) k).2 = if k = i then v else (z k).2 := by
    intro k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [Function.update, hk]
  have hpot : (∑ k : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => k < j),
      (‖(Function.update z i ((z i).1, v) k).1 -
        (Function.update z i ((z i).1, v) j).1‖)⁻¹)
      = ∑ k : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => k < j),
          (‖(z k).1 - (z j).1‖)⁻¹ := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hpos k, hpos j]
  unfold trkF1_energyReal
  rw [hpot]
  have hsum : (∑ k : Fin n, ‖(Function.update z i ((z i).1, v) k).2‖ ^ 2)
      = (∑ k : Fin n, ‖(z k).2‖ ^ 2) + (‖v‖ ^ 2 - ‖(z i).2‖ ^ 2) := by
    rw [← Finset.insert_erase (Finset.mem_univ i)]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have herase : (∑ k ∈ (Finset.univ : Finset (Fin n)).erase i,
        ‖(Function.update z i ((z i).1, v) k).2‖ ^ 2)
        = ∑ k ∈ (Finset.univ : Finset (Fin n)).erase i, ‖(z k).2‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      rw [hvel k, ite_eq_right hki]
    rw [herase, hvel i, ite_eq_left rfl]
    ring
  rw [hsum]
  ring

/-- The scaled energy is smooth near every collision-free configuration. -/
theorem trkF1_energyReal_contDiffAt (N : ℕ) {n : ℕ} {z : Config n}
    (hsep : ∀ i j : Fin n, i ≠ j → (z i).1 ≠ (z j).1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (trkF1_energyReal N) z := by
  classical
  -- Velocity coordinates are smooth everywhere.
  have hcoord : ∀ i : Fin n,
      ContDiff ℝ (⊤ : ℕ∞) (fun w : Config n => (w i).2) := fun i =>
    contDiff_snd.comp (contDiff_apply ℝ (fun _ : Fin n => Phase) i)
  have hxcoord : ∀ i : Fin n,
      ContDiff ℝ (⊤ : ℕ∞) (fun w : Config n => (w i).1) := fun i =>
    contDiff_fst.comp (contDiff_apply ℝ (fun _ : Fin n => Phase) i)
  have hvelsum : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : Config n => ∑ i : Fin n, ‖(w i).2‖ ^ 2) z := by
    refine ContDiffAt.sum fun i _ => ?_
    exact (((contDiff_norm_sq (E := Pos) (𝕜 := ℝ)).comp (hcoord i)).contDiffAt)
  have hpot : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : Config n => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (‖(w i).1 - (w j).1‖)⁻¹) z := by
    refine ContDiffAt.sum fun i _ => ?_
    refine ContDiffAt.sum fun j hj => ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hne : (z i).1 - (z j).1 ≠ 0 :=
      sub_ne_zero.mpr (hsep i j hij.ne)
    have hdiff : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun w : Config n => (w i).1 - (w j).1) z :=
      (hxcoord i).contDiffAt.sub (hxcoord j).contDiffAt
    have hnorm : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun w : Config n => ‖(w i).1 - (w j).1‖) z :=
      (contDiffAt_norm ℝ hne).comp z hdiff
    exact hnorm.inv (norm_ne_zero_iff.mpr hne)
  have hfun : trkF1_energyReal N = fun w : Config n =>
      (N : ℝ)⁻¹ * (∑ i : Fin n, ‖(w i).2‖ ^ 2)
        + 2 * ((N : ℝ) ^ 2)⁻¹ * (∑ i : Fin n,
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              (‖(w i).1 - (w j).1‖)⁻¹) := by
    funext w
    rfl
  rw [hfun]
  have hvelsum' : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : Config n => (N : ℝ)⁻¹ * ∑ i : Fin n, ‖(w i).2‖ ^ 2) z :=
    contDiffAt_const.mul hvelsum
  have hpot' : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : Config n => 2 * ((N : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (‖(w i).1 - (w j).1‖)⁻¹) z :=
    contDiffAt_const.mul hpot
  exact hvelsum'.add hpot'

/-- Directional derivative of the scaled energy along an arbitrary straight line. -/
theorem trkF1_energyReal_line_hasDerivAt (N : ℕ) {n : ℕ} {z : Config n}
    (hsep : ∀ i j : Fin n, i ≠ j → (z i).1 ≠ (z j).1) (d : Config n) :
    HasDerivAt (fun τ : ℝ => trkF1_energyReal N (z + τ • d))
      ((N : ℝ)⁻¹ * (∑ i : Fin n, 2 * inner ℝ (z i).2 (d i).2)
        + 2 * ((N : ℝ) ^ 2)⁻¹ *
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            -inner ℝ (kC ((z i).1 - (z j).1)) ((d i).1 - (d j).1))) 0 := by
  classical
  let Z : ℝ → Config n := fun τ => z + τ • d
  have hZ0 : Z 0 = z := by simp [Z]
  have hX (i : Fin n) : HasDerivAt (fun τ : ℝ => (Z τ i).1) ((d i).1) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const ((d i).1)).const_add ((z i).1)
    have hfun : (fun τ : ℝ => (Z τ i).1) = fun τ => (z i).1 + τ • (d i).1 := by
      funext τ; rfl
    rw [hfun]
    simpa using h
  have hV (i : Fin n) : HasDerivAt (fun τ : ℝ => (Z τ i).2) ((d i).2) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const ((d i).2)).const_add ((z i).2)
    have hfun : (fun τ : ℝ => (Z τ i).2) = fun τ => (z i).2 + τ • (d i).2 := by
      funext τ; rfl
    rw [hfun]
    simpa using h
  have hkin_i (i : Fin n) : HasDerivAt (fun τ : ℝ => ‖(Z τ i).2‖ ^ 2)
      (2 * inner ℝ (z i).2 (d i).2) 0 := by
    have h := (hV i).norm_sq
    simpa [hZ0] using h
  have hpair_ij (i j : Fin n) (hij : i < j) :
      HasDerivAt (fun τ : ℝ => ‖(Z τ i).1 - (Z τ j).1‖⁻¹)
        (- inner ℝ (kC ((z i).1 - (z j).1)) ((d i).1 - (d j).1)) 0 := by
    have hd : HasDerivAt (fun τ : ℝ => (Z τ i).1 - (Z τ j).1)
        ((d i).1 - (d j).1) 0 := (hX i).sub (hX j)
    have hne : (Z 0 i).1 - (Z 0 j).1 ≠ 0 := by
      rw [hZ0]
      exact sub_ne_zero.mpr (hsep i j hij.ne)
    have h := VPFPChaos.Tracking.S1.hasDerivAt_norm_inv_comp hd hne
    simpa [hZ0] using h
  have hkin : HasDerivAt (fun τ : ℝ => (N : ℝ)⁻¹ * ∑ i : Fin n, ‖(Z τ i).2‖ ^ 2)
      ((N : ℝ)⁻¹ * ∑ i : Fin n, 2 * inner ℝ (z i).2 (d i).2) 0 :=
    (HasDerivAt.fun_sum fun i _ => hkin_i i).const_mul _
  have hpair_i (i : Fin n) :
      HasDerivAt (fun τ : ℝ => ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          ‖(Z τ i).1 - (Z τ j).1‖⁻¹)
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          -inner ℝ (kC ((z i).1 - (z j).1)) ((d i).1 - (d j).1)) 0 := by
    refine HasDerivAt.fun_sum ?_
    intro j hj
    exact hpair_ij i j (Finset.mem_filter.mp hj).2
  have hpair : HasDerivAt (fun τ : ℝ => 2 * ((N : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          ‖(Z τ i).1 - (Z τ j).1‖⁻¹)
      (2 * ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          -inner ℝ (kC ((z i).1 - (z j).1)) ((d i).1 - (d j).1)) 0 :=
    (HasDerivAt.fun_sum fun i _ => hpair_i i).const_mul _
  have hsum := hkin.add hpair
  have hfun : (fun τ : ℝ => trkF1_energyReal N (Z τ)) =
      fun τ => (N : ℝ)⁻¹ * ∑ i : Fin n, ‖(Z τ i).2‖ ^ 2
        + 2 * ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin n,
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              ‖(Z τ i).1 - (Z τ j).1‖⁻¹ := by
    funext τ
    rfl
  rw [hfun]
  exact hsum

/-- The derivative of the scaled energy at a collision-free configuration in an arbitrary
direction, obtained by testing along the straight line through the configuration. -/
theorem trkF1_fderiv_energyReal_apply (N : ℕ) {n : ℕ} {z : Config n}
    (hsep : ∀ i j : Fin n, i ≠ j → (z i).1 ≠ (z j).1) (d : Config n) :
    fderiv ℝ (trkF1_energyReal N) z d
      = (N : ℝ)⁻¹ * (∑ i : Fin n, 2 * inner ℝ (z i).2 (d i).2)
        + 2 * ((N : ℝ) ^ 2)⁻¹ *
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            -inner ℝ (kC ((z i).1 - (z j).1)) ((d i).1 - (d j).1)) := by
  have hcd := trkF1_energyReal_contDiffAt N hsep
  have hdiff : DifferentiableAt ℝ (trkF1_energyReal N) z :=
    hcd.differentiableAt (by norm_num)
  have hline : HasDerivAt (fun τ : ℝ => z + τ • d) d 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z
    simpa using h
  have hcomp : HasDerivAt (fun τ : ℝ => trkF1_energyReal N (z + τ • d))
      (fderiv ℝ (trkF1_energyReal N) z d) 0 := by
    have h0 : (0 : ℝ) • d = 0 := by simp
    have hpt : z + (0 : ℝ) • d = z := by simp
    have hf : HasFDerivAt (trkF1_energyReal N) (fderiv ℝ (trkF1_energyReal N) z)
        (z + (0 : ℝ) • d) := by simpa [hpt] using hdiff.hasFDerivAt
    exact hf.comp_hasDerivAt 0 hline
  have hcalc := trkF1_energyReal_line_hasDerivAt N hsep d
  exact hcomp.unique hcalc

/-- Local decomposition of the derivative along a lifted velocity/drift pair into the
generator's slot gradients; this is the local-`DifferentiableAt` version of
`VPFPChaos.Dynkin.genK_eq_fderiv`. -/
theorem trkF1_fderiv_energyReal_liftPV (N : ℕ) {n : ℕ} {z : Config n}
    (hsep : ∀ i j : Fin n, i ≠ j → (z i).1 ≠ (z j).1) (v β : Fin n → Pos) :
    fderiv ℝ (trkF1_energyReal N) z (VPFPChaos.Dynkin.liftPV v β)
      = ∑ i : Fin n,
          (inner ℝ (v i) (gradient (fun x => trkF1_energyReal N
              (Function.update z i (x, (z i).2))) (z i).1)
            + inner ℝ (β i) (gradient (fun w => trkF1_energyReal N
              (Function.update z i ((z i).1, w))) (z i).2)) := by
  have hcd := trkF1_energyReal_contDiffAt N hsep
  have hd : DifferentiableAt ℝ (trkF1_energyReal N) z :=
    hcd.differentiableAt (by norm_num)
  have hslot (i : Fin n) :
      HasFDerivAt (fun y : Phase => trkF1_energyReal N (Function.update z i y))
        ((fderiv ℝ (trkF1_energyReal N) z).comp (VPFPChaos.Dynkin.slotCLM i)) (z i) := by
    have h1 : HasFDerivAt (fun y : Phase => z + VPFPChaos.Dynkin.slotCLM i (y + -(z i)))
        (VPFPChaos.Dynkin.slotCLM i) (z i) := by
      have h := (VPFPChaos.Dynkin.slotCLM i).hasFDerivAt.comp (z i)
        ((hasFDerivAt_id (z i)).add_const (-(z i)))
      have h' := h.const_add z
      simpa [Function.comp, ContinuousLinearMap.comp_id] using h'
    have h2 : HasFDerivAt (trkF1_energyReal N) (fderiv ℝ (trkF1_energyReal N) z)
        (z + VPFPChaos.Dynkin.slotCLM i (z i + -(z i))) := by
      simpa using hd.hasFDerivAt
    have h3 := h2.comp (z i) h1
    have e : (fun y : Phase => trkF1_energyReal N (Function.update z i y))
        = fun y : Phase => trkF1_energyReal N
            (z + VPFPChaos.Dynkin.slotCLM i (y + -(z i))) := by
      funext y
      rw [VPFPChaos.Dynkin.update_eq_add_slotCLM]
    rw [e]
    exact h3
  have hinnerX (i : Fin n) (a : Pos) :
      inner ℝ a (gradient (fun x => trkF1_energyReal N
          (Function.update z i (x, (z i).2))) (z i).1)
        = fderiv ℝ (trkF1_energyReal N) z
            (VPFPChaos.Dynkin.slotCLM i (ContinuousLinearMap.inl ℝ Pos Pos a)) := by
    have hp : HasFDerivAt (fun x : Pos => ((x, (z i).2) : Phase))
        (ContinuousLinearMap.inl ℝ Pos Pos) (z i).1 := by
      have h := ((ContinuousLinearMap.inl ℝ Pos Pos).hasFDerivAt (x := (z i).1)).add_const
        (((0 : Pos), (z i).2))
      simpa using h
    have hg := (hslot i).comp (z i).1 hp
    have e : (fun x : Pos => trkF1_energyReal N
        (Function.update z i (x, (z i).2)))
        = (fun y : Phase => trkF1_energyReal N (Function.update z i y)) ∘
            fun x : Pos => ((x, (z i).2) : Phase) := rfl
    rw [e, real_inner_comm]
    unfold gradient
    rw [InnerProductSpace.toDual_symm_apply, hg.fderiv]
    rfl
  have hinnerV (i : Fin n) (b : Pos) :
      inner ℝ b (gradient (fun w => trkF1_energyReal N
          (Function.update z i ((z i).1, w))) (z i).2)
        = fderiv ℝ (trkF1_energyReal N) z
            (VPFPChaos.Dynkin.slotCLM i (ContinuousLinearMap.inr ℝ Pos Pos b)) := by
    have hp : HasFDerivAt (fun w : Pos => (((z i).1, w) : Phase))
        (ContinuousLinearMap.inr ℝ Pos Pos) (z i).2 := by
      have h := ((ContinuousLinearMap.inr ℝ Pos Pos).hasFDerivAt (x := (z i).2)).add_const
        (((z i).1, (0 : Pos)))
      simpa using h
    have hg := (hslot i).comp (z i).2 hp
    have e : (fun w : Pos => trkF1_energyReal N
        (Function.update z i ((z i).1, w)))
        = (fun y : Phase => trkF1_energyReal N (Function.update z i y)) ∘
            fun w : Pos => (((z i).1, w) : Phase) := rfl
    rw [e, real_inner_comm]
    unfold gradient
    rw [InnerProductSpace.toDual_symm_apply, hg.fderiv]
    rfl
  simp only [hinnerX, hinnerV]
  -- Expand `liftPV` using the slot maps and apply linearity of `fderiv`.
  have hsliceX (i : Fin n) (a : Pos) :
      VPFPChaos.Dynkin.sliceXCLM i a
        = VPFPChaos.Dynkin.slotCLM i (ContinuousLinearMap.inl ℝ Pos Pos a) := by
    funext j
    refine Prod.ext ?_ ?_ <;> by_cases hj : j = i <;>
      simp [VPFPChaos.Dynkin.sliceXCLM, VPFPChaos.Dynkin.slotCLM, hj]
  have hsliceV (i : Fin n) (b : Pos) :
      VPFPChaos.Dynkin.sliceCLM i b
        = VPFPChaos.Dynkin.slotCLM i (ContinuousLinearMap.inr ℝ Pos Pos b) := by
    funext j
    refine Prod.ext ?_ ?_ <;> by_cases hj : j = i <;>
      simp [VPFPChaos.Dynkin.sliceCLM, VPFPChaos.Dynkin.slotCLM, hj]
  have hsplit (i : Fin n) :
      VPFPChaos.Dynkin.liftPV (Pi.single i (v i)) (Pi.single i (β i))
        = VPFPChaos.Dynkin.sliceXCLM i (v i) + VPFPChaos.Dynkin.sliceCLM i (β i) := by
    rw [VPFPChaos.Dynkin.sliceXCLM_eq]
    -- `sliceCLM` is the velocity counterpart of `sliceXCLM_eq`.
    have hslice : VPFPChaos.Dynkin.sliceCLM i (β i)
        = VPFPChaos.Dynkin.liftPV 0 (Pi.single i (β i)) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [VPFPChaos.Dynkin.sliceCLM, VPFPChaos.Dynkin.liftPV]
      · simp [VPFPChaos.Dynkin.sliceCLM, VPFPChaos.Dynkin.liftPV, hj]
    rw [hslice, VPFPChaos.Dynkin.liftPV_split]
  rw [VPFPChaos.Dynkin.liftPV_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsplit i, map_add, hsliceX, hsliceV]
/-- The velocity Laplacian of the scaled energy in one slot is `6 / N`. -/
theorem trkF1_energyReal_slice_laplacian (N : ℕ) {n : ℕ} (z : Config n) (i : Fin n) :
    Laplacian.laplacian (fun w : Pos => trkF1_energyReal N
        (Function.update z i ((z i).1, w))) (z i).2 = 6 * (N : ℝ)⁻¹ := by
  have hfun : (fun w : Pos => trkF1_energyReal N (Function.update z i ((z i).1, w)))
      = fun w : Pos => (trkF1_energyReal N z - (N : ℝ)⁻¹ * ‖(z i).2‖ ^ 2)
          + (N : ℝ)⁻¹ * ‖w‖ ^ 2 := by
    funext w
    rw [trkF1_energyReal_update_self]
    ring
  rw [hfun]
  have hc : ContDiffAt ℝ 2 (fun _ : Pos => trkF1_energyReal N z
      - (N : ℝ)⁻¹ * ‖(z i).2‖ ^ 2) (z i).2 := contDiff_const.contDiffAt
  have hn : ContDiffAt ℝ 2 (fun w : Pos => (N : ℝ)⁻¹ * ‖w‖ ^ 2) (z i).2 :=
    (contDiff_const.contDiffAt).mul ((contDiff_norm_sq (E := Pos) (𝕜 := ℝ)).contDiffAt)
  have ha := hc.laplacian_add hn
  change Laplacian.laplacian ((fun _ : Pos => trkF1_energyReal N z
      - (N : ℝ)⁻¹ * ‖(z i).2‖ ^ 2) + fun w : Pos => (N : ℝ)⁻¹ * ‖w‖ ^ 2) (z i).2 = _
  rw [ha]
  have hconst : Laplacian.laplacian (fun _ : Pos =>
      trkF1_energyReal N z - (N : ℝ)⁻¹ * ‖(z i).2‖ ^ 2) (z i).2 = 0 := by
    simp
  have hscaled : Laplacian.laplacian (fun w : Pos => (N : ℝ)⁻¹ * ‖w‖ ^ 2) (z i).2
      = (N : ℝ)⁻¹ * Laplacian.laplacian (fun w : Pos => ‖w‖ ^ 2) (z i).2 := by
    change Laplacian.laplacian ((N : ℝ)⁻¹ • fun w : Pos => ‖w‖ ^ 2) (z i).2 = _
    have hsm := InnerProductSpace.laplacian_smul (𝕜 := ℝ) (v := (N : ℝ)⁻¹)
      (f := fun w : Pos => ‖w‖ ^ 2) (x := (z i).2)
      ((contDiff_norm_sq (E := Pos) (𝕜 := ℝ)).contDiffAt)
    simpa using hsm
  rw [hconst, zero_add, hscaled, trkF1_laplacian_norm_sq]
  ring

/-- **Generator of the scaled energy.** On every collision-free configuration,
`genK ν ℰ z (trkF1_forceN N z) = 6 ν n / N`. -/
theorem trkF1_genK_energyReal (N : ℕ) (hN : 0 < N) {n : ℕ} (ν : ℝ) (z : Config n)
    (hsep : ∀ i j : Fin n, i ≠ j → (z i).1 ≠ (z j).1) :
    VPFPChaos.Dynkin.genK ν (trkF1_energyReal N) z (trkF1_forceN N z)
      = 6 * ν * (n : ℝ) / (N : ℝ) := by
  classical
  have hdiff : DifferentiableAt ℝ (trkF1_energyReal N) z :=
    (trkF1_energyReal_contDiffAt N hsep).differentiableAt (by norm_num)
  -- First-order part is the directional derivative along `(v, force)`.
  have hfirst : ∑ i : Fin n,
      (inner ℝ (z i).2 (gradient (fun x => trkF1_energyReal N
          (Function.update z i (x, (z i).2))) (z i).1)
        + inner ℝ (trkF1_forceN N z i) (gradient (fun w => trkF1_energyReal N
          (Function.update z i ((z i).1, w))) (z i).2))
      = 0 := by
    rw [← trkF1_fderiv_energyReal_liftPV N hsep (fun i => (z i).2) (trkF1_forceN N z)]
    rw [trkF1_fderiv_energyReal_apply N hsep]
    have hd : VPFPChaos.Dynkin.liftPV (fun i => (z i).2) (trkF1_forceN N z)
        = (fun i => ((z i).2, trkF1_forceN N z i)) := rfl
    -- The directional formula at this displacement is the derivative algebra identity.
    have hcomp := trkF1_energy_derivative_algebra N hN z
    simpa [VPFPChaos.Dynkin.liftPV] using hcomp
  -- Second-order part: `ν` times the sum of the velocity Laplacians.
  have hsecond : ∑ i : Fin n, Laplacian.laplacian (fun w : Pos => trkF1_energyReal N
      (Function.update z i ((z i).1, w))) (z i).2 = 6 * (n : ℝ) * (N : ℝ)⁻¹ := by
    simp_rw [trkF1_energyReal_slice_laplacian N z]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  unfold VPFPChaos.Dynkin.genK
  rw [Finset.sum_add_distrib, hfirst, zero_add]
  rw [← Finset.mul_sum, hsecond]
  ring

end VPFPChaos.Tracking.F1

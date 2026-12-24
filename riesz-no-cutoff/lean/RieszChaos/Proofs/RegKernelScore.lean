module

public import RieszChaos.Proofs.RegKernelCLM
public import RieszChaos.Proofs.RegKernelJet
public import RieszChaos.Setting.Prelude
public import RieszChaos.Proofs.RegKernelJet2
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Joint continuity of derivatives under a uniform Lipschitz bound (JOB 1(i))

* `rk_taylor_remainder`: for `g` with derivative `g' z` and `g'` `L`-Lipschitz, the first-order
  Taylor remainder along a segment is `≤ L ‖v‖² δ²`.
* `rk_deriv_continuousOn_of_lip`: a family `g t` of Fréchet differentiable maps with jointly
  continuous values and uniformly Lipschitz derivatives has jointly continuous derivative
  `(t,z) ↦ g' t z` on `S × univ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace
open RieszChaos

namespace RieszChaos.Proofs

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- First-order Taylor remainder along a segment, for a Lipschitz derivative. -/
theorem rk_taylor_remainder {g : Phase → F} {g' : Phase → (Phase →L[ℝ] F)}
    (hd : ∀ z, HasFDerivAt g (g' z) z) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ z z', ‖g' z - g' z'‖ ≤ L * ‖z - z'‖) (z v : Phase) {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖g (z + δ • v) - g z - δ • g' z v‖ ≤ L * ‖v‖ ^ 2 * δ ^ 2 := by
  set φ : ℝ → F := fun s => g (z + s • v) - s • g' z v with hφ
  have hderiv : ∀ s ∈ Icc (0 : ℝ) δ,
      HasDerivWithinAt φ (g' (z + s • v) v - g' z v) (Icc 0 δ) s := by
    intro s _
    have hline : HasDerivAt (fun r : ℝ => z + r • v) v s := by
      simpa using (((hasDerivAt_id' s).smul_const v).const_add z)
    have hgl : HasDerivAt (fun r : ℝ => g (z + r • v)) (g' (z + s • v) v) s :=
      (hd (z + s • v)).comp_hasDerivAt s hline
    have hl : HasDerivAt (fun r : ℝ => r • g' z v) (g' z v) s := by
      simpa using (hasDerivAt_id' s).smul_const (g' z v)
    exact (hgl.sub hl).hasDerivWithinAt
  have hbd : ∀ s ∈ Ico (0 : ℝ) δ, ‖g' (z + s • v) v - g' z v‖ ≤ L * ‖v‖ ^ 2 * δ := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hsδ : s ≤ δ := hs.2.le
    have hA : ‖g' (z + s • v) - g' z‖ ≤ L * (s * ‖v‖) := by
      have h := hL (z + s • v) z
      rwa [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0] at h
    have hB : ‖g' (z + s • v) v - g' z v‖ ≤ ‖g' (z + s • v) - g' z‖ * ‖v‖ := by
      rw [← sub_apply]
      exact ContinuousLinearMap.le_opNorm _ _
    have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
    calc ‖g' (z + s • v) v - g' z v‖ ≤ ‖g' (z + s • v) - g' z‖ * ‖v‖ := hB
      _ ≤ (L * (s * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right hA hv0
      _ ≤ (L * (δ * ‖v‖)) * ‖v‖ := by
          apply mul_le_mul_of_nonneg_right _ hv0
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsδ hv0) hL0
      _ = L * ‖v‖ ^ 2 * δ := by ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := δ) hderiv hbd δ
    ⟨hδ, le_rfl⟩
  have hφ0 : φ 0 = g z := by simp [hφ]
  have hφδ : φ δ = g (z + δ • v) - δ • g' z v := rfl
  rw [hφ0, hφδ] at hmv
  calc ‖g (z + δ • v) - g z - δ • g' z v‖
      = ‖g (z + δ • v) - δ • g' z v - g z‖ := by
        congr 1; abel
    _ ≤ L * ‖v‖ ^ 2 * δ * (δ - 0) := hmv
    _ = L * ‖v‖ ^ 2 * δ ^ 2 := by ring

/-- **Joint continuity of a uniformly Lipschitz derivative.** If `g t` is differentiable with
jointly continuous values on `S × univ` and its derivatives `g' t` are `L`-Lipschitz uniformly
in `t ∈ S`, then `(t,z) ↦ g' t z` is continuous on `S × univ`. -/
theorem rk_deriv_continuousOn_of_lip {S : Set ℝ} {g : ℝ → Phase → F}
    {g' : ℝ → Phase → (Phase →L[ℝ] F)}
    (hg : ContinuousOn (fun p : ℝ × Phase => g p.1 p.2) (S ×ˢ (univ : Set Phase)))
    (hd : ∀ t ∈ S, ∀ z, HasFDerivAt (g t) (g' t z) z) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ t ∈ S, ∀ z z', ‖g' t z - g' t z'‖ ≤ L * ‖z - z'‖) :
    ContinuousOn (fun p : ℝ × Phase => g' p.1 p.2) (S ×ˢ (univ : Set Phase)) := by
  refine rk_clm_continuousOn_of_apply _ ?_
  intro v
  -- difference quotients in the direction `v`
  set Q : ℝ → ℝ × Phase → F := fun δ p => δ⁻¹ • (g p.1 (p.2 + δ • v) - g p.1 p.2) with hQ
  have hQcont : ∀ δ : ℝ, 0 < δ → ContinuousOn (Q δ) (S ×ˢ (univ : Set Phase)) := by
    intro δ hδ
    have hmap : MapsTo (fun p : ℝ × Phase => (p.1, p.2 + δ • v)) (S ×ˢ (univ : Set Phase))
        (S ×ˢ (univ : Set Phase)) := fun p hp => ⟨hp.1, mem_univ _⟩
    have hshift : ContinuousOn (fun p : ℝ × Phase => g p.1 (p.2 + δ • v))
        (S ×ˢ (univ : Set Phase)) :=
      hg.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn hmap
    exact continuousOn_const.smul (hshift.sub hg)
  have hbound : ∀ δ : ℝ, 0 < δ → ∀ p ∈ S ×ˢ (univ : Set Phase),
      ‖Q δ p - g' p.1 p.2 v‖ ≤ L * ‖v‖ ^ 2 * δ := by
    intro δ hδ p hp
    have hp1 : p.1 ∈ S := hp.1
    have hne : δ ≠ 0 := hδ.ne'
    have key : Q δ p - g' p.1 p.2 v =
        δ⁻¹ • (g p.1 (p.2 + δ • v) - g p.1 p.2 - δ • g' p.1 p.2 v) := by
      simp only [hQ, smul_sub, inv_smul_smul₀ hne]
    have hX := rk_taylor_remainder (g := g p.1) (g' := g' p.1) (hd p.1 hp1) hL0
      (hL p.1 hp1) p.2 v hδ.le
    rw [key, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hδ.le)]
    calc δ⁻¹ * ‖g p.1 (p.2 + δ • v) - g p.1 p.2 - δ • g' p.1 p.2 v‖
        ≤ δ⁻¹ * (L * ‖v‖ ^ 2 * δ ^ 2) := mul_le_mul_of_nonneg_left hX (inv_nonneg.2 hδ.le)
      _ = L * ‖v‖ ^ 2 * δ := by field_simp
  have hunif : TendstoUniformlyOn Q (fun p : ℝ × Phase => g' p.1 p.2 v) (𝓝[>] (0 : ℝ))
      (S ×ˢ (univ : Set Phase)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlin : Tendsto (fun δ : ℝ => L * ‖v‖ ^ 2 * δ) (𝓝 0) (𝓝 0) := by
      have h : Tendsto (fun δ : ℝ => L * ‖v‖ ^ 2 * δ) (𝓝 0) (𝓝 (L * ‖v‖ ^ 2 * 0)) :=
        tendsto_id.const_mul _
      simpa using h
    have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), L * ‖v‖ ^ 2 * δ < ε :=
      hlin.eventually (gt_mem_nhds hε)
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with δ hδ1 hδ2
    intro p hp
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt (hbound δ hδ2 p hp) hδ1
  exact hunif.continuousOn (Filter.Eventually.frequently
    (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ => hQcont δ hδ))


/-- Operator-norm Lipschitz bound of the second phase derivative from the third. -/
theorem rk_fderiv_fderiv_lipschitz {g : Phase → ℝ} (hg : ContDiff ℝ 3 g) {C : ℝ}
    (hC : ∀ w : Phase, ‖iteratedFDeriv ℝ 3 g w‖ ≤ C) (z z' : Phase) :
    ‖fderiv ℝ (fderiv ℝ g) z - fderiv ℝ (fderiv ℝ g) z'‖ ≤ C * ‖z - z'‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hlip := rk_iter2_lipschitz hg hC z z'
  have hcm : ∀ v u : Phase,
      ‖(fderiv ℝ (fderiv ℝ g) z - fderiv ℝ (fderiv ℝ g) z') v u‖ ≤
        C * ‖z - z'‖ * ‖v‖ * ‖u‖ := by
    intro v u
    have hid : (fderiv ℝ (fderiv ℝ g) z - fderiv ℝ (fderiv ℝ g) z') v u =
        (iteratedFDeriv ℝ 2 g z - iteratedFDeriv ℝ 2 g z') ![v, u] := by
      simp [iteratedFDeriv_two_apply]
    rw [hid]
    have hop := ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ 2 g z - iteratedFDeriv ℝ 2 g z') ![v, u]
    have hprod : ∏ i : Fin 2, ‖(![v, u] : Fin 2 → Phase) i‖ = ‖v‖ * ‖u‖ := by
      simp [Fin.prod_univ_two]
    rw [hprod] at hop
    calc _ ≤ ‖iteratedFDeriv ℝ 2 g z - iteratedFDeriv ℝ 2 g z'‖ * (‖v‖ * ‖u‖) := hop
      _ ≤ (C * ‖z - z'‖) * (‖v‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_right hlip (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = C * ‖z - z'‖ * ‖v‖ * ‖u‖ := by ring
  have hM : 0 ≤ C * ‖z - z'‖ := mul_nonneg hC0 (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hM (fun v => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg _)) (fun u => ?_)
  exact hcm v u

/-- **Joint continuity of the second phase derivative** of a jointly `C¹` family of
functions whose third phase derivatives are uniformly bounded. -/
theorem rk_second_jet_continuousOn {S : Set ℝ} {f : ℝ → Phase → ℝ}
    (hF : ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2) (S ×ˢ (univ : Set Phase)))
    (hft : ∀ t ∈ S, ContDiff ℝ 3 (f t)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ t ∈ S, ∀ w : Phase, ‖iteratedFDeriv ℝ 3 (f t) w‖ ≤ C) (hS : UniqueDiffOn ℝ S) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fderiv ℝ (f p.1)) p.2)
      (S ×ˢ (univ : Set Phase)) := by
  refine rk_deriv_continuousOn_of_lip (g := fun t => fderiv ℝ (f t))
    (g' := fun t z => fderiv ℝ (fderiv ℝ (f t)) z) ?_ ?_ hC0 ?_
  · exact rk_slice_fderiv_continuousOn hS hF
  · intro t ht z
    exact (((hft t ht).fderiv_right (m := 2) (by norm_num)).differentiable
      (by norm_num) z).hasFDerivAt
  · intro t ht z z'
    exact rk_fderiv_fderiv_lipschitz (hft t ht) (hC t ht) z z'

end RieszChaos.Proofs

end

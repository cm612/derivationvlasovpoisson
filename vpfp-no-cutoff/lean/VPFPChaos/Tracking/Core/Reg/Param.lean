module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Item (5): joint continuity of the derivatives of a family, with a parameter

Let `f : ℝ → V → G` with `V` finite-dimensional, and `S ⊆ ℝ`.  If `s ↦ f s z` is continuous on `S`
for each `z`, and each `f s` (`s ∈ S`) is `C^{j+1}` with derivatives of orders `0..j+1` bounded by
one constant `K` on `S`, then `(s,z) ↦ D^j (f s) z` is continuous on `S × V`.

The proof is by induction on `j`.  The base case is a uniform Lipschitz bound in `z` together with
continuity in `s`.  The step uses that `s ↦ fderiv (f s) z` is a uniform limit on `S` of
difference quotients along a basis (error `K ‖e‖² τ`), and then applies the induction hypothesis to
the derivative family.

Main declaration: `trkCR_param_cont`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open Set Filter Topology

section Param

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Taylor estimate along a line: the difference quotient of `F` along `e` differs from
`fderiv F z e` by at most `K ‖e‖² τ`, when the second derivative of `F` is bounded by `K`. -/
lemma trkCR_diffquot_err {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : V → G) (hF : ContDiff ℝ 2 F) (K : ℝ) (hK : ∀ z, ‖iteratedFDeriv ℝ 2 F z‖ ≤ K)
    (z e : V) {τ : ℝ} (hτ : 0 < τ) :
    ‖τ⁻¹ • (F (z + τ • e) - F z) - fderiv ℝ F z e‖ ≤ K * ‖e‖ ^ 2 * τ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK z)
  have hD1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by norm_num)
  have hDdiff : Differentiable ℝ (fderiv ℝ F) := hD1.differentiable (by norm_num)
  have hDlip : ∀ x y : V, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ K * ‖x - y‖ := by
    intro x y
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun w _ => hDdiff w)
      (fun w _ => ?_) (mem_univ y) (mem_univ x)
    have h1 : ‖iteratedFDeriv ℝ 1 (fderiv ℝ F) w‖ = ‖iteratedFDeriv ℝ 2 F w‖ :=
      norm_iteratedFDeriv_fderiv
    rw [norm_iteratedFDeriv_one] at h1
    rw [h1]
    exact hK w
  have hpsi : ∀ u ∈ Icc (0 : ℝ) τ, HasDerivWithinAt
      (fun u : ℝ => F (z + u • e) - u • fderiv ℝ F z e)
      (fderiv ℝ F (z + u • e) e - fderiv ℝ F z e) (Icc 0 τ) u := by
    intro u _
    have hl : HasDerivAt (fun u : ℝ => z + u • e) e u := by
      simpa using ((hasDerivAt_id u).smul_const e).const_add z
    have hF' : HasFDerivAt F (fderiv ℝ F (z + u • e)) (z + u • e) :=
      ((hF.differentiable (by norm_num)) _).hasFDerivAt
    have h2 : HasDerivAt (fun u : ℝ => F (z + u • e)) (fderiv ℝ F (z + u • e) e) u :=
      hF'.comp_hasDerivAt u hl
    have h3 : HasDerivAt (fun u : ℝ => u • fderiv ℝ F z e) (fderiv ℝ F z e) u := by
      simpa using (hasDerivAt_id u).smul_const (fderiv ℝ F z e)
    exact (h2.sub h3).hasDerivWithinAt
  have hbound : ∀ u ∈ Ico (0 : ℝ) τ,
      ‖fderiv ℝ F (z + u • e) e - fderiv ℝ F z e‖ ≤ K * ‖e‖ ^ 2 * τ := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have huτ : u ≤ τ := hu.2.le
    calc ‖fderiv ℝ F (z + u • e) e - fderiv ℝ F z e‖
        = ‖(fderiv ℝ F (z + u • e) - fderiv ℝ F z) e‖ := by simp
      _ ≤ ‖fderiv ℝ F (z + u • e) - fderiv ℝ F z‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * ‖z + u • e - z‖) * ‖e‖ :=
          mul_le_mul_of_nonneg_right (hDlip _ _) (norm_nonneg _)
      _ = K * (u * ‖e‖) * ‖e‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu0]
      _ ≤ K * (τ * ‖e‖) * ‖e‖ := by
          gcongr
      _ = K * ‖e‖ ^ 2 * τ := by ring
  have hseg := norm_image_sub_le_of_norm_deriv_le_segment' hpsi hbound τ
    ⟨hτ.le, le_rfl⟩
  simp only [zero_smul, add_zero, sub_zero] at hseg
  rw [sub_right_comm] at hseg
  have key : τ⁻¹ • (F (z + τ • e) - F z) - fderiv ℝ F z e =
      τ⁻¹ • (F (z + τ • e) - F z - τ • fderiv ℝ F z e) := by
    simp only [smul_sub]
    rw [smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
  rw [key, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ)]
  calc τ⁻¹ * ‖F (z + τ • e) - F z - τ • fderiv ℝ F z e‖
      ≤ τ⁻¹ * (K * ‖e‖ ^ 2 * τ * τ) :=
        mul_le_mul_of_nonneg_left hseg (inv_nonneg.mpr hτ.le)
    _ = K * ‖e‖ ^ 2 * τ := by
        have := hτ.ne'
        field_simp

/-- Directional derivatives of a family with uniformly bounded second derivative are continuous in
the parameter (uniform limit of the continuous difference quotients). -/
lemma trkCR_dir_cont {S : Set ℝ} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : ℝ → V → G) (hS : ∀ z, ContinuousOn (fun s => f s z) S)
    (hsm : ∀ s ∈ S, ContDiff ℝ 2 (f s)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ s ∈ S, ∀ z, ‖iteratedFDeriv ℝ 2 (f s) z‖ ≤ K) (z e : V) :
    ContinuousOn (fun s => fderiv ℝ (f s) z e) S := by
  have hU : TendstoUniformlyOn
      (fun (n : ℕ) (s : ℝ) => ((1:ℝ) / ((n:ℝ) + 1))⁻¹ •
        (f s (z + ((1:ℝ) / ((n:ℝ) + 1)) • e) - f s z))
      (fun s => fderiv ℝ (f s) z e) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hc : (0:ℝ) < K * ‖e‖ ^ 2 + 1 := by positivity
    have hc' := hc.ne'
    have hev := (tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2
      (ε / (K * ‖e‖ ^ 2 + 1)) (div_pos hε hc)
    filter_upwards [hev] with n hn
    intro s hs
    have hτ : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    have herr := trkCR_diffquot_err (f s) (hsm s hs) K (hK s hs) z e hτ
    have h1 : K * ‖e‖ ^ 2 * (1 / ((n:ℝ) + 1)) ≤ (K * ‖e‖ ^ 2 + 1) * (1 / ((n:ℝ) + 1)) := by
      nlinarith
    have h2 : (K * ‖e‖ ^ 2 + 1) * (1 / ((n:ℝ) + 1)) < ε := by
      calc (K * ‖e‖ ^ 2 + 1) * (1 / ((n:ℝ) + 1))
          < (K * ‖e‖ ^ 2 + 1) * (ε / (K * ‖e‖ ^ 2 + 1)) := mul_lt_mul_of_pos_left hn hc
        _ = ε := by field_simp
    rw [dist_comm, dist_eq_norm]
    linarith
  refine hU.continuousOn (Filter.Eventually.frequently (Filter.Eventually.of_forall fun n => ?_))
  exact ((hS _).sub (hS z)).const_smul _

/-- A map into `V →L G` is continuous on `S` once all its values on basis vectors are. -/
lemma trkCR_clm_continuousOn {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ V) {S : Set ℝ}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : ℝ → V →L[ℝ] G)
    (h : ∀ e : V, ContinuousOn (fun s => L s e) S) : ContinuousOn L S := by
  have hrep : ∀ s, L s = ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (L s (b i)) := by
    intro s
    ext x
    have hx := map_sum (ContinuousLinearMap.apply ℝ G x)
      (fun i => (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (L s (b i))) Finset.univ
    simp only [ContinuousLinearMap.apply_apply] at hx
    have hsum : L s x = ∑ i, b.repr x i • L s (b i) := by
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]
      simp only [map_smul]
    rw [hx, hsum]
    simp [ContinuousLinearMap.smulRight_apply, Module.Basis.coord_apply]
  have hc : ∀ i, ContinuousOn
      (fun s => (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (L s (b i))) S := fun i =>
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ V G
      (LinearMap.toContinuousLinearMap (b.coord i))).continuous.comp_continuousOn (h (b i))
  have hsumc : ContinuousOn
      (fun s => ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (L s (b i))) S := by
    fun_prop
  exact hsumc.congr (fun s _ => hrep s)

/-- Joint continuity from continuity in the parameter and a uniform Lipschitz bound in `z`. -/
lemma trkCR_joint_of_lip {S : Set ℝ} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : ℝ → V → G) (hS : ∀ z, ContinuousOn (fun s => f s z) S) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ s ∈ S, ∀ z z', ‖f s z - f s z'‖ ≤ L * ‖z - z'‖) :
    ContinuousOn (fun p : ℝ × V => f p.1 p.2) (S ×ˢ univ) := by
  rintro ⟨s₀, z₀⟩ ⟨hs₀, -⟩
  refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
  obtain ⟨δ₂, hδ₂, hcont⟩ := Metric.continuousWithinAt_iff.1 (hS z₀ s₀ hs₀) (ε / 2) (by positivity)
  have hδ₁ : (0:ℝ) < ε / (2 * (L + 1)) := by positivity
  refine ⟨min δ₂ (ε / (2 * (L + 1))), lt_min hδ₂ hδ₁, ?_⟩
  rintro ⟨s, z⟩ ⟨hs, -⟩ hd
  rw [Prod.dist_eq] at hd
  have hA : dist s s₀ < min δ₂ (ε / (2 * (L + 1))) := lt_of_le_of_lt (le_max_left _ _) hd
  have hB : dist z z₀ < min δ₂ (ε / (2 * (L + 1))) := lt_of_le_of_lt (le_max_right _ _) hd
  have hA' : dist s s₀ < δ₂ := lt_of_lt_of_le hA (min_le_left _ _)
  have hB' : dist z z₀ < ε / (2 * (L + 1)) := lt_of_lt_of_le hB (min_le_right _ _)
  have h1 : dist (f s z₀) (f s₀ z₀) < ε / 2 := hcont hs hA'
  have h2 : L * dist z z₀ < ε / 2 := by
    have h3 : (L + 1) * dist z z₀ < ε / 2 := by
      calc (L + 1) * dist z z₀ < (L + 1) * (ε / (2 * (L + 1))) :=
            mul_lt_mul_of_pos_left hB' (by linarith)
        _ = ε / 2 := by field_simp
    nlinarith [dist_nonneg (x := z) (y := z₀)]
  have h4 : dist (f s z) (f s z₀) ≤ L * dist z z₀ := by
    rw [dist_eq_norm, dist_eq_norm]
    exact hL s hs z z₀
  show dist (f s z) (f s₀ z₀) < ε
  calc dist (f s z) (f s₀ z₀) ≤ dist (f s z) (f s z₀) + dist (f s z₀) (f s₀ z₀) :=
        dist_triangle _ _ _
    _ < ε := by linarith

/-- Joint continuity in `(s, z)` of all `j`-th derivatives of a family `f s`, uniformly bounded
together with all derivatives on `S`, and continuous in `s` for each `z`. -/
theorem trkCR_param_cont (S : Set ℝ) : ∀ (j : ℕ) {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (f : ℝ → V → G), (∀ z, ContinuousOn (fun s => f s z) S) →
    (∀ n : ℕ, ∃ K : ℝ, ∀ s ∈ S, ContDiff ℝ n (f s) ∧
      ∀ i : ℕ, i ≤ n → ∀ z, ‖iteratedFDeriv ℝ i (f s) z‖ ≤ K) →
    ContinuousOn (fun p : ℝ × V => iteratedFDeriv ℝ j (f p.1) p.2) (S ×ˢ univ) := by
  intro j
  induction j with
  | zero =>
    intro G _ _ f hS hB
    obtain ⟨K, hK⟩ := hB 1
    have hjoint := trkCR_joint_of_lip (S := S) f hS (L := max K 0) (le_max_right _ _) (by
      intro s hs z z'
      have hbd : ∀ x, ‖fderiv ℝ (f s) x‖ ≤ max K 0 := fun x => by
        have h := (hK s hs).2 1 le_rfl x
        rw [norm_iteratedFDeriv_one] at h
        exact h.trans (le_max_left _ _)
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => ((hK s hs).1.differentiable (by norm_num)) x) (fun x _ => hbd x)
        (mem_univ z') (mem_univ z))
    have e : (fun p : ℝ × V => iteratedFDeriv ℝ 0 (f p.1) p.2) =
        (continuousMultilinearCurryFin0 ℝ V G).symm ∘ (fun p : ℝ × V => f p.1 p.2) := by
      funext p
      rw [iteratedFDeriv_zero_eq_comp]
      rfl
    rw [e]
    exact (continuousMultilinearCurryFin0 ℝ V G).symm.continuous.comp_continuousOn hjoint
  | succ j ih =>
    intro G _ _ f hS hB
    obtain ⟨K2, hK2⟩ := hB 2
    have hK2' : ∀ s ∈ S, ∀ z, ‖iteratedFDeriv ℝ 2 (f s) z‖ ≤ max K2 0 :=
      fun s hs z => ((hK2 s hs).2 2 le_rfl z).trans (le_max_left _ _)
    have hgc : ∀ z, ContinuousOn (fun s => fderiv ℝ (f s) z) S := fun z =>
      trkCR_clm_continuousOn (Module.finBasis ℝ V) (fun s => fderiv ℝ (f s) z) (fun e =>
        trkCR_dir_cont f hS (fun s hs => (hK2 s hs).1) (le_max_right _ _) hK2' z e)
    have hB' : ∀ n : ℕ, ∃ K : ℝ, ∀ s ∈ S, ContDiff ℝ n (fun z => fderiv ℝ (f s) z) ∧
        ∀ i : ℕ, i ≤ n → ∀ z, ‖iteratedFDeriv ℝ i (fun z => fderiv ℝ (f s) z) z‖ ≤ K := by
      intro n
      obtain ⟨K, hK⟩ := hB (n + 1)
      refine ⟨K, fun s hs => ⟨?_, fun i hi z => ?_⟩⟩
      · exact (hK s hs).1.fderiv_right (m := n) (by push_cast; exact le_rfl)
      · exact (norm_iteratedFDeriv_fderiv (n := i)).trans_le ((hK s hs).2 (i + 1) (by omega) z)
    have hih : ContinuousOn (fun p : ℝ × V => iteratedFDeriv ℝ j (fun z => fderiv ℝ (f p.1) z) p.2)
        (S ×ˢ univ) := ih _ hgc hB'
    have e2 : (fun p : ℝ × V => iteratedFDeriv ℝ (j + 1) (f p.1) p.2) =
        (continuousMultilinearCurryRightEquiv' ℝ j V G).symm ∘
          (fun p : ℝ × V => iteratedFDeriv ℝ j (fun z => fderiv ℝ (f p.1) z) p.2) := by
      funext p
      rw [iteratedFDeriv_succ_eq_comp_right]
      rfl
    rw [e2]
    exact (continuousMultilinearCurryRightEquiv' ℝ j V G).symm.continuous.comp_continuousOn hih

end Param

end VPFPChaos.Tracking.Core

module

public import VPFPChaos.Infra.Dynkin.Moments

/-!
# Gaussian moments of the one-particle velocity kick

For the Gaussian law `gaussPos h` on `Pos` and a continuous linear map `L : Pos →L F`:

* a continuous real functional of `L x` has zero mean (`trkCK_gauss_mean_lin`);
* a continuous bilinear form `B` satisfies `E[B(Lx, Lx)] = h · ∑ᵢ B(L bᵢ, L bᵢ)` for an
  orthonormal basis `bᵢ` (`trkCK_gauss_quad`).

These are the two moment identities used in the one-step expansion of the backward generator.
The bilinear form of a two-argument continuous multilinear map is `trkCK_bil`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open MeasureTheory ProbabilityTheory VPFPChaos.Dynkin CoulombCutoff
open scoped NNReal

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The bilinear form `(u, v) ↦ M ![u, v]` of a continuous two-argument multilinear map. -/
noncomputable def trkCK_bil (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => F) ℝ) :
    F →L[ℝ] F →L[ℝ] ℝ :=
  (continuousMultilinearCurryFin1 ℝ F ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => F) ℝ M)

/-- Evaluation of `trkCK_bil` on a pair of vectors. -/
theorem trkCK_bil_apply (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => F) ℝ) (u v : F) :
    trkCK_bil M u v = M ![u, v] := by
  have hv : (Fin.cons u (Fin.snoc (0 : Fin 0 → F) v : Fin 1 → F) : Fin 2 → F) = ![u, v] := by
    funext k
    fin_cases k <;> simp
  show (continuousMultilinearCurryFin1 ℝ F ℝ)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => F) ℝ M) u) v = _
  rw [continuousMultilinearCurryFin1_apply, continuousMultilinearCurryLeftEquiv_apply, hv]

/-- Expansion of a linear map in an orthonormal basis: `L x = ∑ᵢ ⟪bᵢ, x⟫ • L bᵢ`. -/
theorem trkCK_expand_L (b : OrthonormalBasis (Fin 3) ℝ Pos) (L : Pos →L[ℝ] F) (x : Pos) :
    L x = ∑ i, inner ℝ (b i) x • L (b i) := by
  conv_lhs => rw [← b.sum_repr' x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]

/-- Application of a finite sum of continuous linear functionals. -/
theorem trkCK_sum_apply {ι : Type*} (s : Finset ι) (f : ι → F →L[ℝ] ℝ) (w : F) :
    (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w :=
  map_sum (ContinuousLinearMap.apply ℝ ℝ w) f s

/-- Bilinear expansion: `B (∑ aᵢ vᵢ) (∑ aⱼ vⱼ) = ∑ᵢ ∑ⱼ aᵢ aⱼ B(vᵢ, vⱼ)`. -/
theorem trkCK_bil_sum (B : F →L[ℝ] F →L[ℝ] ℝ) {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (v : ι → F) :
    B (∑ i ∈ s, a i • v i) (∑ j ∈ s, a j • v j) =
      ∑ i ∈ s, ∑ j ∈ s, a i * a j * B (v i) (v j) := by
  have h1 : B (∑ i ∈ s, a i • v i) = ∑ i ∈ s, a i • B (v i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [h1, trkCK_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show ((a i • B (v i)) (∑ j ∈ s, a j • v j)) = a i * (B (v i)) (∑ j ∈ s, a j • v j) from rfl,
    map_sum]
  simp only [map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Integrability of `x ↦ ⟪c, x⟫ ⟪c', x⟫` under the Gaussian law. -/
theorem trkCK_integrable_inner_mul (c c' : Pos) (h : ℝ≥0) :
    Integrable (fun x : Pos => inner ℝ c x * inner ℝ c' x) (gaussPos h) := by
  have hI : Integrable (fun x : Pos => ‖c‖ * ‖c'‖ * ‖x‖ ^ (2 : ℝ)) (gaussPos h) :=
    (integrable_norm_rpow_gaussPos (by norm_num) h).const_mul _
  refine hI.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact ((continuous_const.inner continuous_id).mul
      (continuous_const.inner continuous_id)).aestronglyMeasurable
  · rw [norm_mul, Real.rpow_two]
    have h1 : ‖inner ℝ c x‖ ≤ ‖c‖ * ‖x‖ := norm_inner_le_norm c x
    have h2 : ‖inner ℝ c' x‖ ≤ ‖c'‖ * ‖x‖ := norm_inner_le_norm c' x
    calc ‖inner ℝ c x‖ * ‖inner ℝ c' x‖ ≤ (‖c‖ * ‖x‖) * (‖c'‖ * ‖x‖) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = ‖c‖ * ‖c'‖ * ‖x‖ ^ 2 := by ring

/-- A continuous linear functional of `L x` has zero mean under `gaussPos h`. -/
theorem trkCK_gauss_mean_lin (h : ℝ≥0) (b : OrthonormalBasis (Fin 3) ℝ Pos)
    (L : Pos →L[ℝ] F) (ℓ : F →L[ℝ] ℝ) :
    ∫ x, ℓ (L x) ∂(gaussPos h) = 0 := by
  have hfun : (fun x : Pos => ℓ (L x)) = fun x : Pos =>
      ∑ i, ℓ (L (b i)) * inner ℝ (b i) x := by
    funext x
    rw [trkCK_expand_L b L x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [hfun, integral_finsetSum _ (fun i _ => (integrable_inner_gaussPos (b i) h).const_mul _)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, integral_inner_gaussPos, mul_zero]

/-- Quadratic Gaussian moment: `E[B(Lx, Lx)] = h · ∑ᵢ B(L bᵢ, L bᵢ)`. -/
theorem trkCK_gauss_quad (h : ℝ≥0) (b : OrthonormalBasis (Fin 3) ℝ Pos)
    (L : Pos →L[ℝ] F) (B : F →L[ℝ] F →L[ℝ] ℝ) :
    ∫ x, B (L x) (L x) ∂(gaussPos h) = (h : ℝ) * ∑ i, B (L (b i)) (L (b i)) := by
  have hfun : (fun x : Pos => B (L x) (L x)) = fun x : Pos =>
      ∑ i, ∑ j, (inner ℝ (b i) x * inner ℝ (b j) x) * B (L (b i)) (L (b j)) := by
    funext x
    rw [trkCK_expand_L b L x]
    refine (trkCK_bil_sum B Finset.univ (fun i => inner ℝ (b i) x) (fun i => L (b i))).trans ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only
  have horth := orthonormal_iff_ite.mp b.orthonormal
  have hint : ∀ i j : Fin 3,
      Integrable (fun x : Pos => (inner ℝ (b i) x * inner ℝ (b j) x) * B (L (b i)) (L (b j)))
        (gaussPos h) :=
    fun i j => (trkCK_integrable_inner_mul (b i) (b j) h).mul_const _
  have hi : ∀ i : Fin 3,
      ∫ x : Pos, ∑ j, (inner ℝ (b i) x * inner ℝ (b j) x) * B (L (b i)) (L (b j)) ∂(gaussPos h)
        = (h : ℝ) * ∑ j, inner ℝ (b i) (b j) * B (L (b i)) (L (b j)) := by
    intro i
    rw [integral_finsetSum _ (fun j _ => hint i j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, integral_inner_mul_gaussPos]
    ring
  rw [hfun, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint i j)]
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [horth, ite_mul]

end VPFPChaos.Tracking.Core

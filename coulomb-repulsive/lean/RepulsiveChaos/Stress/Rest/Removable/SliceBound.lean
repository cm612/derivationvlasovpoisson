module
public import RepulsiveChaos.Stress.Rest.Removable.AffineBump
public import RepulsiveChaos.Stress.Rest.Removable.SliceFlow
public import RepulsiveChaos.Stress.Rest.Removable.BumpDecay
public import RepulsiveChaos.Stress.Rest.Removable.Packing

/-! # R2 slice bounds: generic lemmas for gated sums of free-coordinate bumps. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Metric Finset Filter Topology

theorem phaseE_continuous : Continuous phaseEuclideanNorm := by
  unfold phaseEuclideanNorm
  fun_prop

/-- A function vanishing on the far region has all its iterated derivatives zero there. -/
theorem iter_zero_of_far (b : Phase → ℝ) (hb : ∀ z, 20 < phaseEuclideanNorm z → b z = 0)
    (j : ℕ) (u : Phase) (hu : 20 < ‖u‖) : iteratedFDeriv ℝ j b u = 0 := by
  have hopen : IsOpen {w : Phase | 20 < phaseEuclideanNorm w} :=
    isOpen_lt continuous_const phaseE_continuous
  have hmem : u ∈ {w : Phase | 20 < phaseEuclideanNorm w} :=
    lt_of_lt_of_le hu (phase_norm_le_phaseE u)
  have hev : b =ᶠ[𝓝 u] (0 : Phase → ℝ) := by
    filter_upwards [hopen.mem_nhds hmem] with w hw
    exact hb w hw
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev j).eq_of_nhds]
  simp

/-- Pointwise bound for the derivatives of `h ∘ (L · + c)`. -/
theorem affine_iter_pointwise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Phase → ℝ) (hh : ContDiff ℝ 3 h) (L : E →L[ℝ] Phase) (c : Phase) (i : ℕ) (hi : i ≤ 3)
    (x : E) :
    ‖iteratedFDeriv ℝ i (fun w => h (L w + c)) x‖ ≤
      ‖L‖ ^ i * ‖iteratedFDeriv ℝ i h (L x + c)‖ := by
  set f' : Phase → ℝ := fun u => h (u + c) with hf'
  have hf'C : ContDiff ℝ 3 f' := hh.comp (contDiff_id.add contDiff_const)
  have hcomp : (fun w => h (L w + c)) = f' ∘ L := rfl
  rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right L hf'C x (by exact_mod_cast hi)]
  have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ i f' (L x)) (fun _ : Fin i => L)
  have hprod : ∏ _j : Fin i, ‖L‖ = ‖L‖ ^ i := by simp
  have hf'eq : ‖iteratedFDeriv ℝ i f' (L x)‖ = ‖iteratedFDeriv ℝ i h (L x + c)‖ := by
    rw [hf', iteratedFDeriv_comp_add_right]
  calc _ ≤ ‖iteratedFDeriv ℝ i f' (L x)‖ * ∏ _j : Fin i, ‖L‖ := h1
    _ = ‖L‖ ^ i * ‖iteratedFDeriv ℝ i h (L x + c)‖ := by rw [hprod, hf'eq, mul_comm]

/-- Derivatives of a finite sum of affine-composed functions. -/
theorem sum_affine_iter_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}
    (S : Finset (Fin m)) (h : Fin m → Phase → ℝ) (hh : ∀ k, ContDiff ℝ 3 (h k))
    (L : E →L[ℝ] Phase) (d : Fin m → Phase) (i : ℕ) (hi : i ≤ 3) (x : E) :
    ‖iteratedFDeriv ℝ i (fun w => ∑ k ∈ S, h k (L w + d k)) x‖ ≤
      ‖L‖ ^ i * ∑ k ∈ S, ‖iteratedFDeriv ℝ i (h k) (L x + d k)‖ := by
  have hcd : ∀ k ∈ S, ContDiff ℝ 3 (fun w => h k (L w + d k)) := fun k _ =>
    (hh k).comp (L.contDiff.add contDiff_const)
  rw [iteratedFDeriv_fun_sum_apply (𝕜 := ℝ) (n := i) (f := fun k w => h k (L w + d k))
    (fun k hk => ((hcd k hk).of_le (by exact_mod_cast hi)).contDiffAt)]
  calc _ ≤ ∑ k ∈ S, ‖iteratedFDeriv ℝ i (fun w => h k (L w + d k)) x‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ S, ‖L‖ ^ i * ‖iteratedFDeriv ℝ i (h k) (L x + d k)‖ :=
        Finset.sum_le_sum (fun k _ => affine_iter_pointwise (h k) (hh k) L (d k) i hi x)
    _ = _ := by rw [Finset.mul_sum]

/-- Only the labels whose free-coordinate distance is at most `20` contribute, and each
contributes at most `Cb`. -/
theorem sum_iter_active_le {m : ℕ} (S : Finset (Fin m)) (h : Fin m → Phase → ℝ) (Cb : ℝ)
    (hfar : ∀ k, ∀ z : Phase, 20 < phaseEuclideanNorm z → h k z = 0)
    (hC : ∀ k, ∀ j : ℕ, j ≤ 3 → ∀ z : Phase, ‖iteratedFDeriv ℝ j (h k) z‖ ≤ Cb)
    (u : Fin m → Phase) (i : ℕ) (hi : i ≤ 3) :
    ∑ k ∈ S, ‖iteratedFDeriv ℝ i (h k) (u k)‖ ≤
      ((S.filter (fun k => ‖u k‖ ≤ 20)).card : ℝ) * Cb := by
  have hterm : ∀ k ∈ S, ‖iteratedFDeriv ℝ i (h k) (u k)‖ ≤ if ‖u k‖ ≤ 20 then Cb else 0 := by
    intro k _
    by_cases hu : ‖u k‖ ≤ 20
    · rw [if_pos hu]
      exact hC k i hi (u k)
    · rw [if_neg hu, iter_zero_of_far (h k) (hfar k) i (u k) (by linarith [not_le.1 hu])]
      simp
  calc _ ≤ ∑ k ∈ S, (if ‖u k‖ ≤ 20 then Cb else 0) := Finset.sum_le_sum hterm
    _ = ∑ k ∈ S.filter (fun k => ‖u k‖ ≤ 20), Cb := (Finset.sum_filter _ _).symm
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Active labels are counted by the packing estimate. -/
theorem card_active_le {m : ℕ} (center : Fin m → Phase)
    (hsep : ∀ i j, i ≠ j → 1 ≤ phaseEuclideanNorm (center i - center j)) (S : Finset (Fin m))
    (w : Phase) :
    ((S.filter (fun k => ‖w - center k‖ ≤ 20)).card : ℝ) ≤ (4 * 21 + 1 : ℝ) ^ 6 := by
  have h := phase_card_le m center hsep w 21 (by norm_num)
  have hsub : S.filter (fun k => ‖w - center k‖ ≤ 20) ⊆
      univ.filter (fun k => ‖w - center k‖ < 21) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, by linarith [hk.2]⟩
  have h2 : ((S.filter (fun k => ‖w - center k‖ ≤ 20)).card : ℝ) ≤
      ((univ.filter (fun k => ‖w - center k‖ < 21)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

/-- The gated sum of free-coordinate bumps, the shape of `removableTest`. -/
noncomputable def gateSum {m : ℕ} (T : ℝ) (c : Fin m → Phase) (R : Fin m → ℝ)
    (h : Fin m → Phase → ℝ) (q : ℝ × Phase) : ℝ :=
  ∑ k, if q.1 < R k then h k (freeCoordinate T q.1 q.2 - c k) else 0

/-- The affine offset of the `k`-th bump on the slice `v ↦ (z1, v)`. -/
noncomputable def sliceOff (T : ℝ) (z1 : Pos) (c : Phase) : Phase :=
  ((T⁻¹ • z1) - c.1, -c.2)

theorem gate_slice_eq {m : ℕ} (T t : ℝ) (c : Fin m → Phase) (R : Fin m → ℝ)
    (h : Fin m → Phase → ℝ) (z1 : Pos) :
    (fun v : Pos => gateSum T c R h (t, (z1, v))) =
      fun v => ∑ k ∈ univ.filter (fun k => t < R k),
        h k (sliceM T t v + sliceOff T z1 (c k)) := by
  funext v
  unfold gateSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [freeCoord_sub_eq_affine]
  rfl

theorem gate_slice_contDiff {m : ℕ} (T t : ℝ) (c : Fin m → Phase) (R : Fin m → ℝ)
    (h : Fin m → Phase → ℝ) (hh : ∀ k, ContDiff ℝ 3 (h k)) (z1 : Pos) :
    ContDiff ℝ 3 (fun v : Pos => gateSum T c R h (t, (z1, v))) := by
  rw [gate_slice_eq]
  refine ContDiff.sum (fun k _ => ?_)
  exact (hh k).comp ((sliceM T t).contDiff.add contDiff_const)

/-- The slice of the gated sum has iterated derivatives bounded by the active-label bound. -/
theorem gate_slice_iter_le {m : ℕ} (T t : ℝ) (c : Fin m → Phase) (R : Fin m → ℝ)
    (h : Fin m → Phase → ℝ) (hh : ∀ k, ContDiff ℝ 3 (h k))
    (hT : 1 ≤ T) (ht0 : 0 ≤ t) (htT : t ≤ T) (A : ℝ)
    (hA : ∀ i : ℕ, i ≤ 3 → ∀ w : Phase,
      ∑ k ∈ univ.filter (fun k => t < R k), ‖iteratedFDeriv ℝ i (h k) (w - c k)‖ ≤ A)
    (z1 z2 : Pos) (i : ℕ) (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (fun v : Pos => gateSum T c R h (t, (z1, v))) z2‖ ≤ A := by
  rw [gate_slice_eq]
  have hw : ∀ k, sliceM T t z2 + sliceOff T z1 (c k) = freeCoordinate T t (z1, z2) - c k := by
    intro k
    rw [freeCoord_sub_eq_affine]
    rfl
  have key := sum_affine_iter_le (univ.filter (fun k => t < R k)) h hh (sliceM T t)
    (fun k => sliceOff T z1 (c k)) i hi z2
  refine key.trans ?_
  have hX := hA i hi (freeCoordinate T t (z1, z2))
  simp only [hw] at key ⊢
  calc ‖sliceM T t‖ ^ i * ∑ k ∈ univ.filter (fun k => t < R k),
          ‖iteratedFDeriv ℝ i (h k) (freeCoordinate T t (z1, z2) - c k)‖
      ≤ 1 * ∑ k ∈ univ.filter (fun k => t < R k),
          ‖iteratedFDeriv ℝ i (h k) (freeCoordinate T t (z1, z2) - c k)‖ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (sliceM_norm_le T t hT ht0 htT))
          (Finset.sum_nonneg (fun k _ => norm_nonneg _))
    _ ≤ A := by rw [one_mul]; exact hX

/-- The velocity Hessian of the gated sum is bounded by the active-label bound. -/
theorem gate_velHess_le {m : ℕ} (T t : ℝ) (c : Fin m → Phase) (R : Fin m → ℝ)
    (h : Fin m → Phase → ℝ) (hh : ∀ k, ContDiff ℝ 3 (h k))
    (hT : 1 ≤ T) (ht0 : 0 ≤ t) (htT : t ≤ T) (A : ℝ)
    (hA : ∀ i : ℕ, i ≤ 3 → ∀ w : Phase,
      ∑ k ∈ univ.filter (fun k => t < R k), ‖iteratedFDeriv ℝ i (h k) (w - c k)‖ ≤ A)
    (z : Phase) :
    ‖velHess (gateSum T c R h) t z‖ ≤ A := by
  obtain ⟨z1, z2⟩ := z
  rw [norm_velHess_eq]
  exact gate_slice_iter_le T t c R h hh hT ht0 htT A hA z1 z2 2 (by norm_num)

/-- The velocity derivative of the velocity Hessian of the gated sum is bounded. -/
theorem gate_fderiv_velHess_le {m : ℕ} (T t : ℝ) (c : Fin m → Phase) (R : Fin m → ℝ)
    (h : Fin m → Phase → ℝ) (hh : ∀ k, ContDiff ℝ 3 (h k))
    (hT : 1 ≤ T) (ht0 : 0 ≤ t) (htT : t ≤ T) (A : ℝ)
    (hA : ∀ i : ℕ, i ≤ 3 → ∀ w : Phase,
      ∑ k ∈ univ.filter (fun k => t < R k), ‖iteratedFDeriv ℝ i (h k) (w - c k)‖ ≤ A)
    (z : Phase) :
    ‖fderiv ℝ (fun v => velHess (gateSum T c R h) t (z.1, v)) z.2‖ ≤ A := by
  obtain ⟨z1, z2⟩ := z
  have hG := gate_slice_contDiff T t c R h hh z1
  refine (norm_fderiv_velHess_le (gateSum T c R h) t (z1, z2) hG).trans ?_
  exact gate_slice_iter_le T t c R h hh hT ht0 htT A hA z1 z2 3 (by norm_num)

/-- The linear change of slice coordinates `q ↦ (q.1 + (-(T⁻¹ t)) • q.2, q.2)` on `Phase`. -/
noncomputable def Lmix (T t : ℝ) : Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.fst ℝ Pos Pos + ((-(T⁻¹ * t)) • ContinuousLinearMap.id ℝ Pos).comp
    (ContinuousLinearMap.snd ℝ Pos Pos)).prod (ContinuousLinearMap.snd ℝ Pos Pos)

theorem Lmix_apply (T t : ℝ) (q : Phase) : Lmix T t q = (q.1 + (-(T⁻¹ * t)) • q.2, q.2) := rfl

theorem Lmix_norm_le (T t : ℝ) (hT : 1 ≤ T) (ht0 : 0 ≤ t) (htT : t ≤ T) : ‖Lmix T t‖ ≤ 2 := by
  have hTpos : 0 < T := by linarith
  have hk0 : 0 ≤ T⁻¹ * t := mul_nonneg (inv_nonneg.2 hTpos.le) ht0
  have hk1 : T⁻¹ * t ≤ 1 := by
    rw [inv_mul_le_iff₀ hTpos]
    linarith
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro q
  have h1 : ‖q.1‖ ≤ ‖q‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h2 : ‖q.2‖ ≤ ‖q‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hfst : ‖q.1 + (-(T⁻¹ * t)) • q.2‖ ≤ 2 * ‖q‖ := by
    calc ‖q.1 + (-(T⁻¹ * t)) • q.2‖ ≤ ‖q.1‖ + ‖(-(T⁻¹ * t)) • q.2‖ := norm_add_le _ _
      _ = ‖q.1‖ + (T⁻¹ * t) * ‖q.2‖ := by rw [norm_smul, norm_neg, Real.norm_of_nonneg hk0]
      _ ≤ ‖q.1‖ + 1 * ‖q.2‖ := by
          gcongr
      _ ≤ 2 * ‖q‖ := by linarith [norm_nonneg q]
  have hsnd : ‖q.2‖ ≤ 2 * ‖q‖ := by linarith [norm_nonneg q]
  rw [Lmix_apply, Prod.norm_def]
  exact max_le (by simpa using hfst) (by simpa using hsnd)

/-- The gated sum in the shifted slice coordinates. -/
noncomputable def Htilde {m : ℕ} (T t : ℝ) (c : Fin m → Phase) (R : Fin m → ℝ)
    (h : Fin m → Phase → ℝ) (q : Phase) : ℝ :=
  ∑ k ∈ univ.filter (fun k => t < R k), h k (Lmix T t q + -(c k))

theorem Htilde_contDiff {m : ℕ} (T t : ℝ) (c : Fin m → Phase) (R : Fin m → ℝ)
    (h : Fin m → Phase → ℝ) (hh : ∀ k, ContDiff ℝ 3 (h k)) :
    ContDiff ℝ 3 (Htilde T t c R h) := by
  unfold Htilde
  exact ContDiff.sum (fun k _ => (hh k).comp ((Lmix T t).contDiff.add contDiff_const))

theorem freeCoord_eq_Lmix (T t : ℝ) (x v : Pos) (c : Phase) :
    freeCoordinate T t (x, v) - c = Lmix T t (T⁻¹ • x, v) + -c := by
  refine Prod.ext ?_ ?_
  · simp only [freeCoordinate, Prod.fst_sub, Prod.fst_add, Prod.fst_neg, Lmix_apply]
    module
  · simp only [freeCoordinate, Prod.snd_sub, Prod.snd_add, Prod.snd_neg, Lmix_apply]
    module

theorem Lmix_free (T t : ℝ) (z1 z2 : Pos) :
    Lmix T t (T⁻¹ • z1, z2) = freeCoordinate T t (z1, z2) := by
  refine Prod.ext ?_ ?_
  · simp only [Lmix_apply, freeCoordinate]
    module
  · rfl

theorem gate_eq_Htilde {m : ℕ} (T t : ℝ) (c : Fin m → Phase) (R : Fin m → ℝ)
    (h : Fin m → Phase → ℝ) (x v : Pos) :
    gateSum T c R h (t, (x, v)) = Htilde T t c R h (T⁻¹ • x, v) := by
  unfold gateSum Htilde
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  split_ifs with hk
  · rw [freeCoord_eq_Lmix]
  · rfl

/-- Partial gradient in the velocity slot: differentiability in the parameter with its derivative. -/
noncomputable def partialGradCLM : (Phase →L[ℝ] ℝ) →L[ℝ] Pos :=
  dualEcl.comp (ContinuousLinearMap.flip (ContinuousLinearMap.compL ℝ Pos Phase ℝ)
    (ContinuousLinearMap.inr ℝ Pos Pos))

theorem partialGradCLM_norm_le : ‖partialGradCLM‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro X
  have hX : partialGradCLM X = dualEcl (X.comp (ContinuousLinearMap.inr ℝ Pos Pos)) := rfl
  rw [hX, norm_dualEcl, one_mul]
  calc ‖X.comp (ContinuousLinearMap.inr ℝ Pos Pos)‖
      ≤ ‖X‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖X‖ * 1 := mul_le_mul_of_nonneg_left inr_norm_le (norm_nonneg _)
    _ = ‖X‖ := mul_one _

theorem partial_grad_hasFDerivAt (H : Phase → ℝ) (hH : ContDiff ℝ 2 H) (y0 z2 : Pos) :
    HasFDerivAt (fun y : Pos => gradient (fun v : Pos => H (y, v)) z2)
      (partialGradCLM.comp ((fderiv ℝ (fderiv ℝ H) (y0, z2)).comp
        (ContinuousLinearMap.inl ℝ Pos Pos))) y0 := by
  have hdH : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (m := 1) (by norm_num)
  have hPfun : (fun y : Pos => gradient (fun v : Pos => H (y, v)) z2) =
      fun y => partialGradCLM (fderiv ℝ H (y, z2)) := by
    funext y
    have hψ : HasFDerivAt (fun v : Pos => ((y, v) : Phase)) (ContinuousLinearMap.inr ℝ Pos Pos) z2 := by
      have : (fun v : Pos => ((y, v) : Phase)) =
          fun v => ContinuousLinearMap.inr ℝ Pos Pos v + (y, 0) := by
        funext v; simp
      rw [this]
      exact (ContinuousLinearMap.inr ℝ Pos Pos).hasFDerivAt.add_const (y, 0)
    have hHd : DifferentiableAt ℝ H (y, z2) := (hH.differentiable (by norm_num)) _
    have hP : fderiv ℝ (fun v : Pos => H (y, v)) z2 =
        (fderiv ℝ H (y, z2)).comp (ContinuousLinearMap.inr ℝ Pos Pos) :=
      (hHd.hasFDerivAt.comp z2 hψ).fderiv
    show dualEcl (fderiv ℝ (fun v : Pos => H (y, v)) z2) = _
    rw [hP]
    rfl
  have hφ : HasFDerivAt (fun y : Pos => ((y, z2) : Phase)) (ContinuousLinearMap.inl ℝ Pos Pos) y0 := by
    have : (fun y : Pos => ((y, z2) : Phase)) =
        fun y => ContinuousLinearMap.inl ℝ Pos Pos y + (0, z2) := by
      funext y; simp
    rw [this]
    exact (ContinuousLinearMap.inl ℝ Pos Pos).hasFDerivAt.add_const (0, z2)
  have hQ : HasFDerivAt (fun y : Pos => fderiv ℝ H (y, z2))
      ((fderiv ℝ (fderiv ℝ H) (y0, z2)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) y0 :=
    ((hdH.differentiable (by norm_num) (y0, z2)).hasFDerivAt).comp y0 hφ
  rw [hPfun]
  exact partialGradCLM.hasFDerivAt.comp y0 hQ

theorem Htilde_iter2_le {m : ℕ} (T t : ℝ) (c : Fin m → Phase) (R : Fin m → ℝ)
    (h : Fin m → Phase → ℝ) (hh : ∀ k, ContDiff ℝ 3 (h k))
    (hT : 1 ≤ T) (ht0 : 0 ≤ t) (htT : t ≤ T) (A : ℝ)
    (hA : ∀ i : ℕ, i ≤ 3 → ∀ w : Phase,
      ∑ k ∈ univ.filter (fun k => t < R k), ‖iteratedFDeriv ℝ i (h k) (w - c k)‖ ≤ A)
    (z1 z2 : Pos) :
    ‖iteratedFDeriv ℝ 2 (Htilde T t c R h) (T⁻¹ • z1, z2)‖ ≤ 4 * A := by
  have key := sum_affine_iter_le (univ.filter (fun k => t < R k)) h hh (Lmix T t)
    (fun k => -(c k)) 2 (by norm_num) (T⁻¹ • z1, z2)
  have hX := hA 2 (by norm_num) (freeCoordinate T t (z1, z2))
  have hfree : ∀ k, Lmix T t (T⁻¹ • z1, z2) + -(c k) = freeCoordinate T t (z1, z2) - c k := by
    intro k
    rw [Lmix_free, sub_eq_add_neg]
  have hunfold : Htilde T t c R h = fun w => ∑ k ∈ univ.filter (fun k => t < R k),
      h k (Lmix T t w + (fun k => -(c k)) k) := rfl
  rw [hunfold]
  simp only [hfree] at key
  have hL : ‖Lmix T t‖ ^ 2 ≤ 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (Lmix_norm_le T t hT ht0 htT) 2
    norm_num at this ⊢
    linarith
  have hnn : 0 ≤ ∑ k ∈ univ.filter (fun k => t < R k),
      ‖iteratedFDeriv ℝ 2 (h k) (freeCoordinate T t (z1, z2) - c k)‖ :=
    Finset.sum_nonneg (fun k _ => norm_nonneg _)
  calc _ ≤ ‖Lmix T t‖ ^ 2 * ∑ k ∈ univ.filter (fun k => t < R k),
        ‖iteratedFDeriv ℝ 2 (h k) (freeCoordinate T t (z1, z2) - c k)‖ := key
    _ ≤ 4 * ∑ k ∈ univ.filter (fun k => t < R k),
        ‖iteratedFDeriv ℝ 2 (h k) (freeCoordinate T t (z1, z2) - c k)‖ :=
        mul_le_mul_of_nonneg_right hL hnn
    _ ≤ 4 * A := by linarith

/-- The `x`-derivative of the velocity gradient of the gated sum carries the factor `T⁻¹`. -/
theorem gate_fderiv_velGrad_le {m : ℕ} (T t : ℝ) (c : Fin m → Phase) (R : Fin m → ℝ)
    (h : Fin m → Phase → ℝ) (hh : ∀ k, ContDiff ℝ 3 (h k))
    (hT : 1 ≤ T) (ht0 : 0 ≤ t) (htT : t ≤ T) (A : ℝ)
    (hA : ∀ i : ℕ, i ≤ 3 → ∀ w : Phase,
      ∑ k ∈ univ.filter (fun k => t < R k), ‖iteratedFDeriv ℝ i (h k) (w - c k)‖ ≤ A)
    (z : Phase) :
    ‖fderiv ℝ (fun x => velGrad (gateSum T c R h) t (x, z.2)) z.1‖ ≤ 4 * A * T⁻¹ := by
  obtain ⟨z1, z2⟩ := z
  have hTpos : 0 < T := by linarith
  have hA0 : 0 ≤ A := le_trans (Finset.sum_nonneg (fun k _ => norm_nonneg _)) (hA 0 (by norm_num) 0)
  have hG : (fun x : Pos => velGrad (gateSum T c R h) t (x, z2)) =
      fun x => (fun y : Pos => gradient (fun v : Pos => Htilde T t c R h (y, v)) z2) (T⁻¹ • x) := by
    funext x
    show gradient (fun v : Pos => gateSum T c R h (t, (x, v))) z2 = _
    congr 1
    funext v
    exact gate_eq_Htilde T t c R h x v
  rw [hG]
  have hHC : ContDiff ℝ 2 (Htilde T t c R h) := (Htilde_contDiff T t c R h hh).of_le (by norm_num)
  have hΓ := partial_grad_hasFDerivAt (Htilde T t c R h) hHC (T⁻¹ • z1) z2
  have hℓ : HasFDerivAt (fun x : Pos => T⁻¹ • x) (T⁻¹ • ContinuousLinearMap.id ℝ Pos) z1 :=
    (T⁻¹ • ContinuousLinearMap.id ℝ Pos).hasFDerivAt
  have hfd : fderiv ℝ (fun x : Pos => (fun y : Pos =>
      gradient (fun v : Pos => Htilde T t c R h (y, v)) z2) (T⁻¹ • x)) z1 = _ :=
    (hΓ.comp z1 hℓ).fderiv
  rw [hfd]
  have hℓn : ‖T⁻¹ • ContinuousLinearMap.id ℝ Pos‖ ≤ T⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hTpos.le)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hTpos.le) ContinuousLinearMap.norm_id_le
  have hdH2 : ‖fderiv ℝ (fderiv ℝ (Htilde T t c R h)) (T⁻¹ • z1, z2)‖ =
      ‖iteratedFDeriv ℝ 2 (Htilde T t c R h) (T⁻¹ • z1, z2)‖ := by
    have e := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := Htilde T t c R h) (n := 1)
      (x := (T⁻¹ • z1, z2))
    rw [norm_iteratedFDeriv_one] at e
    exact e
  have hX := Htilde_iter2_le T t c R h hh hT ht0 htT A hA z1 z2
  have hM : ‖(fderiv ℝ (fderiv ℝ (Htilde T t c R h)) (T⁻¹ • z1, z2)).comp
      (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤ 4 * A := by
    calc _ ≤ ‖fderiv ℝ (fderiv ℝ (Htilde T t c R h)) (T⁻¹ • z1, z2)‖ *
          ‖ContinuousLinearMap.inl ℝ Pos Pos‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖fderiv ℝ (fderiv ℝ (Htilde T t c R h)) (T⁻¹ • z1, z2)‖ * 1 :=
          mul_le_mul_of_nonneg_left inl_norm_le (by positivity)
      _ = ‖iteratedFDeriv ℝ 2 (Htilde T t c R h) (T⁻¹ • z1, z2)‖ := by rw [mul_one, hdH2]
      _ ≤ 4 * A := hX
  calc _ ≤ ‖partialGradCLM.comp ((fderiv ℝ (fderiv ℝ (Htilde T t c R h)) (T⁻¹ • z1, z2)).comp
          (ContinuousLinearMap.inl ℝ Pos Pos))‖ * ‖T⁻¹ • ContinuousLinearMap.id ℝ Pos‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 * (4 * A)) * T⁻¹ := by
        apply mul_le_mul _ hℓn (by positivity) (by linarith)
        calc _ ≤ ‖partialGradCLM‖ * ‖(fderiv ℝ (fderiv ℝ (Htilde T t c R h)) (T⁻¹ • z1, z2)).comp
              (ContinuousLinearMap.inl ℝ Pos Pos)‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * (4 * A) := mul_le_mul partialGradCLM_norm_le hM (by positivity) zero_le_one
    _ = 4 * A * T⁻¹ := by ring

theorem sliceN_norm_le_inv (T : ℝ) (hT : 1 ≤ T) : ‖sliceN T‖ ≤ T⁻¹ := by
  have hTpos : 0 < T := by linarith
  have hinv0 : 0 ≤ T⁻¹ := inv_nonneg.2 hTpos.le
  apply ContinuousLinearMap.opNorm_le_bound _ hinv0
  intro v
  have hTinv : ‖-(T⁻¹) • v‖ ≤ T⁻¹ * ‖v‖ := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hinv0]
  rw [sliceN_apply, Prod.norm_def]
  exact max_le (by simpa using hTinv) (by simp; positivity)

theorem gate_eq_filter {m : ℕ} (T t τ : ℝ) (c : Fin m → Phase) (R : Fin m → ℝ)
    (h : Fin m → Phase → ℝ) (w : Phase) (hgate : ∀ k, (τ < R k ↔ t < R k)) :
    gateSum T c R h (τ, w) = ∑ k ∈ univ.filter (fun k => t < R k), h k (freeCoordinate T τ w - c k) := by
  unfold gateSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  by_cases hk : t < R k
  · rw [if_pos ((hgate k).2 hk), if_pos hk]
  · rw [if_neg (fun h' => hk ((hgate k).1 h')), if_neg hk]

theorem slice_contDiff_H {m : ℕ} (T τ : ℝ) (c : Fin m → Phase) (h : Fin m → Phase → ℝ)
    (hh : ∀ k, ContDiff ℝ 3 (h k)) (k : Fin m) (x : Pos) :
    ContDiff ℝ 3 (fun v : Pos => h k (freeCoordinate T τ (x, v) - c k)) := by
  have e : (fun v : Pos => h k (freeCoordinate T τ (x, v) - c k)) =
      fun v => h k (sliceM T τ v + sliceOff T x (c k)) := by
    funext v
    rw [freeCoord_sub_eq_affine]
    rfl
  rw [e]
  exact (hh k).comp ((sliceM T τ).contDiff.add contDiff_const)

/-- The velocity Hessian of the gated sum at a time with the same active labels. -/
theorem velHess_gate_eq {m : ℕ} (T t τ : ℝ) (c : Fin m → Phase) (R : Fin m → ℝ)
    (h : Fin m → Phase → ℝ) (hh : ∀ k, ContDiff ℝ 3 (h k)) (hgate : ∀ k, (τ < R k ↔ t < R k))
    (x z2 : Pos) :
    velHess (gateSum T c R h) τ (x, z2) =
      ∑ k ∈ univ.filter (fun k => t < R k),
        velHess (fun q : ℝ × Phase => h k (freeCoordinate T q.1 q.2 - c k)) τ (x, z2) := by
  have hcongr : velHess (gateSum T c R h) τ (x, z2) =
      velHess (fun q : ℝ × Phase => ∑ k ∈ univ.filter (fun k => t < R k),
        h k (freeCoordinate T q.1 q.2 - c k)) τ (x, z2) := by
    apply velHess_congr_slice
    intro w
    exact gate_eq_filter T t τ c R h w hgate
  have hs := velHess_finset_sum (univ.filter (fun k => t < R k))
    (fun k q => h k (freeCoordinate T q.1 q.2 - c k)) τ x z2
    (fun k => slice_contDiff_H T τ c h hh k x)
  rw [hcongr]
  exact hs

/-- Along the flow line the velocity Hessian of one label is an explicit curve. -/
theorem flow_term_hasDeriv (f : Phase → ℝ) (hf : ContDiff ℝ 3 f) (T t : ℝ) (z1 z2 : Pos)
    (cc : Phase) (a : Pos) :
    HasDerivAt (fun s : ℝ => velHess (fun q : ℝ × Phase => f (freeCoordinate T q.1 q.2 - cc))
        (t + s) (z1 + s • z2, z2) a)
      (dualEcl ((fderiv ℝ (fderiv ℝ f) (freeCoordinate T t (z1, z2) - cc) (sliceN T a)).comp
          (sliceM T t) +
        (fderiv ℝ (fderiv ℝ f) (freeCoordinate T t (z1, z2) - cc) (sliceM T t a)).comp (sliceN T)))
      0 := by
  have hfun : (fun s : ℝ => velHess (fun q : ℝ × Phase => f (freeCoordinate T q.1 q.2 - cc))
        (t + s) (z1 + s • z2, z2) a) =
      fun s => dualEcl ((fderiv ℝ (fderiv ℝ f) (freeCoordinate T t (z1, z2) - cc)
        (sliceM T (t + s) a)).comp (sliceM T (t + s))) := by
    funext s
    exact velHess_flow_closed f hf T t s z1 z1 z2 a cc
  rw [hfun]
  have hc := curve_term_hasDeriv f hf T t (freeCoordinate T t (z1, z2) - cc) a
  exact dualEcl.hasFDerivAt.comp_hasDerivAt 0 hc

theorem norm_fderiv_fderiv_eq (b : Phase → ℝ) (P : Phase) :
    ‖fderiv ℝ (fderiv ℝ b) P‖ = ‖iteratedFDeriv ℝ 2 b P‖ := by
  have e := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := b) (n := 1) (x := P)
  rw [norm_iteratedFDeriv_one] at e
  exact e

/-- The flow derivative in direction `(1, (z.2, 0))` of the velocity Hessian of the gated sum. -/
theorem gate_flow_fderiv_le {m : ℕ} (T t : ℝ) (c : Fin m → Phase) (R : Fin m → ℝ)
    (h : Fin m → Phase → ℝ) (hh : ∀ k, ContDiff ℝ 3 (h k))
    (hT : 1 ≤ T) (ht0 : 0 ≤ t) (htT : t ≤ T) (hR : ∀ k, t ≠ R k) (A : ℝ)
    (hA : ∀ i : ℕ, i ≤ 3 → ∀ w : Phase,
      ∑ k ∈ univ.filter (fun k => t < R k), ‖iteratedFDeriv ℝ i (h k) (w - c k)‖ ≤ A)
    (z : Phase) :
    ‖fderiv ℝ (fun y : ℝ × Phase => velHess (gateSum T c R h) y.1 y.2) (t, z) (1, (z.2, 0))‖ ≤
      2 * A * T⁻¹ := by
  obtain ⟨z1, z2⟩ := z
  show ‖fderiv ℝ (fun y : ℝ × Phase => velHess (gateSum T c R h) y.1 y.2) (t, (z1, z2))
    (1, (z2, 0))‖ ≤ 2 * A * T⁻¹
  have hTpos : 0 < T := by linarith
  have hA0 : 0 ≤ A := le_trans (Finset.sum_nonneg (fun k _ => norm_nonneg _)) (hA 0 (by norm_num) 0)
  have hbound : 0 ≤ 2 * A * T⁻¹ := by positivity
  by_cases hD : DifferentiableAt ℝ (fun y : ℝ × Phase => velHess (gateSum T c R h) y.1 y.2)
      (t, (z1, z2))
  swap
  · rw [fderiv_zero_of_not_differentiableAt hD]
    simpa using hbound
  -- the flow line
  set p : ℝ × Phase := (t, (z1, z2)) with hp
  set d : ℝ × Phase := (1, (z2, 0)) with hd
  have hγ : HasDerivAt (fun s : ℝ => p + s • d) d 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add p
  have hpsd : ∀ s : ℝ, p + s • d = (t + s, (z1 + s • z2, z2)) := by
    intro s
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [p, d]
  have hcomp := hD.hasFDerivAt.comp_hasDerivAt_of_eq (f := fun s : ℝ => p + s • d) (x := 0)
    hγ (by simp)
  have hfun : ((fun y : ℝ × Phase => velHess (gateSum T c R h) y.1 y.2) ∘ fun s : ℝ => p + s • d) =
      fun s : ℝ => velHess (gateSum T c R h) (t + s) (z1 + s • z2, z2) := by
    funext s
    simp only [Function.comp]
    rw [hpsd s]
  rw [hfun] at hcomp
  -- eventually the gating is constant along the flow line
  have hk : ∀ k, ∀ᶠ s in 𝓝 (0:ℝ), (t + s < R k ↔ t < R k) := by
    intro k
    rcases lt_or_gt_of_ne (hR k) with hlt | hgt
    · have hE : ∀ᶠ s in 𝓝 (0:ℝ), t + s < R k :=
        ((continuous_const.add continuous_id).continuousAt (x := 0)).eventually_lt
          continuousAt_const (by simpa using hlt)
      filter_upwards [hE] with s hs
      exact ⟨fun _ => hlt, fun _ => hs⟩
    · have hE : ∀ᶠ s in 𝓝 (0:ℝ), R k < t + s :=
        continuousAt_const.eventually_lt ((continuous_const.add continuous_id).continuousAt (x := 0))
          (by simpa using hgt)
      filter_upwards [hE] with s hs
      exact ⟨fun h' => absurd h' (not_lt.2 hs.le), fun h' => absurd h' (not_lt.2 hgt.le)⟩
  have hfin : ∀ᶠ s in 𝓝 (0:ℝ), ∀ k, (t + s < R k ↔ t < R k) := Filter.eventually_all.2 hk
  have hev : ∀ᶠ s in 𝓝 (0:ℝ), ∀ a : Pos,
      velHess (gateSum T c R h) (t + s) (z1 + s • z2, z2) a =
        ∑ k ∈ univ.filter (fun k => t < R k),
          velHess (fun q : ℝ × Phase => h k (freeCoordinate T q.1 q.2 - c k))
            (t + s) (z1 + s • z2, z2) a := by
    filter_upwards [hfin] with s hs
    intro a
    rw [velHess_gate_eq T t (t + s) c R h hh hs (z1 + s • z2) z2]
    simp
  -- derivatives of each label
  have hEq : ∀ a : Pos, fderiv ℝ (fun y : ℝ × Phase => velHess (gateSum T c R h) y.1 y.2)
      (t, (z1, z2)) (1, (z2, 0)) a =
        ∑ k ∈ univ.filter (fun k => t < R k),
          dualEcl ((fderiv ℝ (fderiv ℝ (h k)) (freeCoordinate T t (z1, z2) - c k) (sliceN T a)).comp
              (sliceM T t) +
            (fderiv ℝ (fderiv ℝ (h k)) (freeCoordinate T t (z1, z2) - c k) (sliceM T t a)).comp
              (sliceN T)) := by
    intro a
    have h1 : HasDerivAt (fun s : ℝ => velHess (gateSum T c R h) (t + s) (z1 + s • z2, z2) a)
        (fderiv ℝ (fun y : ℝ × Phase => velHess (gateSum T c R h) y.1 y.2) (t, (z1, z2))
          (1, (z2, 0)) a) 0 := by
      have := hcomp.clm_apply (hasDerivAt_const (0:ℝ) a)
      simpa using this
    have h2 : HasDerivAt (fun s : ℝ => ∑ k ∈ univ.filter (fun k => t < R k),
          velHess (fun q : ℝ × Phase => h k (freeCoordinate T q.1 q.2 - c k)) (t + s) (z1 + s • z2, z2) a)
        (∑ k ∈ univ.filter (fun k => t < R k),
          dualEcl ((fderiv ℝ (fderiv ℝ (h k)) (freeCoordinate T t (z1, z2) - c k) (sliceN T a)).comp
              (sliceM T t) +
            (fderiv ℝ (fderiv ℝ (h k)) (freeCoordinate T t (z1, z2) - c k) (sliceM T t a)).comp
              (sliceN T))) 0 := by
      have hs := HasDerivAt.sum (u := univ.filter (fun k => t < R k))
        (fun k _ => flow_term_hasDeriv (h k) (hh k) T t z1 z2 (c k) a)
      convert hs using 1
      funext s
      simp [Finset.sum_apply]
    have hcongr : HasDerivAt (fun s : ℝ => velHess (gateSum T c R h) (t + s) (z1 + s • z2, z2) a)
        (∑ k ∈ univ.filter (fun k => t < R k),
          dualEcl ((fderiv ℝ (fderiv ℝ (h k)) (freeCoordinate T t (z1, z2) - c k) (sliceN T a)).comp
              (sliceM T t) +
            (fderiv ℝ (fderiv ℝ (h k)) (freeCoordinate T t (z1, z2) - c k) (sliceM T t a)).comp
              (sliceN T))) 0 := by
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hev] with s hs
      exact hs a
    exact h1.unique hcongr
  -- norm bound
  have hN := sliceN_norm_le_inv T hT
  have hM := sliceM_norm_le T t hT ht0 htT
  have hsumA : ∑ k ∈ univ.filter (fun k => t < R k),
      ‖iteratedFDeriv ℝ 2 (h k) (freeCoordinate T t (z1, z2) - c k)‖ ≤ A :=
    hA 2 (by norm_num) (freeCoordinate T t (z1, z2))
  apply ContinuousLinearMap.opNorm_le_bound _ hbound
  intro a
  have hterm : ∀ k ∈ univ.filter (fun k => t < R k),
      ‖dualEcl ((fderiv ℝ (fderiv ℝ (h k)) (freeCoordinate T t (z1, z2) - c k) (sliceN T a)).comp
          (sliceM T t) +
        (fderiv ℝ (fderiv ℝ (h k)) (freeCoordinate T t (z1, z2) - c k) (sliceM T t a)).comp
          (sliceN T))‖ ≤
        2 * T⁻¹ * ‖a‖ * ‖iteratedFDeriv ℝ 2 (h k) (freeCoordinate T t (z1, z2) - c k)‖ := by
    intro k _
    rw [norm_dualEcl, ← norm_fderiv_fderiv_eq (h k) (freeCoordinate T t (z1, z2) - c k)]
    have hc := curve_deriv_norm_le (fderiv ℝ (fderiv ℝ (h k)) (freeCoordinate T t (z1, z2) - c k))
      T t a
    calc _ ≤ 2 * ‖fderiv ℝ (fderiv ℝ (h k)) (freeCoordinate T t (z1, z2) - c k)‖ *
          ‖sliceN T‖ * ‖sliceM T t‖ * ‖a‖ := hc
      _ ≤ 2 * ‖fderiv ℝ (fderiv ℝ (h k)) (freeCoordinate T t (z1, z2) - c k)‖ * T⁻¹ * 1 * ‖a‖ := by
          gcongr
      _ = 2 * T⁻¹ * ‖a‖ * ‖fderiv ℝ (fderiv ℝ (h k)) (freeCoordinate T t (z1, z2) - c k)‖ := by ring
  calc ‖fderiv ℝ (fun y : ℝ × Phase => velHess (gateSum T c R h) y.1 y.2) (t, (z1, z2))
        (1, (z2, 0)) a‖
      = ‖∑ k ∈ univ.filter (fun k => t < R k),
          dualEcl ((fderiv ℝ (fderiv ℝ (h k)) (freeCoordinate T t (z1, z2) - c k) (sliceN T a)).comp
              (sliceM T t) +
            (fderiv ℝ (fderiv ℝ (h k)) (freeCoordinate T t (z1, z2) - c k) (sliceM T t a)).comp
              (sliceN T))‖ := by rw [hEq a]
    _ ≤ ∑ k ∈ univ.filter (fun k => t < R k), ‖dualEcl ((fderiv ℝ (fderiv ℝ (h k))
          (freeCoordinate T t (z1, z2) - c k) (sliceN T a)).comp (sliceM T t) +
            (fderiv ℝ (fderiv ℝ (h k)) (freeCoordinate T t (z1, z2) - c k) (sliceM T t a)).comp
              (sliceN T))‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ univ.filter (fun k => t < R k),
          2 * T⁻¹ * ‖a‖ * ‖iteratedFDeriv ℝ 2 (h k) (freeCoordinate T t (z1, z2) - c k)‖ :=
        Finset.sum_le_sum hterm
    _ = (2 * T⁻¹ * ‖a‖) * ∑ k ∈ univ.filter (fun k => t < R k),
          ‖iteratedFDeriv ℝ 2 (h k) (freeCoordinate T t (z1, z2) - c k)‖ := by
        rw [Finset.mul_sum]
    _ ≤ (2 * T⁻¹ * ‖a‖) * A := mul_le_mul_of_nonneg_left hsumA (by positivity)
    _ = (2 * A * T⁻¹) * ‖a‖ := by ring

theorem positiveBump_contDiff : ContDiff ℝ 3 positiveBump := by
  have e : positiveBump = fun u => Real.exp (-Real.sqrt (1 + sqQ u)) := funext positiveBump_eq
  rw [e]
  have hs : ContDiff ℝ 3 (fun u : Phase => Real.sqrt (1 + sqQ u)) :=
    (contDiff_const.add sqQ_contDiff).sqrt (fun u => ne_of_gt (by linarith [sqQ_nonneg u]))
  exact Real.contDiff_exp.comp hs.neg

/-- The five quantities of one half of `removable_slice_score`, for a gated family with a common
active-label bound `A`. -/
theorem slice_half {m : ℕ} (T t : ℝ) (c : Fin m → Phase) (R : Fin m → ℝ)
    (h : Fin m → Phase → ℝ) (hh : ∀ k, ContDiff ℝ 3 (h k))
    (hT : 1 ≤ T) (ht0 : 0 ≤ t) (htT : t ≤ T) (hR : ∀ k, t ≠ R k) (A : ℝ)
    (hA : ∀ i : ℕ, i ≤ 3 → ∀ w : Phase,
      ∑ k ∈ univ.filter (fun k => t < R k), ‖iteratedFDeriv ℝ i (h k) (w - c k)‖ ≤ A)
    (z : Phase) :
    ‖velHess (gateSum T c R h) t z‖ +
      ‖fderiv ℝ (fun v => velHess (gateSum T c R h) t (z.1, v)) z.2‖ +
      (1 + T) * (‖fderiv ℝ (fun x => velGrad (gateSum T c R h) t (x, z.2)) z.1‖ +
        ‖fderiv ℝ (fun y : ℝ × Phase => velHess (gateSum T c R h) y.1 y.2) (t, z) (1, (z.2, 0))‖)
      ≤ 14 * A := by
  have hTpos : 0 < T := by linarith
  have hA0 : 0 ≤ A := le_trans (Finset.sum_nonneg (fun k _ => norm_nonneg _)) (hA 0 (by norm_num) 0)
  have h1 := gate_velHess_le T t c R h hh hT ht0 htT A hA z
  have h2 := gate_fderiv_velHess_le T t c R h hh hT ht0 htT A hA z
  have h3 := gate_fderiv_velGrad_le T t c R h hh hT ht0 htT A hA z
  have h4 := gate_flow_fderiv_le T t c R h hh hT ht0 htT hR A hA z
  have hs : ‖fderiv ℝ (fun x => velGrad (gateSum T c R h) t (x, z.2)) z.1‖ +
      ‖fderiv ℝ (fun y : ℝ × Phase => velHess (gateSum T c R h) y.1 y.2) (t, z) (1, (z.2, 0))‖ ≤
      6 * A * T⁻¹ := by linarith
  have hTinv : (1 + T) * T⁻¹ ≤ 2 := by
    have e : (1 + T) * T⁻¹ = T⁻¹ + 1 := by
      rw [add_mul, one_mul, mul_inv_cancel₀ hTpos.ne', add_comm]
    rw [e]
    linarith [inv_le_one_of_one_le₀ hT]
  have hQ : (1 + T) * (‖fderiv ℝ (fun x => velGrad (gateSum T c R h) t (x, z.2)) z.1‖ +
      ‖fderiv ℝ (fun y : ℝ × Phase => velHess (gateSum T c R h) y.1 y.2) (t, z) (1, (z.2, 0))‖) ≤
      12 * A := by
    calc _ ≤ (1 + T) * (6 * A * T⁻¹) := mul_le_mul_of_nonneg_left hs (by linarith)
      _ = 6 * A * ((1 + T) * T⁻¹) := by ring
      _ ≤ 6 * A * 2 := mul_le_mul_of_nonneg_left hTinv (by linarith)
      _ = 12 * A := by ring
  linarith

/-- (R2) Bounds of `bump_i` and its free-coordinate derivatives by the majorant, uniformly:
the five quantities of `StressScore` for `removableTest` and `removableMajorant` at a time `t ∈ [0,T]` which is not a removal time
are `≤ C C_bump` resp. `≤ C` (`bump` supported in the ball of radius `20`, `positiveBump ≥ e^{-√401}` there, the chain rule for
`z = ((x - t v)/T, v)` costs factors `t/T ≤ 1` and `1/T ≤ 1`; `(∂_t + v·∇_x)` annihilates functions of `z`; `T ≥ k ≥ 1`; `bump_packing`).
REPAIR (STATEMENT_ISSUE): the hypothesis `0 ≤ Cb` is added. Without it the test half is false when `b.m = 0`
(`Valid` is then vacuous, `removableTest = 0`, and the right side `C (1 + Cb) < 0` for `Cb < -1`). -/
theorem removable_slice_score :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : StressParams) (Cb : ℝ) (b : RemovableBumps), 1 ≤ p.T → 0 ≤ Cb → b.Valid p Cb →
      ∀ t ∈ Icc 0 p.T, (∀ α, t ≠ b.removal α) → ∀ z : Phase,
        (‖velHess (removableTest p b) t z‖ + ‖fderiv ℝ (fun v => velHess (removableTest p b) t (z.1, v)) z.2‖ +
          (1 + p.T) * (‖fderiv ℝ (fun x => velGrad (removableTest p b) t (x, z.2)) z.1‖ +
            ‖fderiv ℝ (fun y : ℝ × Phase => velHess (removableTest p b) y.1 y.2) (t, z) (1, (z.2, 0))‖) ≤ C * (1 + Cb)) ∧
        (‖velHess (removableMajorant p b) t z‖ + ‖fderiv ℝ (fun v => velHess (removableMajorant p b) t (z.1, v)) z.2‖ +
          (1 + p.T) * (‖fderiv ℝ (fun x => velGrad (removableMajorant p b) t (x, z.2)) z.1‖ +
            ‖fderiv ℝ (fun y : ℝ × Phase => velHess (removableMajorant p b) y.1 y.2) (t, z) (1, (z.2, 0))‖) ≤ C) := by
  obtain ⟨Cpk, hCpk, hpack⟩ := bump_packing
  have hsC := sqrtConst_nonneg
  have hK0 : 0 ≤ 6 * (24 * (sqrtConst + 1)) ^ 3 := by
    apply mul_nonneg (by norm_num)
    exact pow_nonneg (mul_nonneg (by norm_num) (by linarith)) 3
  have hKC : 0 ≤ 6 * (24 * (sqrtConst + 1)) ^ 3 * Cpk := mul_nonneg hK0 hCpk.le
  have h85 : (0:ℝ) ≤ (4 * 21 + 1) ^ 6 := by norm_num
  refine ⟨14 * ((4 * 21 + 1) ^ 6 + 6 * (24 * (sqrtConst + 1)) ^ 3 * Cpk) + 1, by linarith, ?_⟩
  intro p Cb b hT hCb hVal t ht hR z
  have hRT : removableTest p b = gateSum p.T b.center b.removal b.bump := rfl
  have hRM : removableMajorant p b =
      gateSum p.T b.center b.removal (fun _ : Fin b.m => positiveBump) := rfl
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ p.T := ht.2
  have hsep := hVal.2.2.1
  have hh : ∀ k, ContDiff ℝ 3 (b.bump k) := fun k => (hVal.2.2.2 k).1
  have hfar : ∀ k, ∀ w : Phase, 20 < phaseEuclideanNorm w → b.bump k w = 0 :=
    fun k => (hVal.2.2.2 k).2.1
  have hbd : ∀ k, ∀ w : Phase, ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j (b.bump k) w‖ ≤ Cb :=
    fun k w j hj => (hVal.2.2.2 k).2.2 w j hj
  have hA_test : ∀ i : ℕ, i ≤ 3 → ∀ w : Phase,
      ∑ k ∈ univ.filter (fun k => t < b.removal k), ‖iteratedFDeriv ℝ i (b.bump k) (w - b.center k)‖ ≤
        (4 * 21 + 1) ^ 6 * Cb := by
    intro i hi w
    have h1 := sum_iter_active_le (univ.filter (fun k => t < b.removal k)) b.bump Cb hfar
      (fun k j hj w' => hbd k w' j hj) (fun k => w - b.center k) i hi
    have h2 := card_active_le b.center hsep (univ.filter (fun k => t < b.removal k)) w
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hCb)
  have hA_maj : ∀ i : ℕ, i ≤ 3 → ∀ w : Phase,
      ∑ k ∈ univ.filter (fun k => t < b.removal k), ‖iteratedFDeriv ℝ i positiveBump (w - b.center k)‖ ≤
        6 * (24 * (sqrtConst + 1)) ^ 3 * Cpk := by
    intro i hi w
    calc ∑ k ∈ univ.filter (fun k => t < b.removal k), ‖iteratedFDeriv ℝ i positiveBump (w - b.center k)‖
        ≤ ∑ k ∈ univ.filter (fun k => t < b.removal k),
            6 * (24 * (sqrtConst + 1)) ^ 3 * positiveBump (w - b.center k) :=
          Finset.sum_le_sum (fun k _ => positiveBump_iter_bound i hi _)
      _ = 6 * (24 * (sqrtConst + 1)) ^ 3 *
            ∑ k ∈ univ.filter (fun k => t < b.removal k), positiveBump (w - b.center k) := by
          rw [Finset.mul_sum]
      _ ≤ 6 * (24 * (sqrtConst + 1)) ^ 3 * Cpk :=
          mul_le_mul_of_nonneg_left
            (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun k _ _ => by unfold positiveBump; positivity))
              (hpack b.m b.center hsep w)) hK0
  refine ⟨?_, ?_⟩
  · rw [hRT]
    refine le_trans (slice_half p.T t b.center b.removal b.bump hh hT ht0 htT hR _ hA_test z) ?_
    have hC14 : 14 * (4 * 21 + 1) ^ 6 ≤
        14 * ((4 * 21 + 1) ^ 6 + 6 * (24 * (sqrtConst + 1)) ^ 3 * Cpk) + 1 := by linarith
    have hCpos : 0 ≤ 14 * ((4 * 21 + 1) ^ 6 + 6 * (24 * (sqrtConst + 1)) ^ 3 * Cpk) + 1 := by
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hC14 hCb]
  · rw [hRM]
    refine le_trans (slice_half p.T t b.center b.removal (fun _ : Fin b.m => positiveBump)
      (fun _ => positiveBump_contDiff) hT ht0 htT hR _ hA_maj z) ?_
    linarith

end RepulsiveChaos

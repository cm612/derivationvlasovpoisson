module
public import RepulsiveChaos.Setting.Basic
public import CoulombCutoff.Infra.VP.BoundsParts.FieldTools

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter
open scoped Topology

/-- The partial derivative in the spatial variable of a function on `Pos × Pos`, as a map
`Phase →L ℝ → Pos →L ℝ` (precomposition with the first slot injection). -/
noncomputable def spatialPartialLin :
    (Pos × Pos →L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ Pos (Pos × Pos) ℝ).flip (ContinuousLinearMap.inl ℝ Pos Pos)

lemma spatialPartialLin_apply (L : Pos × Pos →L[ℝ] ℝ) :
    spatialPartialLin L = L.comp (ContinuousLinearMap.inl ℝ Pos Pos) := by
  ext e
  simp [spatialPartialLin]

lemma spatialPartialLin_norm_le : ‖spatialPartialLin‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun L => ?_)
  rw [spatialPartialLin_apply, one_mul]
  refine (ContinuousLinearMap.opNorm_comp_le L _).trans ?_
  have hinl : ‖ContinuousLinearMap.inl ℝ Pos Pos‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun e => ?_)
    simp [ContinuousLinearMap.inl_apply, Prod.norm_def]
  calc ‖L‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ ≤ ‖L‖ * 1 :=
        mul_le_mul_of_nonneg_left hinl (norm_nonneg _)
    _ = ‖L‖ := mul_one _


lemma inl_norm_le_one : ‖ContinuousLinearMap.inl ℝ Pos Pos‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun e => ?_)
  simp [ContinuousLinearMap.inl_apply, Prod.norm_def]

lemma norm_comp_inl_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Pos × Pos →L[ℝ] E) : ‖M.comp (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤ ‖M‖ :=
  (ContinuousLinearMap.opNorm_comp_le M _).trans
    (mul_le_of_le_one_right (norm_nonneg M) inl_norm_le_one)

/-- Bound for the derivative in `v` of the spatial partial, from a bound on the Hessian. -/
lemma spatial_fderiv_bound (M : Pos × Pos →L[ℝ] (Pos × Pos →L[ℝ] ℝ)) (K : ℝ) (h : ‖M‖ ≤ K) :
    ‖spatialPartialLin.comp (M.comp (ContinuousLinearMap.inl ℝ Pos Pos))‖ ≤ K := by
  have h1 : ‖spatialPartialLin.comp (M.comp (ContinuousLinearMap.inl ℝ Pos Pos))‖ ≤
      ‖spatialPartialLin‖ * ‖M.comp (ContinuousLinearMap.inl ℝ Pos Pos)‖ :=
    ContinuousLinearMap.opNorm_comp_le _ _
  have h2 : ‖M.comp (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤ K :=
    (norm_comp_inl_le M).trans h
  calc _ ≤ ‖spatialPartialLin‖ * ‖M.comp (ContinuousLinearMap.inl ℝ Pos Pos)‖ := h1
    _ ≤ 1 * K := mul_le_mul spatialPartialLin_norm_le h2 (norm_nonneg (M.comp (ContinuousLinearMap.inl ℝ Pos Pos))) zero_le_one
    _ = K := one_mul K

/-- The spatial partial derivative of `g` at `(x, v)`, as a map `Pos →L ℝ`. -/
noncomputable def spatialD1 (g : Pos × Pos → ℝ) (x v : Pos) : Pos →L[ℝ] ℝ :=
  spatialPartialLin (fderiv ℝ g (x, v))

/-- Core of (ST0): the self-field kernel convolution of a `C⁴` density with the
Gaussian-type envelope on `Pos × Pos` is `C²`. -/
theorem kernelConv_of_slice_C2 {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (g : Pos × Pos → ℝ)
    (hg : ContDiff ℝ 4 g)
    (hb : ∀ z : Pos × Pos, ∀ j : ℕ, j ≤ 2 →
      ‖iteratedFDeriv ℝ j g z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖)))
    (hint : Integrable g (volume : Measure (Pos × Pos))) :
    ContDiff ℝ 2 (CoulombCutoff.kernelConv 1 (fun x => ∫ v, g (x, v))) := by
  -- envelopes
  have hexp : ∀ x v : Pos, Real.exp (-c * (‖x‖ + ‖v‖)) ≤ Real.exp (-(c * ‖v‖)) := by
    intro x v
    apply Real.exp_le_exp.mpr
    nlinarith [norm_nonneg x, norm_nonneg v]
  have hsplit : ∀ x v : Pos, C * Real.exp (-c * (‖x‖ + ‖v‖)) =
      Real.exp (-(c * ‖x‖)) * (C * Real.exp (-(c * ‖v‖))) := by
    intro x v
    rw [show -c * (‖x‖ + ‖v‖) = -(c * ‖x‖) + -(c * ‖v‖) by ring, Real.exp_add]
    ring
  have hbound_int : Integrable (fun v : Pos => C * Real.exp (-(c * ‖v‖))) :=
    (CoulombCutoff.integrable_exp_neg_const_mul_norm hc).const_mul C
  have hg0 : ∀ z : Pos × Pos, ‖g z‖ ≤ C * Real.exp (-(c * ‖z.2‖)) := by
    intro z
    have h := hb z 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hexp z.1 z.2) hC.le)
  have hd1 : ∀ z : Pos × Pos, ‖fderiv ℝ g z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖)) := by
    intro z
    have h := hb z 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one] at h
  have hd2 : ∀ z : Pos × Pos, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤
      C * Real.exp (-c * (‖z.1‖ + ‖z.2‖)) := by
    intro z
    have h := hb z 2 le_rfl
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    exact h
  -- smoothness of the first derivative
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hfg : ContDiff ℝ 3 (fderiv ℝ g) := hg.fderiv_right (m := 3) (by norm_num)
  have hfgd : Differentiable ℝ (fderiv ℝ g) := hfg.differentiable (by norm_num)
  have hfgc : Continuous (fderiv ℝ g) := hfg.continuous
  -- the derivative of the partial slices
  have hA : ∀ x v : Pos, HasFDerivAt (fun y : Pos => fderiv ℝ g (y, v))
      ((fderiv ℝ (fderiv ℝ g) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) x := by
    intro x v
    exact (hfgd (x, v)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x v)
  have hD1 : ∀ x v : Pos, HasFDerivAt (fun y : Pos => spatialD1 g y v)
      (spatialPartialLin.comp
        ((fderiv ℝ (fderiv ℝ g) (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos))) x :=
    fun x v => spatialPartialLin.hasFDerivAt.comp x (hA x v)
  have hD1eq : ∀ x v : Pos, spatialD1 g x v =
      (fderiv ℝ g (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos) := fun x v =>
    spatialPartialLin_apply _
  have hD1norm : ∀ x v : Pos, ‖spatialD1 g x v‖ ≤ C * Real.exp (-c * (‖x‖ + ‖v‖)) := by
    intro x v
    have h1 : ‖spatialD1 g x v‖ ≤ ‖fderiv ℝ g (x, v)‖ := by
      calc ‖spatialPartialLin (fderiv ℝ g (x, v))‖
          ≤ ‖spatialPartialLin‖ * ‖fderiv ℝ g (x, v)‖ := spatialPartialLin.le_opNorm _
        _ ≤ 1 * ‖fderiv ℝ g (x, v)‖ :=
            mul_le_mul_of_nonneg_right spatialPartialLin_norm_le (norm_nonneg _)
        _ = ‖fderiv ℝ g (x, v)‖ := one_mul _
    exact h1.trans (hd1 (x, v))
  have hD1bd : ∀ x v : Pos, ‖spatialD1 g x v‖ ≤ C * Real.exp (-(c * ‖v‖)) :=
    fun x v => (hD1norm x v).trans (mul_le_mul_of_nonneg_left (hexp x v) hC.le)
  have hD1dec : ∀ x v : Pos, ‖spatialD1 g x v‖ ≤
      Real.exp (-(c * ‖x‖)) * (C * Real.exp (-(c * ‖v‖))) :=
    fun x v => (hD1norm x v).trans (hsplit x v).le
  have hcont1 : ∀ v : Pos, Continuous (fun x : Pos => spatialD1 g x v) := fun v =>
    spatialPartialLin.continuous.comp (hfgc.comp (continuous_id.prodMk continuous_const))
  have hmeas1 : ∀ x : Pos, AEStronglyMeasurable (fun v : Pos => spatialD1 g x v) volume :=
    fun x => (spatialPartialLin.continuous.comp
      (hfgc.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  -- the density and its derivative
  set R : ℝ := ∫ v : Pos, C * Real.exp (-(c * ‖v‖)) with hR
  have hR0 : 0 ≤ R := integral_nonneg (fun v => by positivity)
  have hdens : ∀ x : Pos, HasFDerivAt (fun x => ∫ v : Pos, g (x, v))
      (∫ v : Pos, spatialD1 g x v) x := by
    intro x₀
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun x v => g (x, v))
      (F' := fun x v => spatialD1 g x v) (bound := fun v => C * Real.exp (-(c * ‖v‖)))
      (s := univ) univ_mem ?_ ?_ ?_ ?_ hbound_int ?_
    · exact Eventually.of_forall (fun x => (hg.continuous.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    · exact hbound_int.mono' (hg.continuous.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (ae_of_all _ (fun v => hg0 (x₀, v)))
    · exact hmeas1 x₀
    · exact ae_of_all _ (fun v x _ => hD1bd x v)
    · refine ae_of_all _ (fun v x _ => ?_)
      rw [hD1eq]
      exact (hgd (x, v)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x v)
  have hfderiv : ∀ x : Pos, fderiv ℝ (fun x => ∫ v : Pos, g (x, v)) x =
      ∫ v : Pos, spatialD1 g x v := fun x => (hdens x).fderiv
  have hcontR : Continuous (fun x : Pos => ∫ v : Pos, spatialD1 g x v) :=
    continuous_of_dominated (fun x => hmeas1 x)
      (fun x => ae_of_all _ (fun v => hD1bd x v)) hbound_int
      (ae_of_all _ (fun v => hcont1 v))
  have hC1 : ContDiff ℝ 1 (fun x => ∫ v : Pos, g (x, v)) := by
    refine contDiff_one_iff_fderiv.mpr ⟨fun x => (hdens x).differentiableAt, ?_⟩
    have hfd : fderiv ℝ (fun x => ∫ v : Pos, g (x, v)) =
        fun x => ∫ v : Pos, spatialD1 g x v := funext hfderiv
    rw [hfd]
    exact hcontR
  have hρint : Integrable (fun x : Pos => ∫ v : Pos, g (x, v)) := by
    rw [Measure.volume_eq_prod Pos Pos] at hint
    exact hint.integral_prod_left
  have hρbd : ∀ x : Pos, |∫ v : Pos, g (x, v)| ≤ R := by
    intro x
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hbound_int (ae_of_all _ (fun v => hg0 (x, v)))
  have hfdbd : ∀ x : Pos, ‖fderiv ℝ (fun x => ∫ v : Pos, g (x, v)) x‖ ≤ R := by
    intro x
    rw [hfderiv x]
    exact norm_integral_le_of_norm_le hbound_int (ae_of_all _ (fun v => hD1bd x v))
  have hfd_eq : (fun x => fderiv ℝ (fun x => ∫ v : Pos, g (x, v)) x) =
      fun x => ∫ v : Pos, spatialD1 g x v := funext hfderiv
  have hfdint : Integrable (fun x => fderiv ℝ (fun x => ∫ v : Pos, g (x, v)) x) := by
    have hmeas : AEStronglyMeasurable (fun x => fderiv ℝ (fun x => ∫ v : Pos, g (x, v)) x) volume := by
      rw [hfd_eq]; exact hcontR.aestronglyMeasurable
    refine (((CoulombCutoff.integrable_exp_neg_const_mul_norm hc).const_mul R)).mono' hmeas
      (ae_of_all _ (fun x => ?_))
    rw [hfderiv x]
    calc ‖∫ v : Pos, spatialD1 g x v‖ ≤ ∫ v : Pos, Real.exp (-(c * ‖x‖)) * (C * Real.exp (-(c * ‖v‖))) :=
          norm_integral_le_of_norm_le ((hbound_int.const_mul _)) (ae_of_all _ (fun v => hD1dec x v))
      _ = Real.exp (-(c * ‖x‖)) * R := by rw [integral_const_mul]
      _ = R * Real.exp (-(c * ‖x‖)) := mul_comm _ _
  -- Hölder continuity of the derivative (Lipschitz bound with constant R, capped by 2R)
  have hlip : ∀ x y : Pos, ‖(∫ v : Pos, spatialD1 g x v) - ∫ v : Pos, spatialD1 g y v‖ ≤
      R * ‖x - y‖ := by
    intro x y
    have hint' : ∀ z : Pos, Integrable (fun v : Pos => spatialD1 g z v) := fun z =>
      hbound_int.mono' (hmeas1 z) (ae_of_all _ (fun v => hD1bd z v))
    rw [← integral_sub (hint' x) (hint' y)]
    have hpt : ∀ v : Pos, ‖spatialD1 g x v - spatialD1 g y v‖ ≤
        (C * Real.exp (-(c * ‖v‖))) * ‖x - y‖ := by
      intro v
      have hm := Convex.norm_image_sub_le_of_norm_fderiv_le
        (f := fun z => spatialD1 g z v) (s := univ) (C := C * Real.exp (-(c * ‖v‖)))
        (fun z _ => (hD1 z v).differentiableAt)
        (fun z _ => by
          rw [(hD1 z v).fderiv]
          have hM : ‖fderiv ℝ (fderiv ℝ g) (z, v)‖ ≤ C * Real.exp (-(c * ‖v‖)) :=
            (hd2 (z, v)).trans (mul_le_mul_of_nonneg_left (hexp z v) hC.le)
          exact spatial_fderiv_bound _ _ hM)
        convex_univ (mem_univ x) (mem_univ y)
      calc ‖spatialD1 g x v - spatialD1 g y v‖
          = ‖spatialD1 g y v - spatialD1 g x v‖ := norm_sub_rev _ _
        _ ≤ (C * Real.exp (-(c * ‖v‖))) * ‖y - x‖ := hm
        _ = (C * Real.exp (-(c * ‖v‖))) * ‖x - y‖ := by rw [norm_sub_rev]
    calc ‖∫ v : Pos, (spatialD1 g x v - spatialD1 g y v)‖
        ≤ ∫ v : Pos, (C * Real.exp (-(c * ‖v‖))) * ‖x - y‖ :=
          norm_integral_le_of_norm_le (hbound_int.mul_const _) (ae_of_all _ hpt)
      _ = R * ‖x - y‖ := by rw [integral_mul_const]
  have hhol : ∀ x y : Pos, ‖fderiv ℝ (fun x => ∫ v : Pos, g (x, v)) x -
      fderiv ℝ (fun x => ∫ v : Pos, g (x, v)) y‖ ≤ 2 * R * ‖x - y‖ ^ (1/2 : ℝ) := by
    intro x y
    rw [hfderiv x, hfderiv y]
    set t := ‖x - y‖ with ht
    have ht0 : 0 ≤ t := norm_nonneg _
    have hsq : ‖x - y‖ ^ (1/2 : ℝ) = Real.sqrt t := (Real.sqrt_eq_rpow t).symm
    rw [hsq]
    have hs0 : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    have hs2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0
    rcases le_total t 1 with h1 | h1
    · have hL := hlip x y
      rw [← ht] at hL
      have hts : t ≤ Real.sqrt t := by nlinarith
      nlinarith
    · have hL : ‖(∫ v : Pos, spatialD1 g x v) - ∫ v : Pos, spatialD1 g y v‖ ≤ 2 * R := by
        have h2 := norm_sub_le (∫ v : Pos, spatialD1 g x v) (∫ v : Pos, spatialD1 g y v)
        have hx := hfdbd x
        have hy := hfdbd y
        rw [hfderiv x] at hx
        rw [hfderiv y] at hy
        linarith
      have hsq1 : 1 ≤ Real.sqrt t := by nlinarith
      nlinarith
  obtain ⟨Ch, hCh0, hCh⟩ := CoulombCutoff.kernelConv_C2_holder (α := 1/2) (by norm_num) (by norm_num)
  exact (hCh 1 (fun x => ∫ v : Pos, g (x, v)) R R (2 * R) hC1 hρint hfdint hρbd
    hfdbd hhol).1

/-- (ST0) The reference field is `C²`: `E f t = kernelConv 1 (spatialDensity f t)` and the
density is `C¹` with bounded integrable derivatives (`kernelConv_of_slice_C2`), for `t` in the
padded window. -/
theorem field_contDiff_two {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) : ContDiff ℝ 2 (E f t) := by
  have hg : ContDiff ℝ 4 (f t) := by
    have hmap : ContDiffOn ℝ 4 (fun z : Phase => ((t, z) : ℝ × Phase)) (univ : Set Phase) :=
      ((contDiff_const (c := t)).prodMk contDiff_id).contDiffOn
    have h := ContDiffOn.comp (s := (univ : Set Phase)) (t := paddedWindow T pad ×ˢ (univ : Set Phase))
      hf.smooth hmap (fun z _ => (⟨ht, mem_univ _⟩ : (t, z) ∈ paddedWindow T pad ×ˢ (univ : Set Phase)))
    exact contDiffOn_univ.mp h
  have hb : ∀ z : Phase, ∀ j : ℕ, j ≤ 2 →
      ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖)) :=
    fun z j hj => hf.density_derivatives t ht z j (by omega)
  have hint : Integrable (f t) (volume : Measure Phase) := (hf.probability t ht).1
  have key := kernelConv_of_slice_C2 hf.C_pos hf.c_pos (f t) hg hb hint
  have hE : E f t = CoulombCutoff.kernelConv 1 (CoulombCutoff.spatialDensity f t) :=
    CoulombCutoff.selfField_eq_kernelConv 1 f t
  rw [hE]
  exact key

end RepulsiveChaos

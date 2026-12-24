module
public import RepulsiveChaos.Restart.Shell.Base
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Row convolutions `x ↦ ∫ L (K w.1) (g (x - w.1, w.2)) dw` over phase space.
The kernel is evaluated at the integration variable, so all `x`-derivatives fall on `g`.
Used for the centring row terms of the shell kernel (ST7).  The coefficient map `L` is only
ever applied, never normed: its bound is the pointwise hypothesis `‖L k v‖ ≤ ‖k‖ * ‖v‖`,
which is preserved by the derivative map `rowL`. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology ContinuousLinearMap

section Generic

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The integrand of a row convolution. -/
noncomputable def rowInt (K : Pos → Pos) (L : Pos →L[ℝ] F →L[ℝ] G) (g : Phase → F)
    (x : Pos) (w : Phase) : G :=
  L (K w.1) (g (x - w.1, w.2))

/-- The row convolution. -/
noncomputable def rowConv (K : Pos → Pos) (L : Pos →L[ℝ] F →L[ℝ] G) (g : Phase → F)
    (x : Pos) : G :=
  ∫ w : Phase, rowInt K L g x w

/-- Precomposition with `inl`: the derivative of `g (· - a, b)` in the first slot. -/
noncomputable def rowQ (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    (Phase →L[ℝ] H) →L[ℝ] (Pos →L[ℝ] H) :=
  (ContinuousLinearMap.compL ℝ Pos Phase H).flip (ContinuousLinearMap.inl ℝ Pos Pos)

/-- Composition of the coefficient map with the derivative of `L`. -/
noncomputable def rowL (L : Pos →L[ℝ] F →L[ℝ] G) :
    Pos →L[ℝ] (Pos →L[ℝ] F) →L[ℝ] (Pos →L[ℝ] G) :=
  (ContinuousLinearMap.compL ℝ Pos F G).comp L

lemma rowQ_apply (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (D : Phase →L[ℝ] H) :
    rowQ H D = D.comp (ContinuousLinearMap.inl ℝ Pos Pos) := rfl

lemma rowL_apply (L : Pos →L[ℝ] F →L[ℝ] G) (k : Pos) (D : Pos →L[ℝ] F) :
    rowL L k D = (L k).comp D := rfl

lemma hasFDerivAt_shift (g : Phase → F) (hg : Differentiable ℝ g) (a b x : Pos) :
    HasFDerivAt (fun x' : Pos => g (x' - a, b))
      ((fderiv ℝ g (x - a, b)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) x := by
  have h1 : HasFDerivAt (fun x' : Pos => (x' - a, b))
      (ContinuousLinearMap.inl ℝ Pos Pos) x := by
    have h2 : HasFDerivAt (fun x' : Pos => x' - a) (ContinuousLinearMap.id ℝ Pos) x :=
      (hasFDerivAt_id x).sub_const a
    have h3 : HasFDerivAt (fun _ : Pos => b) (0 : Pos →L[ℝ] Pos) x := hasFDerivAt_const b x
    exact h2.prodMk h3
  exact (hg (x - a, b)).hasFDerivAt.comp x h1

/-- The operator norm of the coefficient at a kernel value is at most the kernel norm. -/
lemma norm_coeff_le (L : Pos →L[ℝ] F →L[ℝ] G)
    (hL : ∀ (k : Pos) (v : F), ‖L k v‖ ≤ ‖k‖ * ‖v‖) (k : Pos) : ‖L k‖ ≤ ‖k‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg k) (fun v => hL k v)

/-- The derivative map preserves the pointwise bound. -/
lemma rowL_bound (L : Pos →L[ℝ] F →L[ℝ] G)
    (hL : ∀ (k : Pos) (v : F), ‖L k v‖ ≤ ‖k‖ * ‖v‖) :
    ∀ (k : Pos) (D : Pos →L[ℝ] F), ‖rowL L k D‖ ≤ ‖k‖ * ‖D‖ := by
  intro k D
  rw [rowL_apply]
  calc ‖(L k).comp D‖ ≤ ‖L k‖ * ‖D‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖k‖ * ‖D‖ := by gcongr; exact norm_coeff_le L hL k

/-- Pointwise domination of the integrand. -/
lemma norm_rowInt_le (K : Pos → Pos) (L : Pos →L[ℝ] F →L[ℝ] G) {M ρ R c : ℝ}
    (hL : ∀ (k : Pos) (v : F), ‖L k v‖ ≤ ‖k‖ * ‖v‖)
    (g : Phase → F) (hM : 0 ≤ M) (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hKb : ∀ y, ‖K y‖ ≤ M) (hKs : ∀ y, ρ < ‖y‖ → K y = 0)
    (hg : ∀ z, ‖g z‖ ≤ R * Real.exp (-c * ‖z.2‖)) (x : Pos) (w : Phase) :
    ‖rowInt K L g x w‖ ≤ M * R *
      ((Metric.closedBall (0:Pos) ρ).indicator (fun _ => (1:ℝ)) w.1 *
        Real.exp (-c * ‖w.2‖)) := by
  by_cases hw : ‖w.1‖ ≤ ρ
  · have hind : (Metric.closedBall (0:Pos) ρ).indicator (fun _ => (1:ℝ)) w.1 = 1 := by
      simp [Metric.mem_closedBall, dist_zero_right, hw]
    rw [hind, one_mul]
    unfold rowInt
    calc ‖L (K w.1) (g (x - w.1, w.2))‖ ≤ ‖K w.1‖ * ‖g (x - w.1, w.2)‖ := hL _ _
      _ ≤ M * (R * Real.exp (-c * ‖w.2‖)) := by
          have h2 := hg (x - w.1, w.2)
          simp only at h2
          gcongr
          · exact hKb w.1
      _ = M * R * Real.exp (-c * ‖w.2‖) := by ring
  · have hK0 : K w.1 = 0 := hKs w.1 (lt_of_not_ge hw)
    have hind : (Metric.closedBall (0:Pos) ρ).indicator (fun _ => (1:ℝ)) w.1 = 0 := by
      simp [Metric.mem_closedBall, dist_zero_right, hw]
    rw [hind, zero_mul, mul_zero]
    unfold rowInt
    simp [hK0]

/-- Pointwise domination of the derivative integrand. -/
lemma norm_rowDeriv_le (K : Pos → Pos) (L : Pos →L[ℝ] F →L[ℝ] G) (g : Phase → F)
    {M ρ R c : ℝ} (hL : ∀ (k : Pos) (v : F), ‖L k v‖ ≤ ‖k‖ * ‖v‖)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hKb : ∀ y, ‖K y‖ ≤ M) (hKs : ∀ y, ρ < ‖y‖ → K y = 0)
    (hd : ∀ z, ‖fderiv ℝ g z‖ ≤ R * Real.exp (-c * ‖z.2‖)) (x : Pos) (w : Phase) :
    ‖(L (K w.1)).comp ((fderiv ℝ g (x - w.1, w.2)).comp (ContinuousLinearMap.inl ℝ Pos Pos))‖ ≤
      M * R *
        ((Metric.closedBall (0:Pos) ρ).indicator (fun _ => (1:ℝ)) w.1 *
          Real.exp (-c * ‖w.2‖)) := by
  by_cases hw : ‖w.1‖ ≤ ρ
  · have hind : (Metric.closedBall (0:Pos) ρ).indicator (fun _ => (1:ℝ)) w.1 = 1 := by
      simp [Metric.mem_closedBall, dist_zero_right, hw]
    rw [hind, one_mul]
    have hD : ‖(fderiv ℝ g (x - w.1, w.2)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤
        R * Real.exp (-c * ‖w.2‖) := by
      have h1 := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ g (x - w.1, w.2))
        (ContinuousLinearMap.inl ℝ Pos Pos)
      have h2 := ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos
      have h3 := hd (x - w.1, w.2)
      simp only at h3
      calc _ ≤ ‖fderiv ℝ g (x - w.1, w.2)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ := h1
        _ ≤ R * Real.exp (-c * ‖w.2‖) * 1 := by gcongr
        _ = _ := mul_one _
    calc _ ≤ ‖L (K w.1)‖ * ‖(fderiv ℝ g (x - w.1, w.2)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖K w.1‖ * (R * Real.exp (-c * ‖w.2‖)) := by
          gcongr
          · exact norm_coeff_le L hL _
      _ ≤ M * (R * Real.exp (-c * ‖w.2‖)) := by
          gcongr
          exact hKb w.1
      _ = M * R * Real.exp (-c * ‖w.2‖) := by ring
  · have hK0 : K w.1 = 0 := hKs w.1 (lt_of_not_ge hw)
    have hind : (Metric.closedBall (0:Pos) ρ).indicator (fun _ => (1:ℝ)) w.1 = 0 := by
      simp [Metric.mem_closedBall, dist_zero_right, hw]
    rw [hind, zero_mul, mul_zero]
    simp [hK0]

/-- Integrability of a constant times the velocity exponential on a position ball. -/
lemma integrable_rowEnv (ρ c A : ℝ) (hc : 0 < c) :
    Integrable (fun w : Phase => A * ((Metric.closedBall (0:Pos) ρ).indicator (fun _ => (1:ℝ)) w.1 *
      Real.exp (-c * ‖w.2‖))) volume := by
  have h1 : Integrable (fun y : Pos => (Metric.closedBall (0:Pos) ρ).indicator (fun _ => (1:ℝ)) y)
      volume :=
    (integrableOn_const (measure_closedBall_lt_top (μ := volume) (x := (0:Pos)) (r := ρ)).ne).integrable_indicator
      measurableSet_closedBall
  have h2 : Integrable (fun y : Pos => Real.exp (-c * ‖y‖)) volume := by
    simpa only [neg_mul] using CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  have hp : Integrable (fun w : Phase =>
      (Metric.closedBall (0:Pos) ρ).indicator (fun _ => (1:ℝ)) w.1 * Real.exp (-c * ‖w.2‖)) volume := by
    rw [Measure.volume_eq_prod]
    exact h1.mul_prod h2
  exact hp.const_mul A

lemma continuous_rowInt_left (K : Pos → Pos) (L : Pos →L[ℝ] F →L[ℝ] G) (g : Phase → F)
    (hK : Continuous K) (hg : Continuous g) (x : Pos) :
    Continuous (rowInt K L g x) := by
  unfold rowInt
  exact (L.continuous.comp (hK.comp continuous_fst)).clm_apply
    (hg.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd))

lemma continuous_rowInt_right (K : Pos → Pos) (L : Pos →L[ℝ] F →L[ℝ] G) (g : Phase → F)
    (hg : Continuous g) (w : Phase) :
    Continuous (fun x : Pos => rowInt K L g x w) := by
  unfold rowInt
  exact continuous_const.clm_apply
    (hg.comp ((continuous_id.sub continuous_const).prodMk continuous_const))

/-- Continuity of the row convolution, by dominated convergence. -/
theorem continuous_rowConv (K : Pos → Pos) (L : Pos →L[ℝ] F →L[ℝ] G) (g : Phase → F)
    {M ρ R c : ℝ} (hc : 0 < c) (hL : ∀ (k : Pos) (v : F), ‖L k v‖ ≤ ‖k‖ * ‖v‖)
    (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hK : Continuous K) (hKb : ∀ y, ‖K y‖ ≤ M) (hKs : ∀ y, ρ < ‖y‖ → K y = 0)
    (hg : Continuous g) (hgb : ∀ z, ‖g z‖ ≤ R * Real.exp (-c * ‖z.2‖)) :
    Continuous (rowConv K L g) := by
  unfold rowConv
  refine continuous_of_dominated (bound := fun w : Phase => M * R *
      ((Metric.closedBall (0:Pos) ρ).indicator (fun _ => (1:ℝ)) w.1 * Real.exp (-c * ‖w.2‖)))
    (fun x => (continuous_rowInt_left K L g hK hg x).aestronglyMeasurable)
    (fun x => ae_of_all _ fun w => norm_rowInt_le K L hL g hM hR hc.le hKb hKs hgb x w)
    (integrable_rowEnv ρ c _ hc) (ae_of_all _ fun w => continuous_rowInt_right K L g hg w)

/-- Differentiation under the integral: the derivative is the row convolution of the
precomposed derivative of `g`, with coefficient map `rowL L`. -/
theorem hasFDerivAt_rowConv (K : Pos → Pos) (L : Pos →L[ℝ] F →L[ℝ] G) (g : Phase → F)
    {M ρ R c : ℝ} (hc : 0 < c) (hL : ∀ (k : Pos) (v : F), ‖L k v‖ ≤ ‖k‖ * ‖v‖)
    (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hK : Continuous K) (hKb : ∀ y, ‖K y‖ ≤ M) (hKs : ∀ y, ρ < ‖y‖ → K y = 0)
    (hgc : ContDiff ℝ 1 g) (hgb : ∀ z, ‖g z‖ ≤ R * Real.exp (-c * ‖z.2‖))
    (hgd : ∀ z, ‖fderiv ℝ g z‖ ≤ R * Real.exp (-c * ‖z.2‖)) (x : Pos) :
    HasFDerivAt (rowConv K L g)
      (rowConv K (rowL L) (fun z => rowQ F (fderiv ℝ g z)) x) x := by
  have hdiff : Differentiable ℝ g := hgc.differentiable one_ne_zero
  have hg : Continuous g := hgc.continuous
  have hcd : Continuous (fderiv ℝ g) := hgc.continuous_fderiv one_ne_zero
  have hLc : Continuous (fun w : Phase => L (K w.1)) := L.continuous.comp (hK.comp continuous_fst)
  have hDc : Continuous (fun w : Phase => (fderiv ℝ g (x - w.1, w.2)).comp
      (ContinuousLinearMap.inl ℝ Pos Pos)) :=
    (hcd.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)).clm_comp continuous_const
  have hbi := integrable_rowEnv ρ c (M * R) hc
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (x₀ := x)
    (s := univ) (F := fun x w => rowInt K L g x w)
    (F' := fun x w => (L (K w.1)).comp ((fderiv ℝ g (x - w.1, w.2)).comp
      (ContinuousLinearMap.inl ℝ Pos Pos)))
    (bound := fun w : Phase => M * R *
      ((Metric.closedBall (0:Pos) ρ).indicator (fun _ => (1:ℝ)) w.1 * Real.exp (-c * ‖w.2‖)))
    univ_mem
    (Eventually.of_forall fun x' => (continuous_rowInt_left K L g hK hg x').aestronglyMeasurable)
    (hbi.mono' (continuous_rowInt_left K L g hK hg x).aestronglyMeasurable
      (ae_of_all _ fun w => norm_rowInt_le K L hL g hM hR hc.le hKb hKs hgb x w))
    (hLc.clm_comp hDc |>.aestronglyMeasurable)
    (ae_of_all _ fun w x' _ => norm_rowDeriv_le K L g hL hM hR hc.le hKb hKs hgd x' w)
    hbi
    (ae_of_all _ fun w x' _ =>
      (L (K w.1)).hasFDerivAt.comp x' (hasFDerivAt_shift g hdiff w.1 w.2 x'))
  exact key

lemma norm_rowQ_apply_le (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (D : Phase →L[ℝ] H) : ‖rowQ H D‖ ≤ ‖D‖ := by
  rw [rowQ_apply]
  calc ‖D.comp (ContinuousLinearMap.inl ℝ Pos Pos)‖ ≤
        ‖D‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖D‖ * 1 := by
        gcongr
        exact ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos
    _ = ‖D‖ := mul_one _

lemma norm_rowQ_le (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] : ‖rowQ H‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun D => by
    simpa using norm_rowQ_apply_le H D)

lemma contDiff_rowQ_fderiv (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : Phase → H} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 1 (fun z => rowQ H (fderiv ℝ g z)) :=
  (rowQ H).contDiff.comp (hg.fderiv_right (m := 1) (by norm_num))

/-- The derivative of the precomposed derivative is bounded by the second derivative. -/
lemma norm_fderiv_rowQ_le (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : Phase → H} (hg : ContDiff ℝ 2 g) (z : Phase) :
    ‖fderiv ℝ (fun z => rowQ H (fderiv ℝ g z)) z‖ ≤ ‖iteratedFDeriv ℝ 2 g z‖ := by
  have hcd : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
  have hd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) z :=
    (hcd.differentiable (by norm_num) z).hasFDerivAt
  have h1 : fderiv ℝ (fun z => rowQ H (fderiv ℝ g z)) z =
      (rowQ H).comp (fderiv ℝ (fderiv ℝ g) z) :=
    ((rowQ H).hasFDerivAt.comp z hd).fderiv
  rw [h1]
  have h2 : ‖fderiv ℝ (fderiv ℝ g) z‖ = ‖iteratedFDeriv ℝ 2 g z‖ := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ g) (x := z)]
    exact norm_iteratedFDeriv_fderiv (n := 1)
  calc ‖(rowQ H).comp (fderiv ℝ (fderiv ℝ g) z)‖
      ≤ ‖rowQ H‖ * ‖fderiv ℝ (fderiv ℝ g) z‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖fderiv ℝ (fderiv ℝ g) z‖ := by
        gcongr
        exact norm_rowQ_le H
    _ = ‖iteratedFDeriv ℝ 2 g z‖ := by rw [one_mul, h2]

lemma integral_rowEnv_const (ρ c : ℝ) :
    ∫ w : Phase, (Metric.closedBall (0:Pos) ρ).indicator (fun _ => (1:ℝ)) w.1 *
      Real.exp (-c * ‖w.2‖) =
      volume.real (Metric.closedBall (0:Pos) ρ) * ∫ y : Pos, Real.exp (-c * ‖y‖) := by
  rw [Measure.volume_eq_prod Pos Pos]
  rw [integral_prod_mul (fun x : Pos => (Metric.closedBall (0:Pos) ρ).indicator (fun _ => (1:ℝ)) x)
    (fun y : Pos => Real.exp (-c * ‖y‖))]
  congr 1
  rw [integral_indicator_const _ measurableSet_closedBall]
  simp

/-- Norm bound for the row convolution. -/
theorem norm_rowConv_le (K : Pos → Pos) (L : Pos →L[ℝ] F →L[ℝ] G) (g : Phase → F)
    {M ρ R c : ℝ} (hc : 0 < c) (hL : ∀ (k : Pos) (v : F), ‖L k v‖ ≤ ‖k‖ * ‖v‖)
    (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hKb : ∀ y, ‖K y‖ ≤ M) (hKs : ∀ y, ρ < ‖y‖ → K y = 0)
    (hgb : ∀ z, ‖g z‖ ≤ R * Real.exp (-c * ‖z.2‖)) (x : Pos) :
    ‖rowConv K L g x‖ ≤ M * R *
      (volume.real (Metric.closedBall (0:Pos) ρ) * ∫ y : Pos, Real.exp (-c * ‖y‖)) := by
  unfold rowConv
  have hbi := integrable_rowEnv ρ c (M * R) hc
  calc ‖∫ w : Phase, rowInt K L g x w‖ ≤ ∫ w : Phase, ‖rowInt K L g x w‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w : Phase, M * R *
          ((Metric.closedBall (0:Pos) ρ).indicator (fun _ => (1:ℝ)) w.1 *
            Real.exp (-c * ‖w.2‖)) :=
        integral_mono_of_nonneg (ae_of_all _ fun w => norm_nonneg _) hbi
          (ae_of_all _ fun w => norm_rowInt_le K L hL g hM hR hc.le hKb hKs hgb x w)
    _ = M * R * (volume.real (Metric.closedBall (0:Pos) ρ) * ∫ y : Pos, Real.exp (-c * ‖y‖)) := by
        rw [integral_const_mul, integral_rowEnv_const]

end Generic

end RepulsiveChaos

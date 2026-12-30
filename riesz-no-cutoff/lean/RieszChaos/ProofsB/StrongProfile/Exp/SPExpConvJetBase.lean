module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpConvLimit
public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpConvJet

/-!
# All-order convolution jets: setup, regularisation and basis control

Definitions and basic estimates for the Riesz convolution jet
`convJet α j Φ`.  The proof of the all-order gain is split across
`SPExpConvJetBase`, `SPExpConvJetBounds`, `SPExpConvJetDiff` and
`SPExpConvJet`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

namespace RieszChaos.I1

open RieszChaos
/-! ## Elementary helpers -/

/-- The map `L ↦ jetSmulL j L` does not increase the norm. -/
lemma norm_jetSmulL_le (j : ℕ) (L : Pos [×j]→L[ℝ] ℝ) :
    ‖jetSmulL j L‖ ≤ ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [jetSmulL, ContinuousMultilinearMap.smulRightL_apply, ← jetSmul_eq]
  exact (norm_jetSmul j L v).le

/-- Compatibility of `jetSmul` with left currying, first slot. -/
lemma jetSmul_curryLeft_apply {j : ℕ} (L : Pos [×(j + 1)]→L[ℝ] ℝ) (v h : Pos) (w : Fin j → Pos) :
    jetSmul j (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ L h) v w =
      L (Fin.cons h w) • v := by
  rw [jetSmul_apply, continuousMultilinearCurryLeftEquiv_apply]

/-- Compatibility of `jetSmul` with left currying, vector-valued side. -/
lemma curryLeft_jetSmul_apply {j : ℕ} (L : Pos [×(j + 1)]→L[ℝ] ℝ) (v h : Pos) (w : Fin j → Pos) :
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) Pos
        (jetSmul (j + 1) L v)) h w =
      L (Fin.cons h w) • v := by
  rw [continuousMultilinearCurryLeftEquiv_apply, jetSmul_apply]

/-- `jetSmul` of a curried multilinear form equals the curry of the shifted jet. -/
lemma jetSmul_curryLeft {j : ℕ} (L : Pos [×(j + 1)]→L[ℝ] ℝ) (v h : Pos) :
    jetSmul j (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ L h) v =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) Pos
        (jetSmul (j + 1) L v) h := by
  apply ContinuousMultilinearMap.ext
  intro w
  rw [jetSmul_curryLeft_apply, curryLeft_jetSmul_apply]

/-- The regularised convolution jet integral. -/
noncomputable def regConvJet (α R : ℝ) (j : ℕ) (Φ : Pos → (Pos [×j]→L[ℝ] ℝ)) (x : Pos) :
    Pos [×j]→L[ℝ] Pos :=
  ∫ y : Pos, jetSmul j (Φ y) (spRegKernel α R (x - y))

/-- The multilinear form obtained by pairing a scalar `j`-jet with a linear map on
the new slot. -/
noncomputable def kernelJetDeriv (j : ℕ) (L : Pos [×j]→L[ℝ] ℝ) (A : Pos →L[ℝ] Pos) :
    Pos [×(j + 1)]→L[ℝ] Pos :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) Pos).symm
    ((jetSmulL j L).comp A)

/-- The derivative candidate of the unregularised convolution jet, as a
multilinear form of arity `j + 1`. -/
noncomputable def dConvJetML (α : ℝ) (j : ℕ) (Φ : Pos → (Pos [×j]→L[ℝ] ℝ)) (x : Pos) :
    Pos [×(j + 1)]→L[ℝ] Pos :=
  ∫ y : Pos, kernelJetDeriv j (Φ y) (fderiv ℝ (rieszKernel α) (x - y))

/-- The derivative candidate of the regularised convolution jet. -/
noncomputable def regDConvJetML (α R : ℝ) (j : ℕ)
    (Φ : Pos → (Pos [×j]→L[ℝ] ℝ)) (x : Pos) :
    Pos [×(j + 1)]→L[ℝ] Pos :=
  ∫ y : Pos, kernelJetDeriv j (Φ y) (fderiv ℝ (spRegKernel α R) (x - y))

lemma kernelJetDeriv_apply_cons {j : ℕ} (L : Pos [×j]→L[ℝ] ℝ) (A : Pos →L[ℝ] Pos)
    (h : Pos) (w : Fin j → Pos) :
    kernelJetDeriv j L A (Fin.cons h w) = L w • A h := by
  rw [← continuousMultilinearCurryLeftEquiv_apply (kernelJetDeriv j L A) h w]
  unfold kernelJetDeriv
  rw [LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
    jetSmulL, ContinuousMultilinearMap.smulRightL_apply]
  rfl

lemma kernelJetDeriv_curryLeft {j : ℕ} (L : Pos [×j]→L[ℝ] ℝ) (A : Pos →L[ℝ] Pos) (h : Pos) :
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) Pos
        (kernelJetDeriv j L A)) h = jetSmul j L (A h) := by
  unfold kernelJetDeriv
  rw [LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply]
  rfl

lemma norm_kernelJetDeriv_le {j : ℕ} (L : Pos [×j]→L[ℝ] ℝ) (A : Pos →L[ℝ] Pos) :
    ‖kernelJetDeriv j L A‖ ≤ ‖L‖ * ‖A‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u => ?_
  have hu : Fin.cons (u 0) (Fin.tail u) = u := Fin.cons_self_tail u
  have heval : kernelJetDeriv j L A u = L (Fin.tail u) • A (u 0) := by
    rw [← hu]; exact kernelJetDeriv_apply_cons L A (u 0) (Fin.tail u)
  rw [heval, norm_smul]
  have hL : ‖L (Fin.tail u)‖ ≤ ‖L‖ * ∏ i : Fin j, ‖Fin.tail u i‖ :=
    ContinuousMultilinearMap.le_opNorm L (Fin.tail u)
  have hA : ‖A (u 0)‖ ≤ ‖A‖ * ‖u 0‖ := A.le_opNorm (u 0)
  have hprod : 0 ≤ ∏ i : Fin j, ‖Fin.tail u i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  calc ‖L (Fin.tail u)‖ * ‖A (u 0)‖
      ≤ (‖L‖ * ∏ i : Fin j, ‖Fin.tail u i‖) * (‖A‖ * ‖u 0‖) :=
        mul_le_mul hL hA (norm_nonneg _) (mul_nonneg (norm_nonneg _) hprod)
    _ = ‖L‖ * ‖A‖ * (‖u 0‖ * ∏ i : Fin j, ‖Fin.tail u i‖) := by ring
    _ = ‖L‖ * ‖A‖ * ∏ i : Fin (j + 1), ‖u i‖ := by
        have hprodEq : (∏ i : Fin (j + 1), ‖u i‖) =
            ‖u 0‖ * ∏ i : Fin j, ‖Fin.tail u i‖ := by
          rw [Fin.prod_univ_succ (f := fun i => ‖u i‖)]
          rfl
        rw [hprodEq]

lemma norm_kernelJetDeriv_sub_le {j : ℕ} (L₁ L₂ : Pos [×j]→L[ℝ] ℝ) (A₁ A₂ : Pos →L[ℝ] Pos) :
    ‖kernelJetDeriv j L₁ A₁ - kernelJetDeriv j L₂ A₂‖ ≤
      ‖L₁ - L₂‖ * ‖A₁‖ + ‖L₂‖ * ‖A₁ - A₂‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u => ?_
  have hu : Fin.cons (u 0) (Fin.tail u) = u := Fin.cons_self_tail u
  have heval₁ : kernelJetDeriv j L₁ A₁ u = L₁ (Fin.tail u) • A₁ (u 0) := by
    rw [← hu]; exact kernelJetDeriv_apply_cons L₁ A₁ (u 0) (Fin.tail u)
  have heval₂ : kernelJetDeriv j L₂ A₂ u = L₂ (Fin.tail u) • A₂ (u 0) := by
    rw [← hu]; exact kernelJetDeriv_apply_cons L₂ A₂ (u 0) (Fin.tail u)
  change ‖kernelJetDeriv j L₁ A₁ u - kernelJetDeriv j L₂ A₂ u‖ ≤ _
  rw [heval₁, heval₂]
  have hdecomp : L₁ (Fin.tail u) • A₁ (u 0) - L₂ (Fin.tail u) • A₂ (u 0) =
      (L₁ - L₂) (Fin.tail u) • A₁ (u 0) + L₂ (Fin.tail u) • (A₁ - A₂) (u 0) := by
    have hL : (L₁ - L₂) (Fin.tail u) = L₁ (Fin.tail u) - L₂ (Fin.tail u) := rfl
    have hA : (A₁ - A₂) (u 0) = A₁ (u 0) - A₂ (u 0) := rfl
    rw [hL, hA, sub_smul, smul_sub]
    abel
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(L₁ - L₂) (Fin.tail u)‖ ≤ ‖L₁ - L₂‖ * ∏ i : Fin j, ‖Fin.tail u i‖ :=
    ContinuousMultilinearMap.le_opNorm (L₁ - L₂) (Fin.tail u)
  have h2 : ‖(L₂) (Fin.tail u)‖ ≤ ‖L₂‖ * ∏ i : Fin j, ‖Fin.tail u i‖ :=
    ContinuousMultilinearMap.le_opNorm L₂ (Fin.tail u)
  have h3 : ‖(A₁ - A₂) (u 0)‖ ≤ ‖A₁ - A₂‖ * ‖u 0‖ := (A₁ - A₂).le_opNorm (u 0)
  have h4 : ‖A₁ (u 0)‖ ≤ ‖A₁‖ * ‖u 0‖ := A₁.le_opNorm (u 0)
  have hprod : 0 ≤ ∏ i : Fin j, ‖Fin.tail u i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [norm_smul, norm_smul]
  have hn1 : 0 ≤ ‖L₁ (Fin.tail u)‖ := norm_nonneg _
  have hn2 : 0 ≤ ‖L₂ (Fin.tail u)‖ := norm_nonneg _
  calc ‖(L₁ - L₂) (Fin.tail u)‖ * ‖A₁ (u 0)‖ +
          ‖L₂ (Fin.tail u)‖ * ‖(A₁ - A₂) (u 0)‖
      ≤ (‖L₁ - L₂‖ * ∏ i : Fin j, ‖Fin.tail u i‖) * (‖A₁‖ * ‖u 0‖) +
          (‖L₂‖ * ∏ i : Fin j, ‖Fin.tail u i‖) * (‖A₁ - A₂‖ * ‖u 0‖) :=
        add_le_add (mul_le_mul h1 h4 (norm_nonneg _) (mul_nonneg (norm_nonneg _) hprod))
          (mul_le_mul h2 h3 (norm_nonneg _) (mul_nonneg (norm_nonneg _) hprod))
    _ = (‖L₁ - L₂‖ * ‖A₁‖ + ‖L₂‖ * ‖A₁ - A₂‖) *
          (‖u 0‖ * ∏ i : Fin j, ‖Fin.tail u i‖) := by ring
    _ = (‖L₁ - L₂‖ * ‖A₁‖ + ‖L₂‖ * ‖A₁ - A₂‖) * ∏ i : Fin (j + 1), ‖u i‖ := by
        have hprodEq : (∏ i : Fin (j + 1), ‖u i‖) =
            ‖u 0‖ * ∏ i : Fin j, ‖Fin.tail u i‖ := by
          rw [Fin.prod_univ_succ (f := fun i => ‖u i‖)]
          rfl
        rw [hprodEq]

/-- Evaluation of an integral of multilinear forms, in the first slot. -/
lemma curryLeft_integral_apply_pos {j : ℕ} {ψ : Pos → (Pos [×(j + 1)]→L[ℝ] Pos)}
    (hint : Integrable ψ volume) (h : Pos) (w : Fin j → Pos) :
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) Pos
        (∫ y, ψ y)) h w =
      ∫ y, (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) Pos
        (ψ y)) h w := by
  rw [continuousMultilinearCurryLeftEquiv_apply,
    ContinuousMultilinearMap.integral_apply hint (Fin.cons h w)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y =>
    (continuousMultilinearCurryLeftEquiv_apply (ψ y) h w).symm

/-- Evaluation of the convolution jet at a test vector gives the scalar
convolution of the evaluate-at-`w` density. -/
lemma convJet_apply {α : ℝ} {j : ℕ} {Φ : Pos → (Pos [×j]→L[ℝ] ℝ)} {x : Pos}
    (hint : Integrable (fun y : Pos => jetSmul j (Φ y) (rieszKernel α (x - y))) volume)
    (w : Fin j → Pos) :
    convJet α j Φ x w = spConv α (fun y : Pos => Φ y w) x := by
  unfold convJet spConv
  rw [ContinuousMultilinearMap.integral_apply hint w]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => jetSmul_apply j (Φ y) (rieszKernel α (x - y)) w


/-! ## Finite-dimensional control of multilinear forms -/

/-- The standard orthonormal basis of `Pos`. -/
noncomputable def posOB : OrthonormalBasis (Fin 3) ℝ Pos :=
  EuclideanSpace.basisFun (Fin 3) ℝ

lemma posOB_norm (i : Fin 3) : ‖posOB i‖ = 1 :=
  OrthonormalBasis.norm_eq_one _ i

lemma pos_expand (w : Pos) :
    ∑ i : Fin 3, inner ℝ (posOB i) w • posOB i = w := by
  simpa [posOB, EuclideanSpace.basisFun] using
    (OrthonormalBasis.sum_repr' (EuclideanSpace.basisFun (Fin 3) ℝ) w)

lemma pos_inner_abs_le (w : Pos) (i : Fin 3) :
    |inner ℝ (posOB i) w| ≤ ‖w‖ := by
  calc |inner ℝ (posOB i) w| ≤ ‖posOB i‖ * ‖w‖ := abs_real_inner_le_norm _ _
    _ = ‖w‖ := by rw [posOB_norm i, one_mul]

lemma cmap_apply_expand {j : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : Pos [×j]→L[ℝ] W) (w : Fin j → Pos) :
    F w = ∑ ι : Fin j → Fin 3,
      (∏ r : Fin j, inner ℝ (posOB (ι r)) (w r)) • F (fun r => posOB (ι r)) := by
  have hw : w = fun r : Fin j => ∑ i : Fin 3, inner ℝ (posOB i) (w r) • posOB i := by
    funext r
    exact (pos_expand (w r)).symm
  have hw' : F w = F (fun r : Fin j =>
      ∑ i : Fin 3, inner ℝ (posOB i) (w r) • posOB i) := congrArg F hw
  rw [hw', ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  exact ContinuousMultilinearMap.map_smul_univ F
    (fun r : Fin j => inner ℝ (posOB (ι r)) (w r)) (fun r => posOB (ι r))

/-- A multilinear form (vector-valued) is controlled by its values on the
orthonormal basis tuples. -/
lemma cmap_norm_le_basis_sum {j : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : Pos [×j]→L[ℝ] W) :
    ‖F‖ ≤ ∑ ι : Fin j → Fin 3, ‖F (fun r => posOB (ι r))‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun w => ?_
  rw [cmap_apply_expand F w]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ ι : Fin j → Fin 3,
      ‖(∏ r : Fin j, inner ℝ (posOB (ι r)) (w r)) • F (fun r => posOB (ι r))‖ ≤
        (∏ r : Fin j, ‖w r‖) * ‖F (fun r => posOB (ι r))‖ := by
    intro ι
    rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
    have hcoeff : ∏ r : Fin j, |inner ℝ (posOB (ι r)) (w r)| ≤ ∏ r : Fin j, ‖w r‖ :=
      Finset.prod_le_prod₀ (fun r _ => abs_nonneg _) fun r _ =>
        pos_inner_abs_le (w r) (ι r)
    exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
  calc ∑ ι : Fin j → Fin 3,
        ‖(∏ r : Fin j, inner ℝ (posOB (ι r)) (w r)) • F (fun r => posOB (ι r))‖
      ≤ ∑ ι : Fin j → Fin 3, (∏ r : Fin j, ‖w r‖) * ‖F (fun r => posOB (ι r))‖ :=
        Finset.sum_le_sum fun ι _ => hterm ι
    _ = (∏ r : Fin j, ‖w r‖) * ∑ ι : Fin j → Fin 3, ‖F (fun r => posOB (ι r))‖ := by
        rw [Finset.mul_sum]
    _ = (∑ ι : Fin j → Fin 3, ‖F (fun r => posOB (ι r))‖) * ∏ r : Fin j, ‖w r‖ := by
        ring

/-- Componentwise differentiability of a multilinear-form-valued map with
compatible derivatives. -/
lemma hasFDerivAt_of_eval {j : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Pos → (Pos [×j]→L[ℝ] W)}
    {L : Pos →L[ℝ] (Pos [×j]→L[ℝ] W)} {x : Pos}
    (h : ∀ w : Fin j → Pos, HasFDerivAt (fun x' => G x' w)
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Pos) W w).comp L) x) :
    HasFDerivAt G L x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let N : ℝ := (3 : ℝ) ^ j
  have hNpos : 0 < N := by positivity
  have hEach : ∀ ι : Fin j → Fin 3, ∀ᶠ hh : Pos in 𝓝 (0 : Pos),
      ‖G (x + hh) (fun r => posOB (ι r)) - G x (fun r => posOB (ι r)) -
        L hh (fun r => posOB (ι r))‖ ≤ (c / N) * ‖hh‖ := by
    intro ι
    have hw := h (fun r => posOB (ι r))
    have hlit := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hw)
    have := (Asymptotics.isLittleO_iff.mp hlit) (by positivity : 0 < c / N)
    filter_upwards [this] with hh hhh
    simpa [Function.comp_def] using hhh
  have hAll : ∀ᶠ hh : Pos in 𝓝 (0 : Pos), ∀ ι : Fin j → Fin 3,
      ‖G (x + hh) (fun r => posOB (ι r)) - G x (fun r => posOB (ι r)) -
        L hh (fun r => posOB (ι r))‖ ≤ (c / N) * ‖hh‖ :=
    Filter.eventually_all.mpr hEach
  filter_upwards [hAll] with hh hhh
  have hval : ∀ ι : Fin j → Fin 3,
      ‖(G (x + hh) - G x - L hh) (fun r => posOB (ι r))‖ ≤ (c / N) * ‖hh‖ := by
    intro ι
    have hpt : (G (x + hh) - G x - L hh) (fun r => posOB (ι r)) =
        G (x + hh) (fun r => posOB (ι r)) - G x (fun r => posOB (ι r)) -
          L hh (fun r => posOB (ι r)) := rfl
    rw [hpt]
    exact hhh ι
  calc ‖G (x + hh) - G x - L hh‖
      ≤ ∑ ι : Fin j → Fin 3, ‖(G (x + hh) - G x - L hh) (fun r => posOB (ι r))‖ :=
        cmap_norm_le_basis_sum _
    _ ≤ ∑ _ι : Fin j → Fin 3, (c / N) * ‖hh‖ :=
        Finset.sum_le_sum fun ι _ => hval ι
    _ = (Fintype.card (Fin j → Fin 3) : ℝ) * ((c / N) * ‖hh‖) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = c * ‖hh‖ := by
        have hcard : (Fintype.card (Fin j → Fin 3) : ℝ) = N := by
          simp [N]
        rw [hcard]
        field_simp

/-! ## Integrability and continuity of the convolution jet integrands -/

lemma continuous_kernelJetDeriv (j : ℕ) :
    Continuous (fun p : (Pos [×j]→L[ℝ] ℝ) × (Pos →L[ℝ] Pos) =>
      kernelJetDeriv j p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p0
  have h1 : Tendsto (fun p : (Pos [×j]→L[ℝ] ℝ) × (Pos →L[ℝ] Pos) =>
      ‖p.1 - p0.1‖ * ‖p.2‖ + ‖p0.1‖ * ‖p.2 - p0.2‖) (𝓝 p0) (𝓝 0) := by
    have hL0 : Tendsto (fun p : (Pos [×j]→L[ℝ] ℝ) × (Pos →L[ℝ] Pos) =>
        p.1 - p0.1) (𝓝 p0) (𝓝 0) := by
      simpa using (continuous_fst.tendsto p0).sub
        (tendsto_const_nhds : Tendsto (fun _ : (Pos [×j]→L[ℝ] ℝ) × (Pos →L[ℝ] Pos) =>
          p0.1) (𝓝 p0) (𝓝 p0.1))
    have hL : Tendsto (fun p : (Pos [×j]→L[ℝ] ℝ) × (Pos →L[ℝ] Pos) =>
        ‖p.1 - p0.1‖) (𝓝 p0) (𝓝 0) := by
      simpa using hL0.norm
    have hA : Tendsto (fun p : (Pos [×j]→L[ℝ] ℝ) × (Pos →L[ℝ] Pos) =>
        ‖p.2‖) (𝓝 p0) (𝓝 ‖p0.2‖) := (continuous_snd.tendsto p0).norm
    have hA0 : Tendsto (fun p : (Pos [×j]→L[ℝ] ℝ) × (Pos →L[ℝ] Pos) =>
        p.2 - p0.2) (𝓝 p0) (𝓝 0) := by
      simpa using (continuous_snd.tendsto p0).sub
        (tendsto_const_nhds : Tendsto (fun _ : (Pos [×j]→L[ℝ] ℝ) × (Pos →L[ℝ] Pos) =>
          p0.2) (𝓝 p0) (𝓝 p0.2))
    have hA' : Tendsto (fun p : (Pos [×j]→L[ℝ] ℝ) × (Pos →L[ℝ] Pos) =>
        ‖p.2 - p0.2‖) (𝓝 p0) (𝓝 0) := by
      simpa using hA0.norm
    simpa using (hL.mul hA).add
      ((tendsto_const_nhds : Tendsto (fun _ : (Pos [×j]→L[ℝ] ℝ) × (Pos →L[ℝ] Pos) =>
        ‖p0.1‖) (𝓝 p0) (𝓝 ‖p0.1‖)).mul hA')
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun p => norm_nonneg _) fun p => ?_
  exact norm_kernelJetDeriv_sub_le p.1 p0.1 p.2 p0.2

lemma integrable_kernelJetDeriv_fderiv {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {j : ℕ} {Φ : Pos → (Pos [×j]→L[ℝ] ℝ)} {C c : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hΦc : Continuous Φ) (hΦd : ∀ y : Pos, ‖Φ y‖ ≤ C * Real.exp (-(c * ‖y‖))) (x : Pos) :
    Integrable (fun y : Pos => kernelJetDeriv j (Φ y) (fderiv ℝ (rieszKernel α) (x - y)))
      volume := by
  obtain ⟨CK, hCK0, hKint, hKbound⟩ := spExpKernelDerivExpBound (α := α) (a := c) hα hα2 hc
  let bound : Pos → ℝ := fun y =>
    C * (‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-(c * ‖y‖)))
  have hb_int : Integrable bound volume := (hKint x).const_mul C
  have hmeas : AEStronglyMeasurable
      (fun y : Pos => kernelJetDeriv j (Φ y) (fderiv ℝ (rieszKernel α) (x - y))) volume := by
    have hfK : ContinuousOn (fun y : Pos => fderiv ℝ (rieszKernel α) (x - y)) {y : Pos | y ≠ x} := by
      have hcomp : ContinuousOn (fun z : Pos => fderiv ℝ (rieszKernel α) z) {z : Pos | z ≠ 0} := by
        intro z hz
        exact ((RieszChaos.ProofsB.contDiffAt_rieszKernel_one hα hz).continuousAt_fderiv
          one_ne_zero).continuousWithinAt
      have hsub : ContinuousOn (fun y : Pos => x - y) {y : Pos | y ≠ x} :=
        (continuous_const.sub continuous_id).continuousOn
      have hmaps : MapsTo (fun y : Pos => x - y) {y : Pos | y ≠ x} {z : Pos | z ≠ 0} := by
        intro y hy
        simpa [sub_eq_zero] using (sub_ne_zero.mpr hy.symm)
      exact hcomp.comp hsub hmaps
    have hpair : ContinuousOn
        (fun y : Pos => (Φ y, fderiv ℝ (rieszKernel α) (x - y))) {y : Pos | y ≠ x} :=
      hΦc.continuousOn.prodMk hfK
    have hcont : ContinuousOn
        (fun y : Pos => kernelJetDeriv j (Φ y) (fderiv ℝ (rieszKernel α) (x - y)))
        {y : Pos | y ≠ x} := by
      have h : ContinuousOn ((fun p : (Pos [×j]→L[ℝ] ℝ) × (Pos →L[ℝ] Pos) =>
          kernelJetDeriv j p.1 p.2) ∘ (fun y : Pos =>
            (Φ y, fderiv ℝ (rieszKernel α) (x - y)))) {y : Pos | y ≠ x} :=
        Continuous.comp_continuousOn (continuous_kernelJetDeriv j) hpair
      simpa [Function.comp_def] using h
    have hs : MeasurableSet {y : Pos | y ≠ x} := isOpen_ne.measurableSet
    have hμ : (volume : Measure Pos) {y : Pos | y ≠ x}ᶜ = 0 := by
      have : {y : Pos | y ≠ x}ᶜ = {x} := by ext y; simp [eq_comm]
      rw [this]
      exact measure_singleton x
    exact aestronglyMeasurable_of_continuousOn_compl_null hcont hs hμ
  refine hb_int.mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
  calc ‖kernelJetDeriv j (Φ y) (fderiv ℝ (rieszKernel α) (x - y))‖
      ≤ ‖Φ y‖ * ‖fderiv ℝ (rieszKernel α) (x - y)‖ := norm_kernelJetDeriv_le _ _
    _ ≤ (C * Real.exp (-(c * ‖y‖))) * ‖fderiv ℝ (rieszKernel α) (x - y)‖ :=
        mul_le_mul_of_nonneg_right (hΦd y) (norm_nonneg _)
    _ = bound y := by simp only [bound]; ring

set_option maxHeartbeats 600000 in
lemma integrable_kernelJetDeriv_reg {α R : ℝ} (hα : 1 < α) (hR : 0 < R)
    {j : ℕ} {Φ : Pos → (Pos [×j]→L[ℝ] ℝ)} {C c : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c)
    (hΦc : Continuous Φ) (hΦd : ∀ y : Pos, ‖Φ y‖ ≤ C * Real.exp (-(c * ‖y‖))) (x : Pos) :
    Integrable (fun y : Pos => kernelJetDeriv j (Φ y) (fderiv ℝ (spRegKernel α R) (x - y)))
      volume := by
  let B : ℝ := spRkFarDerivC α hα * R ^ (-(1 + α))
  have hB0 : 0 ≤ B := mul_nonneg (spRkFarDerivC_spec α hα).1 (Real.rpow_nonneg hR.le _)
  have hΦint : Integrable Φ volume := by
    refine ((spExp_integrable_exp_neg_norm hc).const_mul C).mono' hΦc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hΦd y)
  have hfKc : Continuous (fun y : Pos => fderiv ℝ (spRegKernel α R) (x - y)) := by
    have h : Continuous (fderiv ℝ (spRegKernel α R)) :=
      (spRegKernel_contDiff (α := α) (R := R) hα).continuous_fderiv (by simp)
    exact h.comp (continuous_const.sub continuous_id)
  have hcont : Continuous (fun y : Pos =>
      kernelJetDeriv j (Φ y) (fderiv ℝ (spRegKernel α R) (x - y))) := by
    have hcomp : Continuous ((fun p : (Pos [×j]→L[ℝ] ℝ) × (Pos →L[ℝ] Pos) =>
        kernelJetDeriv j p.1 p.2) ∘ (fun y : Pos =>
          (Φ y, fderiv ℝ (spRegKernel α R) (x - y)))) :=
      (continuous_kernelJetDeriv j).comp (hΦc.prodMk hfKc)
    simpa [Function.comp_def] using hcomp
  have hmeas : AEStronglyMeasurable (fun y : Pos =>
      kernelJetDeriv j (Φ y) (fderiv ℝ (spRegKernel α R) (x - y))) volume :=
    aestronglyMeasurable_of_continuousOn_compl_null hcont.continuousOn MeasurableSet.univ
      (by simp)
  refine (hΦint.norm.mul_const B).mono' hmeas
    (Filter.Eventually.of_forall fun y => ?_)
  calc ‖kernelJetDeriv j (Φ y) (fderiv ℝ (spRegKernel α R) (x - y))‖
      ≤ ‖Φ y‖ * ‖fderiv ℝ (spRegKernel α R) (x - y)‖ := norm_kernelJetDeriv_le _ _
    _ ≤ ‖Φ y‖ * B :=
        mul_le_mul_of_nonneg_left (spRegKernel_fderiv_bound hα hR (x - y)) (norm_nonneg _)


end RieszChaos.I1

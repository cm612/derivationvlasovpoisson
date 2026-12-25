module

public import RepulsiveChaos.Stress.Rest.Growing.Chord
public import RepulsiveChaos.Stress.Chord.CorrectionDeriv
public import RepulsiveChaos.Stress.Pressure.PhysicalLine

/-! # Growing work: absolute continuity of the radial scalar `K = scalarK` (for `radial_ibp`, `G7`). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open StressChord

/-- The velocity Hessian is self-adjoint (Schwarz for the `C²` potential `v ↦ g(t,(z₁,v))`). -/
theorem velHess_inner_symm {g : ℝ × Phase → ℝ} (hg : ContDiff ℝ 1 g)
    (hG : ContDiff ℝ 1 (fun z : ℝ × Phase => velGrad g z.1 z.2)) (t : ℝ) (z : Phase) (a b : Pos) :
    inner ℝ a (velHess g t z b) = inner ℝ b (velHess g t z a) := by
  set φ : Pos → ℝ := fun v => g (t, (z.1, v)) with hφdef
  have hφ1 : ContDiff ℝ 1 φ := hg.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hslice : ContDiff ℝ 1 (fun w : Pos => velGrad g t (z.1, w)) :=
    hG.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hgrad : ∀ w : Pos, velGrad g t (z.1, w) = (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ φ w) :=
    fun w => rfl
  have hDφ : ∀ w : Pos, HasFDerivAt φ (fderiv ℝ φ w) w :=
    fun w => ((hφ1.differentiable (by norm_num)) w).hasFDerivAt
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ φ) z.2 := by
    have heq : fderiv ℝ φ = fun w => (InnerProductSpace.toDual ℝ Pos) (velGrad g t (z.1, w)) := by
      funext w
      rw [hgrad w, LinearIsometryEquiv.apply_symm_apply]
    rw [heq]
    exact ((InnerProductSpace.toDual ℝ Pos).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      hslice).contDiffAt
  have hC2 : ContDiffAt ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) φ z.2 := by
    rw [contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨fderiv ℝ φ, ⟨univ, univ_mem, fun w _ => hDφ w⟩, hfd⟩
  have hsymm := hC2.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)
  set D := fderiv ℝ (fderiv ℝ φ) z.2 with hD
  have hDfun : HasFDerivAt (fderiv ℝ φ) D z.2 :=
    ((hfd.differentiableAt (by norm_num)).hasFDerivAt)
  have hcomp : HasFDerivAt (fun w => (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ φ w))
      ((InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp D) z.2 :=
    ((InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).comp
      z.2 hDfun
  have hvH : ∀ c : Pos, velHess g t z c = (InnerProductSpace.toDual ℝ Pos).symm (D c) := by
    intro c
    have hfun : (fun w : Pos => velGrad g t (z.1, w)) = fun w => (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ φ w) :=
      funext fun w => hgrad w
    unfold velHess
    rw [hfun, hcomp.fderiv]
    rfl
  have hkey : ∀ x c : Pos, inner ℝ x ((InnerProductSpace.toDual ℝ Pos).symm (D c)) = D c x := by
    intro x c
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  rw [hvH b, hvH a, hkey, hkey]
  exact hsymm b a

/-- Pair state `(t, (x_i, x_j), (v_i, v_j))`. -/
abbrev PairState := ℝ × (Pos × Pos) × (Pos × Pos)

/-- `X / ‖X‖`; `relN a t i j = unitDir (relX a t i j)`. -/
noncomputable def unitDir (X : Pos) : Pos := ‖X‖⁻¹ • X

/-- Integrand of `hessNN` as a function of the pair state and of `u`. -/
noncomputable def phiF (g : ℝ × Phase → ℝ) (S : PairState) (u : ℝ) : ℝ :=
  inner ℝ (unitDir (S.2.1.1 - S.2.1.2))
    (velHess g S.1 (chord u S.2.1.1 S.2.1.2, chord u S.2.2.1 S.2.2.2) (unitDir (S.2.1.1 - S.2.1.2)))

/-- The open set where the two positions differ. -/
def pairOpen : Set PairState := {S | S.2.1.1 ≠ S.2.1.2}

theorem isOpen_pairOpen : IsOpen pairOpen :=
  isOpen_ne_fun (f := fun S : PairState => S.2.1.1) (g := fun S : PairState => S.2.1.2)
    (by fun_prop) (by fun_prop)

/-- `phiF` is `C¹` jointly in the state and `u`, where the positions differ. -/
theorem phiF_contDiffOn {g : ℝ × Phase → ℝ}
    (hH : ContDiff ℝ 1 (fun z : ℝ × Phase => velHess g z.1 z.2)) :
    ContDiffOn ℝ 1 (Function.uncurry (phiF g)) (pairOpen ×ˢ univ) := by
  rintro ⟨S, u⟩ ⟨hS, -⟩
  have hX : S.2.1.1 - S.2.1.2 ≠ 0 := sub_ne_zero.2 hS
  have hΓ : ContDiff ℝ 1 (fun q : PairState × ℝ =>
      ((q.1.1, (chord q.2 q.1.2.1.1 q.1.2.1.2, chord q.2 q.1.2.2.1 q.1.2.2.2)) : ℝ × Phase)) := by
    unfold chord; fun_prop
  have hHΓ : ContDiffAt ℝ 1 (fun q : PairState × ℝ => velHess g q.1.1
      (chord q.2 q.1.2.1.1 q.1.2.1.2, chord q.2 q.1.2.2.1 q.1.2.2.2)) (S, u) :=
    hH.contDiffAt.comp (S, u) hΓ.contDiffAt
  have hsub : ContDiffAt ℝ 1 (fun q : PairState × ℝ => q.1.2.1.1 - q.1.2.1.2) (S, u) :=
    (by fun_prop : ContDiff ℝ 1 (fun q : PairState × ℝ => q.1.2.1.1 - q.1.2.1.2)).contDiffAt
  have hn : ContDiffAt ℝ 1 (fun q : PairState × ℝ => ‖q.1.2.1.1 - q.1.2.1.2‖) (S, u) :=
    (contDiffAt_norm ℝ hX).comp (S, u) hsub
  have hinv : ContDiffAt ℝ 1 (fun q : PairState × ℝ => ‖q.1.2.1.1 - q.1.2.1.2‖⁻¹) (S, u) :=
    hn.inv (norm_ne_zero_iff.2 hX)
  have hunit : ContDiffAt ℝ 1 (fun q : PairState × ℝ => unitDir (q.1.2.1.1 - q.1.2.1.2)) (S, u) :=
    hinv.smul hsub
  have hfin : ContDiffAt ℝ 1 (fun q : PairState × ℝ => inner ℝ (unitDir (q.1.2.1.1 - q.1.2.1.2))
      (velHess g q.1.1 (chord q.2 q.1.2.1.1 q.1.2.1.2, chord q.2 q.1.2.2.1 q.1.2.2.2)
        (unitDir (q.1.2.1.1 - q.1.2.1.2)))) (S, u) :=
    ContDiffAt.inner ℝ hunit (hHΓ.clm_apply hunit)
  exact hfin.contDiffWithinAt

/-- The `u`-integral of `phiF` is `C¹` in the state on the open set. -/
theorem phi_integral_contDiffOn {g : ℝ × Phase → ℝ}
    (hH : ContDiff ℝ 1 (fun z : ℝ × Phase => velHess g z.1 z.2)) :
    ContDiffOn ℝ 1 (fun S : PairState => ∫ u in Icc (0 : ℝ) 1, phiF g S u) pairOpen :=
  ContDiffOn.parametric_integral (𝕜 := ℝ) isOpen_pairOpen isCompact_Icc (n := 1) subset_rfl
    ((phiF_contDiffOn hH).mono (prod_mono subset_rfl (subset_univ _))) (by simp)

/-- Derivative of the norm `‖f σ‖` along a differentiable path with `f τ ≠ 0`. -/
theorem norm_hasDerivAt {f : ℝ → Pos} {f' : Pos} {τ : ℝ} (hf : HasDerivAt f f' τ) (h0 : f τ ≠ 0) :
    HasDerivAt (fun σ => ‖f σ‖) (inner ℝ (f τ) f' / ‖f τ‖) τ := by
  have hr0 : ‖f τ‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h2 : HasDerivAt (fun σ => ‖f σ‖ ^ 2) (2 * inner ℝ (f τ) f') τ := by
    have h := hf.inner ℝ hf
    convert h using 1
    · funext σ
      rw [real_inner_self_eq_norm_sq]
    · rw [real_inner_comm]
      ring
  have h3 := h2.sqrt (pow_ne_zero 2 hr0)
  have hval : (2 * inner ℝ (f τ) f') / (2 * √(‖f τ‖ ^ 2)) = inner ℝ (f τ) f' / ‖f τ‖ := by
    rw [Real.sqrt_sq (norm_nonneg _)]
    field_simp
  rw [hval] at h3
  convert h3 using 1
  funext σ
  rw [Real.sqrt_sq (norm_nonneg _)]

/-- Derivative of the unit direction `f/‖f‖` along a differentiable path `f` with `f τ ≠ 0`. -/
theorem unitDir_hasDerivAt {f : ℝ → Pos} {f' : Pos} {τ : ℝ} (hf : HasDerivAt f f' τ) (h0 : f τ ≠ 0) :
    HasDerivAt (fun σ => unitDir (f σ))
      (‖f τ‖⁻¹ • (f' - inner ℝ (unitDir (f τ)) f' • unitDir (f τ))) τ := by
  have hr0 : ‖f τ‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h2 : HasDerivAt (fun σ => ‖f σ‖ ^ 2) (2 * inner ℝ (f τ) f') τ := by
    have h := hf.inner ℝ hf
    convert h using 1
    · funext σ
      rw [real_inner_self_eq_norm_sq]
    · rw [real_inner_comm]
      ring
  have hsq : HasDerivAt (fun σ => ‖f σ‖) (inner ℝ (f τ) f' / ‖f τ‖) τ := by
    have h3 := h2.sqrt (pow_ne_zero 2 hr0)
    have hval : (2 * inner ℝ (f τ) f') / (2 * √(‖f τ‖ ^ 2)) = inner ℝ (f τ) f' / ‖f τ‖ := by
      rw [Real.sqrt_sq (norm_nonneg _)]
      field_simp
    rw [hval] at h3
    convert h3 using 1
    funext σ
    rw [Real.sqrt_sq (norm_nonneg _)]
  have hinv := hsq.inv hr0
  have hprod := hinv.smul hf
  have e : (fun σ => unitDir (f σ)) = (fun σ => ‖f σ‖)⁻¹ • f := by
    funext σ
    simp [unitDir]
  rw [e]
  convert hprod using 1
  simp only [unitDir, real_inner_smul_left, smul_sub, smul_smul, Pi.inv_apply]
  module

/-- Symmetry of the perpendicular part: `⟨c(W - ⟨n,W⟩n), Y⟩ = ⟨Y, c(W - ⟨W,n⟩n)⟩`. -/
theorem inner_perp_pair (c : ℝ) (n W Y : Pos) :
    inner ℝ (c • (W - inner ℝ n W • n)) Y = inner ℝ Y (c • (W - inner ℝ W n • n)) := by
  simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right]
  rw [real_inner_comm W Y, real_inner_comm n W, real_inner_comm n Y]

/-- Derivative of `σ ↦ phiF g (σ, (x_i σ, x_j σ), (v_i σ, v_j σ)) u` at a point where the positions differ:
the `scalarKDeriv` integrand. -/
theorem phiF_hasDerivAt {g : ℝ × Phase → ℝ} (hg : ContDiff ℝ 1 g)
    (hG : ContDiff ℝ 1 (fun z : ℝ × Phase => velGrad g z.1 z.2))
    (hH : ContDiff ℝ 1 (fun z : ℝ × Phase => velHess g z.1 z.2)) {u τ : ℝ}
    {xi xj vi vj : ℝ → Pos} {Vi Vj Ai Aj : Pos}
    (hxi : HasDerivAt xi Vi τ) (hxj : HasDerivAt xj Vj τ) (hvi : HasDerivAt vi Ai τ)
    (hvj : HasDerivAt vj Aj τ) (hX : xi τ - xj τ ≠ 0) :
    HasDerivAt (fun σ => phiF g (σ, (xi σ, xj σ), (vi σ, vj σ)) u)
      (inner ℝ (unitDir (xi τ - xj τ))
          (fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (τ, (chord u (xi τ) (xj τ), chord u (vi τ) (vj τ)))
            (1, (chord u Vi Vj, chord u Ai Aj)) (unitDir (xi τ - xj τ))) +
        2 * inner ℝ (velHess g τ (chord u (xi τ) (xj τ), chord u (vi τ) (vj τ)) (unitDir (xi τ - xj τ)))
          (‖xi τ - xj τ‖⁻¹ • (Vi - Vj - inner ℝ (Vi - Vj) (unitDir (xi τ - xj τ)) • unitDir (xi τ - xj τ)))) τ := by
  set X : ℝ → Pos := fun σ => xi σ - xj σ with hXdef
  set Z : ℝ → Phase := fun σ => (chord u (xi σ) (xj σ), chord u (vi σ) (vj σ)) with hZdef
  have hXd : HasDerivAt X (Vi - Vj) τ := hxi.sub hxj
  have hn := unitDir_hasDerivAt hXd hX
  have hchord : ∀ (x y : ℝ → Pos) (x' y' : Pos), HasDerivAt x x' τ → HasDerivAt y y' τ →
      HasDerivAt (fun σ => chord u (x σ) (y σ)) (chord u x' y') τ := by
    intro x y x' y' hx hy
    unfold chord
    exact (hy.const_smul (1 - u)).add (hx.const_smul u)
  have hZd : HasDerivAt Z (chord u Vi Vj, chord u Ai Aj) τ :=
    (hchord xi xj Vi Vj hxi hxj).prodMk (hchord vi vj Ai Aj hvi hvj)
  have hcurve : HasDerivAt (fun σ => ((σ, Z σ) : ℝ × Phase)) (1, (chord u Vi Vj, chord u Ai Aj)) τ :=
    (hasDerivAt_id τ).prodMk hZd
  have hHd : DifferentiableAt ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (τ, Z τ) :=
    (hH.differentiable (by norm_num)) _
  have hΦ := hHd.hasFDerivAt.comp_hasDerivAt τ hcurve
  have hΦn := hΦ.clm_apply hn
  have hXne : X τ ≠ 0 := hX
  have hfin := hn.inner ℝ hΦn
  have hsy := velHess_inner_symm hg hG τ (Z τ) (unitDir (X τ))
    (‖X τ‖⁻¹ • (Vi - Vj - inner ℝ (unitDir (X τ)) (Vi - Vj) • unitDir (X τ)))
  convert hfin using 1
  · rfl
  · simp only [hXdef, hZdef, Function.comp_apply] at hsy ⊢
    simp only [inner_add_right]
    rw [hsy, inner_perp_pair]
    ring


/-- The pair state along a time path. -/
noncomputable def stateOf {n : ℕ} (a : StressPaths n) (t : ℝ) (i j : Fin n) : PairState :=
  (t, (a.x t i, a.x t j), (a.v t i, a.v t j))

theorem hessNN_eq_phiF {n : ℕ} (g : ℝ × Phase → ℝ) (a : StressPaths n) (t : ℝ) (i j : Fin n) (u : ℝ) :
    hessNN g a t i j u = phiF g (stateOf a t i j) u := rfl

/-- Path regularity of positions and velocities with the unscaled time (`H = 1`). -/
theorem path_one {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) (k : Fin n) :
    AbsolutelyContinuousOnInterval (fun τ => a.v τ k) 0 p.T ∧
    (∀ᵐ τ, τ ∈ Ioo 0 p.T → HasDerivAt (fun τ => a.v τ k) (dimAccel p a τ k) τ) ∧
    AbsolutelyContinuousOnInterval (fun τ => a.x τ k) 0 p.T ∧
    (∀ τ ∈ Ioo 0 p.T, HasDerivAt (fun τ => a.x τ k) (a.v τ k) τ) := by
  have hp1 : speedScale p 1 := pressure_speed_one p ha.valid
  have hT : p.T ∈ Icc 0 p.T := ⟨ha.valid.2.2.1, le_rfl⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := path_regularity p a ha hp1 hT k
  simp only [one_mul, div_one, scaledV, scaledAccel, inv_one, one_smul, one_pow] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem ac_id_interval {T : ℝ} : AbsolutelyContinuousOnInterval (fun τ : ℝ => τ) 0 T :=
  LipschitzOnWith.absolutelyContinuousOnInterval (K := 1) LipschitzWith.id.lipschitzOnWith

theorem state_ac {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) (i j : Fin n) :
    AbsolutelyContinuousOnInterval (fun τ => stateOf a τ i j) 0 p.T := by
  obtain ⟨hvi, -, hxi, -⟩ := path_one a ha i
  obtain ⟨hvj, -, hxj, -⟩ := path_one a ha j
  have hT : (0:ℝ) ≤ p.T := ha.valid.2.2.1
  exact ac_prod hT (ac_id_interval (T := p.T)) (ac_prod hT (ac_prod hT hxi hxj) (ac_prod hT hvi hvj))

theorem state_mem {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) (i j : Fin n)
    (hij : i ≠ j) {τ : ℝ} (hτ : τ ∈ Icc 0 p.T) : stateOf a τ i j ∈ pairOpen := by
  have h := ha.distinct τ hτ i j hij
  have hX : a.x τ i - a.x τ j ≠ 0 := by
    intro h0
    simp only [relR, relX, h0, norm_zero] at h
    exact lt_irrefl _ h
  exact sub_ne_zero.1 hX

theorem fderiv_slice_eq {F : PairState × ℝ → ℝ} {S : PairState} {u : ℝ}
    (hF : DifferentiableAt ℝ F (S, u)) :
    fderiv ℝ (fun S' => F (S', u)) S = (fderiv ℝ F (S, u)).comp (ContinuousLinearMap.inl ℝ PairState ℝ) := by
  have h1 : HasFDerivAt (fun S' : PairState => (S', u)) (ContinuousLinearMap.inl ℝ PairState ℝ) S :=
    hasFDerivAt_prodMk_left S u
  exact (hF.hasFDerivAt.comp S h1).fderiv

theorem slice_differentiableAt {F : PairState × ℝ → ℝ} {S : PairState} {u : ℝ}
    (hF : DifferentiableAt ℝ F (S, u)) : DifferentiableAt ℝ (fun S' => F (S', u)) S :=
  hF.comp S (differentiableAt_id.prodMk (differentiableAt_const u))

/-- The slice derivatives of `phiF` depend continuously on `u`, at a fixed state in `pairOpen`. -/
theorem slice_fderiv_continuousOn {g : ℝ × Phase → ℝ}
    (hH : ContDiff ℝ 1 (fun z : ℝ × Phase => velHess g z.1 z.2)) {S : PairState} (hS : S ∈ pairOpen) :
    ContinuousOn (fun u : ℝ => fderiv ℝ (fun S' => phiF g S' u) S) univ := by
  have hF := phiF_contDiffOn hH
  have hc : ContinuousOn (fderiv ℝ (Function.uncurry (phiF g))) (pairOpen ×ˢ univ) :=
    hF.continuousOn_fderiv_of_isOpen (isOpen_pairOpen.prod isOpen_univ) le_rfl
  have hmap : ContinuousOn (fun u : ℝ => fderiv ℝ (Function.uncurry (phiF g)) (S, u)) univ := by
    refine hc.comp (continuous_const.prodMk continuous_id).continuousOn ?_
    intro u _
    exact ⟨hS, mem_univ _⟩
  have heq : (fun u : ℝ => fderiv ℝ (fun S' => phiF g S' u) S) =
      fun u => (fderiv ℝ (Function.uncurry (phiF g)) (S, u)).comp (ContinuousLinearMap.inl ℝ PairState ℝ) := by
    funext u
    have hd : DifferentiableAt ℝ (Function.uncurry (phiF g)) (S, u) :=
      ((hF.differentiableOn (by norm_num)).differentiableAt
        ((isOpen_pairOpen.prod isOpen_univ).mem_nhds ⟨hS, mem_univ _⟩))
    exact fderiv_slice_eq (F := Function.uncurry (phiF g)) hd
  rw [heq]
  exact hmap.clm_comp continuousOn_const

/-- (G7 input) `K = scalarK g a · i j` is absolutely continuous on `[0,T]`, with a.e. derivative `scalarKDeriv`. -/
theorem scalarK_ac_deriv {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) {Cs : ℝ}
    (g : ℝ × Phase → ℝ) (hg : StressScore p Cs g) (i j : Fin n) (hij : i ≠ j) :
    AbsolutelyContinuousOnInterval (fun τ => scalarK g a τ i j) 0 p.T ∧
    ∀ᵐ τ, τ ∈ Ioo 0 p.T → HasDerivAt (fun τ => scalarK g a τ i j) (scalarKDeriv p g a τ i j) τ := by
  have hT : (0:ℝ) ≤ p.T := ha.valid.2.2.1
  have hg1 : ContDiff ℝ 1 g := hg.1
  have hG : ContDiff ℝ 1 (fun z : ℝ × Phase => velGrad g z.1 z.2) := hg.2.1
  have hH : ContDiff ℝ 1 (fun z : ℝ × Phase => velHess g z.1 z.2) := hg.2.2.1
  have hI_ac : AbsolutelyContinuousOnInterval (fun τ => ∫ u in Icc (0:ℝ) 1, phiF g (stateOf a τ i j) u) 0 p.T :=
    ac_comp_contDiffOn isOpen_pairOpen (phi_integral_contDiffOn hH) hT (state_ac a ha i j)
      (fun τ hτ => state_mem a ha i j hij hτ)
  have hp : ContDiff ℝ 1 stressPsi := stressPsi_facts.1.of_le (by simp)
  obtain ⟨hvi, hvi', hxi, hxi'⟩ := path_one a ha i
  obtain ⟨hvj, hvj', hxj, hxj'⟩ := path_one a ha j
  have hW : AbsolutelyContinuousOnInterval (fun τ => relV a τ i j) 0 p.T := hvi.sub hvj
  have hψ_ac : AbsolutelyContinuousOnInterval (fun τ => stressPsi (relV a τ i j)) 0 p.T :=
    ac_comp_contDiffOn isOpen_univ hp.contDiffOn hT hW (fun _ _ => mem_univ _)
  refine ⟨hψ_ac.mul hI_ac, ?_⟩
  filter_upwards [hvi', hvj'] with τ hvi0 hvj0 hτ
  have hvi_d : HasDerivAt (fun σ => a.v σ i) (dimAccel p a τ i) τ := hvi0 hτ
  have hvj_d : HasDerivAt (fun σ => a.v σ j) (dimAccel p a τ j) τ := hvj0 hτ
  have hτc : τ ∈ Icc 0 p.T := Ioo_subset_Icc_self hτ
  have hmem : stateOf a τ i j ∈ pairOpen := state_mem a ha i j hij hτc
  have hX : a.x τ i - a.x τ j ≠ 0 := sub_ne_zero.2 hmem
  have hxi_d : HasDerivAt (fun σ => a.x σ i) (a.v τ i) τ := hxi' τ hτ
  have hxj_d : HasDerivAt (fun σ => a.x σ j) (a.v τ j) τ := hxj' τ hτ
  have hS : HasDerivAt (fun σ => stateOf a σ i j)
      (1, ((a.v τ i, a.v τ j), (dimAccel p a τ i, dimAccel p a τ j))) τ :=
    (hasDerivAt_id' τ).prodMk ((hxi_d.prodMk hxj_d).prodMk (hvi_d.prodMk hvj_d))
  have hF := phiF_contDiffOn hH
  have hL : ∀ u : ℝ, HasDerivAt (fun σ => phiF g (stateOf a σ i j) u)
      (fderiv ℝ (fun S' => phiF g S' u) (stateOf a τ i j)
        (1, ((a.v τ i, a.v τ j), (dimAccel p a τ i, dimAccel p a τ j)))) τ := by
    intro u
    have hdu : DifferentiableAt ℝ (Function.uncurry (phiF g)) (stateOf a τ i j, u) :=
      ((hF.differentiableOn (by norm_num)).differentiableAt
        ((isOpen_pairOpen.prod isOpen_univ).mem_nhds ⟨hmem, mem_univ _⟩))
    exact (slice_differentiableAt hdu).hasFDerivAt.comp_hasDerivAt τ hS
  have hval : ∀ u : ℝ, fderiv ℝ (fun S' => phiF g S' u) (stateOf a τ i j)
      (1, ((a.v τ i, a.v τ j), (dimAccel p a τ i, dimAccel p a τ j))) =
      inner ℝ (unitDir (a.x τ i - a.x τ j))
          (fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (τ, (chord u (a.x τ i) (a.x τ j), chord u (a.v τ i) (a.v τ j)))
            (1, (chord u (a.v τ i) (a.v τ j), chord u (dimAccel p a τ i) (dimAccel p a τ j)))
            (unitDir (a.x τ i - a.x τ j))) +
        2 * inner ℝ (velHess g τ (chord u (a.x τ i) (a.x τ j), chord u (a.v τ i) (a.v τ j)) (unitDir (a.x τ i - a.x τ j)))
          (‖a.x τ i - a.x τ j‖⁻¹ • (a.v τ i - a.v τ j -
            inner ℝ (a.v τ i - a.v τ j) (unitDir (a.x τ i - a.x τ j)) • unitDir (a.x τ i - a.x τ j))) := by
    intro u
    exact (hL u).unique (phiF_hasDerivAt hg1 hG hH hxi_d hxj_d hvi_d hvj_d hX)
  have hF_int : HasFDerivAt (fun S' => ∫ u in Icc (0:ℝ) 1, phiF g S' u)
      (∫ u in Icc (0:ℝ) 1, fderiv ℝ (fun S' => phiF g S' u) (stateOf a τ i j)) (stateOf a τ i j) :=
    hasFDerivAt_integral_of_contDiffOn (μ := volume) (u := pairOpen) (isOpen_pairOpen.mem_nhds hmem)
      isCompact_Icc (by simp [Real.volume_Icc]) subset_rfl
      (hF.mono (prod_mono subset_rfl (subset_univ _)))
  have hint_L : IntegrableOn (fun u => fderiv ℝ (fun S' => phiF g S' u) (stateOf a τ i j)) (Icc 0 1) :=
    ((slice_fderiv_continuousOn hH hmem).mono (subset_univ _)).integrableOn_compact isCompact_Icc
  have hcomb := hF_int.comp_hasDerivAt τ hS
  rw [ContinuousLinearMap.integral_apply hint_L] at hcomb
  have hint_eq : ∫ u in Icc (0:ℝ) 1, fderiv ℝ (fun S' => phiF g S' u) (stateOf a τ i j)
      (1, ((a.v τ i, a.v τ j), (dimAccel p a τ i, dimAccel p a τ j))) =
      ∫ u in Icc (0:ℝ) 1, (inner ℝ (unitDir (a.x τ i - a.x τ j))
          (fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (τ, (chord u (a.x τ i) (a.x τ j), chord u (a.v τ i) (a.v τ j)))
            (1, (chord u (a.v τ i) (a.v τ j), chord u (dimAccel p a τ i) (dimAccel p a τ j)))
            (unitDir (a.x τ i - a.x τ j))) +
        2 * inner ℝ (velHess g τ (chord u (a.x τ i) (a.x τ j), chord u (a.v τ i) (a.v τ j)) (unitDir (a.x τ i - a.x τ j)))
          (‖a.x τ i - a.x τ j‖⁻¹ • (a.v τ i - a.v τ j -
            inner ℝ (a.v τ i - a.v τ j) (unitDir (a.x τ i - a.x τ j)) • unitDir (a.x τ i - a.x τ j)))) :=
    setIntegral_congr_fun measurableSet_Icc (fun u _ => hval u)
  have hψ' : HasDerivAt (fun σ => stressPsi (relV a σ i j))
      (fderiv ℝ stressPsi (relV a τ i j) (dimAccel p a τ i - dimAccel p a τ j)) τ :=
    ((hp.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt τ (hvi_d.sub hvj_d)
  have hK := hψ'.mul hcomb
  refine hK.congr_deriv ?_
  rw [hint_eq]
  unfold scalarKDeriv
  rfl

end RepulsiveChaos

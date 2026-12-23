module

public import VPFPChaos.Limit.Kernel
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Oddness of the potential and of the kernel

Off the periods, the potential is even, `g (-x) = g x`, and the kernel is odd, `K (-x) = -K x`.
On `ℝ³` this follows from `g = ε c / |x|`. On the torus the odd part
`u x = g x - g (-x)` (extended by `0` on the lattice) is periodic, `C²` and harmonic off the
lattice. A divergence-theorem argument on the unit cube shows that `∇u = 0`, so `u` is constant
and `u 0 = 0`. The constancy argument is in `VPFPChaos.Oddness`.

Main declarations: `g_neg`, `K_neg`.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Set Metric Filter Topology

namespace VPFPChaos.Oddness

/-- The coordinate map `ℝ³ → Pos` as a continuous linear map. -/
noncomputable def T : (Fin 3 → ℝ) →L[ℝ] Pos :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) ≃L[ℝ] Pos).toContinuousLinearMap

theorem T_basis (i : Fin 3) : T (Pi.single i 1) = EuclideanSpace.basisFun (Fin 3) ℝ i := by
  ext j
  simp [T, EuclideanSpace.basisFun_apply]

theorem lap_eq_sum_basis (F : Pos → ℝ) (x : Pos) :
    Laplacian.laplacian F x = ∑ i : Fin 3, iteratedFDeriv ℝ 2 F x
      ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i] :=
  congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis F
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x

theorem lapV_eq (F : Pos → ℝ) (hF : ContDiff ℝ 2 F) (y : Fin 3 → ℝ) :
    ∑ i : Fin 3, fderiv ℝ (fderiv ℝ (F ∘ T)) y (Pi.single i 1) (Pi.single i 1)
      = Laplacian.laplacian F (T y) := by
  rw [lap_eq_sum_basis]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : iteratedFDeriv ℝ 2 (F ∘ T) y = (iteratedFDeriv ℝ 2 F (T y)).compContinuousLinearMap
      fun _ => T :=
    ContinuousLinearMap.iteratedFDeriv_comp_right T hF y (i := 2) (by norm_num)
  have e1 : iteratedFDeriv ℝ 2 (F ∘ T) y ![Pi.single i 1, Pi.single i 1]
      = iteratedFDeriv ℝ 2 F (T y) ![T (Pi.single i 1), T (Pi.single i 1)] := by
    rw [hc]
    show iteratedFDeriv ℝ 2 F (T y) (fun j => T (![Pi.single i 1, Pi.single i 1] j))
      = iteratedFDeriv ℝ 2 F (T y) ![T (Pi.single i 1), T (Pi.single i 1)]
    congr 1
    ext j
    fin_cases j <;> rfl
  rw [T_basis] at e1
  rw [iteratedFDeriv_two_apply] at e1
  simpa using e1

theorem fderiv_periodic {U : (Fin 3 → ℝ) → ℝ} (m : Fin 3 → ℝ) (hper : ∀ z, U (z + m) = U z)
    (y : Fin 3 → ℝ) : fderiv ℝ U (y + m) = fderiv ℝ U y := by
  have hf : (fun z => U (z + m)) = U := funext hper
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := U) (x := y) m
  rw [hf] at h
  exact h.symm

theorem hasFDerivAt_flux {U : (Fin 3 → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) (y : Fin 3 → ℝ) :
    HasFDerivAt (fun z : Fin 3 → ℝ => fun i => U z * fderiv ℝ U z (Pi.single i 1))
      (ContinuousLinearMap.pi fun i => U y • (fderiv ℝ (fderiv ℝ U) y).flip (Pi.single i 1)
        + fderiv ℝ U y (Pi.single i 1) • fderiv ℝ U y) y := by
  refine (hasFDerivAt_pi).2 fun i => ?_
  have hD : Differentiable ℝ (fderiv ℝ U) := (hU.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : HasFDerivAt U (fderiv ℝ U y) y := (hU.differentiable (by norm_num) y).hasFDerivAt
  have h2 : HasFDerivAt (fun z => fderiv ℝ U z (Pi.single i 1))
      ((fderiv ℝ (fderiv ℝ U) y).flip (Pi.single i 1)) y := by
    have := (hD y).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i 1) y)
    convert this using 1
    ext v
    simp
  exact h1.mul h2

theorem integrand_eq {U : (Fin 3 → ℝ) → ℝ} (y : Fin 3 → ℝ) :
    ∑ i : Fin 3, (ContinuousLinearMap.pi fun j => U y • (fderiv ℝ (fderiv ℝ U) y).flip (Pi.single j 1)
        + fderiv ℝ U y (Pi.single j 1) • fderiv ℝ U y) (Pi.single i 1) i
      = ∑ i : Fin 3, (fderiv ℝ U y (Pi.single i 1)) ^ 2
        + U y * ∑ i : Fin 3, fderiv ℝ (fderiv ℝ U) y (Pi.single i 1) (Pi.single i 1) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ContinuousLinearMap.pi_apply, ContinuousLinearMap.flip_apply, sq]
  ring


/-- The lower corner of the cube `[-1/2, 1/2]³`. -/
noncomputable def cubeA : Fin 3 → ℝ := fun _ => -(1/2)

/-- The upper corner of the cube `[-1/2, 1/2]³`. -/
noncomputable def cubeB : Fin 3 → ℝ := fun _ => 1/2

theorem cubeA_le : cubeA ≤ cubeB := fun _ => by norm_num [cubeA, cubeB]

theorem insertNth_add_single (i : Fin 3) (c : ℝ) (x : Fin 2 → ℝ) :
    Fin.insertNth (α := fun _ => ℝ) i (c + 1) x = Fin.insertNth (α := fun _ => ℝ) i c x + Pi.single i 1 := by
  ext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · simp
  · simp [Fin.insertNth_apply_succAbove, Pi.single_apply, Fin.succAbove_ne]

/-- The flux `z ↦ (U z ∂_i U z)_i`. -/
noncomputable def flux (U : (Fin 3 → ℝ) → ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => U z * fderiv ℝ U z (Pi.single i 1)

/-- Opposite faces of the cube carry the same flux by periodicity. -/
theorem face_eq {U : (Fin 3 → ℝ) → ℝ} (hU : ContDiff ℝ 2 U)
    (hper : ∀ z i, U (z + Pi.single i 1) = U z) (i : Fin 3) (x : Fin 2 → ℝ) :
    flux U (Fin.insertNth (α := fun _ => ℝ) i (cubeB i) x) i
      = flux U (Fin.insertNth (α := fun _ => ℝ) i (cubeA i) x) i := by
  have hBA : cubeB i = cubeA i + 1 := by simp [cubeA, cubeB]; norm_num
  rw [hBA, insertNth_add_single]
  simp only [flux]
  rw [hper _ i, fderiv_periodic (Pi.single i 1) (fun z => hper z i)]

/-- The energy density `|∇U|²`. -/
noncomputable def Gsq (U : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ U y (Pi.single i 1)) ^ 2

/-- The Laplacian term `U ΔU`. -/
noncomputable def Hlap (U : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  U y * ∑ i : Fin 3, fderiv ℝ (fderiv ℝ U) y (Pi.single i 1) (Pi.single i 1)

theorem continuous_GH {U : (Fin 3 → ℝ) → ℝ} (hU : ContDiff ℝ 2 U) :
    Continuous (Gsq U) ∧ Continuous (Hlap U) := by
  have hc1 : Continuous (fderiv ℝ U) := hU.continuous_fderiv (by norm_num)
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ U)) :=
    ((hU.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))
  constructor
  · unfold Gsq
    exact continuous_finsetSum _ fun i _ =>
      ((hc1.clm_apply continuous_const).pow 2)
  · unfold Hlap
    refine hU.continuous.mul (continuous_finsetSum _ fun i _ => ?_)
    exact (hc2.clm_apply continuous_const).clm_apply continuous_const

/-- The derivative of the flux. -/
noncomputable def fluxD (U : (Fin 3 → ℝ) → ℝ) (y : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun j => U y • (fderiv ℝ (fderiv ℝ U) y).flip (Pi.single j 1)
    + fderiv ℝ U y (Pi.single j 1) • fderiv ℝ U y

theorem integrand_eq' {U : (Fin 3 → ℝ) → ℝ} (y : Fin 3 → ℝ) :
    ∑ i : Fin 3, fluxD U y (Pi.single i 1) i = Gsq U y + Hlap U y := by
  unfold fluxD
  rw [integrand_eq]
  rfl

/-- The energy integral over the open cube controls a ball around each point. -/
theorem Gsq_zero_of_int {G : (Fin 3 → ℝ) → ℝ} (hG : Continuous G) (hG0 : ∀ y, 0 ≤ G y)
    (hint : ∫ y in Icc cubeA cubeB, G y = 0) {y : Fin 3 → ℝ}
    (hy : y ∈ univ.pi fun i => Ioo (cubeA i) (cubeB i)) : G y = 0 := by
  by_contra hne
  have hpos : 0 < G y := lt_of_le_of_ne (hG0 y) (Ne.symm hne)
  have hP : IsOpen (univ.pi fun i => Ioo (cubeA i) (cubeB i)) :=
    isOpen_set_pi finite_univ fun i _ => isOpen_Ioo
  obtain ⟨δ1, hδ1, hball1⟩ := Metric.isOpen_iff.1 hP y hy
  have hev : ∀ᶠ z in 𝓝 y, G y / 2 < G z := (hG.tendsto y).eventually (lt_mem_nhds (by linarith))
  obtain ⟨δ2, hδ2, hball2⟩ := Metric.eventually_nhds_iff.1 hev
  have hδ : 0 < min δ1 δ2 := lt_min hδ1 hδ2
  have hsub : ball y (min δ1 δ2) ⊆ Icc cubeA cubeB := fun z hz => by
    have hz' := hball1 (mem_ball.2 (lt_of_lt_of_le (mem_ball.1 hz) (min_le_left _ _)))
    exact ⟨fun i => (hz' i (mem_univ i)).1.le, fun i => (hz' i (mem_univ i)).2.le⟩
  have hlarge : ∀ z ∈ ball y (min δ1 δ2), G y / 2 ≤ G z := fun z hz =>
    (hball2 (lt_of_lt_of_le (mem_ball.1 hz) (min_le_right _ _))).le
  have hIcc : IntegrableOn G (Icc cubeA cubeB) := hG.integrableOn_Icc
  have h1 : ∫ z in ball y (min δ1 δ2), G z ≤ ∫ z in Icc cubeA cubeB, G z :=
    setIntegral_mono_set hIcc (ae_restrict_of_ae (ae_of_all _ hG0)) (ae_of_all _ fun x hx => hsub hx)
  have h2 : volume.real (ball y (min δ1 δ2)) • (G y / 2) ≤ ∫ z in ball y (min δ1 δ2), G z :=
    setIntegral_ge_of_const_le measurableSet_ball (measure_ball_lt_top).ne hlarge
      (hIcc.mono_set hsub)
  have hvol : 0 < volume.real (ball y (min δ1 δ2)) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume y hδ).ne' measure_ball_lt_top.ne
  rw [smul_eq_mul] at h2
  have := mul_pos hvol (show 0 < G y / 2 by linarith)
  linarith


/-- The energy integral over the cube vanishes for a periodic `C²` function whose Laplacian
vanishes off a countable set. -/
theorem int_Gsq_zero {U : (Fin 3 → ℝ) → ℝ} (hU : ContDiff ℝ 2 U)
    (hper : ∀ z i, U (z + Pi.single i 1) = U z) (S : Set (Fin 3 → ℝ)) (hS : S.Countable)
    (hlap : ∀ y ∉ S, ∑ i : Fin 3, fderiv ℝ (fderiv ℝ U) y (Pi.single i 1) (Pi.single i 1) = 0) :
    ∫ y in Icc cubeA cubeB, Gsq U y = 0 := by
  obtain ⟨hGc, hHc⟩ := continuous_GH hU
  have hcont : ContinuousOn (flux U) (Icc cubeA cubeB) :=
    (continuous_iff_continuousAt.2 fun y => (hasFDerivAt_flux hU y).continuousAt).continuousOn
  have hd : ∀ x ∈ (univ.pi fun i => Ioo (cubeA i) (cubeB i)) \ (∅ : Set (Fin 3 → ℝ)),
      HasFDerivAt (flux U) (fluxD U x) x := fun x _ => hasFDerivAt_flux hU x
  have hint : IntegrableOn (fun x => ∑ i : Fin 3, fluxD U x (Pi.single i 1) i) (Icc cubeA cubeB) := by
    have : (fun x => ∑ i : Fin 3, fluxD U x (Pi.single i 1) i) = fun x => Gsq U x + Hlap U x :=
      funext integrand_eq'
    rw [this]
    exact (hGc.add hHc).integrableOn_Icc
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable (n := 2) cubeA cubeB cubeA_le
    (flux U) (fluxD U) ∅ countable_empty hcont hd hint
  have hface : ∑ i : Fin 3,
      ((∫ x : Fin 2 → ℝ in Icc (cubeA ∘ i.succAbove) (cubeB ∘ i.succAbove),
          flux U (Fin.insertNth (α := fun _ => ℝ) i (cubeB i) x) i)
        - ∫ x : Fin 2 → ℝ in Icc (cubeA ∘ i.succAbove) (cubeB ∘ i.succAbove),
          flux U (Fin.insertNth (α := fun _ => ℝ) i (cubeA i) x) i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [face_eq hU hper i, sub_self]
  have key : ∫ x in Icc cubeA cubeB, ∑ i : Fin 3, fluxD U x (Pi.single i 1) i = 0 :=
    hdiv.trans hface
  simp only [integrand_eq'] at key
  rw [integral_add hGc.integrableOn_Icc hHc.integrableOn_Icc] at key
  have hH0 : ∫ y in Icc cubeA cubeB, Hlap U y = 0 := by
    have hae : Hlap U =ᵐ[volume.restrict (Icc cubeA cubeB)] fun _ => 0 := by
      filter_upwards [ae_restrict_of_ae (hS.ae_notMem volume)] with y hy
      simp [Hlap, hlap y hy]
    rw [integral_congr_ae hae]
    simp
  linarith [hH0, key]


/-- A linear map on `ℝ³` vanishing on the basis vanishes. -/
theorem fderiv_zero_of_basis {U : (Fin 3 → ℝ) → ℝ} (y : Fin 3 → ℝ)
    (h : ∀ i : Fin 3, fderiv ℝ U y (Pi.single i 1) = 0) : fderiv ℝ U y = 0 := by
  ext v
  have hv : v = ∑ i : Fin 3, v i • (Pi.single i 1 : Fin 3 → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  simp [map_smul, h]

theorem single_int (i : Fin 3) : ∀ j, ∃ n : ℤ, (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j = n := by
  intro j
  refine ⟨if j = i then 1 else 0, ?_⟩
  by_cases h : j = i <;> simp [Pi.single_apply, h]

/-- The derivative vanishes on the closed cube, once it vanishes on the open cube. -/
theorem fderiv_zero_cube {U : (Fin 3 → ℝ) → ℝ} (hU : ContDiff ℝ 2 U)
    (hG : ∀ y ∈ univ.pi (fun i => Ioo (cubeA i) (cubeB i)), Gsq U y = 0) :
    ∀ y ∈ Icc cubeA cubeB, fderiv ℝ U y = 0 := by
  have hc1 : Continuous (fderiv ℝ U) := hU.continuous_fderiv (by norm_num)
  have hP0 : univ.pi (fun i => Ioo (cubeA i) (cubeB i)) ⊆ {y | fderiv ℝ U y = 0} := by
    intro y hy
    have hsq := hG y hy
    unfold Gsq at hsq
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ (fderiv ℝ U y (Pi.single i 1)) ^ 2 :=
      fun i _ => sq_nonneg _
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsq
    refine fderiv_zero_of_basis y fun i => ?_
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (hz i (Finset.mem_univ i))
  have hne : ∀ i : Fin 3, cubeA i ≠ cubeB i := fun i => by simp only [cubeA, cubeB]; norm_num
  have hcl : closure (univ.pi fun i => Ioo (cubeA i) (cubeB i)) = Icc cubeA cubeB := by
    rw [closure_pi_set]
    have : ∀ i, closure (Ioo (cubeA i) (cubeB i)) = Icc (cubeA i) (cubeB i) :=
      fun i => closure_Ioo (hne i)
    simp only [this]
    exact pi_univ_Icc _ _
  have hZ : Icc cubeA cubeB ⊆ {y | fderiv ℝ U y = 0} := by
    rw [← hcl]
    exact closure_minimal hP0 (isClosed_eq hc1 continuous_const)
  exact fun y hy => hZ hy

/-- A `C²` function on `ℝ³` which is periodic under integer translations and has zero
Laplacian off a countable set is constant. -/
theorem const_of_periodic_lap {U : (Fin 3 → ℝ) → ℝ} (hU : ContDiff ℝ 2 U)
    (hper : ∀ z (m : Fin 3 → ℝ), (∀ i, ∃ n : ℤ, m i = n) → U (z + m) = U z)
    (S : Set (Fin 3 → ℝ)) (hS : S.Countable)
    (hlap : ∀ y ∉ S, ∑ i : Fin 3, fderiv ℝ (fderiv ℝ U) y (Pi.single i 1) (Pi.single i 1) = 0)
    (y z : Fin 3 → ℝ) : U y = U z := by
  have hint := int_Gsq_zero hU (fun w i => hper w (Pi.single i 1) (single_int i)) S hS hlap
  have hcube := fderiv_zero_cube hU (fun y hy => Gsq_zero_of_int
    (continuous_GH hU).1 (fun w => Finset.sum_nonneg fun i _ => sq_nonneg _) hint hy)
  have hall : ∀ w, fderiv ℝ U w = 0 := by
    intro w
    obtain ⟨m, hm⟩ : ∃ m : Fin 3 → ℝ, ∀ i, m i = ⌊w i + 1/2⌋ := ⟨fun i => ⌊w i + 1/2⌋, fun i => rfl⟩
    have hmint : ∀ i, ∃ n : ℤ, m i = n := fun i => ⟨_, hm i⟩
    have hzmem : w - m ∈ Icc cubeA cubeB := by
      refine ⟨fun j => ?_, fun j => ?_⟩
      · show -(1/2 : ℝ) ≤ (w - m) j
        rw [Pi.sub_apply, hm j]
        linarith [Int.floor_le (w j + 1/2)]
      · show (w - m) j ≤ (1/2 : ℝ)
        rw [Pi.sub_apply, hm j]
        linarith [Int.lt_floor_add_one (w j + 1/2)]
    have h := fderiv_periodic m (fun q => hper q m hmint) (w - m)
    rw [sub_add_cancel] at h
    rw [h]
    exact hcube _ hzmem
  exact is_const_of_fderiv_eq_zero (hU.differentiable (by norm_num)) (fun w => hall w) y z


/-- The Laplacian of `y ↦ F (-y)` at `x`, when `F` is smooth on an open set containing `-x`. -/
theorem lap_comp_neg_at {F : Pos → ℝ} {s : Set Pos} (hs : IsOpen s) (hF : ContDiffOn ℝ 2 F s)
    {x : Pos} (hx : -x ∈ s) :
    Laplacian.laplacian (fun y => F (-y)) x = Laplacian.laplacian F (-x) := by
  let N : Pos →L[ℝ] Pos := -ContinuousLinearMap.id ℝ Pos
  have hN : ∀ y, N y = -y := fun y => by simp [N]
  have hxN : N x ∈ s := by rw [hN]; exact hx
  have hx' : x ∈ N ⁻¹' s := hxN
  have hcomp := ContinuousLinearMap.iteratedFDerivWithin_comp_right N hF hs.uniqueDiffOn
    (hs.preimage N.continuous).uniqueDiffOn hxN (i := 2) le_rfl
  have hfun : (fun y => F (-y)) = F ∘ N := funext fun y => by simp [N]
  rw [lap_eq_sum_basis, lap_eq_sum_basis, hfun]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← iteratedFDerivWithin_of_isOpen 2 (hs.preimage N.continuous) hx', hcomp,
    iteratedFDerivWithin_of_isOpen 2 hs hxN, hN]
  change iteratedFDeriv ℝ 2 F (-x) (fun k => N (![EuclideanSpace.basisFun (Fin 3) ℝ i,
    EuclideanSpace.basisFun (Fin 3) ℝ i] k)) = iteratedFDeriv ℝ 2 F (-x)
    ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i]
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp [hN]


theorem lattice_isClosed : IsClosed Geometry.lattice := by
  have h : Geometry.lattice = ⋂ i : Fin 3, (fun y : Pos => y i) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext y
    simp only [Geometry.lattice, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_range]
    exact forall_congr' fun i => exists_congr fun n => eq_comm
  rw [h]
  exact isClosed_iInter fun i => Real.isClosed_range_intCast.preimage (by fun_prop)

theorem lattice_add' {x m : Pos} (hx : x ∈ Geometry.lattice) (hm : m ∈ Geometry.lattice) :
    x + m ∈ Geometry.lattice := by
  have hx' : ∀ i, ∃ n : ℤ, x i = n := hx
  have hm' : ∀ i, ∃ n : ℤ, m i = n := hm
  show ∀ i, ∃ n : ℤ, (x + m) i = n
  intro i
  obtain ⟨n, hn⟩ := hx' i
  obtain ⟨k, hk⟩ := hm' i
  exact ⟨n + k, by rw [PiLp.add_apply, hn, hk]; push_cast; ring⟩

theorem lattice_neg' {x : Pos} (hx : x ∈ Geometry.lattice) : -x ∈ Geometry.lattice := by
  have hx' : ∀ i, ∃ n : ℤ, x i = n := hx
  show ∀ i, ∃ n : ℤ, (-x) i = n
  intro i
  obtain ⟨n, hn⟩ := hx' i
  exact ⟨-n, by rw [PiLp.neg_apply, hn]; push_cast; ring⟩

theorem lattice_of_add_left {a b : Pos} (ha : a ∈ Geometry.lattice) (h : a + b ∈ Geometry.lattice) :
    b ∈ Geometry.lattice := by
  have h2 := lattice_add' h (lattice_neg' ha)
  rwa [show a + b + -a = b by abel] at h2

theorem lattice_of_add_right {a b : Pos} (hb : b ∈ Geometry.lattice) (h : a + b ∈ Geometry.lattice) :
    a ∈ Geometry.lattice := by
  have h2 := lattice_add' h (lattice_neg' hb)
  rwa [show a + b + -b = a by abel] at h2

theorem geom_cases (G : Geometry) : G = .whole ∨ G = .torus := by
  cases G <;> simp

theorem periods_isClosed (I : Interaction) : IsClosed I.geom.periods := by
  rcases geom_cases I.geom with hG | hG
  · rw [hG]; exact isClosed_singleton
  · rw [hG]; exact lattice_isClosed

theorem neg_not_mem_periods (I : Interaction) {x : Pos} (hx : x ∉ I.geom.periods) :
    -x ∉ I.geom.periods := by
  rcases geom_cases I.geom with hG | hG
  · rw [hG] at hx ⊢
    intro h
    apply hx
    simp only [Geometry.periods, Set.mem_singleton_iff] at h ⊢
    exact neg_eq_zero.1 h
  · rw [hG] at hx ⊢
    intro h
    apply hx
    have h' : -x ∈ Geometry.lattice := h
    have h2 := lattice_neg' h'
    rwa [neg_neg] at h2

/-- The odd part `u x = g x - g (-x)` off the lattice, extended by `0` on the lattice. -/
noncomputable def oddPart (I : Interaction) (x : Pos) : ℝ :=
  (Geometry.lattice)ᶜ.indicator (fun y => I.g y - I.g (-y)) x

theorem oddPart_of_mem (I : Interaction) {x : Pos} (hx : x ∈ Geometry.lattice) :
    oddPart I x = 0 :=
  Set.indicator_of_notMem (fun h => (Set.mem_compl_iff _ _).1 h hx) _

theorem oddPart_of_not_mem (I : Interaction) {x : Pos} (hx : x ∉ Geometry.lattice) :
    oddPart I x = I.g x - I.g (-x) :=
  Set.indicator_of_mem ((Set.mem_compl_iff _ _).2 hx) _

theorem g_contDiffOn (I : Interaction) (hG : I.geom = .torus) :
    ContDiffOn ℝ 2 I.g (Geometry.lattice)ᶜ := by
  have h := I.g_smooth
  rw [hG] at h
  exact h.of_le (by simp)

theorem g_contDiffAt (I : Interaction) (hG : I.geom = .torus) {x : Pos} (hx : x ∉ Geometry.lattice) :
    ContDiffAt ℝ 2 I.g x :=
  (g_contDiffOn I hG).contDiffAt (lattice_isClosed.isOpen_compl.mem_nhds hx)

theorem oddPart_add_mem (I : Interaction) (hG : I.geom = .torus) {x m : Pos}
    (hm : m ∈ Geometry.lattice) : oddPart I (x + m) = oddPart I x := by
  by_cases hx : x ∈ Geometry.lattice
  · rw [oddPart_of_mem I hx, oddPart_of_mem I (lattice_add' hx hm)]
  · have hxm : x + m ∉ Geometry.lattice := fun h => hx (lattice_of_add_right hm h)
    rw [oddPart_of_not_mem I hxm, oddPart_of_not_mem I hx, I.g_periodic hG x m hm]
    rw [show -(x + m) = -x + -m by abel, I.g_periodic hG (-x) (-m) (lattice_neg' hm)]

theorem oddPart_contDiffAt_of_not_mem (I : Interaction) (hG : I.geom = .torus) {x : Pos}
    (hx : x ∉ Geometry.lattice) : ContDiffAt ℝ 2 (oddPart I) x := by
  have hev : oddPart I =ᶠ[𝓝 x] fun y => I.g y - I.g (-y) := by
    filter_upwards [lattice_isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact oddPart_of_not_mem I hy
  have hnx : -x ∉ Geometry.lattice := fun h => hx (by simpa using lattice_neg' h)
  have hg2 : ContDiffAt ℝ 2 (fun y => I.g (-y)) x :=
    (g_contDiffAt I hG hnx).comp x (by fun_prop)
  exact ((g_contDiffAt I hG hx).sub hg2).congr_of_eventuallyEq hev


theorem lap_oddPart_of_not_mem (I : Interaction) (hG : I.geom = .torus) {x : Pos}
    (hx : x ∉ Geometry.lattice) : Laplacian.laplacian (oddPart I) x = 0 := by
  have hev : oddPart I =ᶠ[𝓝 x] fun y => I.g y - I.g (-y) := by
    filter_upwards [lattice_isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact oddPart_of_not_mem I hy
  have hnx : -x ∉ Geometry.lattice := fun h => hx (by simpa using lattice_neg' h)
  have hg2 : ContDiffAt ℝ 2 (fun y => I.g (-y)) x :=
    (g_contDiffAt I hG hnx).comp x (by fun_prop)
  have hsub : Laplacian.laplacian (fun y => I.g y - I.g (-y)) x
      = Laplacian.laplacian I.g x - Laplacian.laplacian (fun y => I.g (-y)) x :=
    ContDiffAt.laplacian_sub (g_contDiffAt I hG hx) hg2
  have hcomp : Laplacian.laplacian (fun y => I.g (-y)) x = Laplacian.laplacian I.g (-x) :=
    lap_comp_neg_at lattice_isClosed.isOpen_compl (g_contDiffOn I hG) hnx
  rw [(InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds, hsub, hcomp,
    I.g_laplacian hG x hx, I.g_laplacian hG (-x) hnx, sub_self]

theorem oddPart_contDiffAt_of_mem (I : Interaction) (hG : I.geom = .torus) {x : Pos}
    (hx : x ∈ Geometry.lattice) : ContDiffAt ℝ 2 (oddPart I) x := by
  obtain ⟨r, hr, h, hhC, hform⟩ := I.g_singular hG
  have hrpos : 0 < min r 1 := lt_min hr zero_lt_one
  have hloc : ∀ y : Pos, ‖y‖ < min r 1 → oddPart I (x + y) = h y - h (-y) := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      simp [oddPart_of_mem I hx]
    · have hyr : ‖y‖ < r := lt_of_lt_of_le hy (min_le_left _ _)
      have hy1 : ‖y‖ < 1 := lt_of_lt_of_le hy (min_le_right _ _)
      have hnot : x + y ∉ Geometry.lattice := fun h' =>
        hy0 (lattice_eq_zero_of_norm_lt_one (lattice_of_add_left hx h') hy1)
      have h1 : I.g (x + y) = I.g y := by
        rw [add_comm]; exact I.g_periodic hG y x hx
      have h2 : I.g (-(x + y)) = I.g (-y) := by
        rw [show -(x + y) = -y + -x by abel]
        exact I.g_periodic hG (-y) (-x) (lattice_neg' hx)
      rw [oddPart_of_not_mem I hnot, h1, h2]
      rw [hform y (mem_ball_zero_iff.2 hyr) hy0,
        hform (-y) (by rw [mem_ball_zero_iff, norm_neg]; exact hyr) (neg_ne_zero.2 hy0), norm_neg]
      ring
  have hev : oddPart I =ᶠ[𝓝 x] fun z => h (z - x) - h (-(z - x)) := by
    filter_upwards [Metric.ball_mem_nhds x hrpos] with z hz
    have hzd : ‖z - x‖ < min r 1 := by
      rw [← dist_eq_norm]; exact mem_ball.1 hz
    have := hloc (z - x) hzd
    simpa using this
  have hh0 : ContDiffAt ℝ 2 h 0 := (hhC.contDiffAt (Metric.ball_mem_nhds 0 hr)).of_le (by simp)
  have hA : ContDiffAt ℝ 2 (fun z => h (z - x)) x := by
    have h0 : ContDiffAt ℝ 2 h (x - x) := by rw [sub_self]; exact hh0
    have hf : ContDiffAt ℝ 2 (fun z : Pos => z - x) x := by fun_prop
    exact ContDiffAt.comp (f := fun z : Pos => z - x) x h0 hf
  have hB : ContDiffAt ℝ 2 (fun z => h (-(z - x))) x := by
    have h0 : ContDiffAt ℝ 2 h (-(x - x)) := by rw [sub_self, neg_zero]; exact hh0
    have hf : ContDiffAt ℝ 2 (fun z : Pos => -(z - x)) x := by fun_prop
    exact ContDiffAt.comp (f := fun z : Pos => -(z - x)) x h0 hf
  exact (hA.sub hB).congr_of_eventuallyEq hev

theorem oddPart_contDiff (I : Interaction) (hG : I.geom = .torus) : ContDiff ℝ 2 (oddPart I) :=
  contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ Geometry.lattice
    · exact oddPart_contDiffAt_of_mem I hG hx
    · exact oddPart_contDiffAt_of_not_mem I hG hx

theorem T_equiv (y : Fin 3 → ℝ) : (EuclideanSpace.equiv (Fin 3) ℝ) (T y) = y :=
  (EuclideanSpace.equiv (Fin 3) ℝ).apply_symm_apply y

theorem T_equiv_symm (x : Pos) : T ((EuclideanSpace.equiv (Fin 3) ℝ) x) = x :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm_apply_apply x

theorem zero_mem_lattice : (0 : Pos) ∈ Geometry.lattice := fun i => ⟨0, by simp⟩

/-- The odd part vanishes on the torus: a periodic harmonic function is constant. -/
theorem oddPart_eq_zero (I : Interaction) (hG : I.geom = .torus) (x : Pos) : oddPart I x = 0 := by
  have hoC := oddPart_contDiff I hG
  have hper : ∀ z (m : Fin 3 → ℝ), (∀ i, ∃ n : ℤ, m i = n) →
      (fun y => oddPart I (T y)) (z + m) = (fun y => oddPart I (T y)) z := by
    intro z m hm
    have hTm : T m ∈ Geometry.lattice := by
      show ∀ i, ∃ n : ℤ, T m i = n
      intro i
      obtain ⟨n, hn⟩ := hm i
      exact ⟨n, by simp [T, hn]⟩
    show oddPart I (T (z + m)) = oddPart I (T z)
    rw [map_add, oddPart_add_mem I hG hTm]
  have hS : (EuclideanSpace.equiv (Fin 3) ℝ '' Geometry.lattice).Countable :=
    (periods_countable Geometry.torus).image _
  have hlap : ∀ y ∉ (EuclideanSpace.equiv (Fin 3) ℝ '' Geometry.lattice),
      ∑ i : Fin 3, fderiv ℝ (fderiv ℝ (fun y => oddPart I (T y))) y (Pi.single i 1) (Pi.single i 1)
        = 0 := by
    intro y hy
    have hTy : T y ∉ Geometry.lattice := fun h => hy ⟨T y, h, T_equiv y⟩
    have hL := lapV_eq (oddPart I) hoC y
    rw [lap_oddPart_of_not_mem I hG hTy] at hL
    exact hL
  have hconst := const_of_periodic_lap (U := fun y => oddPart I (T y))
    (hoC.comp T.contDiff) hper _ hS hlap (EuclideanSpace.equiv (Fin 3) ℝ x) 0
  have hconst' : oddPart I (T ((EuclideanSpace.equiv (Fin 3) ℝ) x)) = oddPart I (T 0) := hconst
  rw [T_equiv_symm, map_zero] at hconst'
  rw [hconst']
  exact oddPart_of_mem I zero_mem_lattice

end VPFPChaos.Oddness

namespace VPFPChaos

open Oddness

/-- The potential is even off the periods. -/
theorem g_neg (I : Interaction) {x : Pos} (hx : x ∉ I.geom.periods) : I.g (-x) = I.g x := by
  rcases geom_cases I.geom with hG | hG
  · rw [hG] at hx
    have hx0 : x ≠ 0 := fun h => hx (by simp [Geometry.periods, h])
    rw [I.g_whole hG (-x) (neg_ne_zero.2 hx0), I.g_whole hG x hx0, norm_neg]
  · rw [hG] at hx
    have h0 := oddPart_eq_zero I hG x
    rw [oddPart_of_not_mem I hx, sub_eq_zero] at h0
    exact h0.symm

/-- The kernel is odd off the periods. -/
theorem K_neg (I : Interaction) {x : Pos} (hx : x ∉ I.geom.periods) : I.K (-x) = -I.K x := by
  have hnx := neg_not_mem_periods I hx
  have hev : (fun y => I.g (-y)) =ᶠ[𝓝 x] I.g := by
    filter_upwards [(periods_isClosed I).isOpen_compl.mem_nhds hx] with y hy
    exact g_neg I hy
  have hdiff : DifferentiableAt ℝ I.g (-x) :=
    (I.g_smooth.contDiffAt ((periods_isClosed I).isOpen_compl.mem_nhds hnx)).differentiableAt
      (by simp)
  have hcomp : HasFDerivAt (fun y : Pos => I.g (-y)) (-(fderiv ℝ I.g (-x))) x := by
    have h1 : HasFDerivAt I.g (fderiv ℝ I.g (-x)) (-x) := hdiff.hasFDerivAt
    have h2 : HasFDerivAt (fun y : Pos => -y) (-ContinuousLinearMap.id ℝ Pos) x :=
      (hasFDerivAt_id x).neg
    have h3 := h1.comp x h2
    have heq : (fderiv ℝ I.g (-x)).comp (-ContinuousLinearMap.id ℝ Pos)
        = -(fderiv ℝ I.g (-x)) := by
      ext v
      simp
    rw [heq] at h3
    exact h3
  have hfd' : fderiv ℝ I.g x = -(fderiv ℝ I.g (-x)) := hev.fderiv_eq.symm.trans hcomp.fderiv
  have hgrad : gradient I.g x = -gradient I.g (-x) := by
    unfold gradient
    rw [hfd', map_neg]
  rw [I.K_eq (-x) hnx, I.K_eq x hx, neg_neg, hgrad]

end VPFPChaos

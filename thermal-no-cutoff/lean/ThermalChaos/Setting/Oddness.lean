module

public import ThermalChaos.Setting.Geometry
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Oddness helpers: divergence-theorem energy identity and constancy of periodic harmonic functions

Part E (`ThermalChaos`) copy of Part C `VPFPChaos/Setting/Oddness.lean` (read-only source, 555 lines).
Namespace `VPFPChaos.Oddness` changed to `ThermalChaos.Oddness`; Part C's `open CoulombCutoff` and
`Interaction`-dependent declarations are left out (they are the odd-part and kernel-oddness
statements `oddPart*`, `lap_oddPart_of_not_mem`, `oddPart_eq_zero`, `g_neg`, `K_neg`, `lattice_*`, `geom_cases`,
`periods_isClosed`, `neg_not_mem_periods`, `g_contDiffOn`, `g_contDiffAt`, `T_equiv*`, `zero_mem_lattice`).
`lap_comp_neg_at` is also not copied here (not needed by the Part E GB block listed below).
Part C `Geometry.lattice` is Part E `lattice`; `Pos` is the Part E abbreviation of `CoulombCutoff.Pos`.

Declarations copied (Part C names kept, same proofs): `T`, `T_basis`, `lap_eq_sum_basis`, `lapV_eq`,
`fderiv_periodic`, `hasFDerivAt_flux`, `integrand_eq`, `cubeA`, `cubeB`, `cubeA_le`, `insertNth_add_single`,
`flux`, `face_eq`, `Gsq`, `Hlap`, `continuous_GH`, `fluxD`, `integrand_eq'`, `Gsq_zero_of_int`, `int_Gsq_zero`,
`fderiv_zero_of_basis`, `single_int`, `fderiv_zero_cube`, `const_of_periodic_lap`.

Used by the Part E plan: `const_of_periodic_lap` (GB6, GE4), `int_Gsq_zero` (GB2 model), `Gsq_zero_of_int`
(GB6), `lap_eq_sum_basis` (GB1).
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology

namespace ThermalChaos.Oddness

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



end ThermalChaos.Oddness

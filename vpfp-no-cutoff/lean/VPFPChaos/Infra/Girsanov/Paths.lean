module

public import VPFPChaos.Infra.Girsanov.Mesh
public import VPFPChaos.Infra.Girsanov.Interp
public import VPFPChaos.Infra.Girsanov.Prog

/-!
# Comparison paths for the Girsanov entropy bound

Blueprint `harness/blueprint/GIRSANOV.md`, sections G7-G9 (definitions only).

* `shiftZero w`: the noise path `w - w(0)`, which starts at `0`. The map `w ↦ shiftZero w` is
  continuous, and the one-particle map composed with it is jointly continuous, hence measurable
  (`measurable_onePathS`). This replaces `onePath` by a measurable version that agrees with it
  on noises vanishing at `0` (`onePathS_of_zero`).
* `driftPath δ p i`: the drifted noise `w_i + ∫_0^· δ_i` of a bounded measurable drift
  (`continuous_driftPath_aux`, `driftPath_apply`, `measurable_driftPath`).
* `compPaths`: the comparison paths `Z̃_i = Ψ(z_i(0), w_i + ∫δ_i)` of the blueprint, and
  `compPathsM`, the measurable version; they agree almost surely (`compPaths_ae_eq`), since the
  noises vanish at `0` almost surely (`ae_zero_samp`).
* `interp_zero`: the piecewise linear interpolation vanishes at time `0` (for every step vector),
  so `onePath` and its shifted version agree on interpolated noises.

Main declarations: `shiftZero`, `measurable_onePathS`, `driftPath`, `driftPath_apply`,
`measurable_driftPath`, `compPaths`, `compPathsM`, `measurable_compPathsM`, `compPaths_ae_eq`,
`interp_zero`.
-/

@[expose] public section

namespace VPFPChaos.Girsanov

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set VPFPChaos.Dynkin
open scoped NNReal ENNReal

/-! ### Shifted noise paths -/

section shift

/-- The noise path `w` shifted by its value at time `0`, so that it starts at `0`. -/
noncomputable def shiftZero (w : C(ℝ≥0, Pos)) : C(ℝ≥0, Pos) :=
  w - ContinuousMap.const _ (w 0)

/-- The shifted path vanishes at time `0`. -/
theorem shiftZero_zero (w : C(ℝ≥0, Pos)) : shiftZero w 0 = 0 := by
  simp [shiftZero]

/-- A path already vanishing at `0` is unchanged by `shiftZero`. -/
theorem shiftZero_of_zero {w : C(ℝ≥0, Pos)} (hw : w 0 = 0) : shiftZero w = w := by
  ext s
  simp [shiftZero, hw]

/-- The shift is continuous on the path space. -/
theorem continuous_shiftZero : Continuous (shiftZero : C(ℝ≥0, Pos) → C(ℝ≥0, Pos)) :=
  continuous_id.sub (ContinuousMap.continuous_const'.comp (continuous_eval_const (0 : ℝ≥0)))

/-- The one-particle map with shifted noise is jointly measurable on all of `Phase × C(ℝ≥0,Pos)`:
it is continuous, because `onePath` is continuous on the closed set of noises vanishing at `0`
(`VPFPChaos.onePath_continuousOn`) and the shift takes values in that set. -/
theorem measurable_onePathS (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) :
    Measurable fun q : Phase × C(ℝ≥0, Pos) => onePath I T E q.1 (shiftZero q.2) := by
  have hc : Continuous fun q : Phase × C(ℝ≥0, Pos) => (q.1, shiftZero q.2) :=
    continuous_fst.prodMk (continuous_shiftZero.comp continuous_snd)
  exact ((VPFPChaos.onePath_continuousOn (I := I) T hF).comp_continuous hc
    (fun q => ⟨mem_univ _, shiftZero_zero _⟩)).measurable

/-- For noises vanishing at `0` the shifted one-particle map is the one-particle map. -/
theorem onePathS_of_zero (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos) (z : Phase)
    {w : C(ℝ≥0, Pos)} (hw : w 0 = 0) :
    onePath I T E z (shiftZero w) = onePath I T E z w := by
  rw [shiftZero_of_zero hw]

end shift

/-! ### The piecewise linear interpolation at time `0` -/

section interpZero

variable {N : ℕ}

/-- The interpolated path starts at `0`, for every choice of steps. -/
theorem interp_zero (T : ℝ≥0) (n : ℕ) (y : Fin n → Fin N → Pos) (i : Fin N) :
    interp T n y i 0 = 0 := by
  show ∑ m : Fin n, (max 0 (min 1 ((((0 : ℝ≥0) : ℝ) - ((mesh 0 T n m : ℝ≥0) : ℝ)) /
    ((T / n : ℝ≥0) : ℝ)))) • y m i = 0
  refine Finset.sum_eq_zero fun m _ => ?_
  have h1 : (((0 : ℝ≥0) : ℝ) - ((mesh 0 T n m : ℝ≥0) : ℝ)) ≤ 0 := by
    simp only [NNReal.coe_zero, zero_sub, neg_nonpos]
    exact NNReal.coe_nonneg _
  have h2 : (((0 : ℝ≥0) : ℝ) - ((mesh 0 T n m : ℝ≥0) : ℝ)) / ((T / n : ℝ≥0) : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg h1 (NNReal.coe_nonneg _)
  rw [min_eq_right (h2.trans zero_le_one), max_eq_left h2, zero_smul]

end interpZero

/-! ### The drifted noise -/

section drift

variable {U : Type*} [MeasurableSpace U] {N : ℕ}

/-- The drifted noise path is continuous for a jointly measurable bounded drift: the primitive
of a bounded measurable function is continuous. -/
theorem continuous_driftPath_aux {δ : ℝ≥0 → Samp U N → Fin N → Pos} {Cδ : ℝ}
    (hδ : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ)
    (p : Samp U N) (i : Fin N) :
    Continuous fun s : ℝ≥0 => p.2 i s + ∫ u in (0 : ℝ)..(s : ℝ), δ u.toNNReal p i := by
  have hm : Measurable fun u : ℝ => δ u.toNNReal p i :=
    ((measurable_pi_apply i).comp hδ).comp (measurable_real_toNNReal.prodMk measurable_const)
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => δ u.toNNReal p i) volume a b := by
    intro a b
    refine ⟨?_, ?_⟩ <;>
    exact Measure.integrableOn_of_bounded (M := Cδ) measure_Ioc_lt_top.ne
      hm.aestronglyMeasurable (ae_of_all _ fun u => hb _ _ _)
  exact (p.2 i).continuous.add
    ((intervalIntegral.continuous_primitive hint 0).comp NNReal.continuous_coe)

open Classical in
/-- The drifted noise `w_i + ∫_0^· δ_i` (a continuous path; the fallback `w_i` is never used
for bounded measurable `δ`, see `continuous_driftPath_aux`). -/
noncomputable def driftPath (δ : ℝ≥0 → Samp U N → Fin N → Pos) (p : Samp U N) (i : Fin N) :
    C(ℝ≥0, Pos) :=
  if h : Continuous fun s : ℝ≥0 => p.2 i s + ∫ u in (0 : ℝ)..(s : ℝ), δ u.toNNReal p i
  then ⟨_, h⟩ else p.2 i

/-- Formula for the drifted noise, for a bounded jointly measurable drift. -/
theorem driftPath_apply {δ : ℝ≥0 → Samp U N → Fin N → Pos} {Cδ : ℝ}
    (hδ : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ)
    (p : Samp U N) (i : Fin N) :
    ∀ s, driftPath δ p i s = p.2 i s + ∫ u in (0 : ℝ)..(s : ℝ), δ u.toNNReal p i := by
  intro s
  unfold driftPath
  rw [dif_pos (continuous_driftPath_aux hδ hb p i)]
  rfl

/-- The drifted noise vanishes at `0` when the noise does. -/
theorem driftPath_zero {δ : ℝ≥0 → Samp U N → Fin N → Pos} {Cδ : ℝ}
    (hδ : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ)
    (p : Samp U N) (i : Fin N) : driftPath δ p i 0 = p.2 i 0 := by
  rw [driftPath_apply hδ hb]
  simp

/-- Joint measurability of the drifted noise in the sample point. -/
theorem measurable_driftPath {δ : ℝ≥0 → Samp U N → Fin N → Pos} {Cδ : ℝ}
    (hδ : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ)
    (i : Fin N) : Measurable fun p : Samp U N => driftPath δ p i := by
  refine ContinuousMap.measurable_iff_eval.2 fun s => ?_
  simp only [driftPath_apply hδ hb _ i]
  have hF : StronglyMeasurable fun q : Samp U N × ℝ => δ q.2.toNNReal q.1 i :=
    (((measurable_pi_apply i).comp hδ).comp
      (measurable_real_toNNReal.comp measurable_snd |>.prodMk measurable_fst)).stronglyMeasurable
  have hint : Measurable fun p : Samp U N => ∫ u in (0 : ℝ)..(s : ℝ), δ u.toNNReal p i := by
    simp_rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg s)]
    exact (hF.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) (s : ℝ)))).measurable
  exact ((ContinuousMap.measurable_eval s).comp ((measurable_pi_apply i).comp measurable_snd)).add
    hint

end drift

/-! ### Comparison paths -/

section compPaths

variable {U : Type*} [MeasurableSpace U] {N : ℕ} {ν : Measure U} [IsProbabilityMeasure ν]
  {W : Measure C(ℝ≥0, Pos)}

/-- The comparison paths of paper L752-790: `Z̃_i = Ψ(z_i(0), w_i + ∫ δ_i)`. -/
noncomputable def compPaths (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos) (z0 : U → Config N)
    (δ : ℝ≥0 → Samp U N → Fin N → Pos) (p : Samp U N) :
    Fin N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) :=
  fun i => onePath I T E (z0 p.1 i) (driftPath δ p i)

/-- The measurable version of `compPaths`: the noise is shifted to start at `0`. It agrees with
`compPaths` wherever the noises vanish at `0`, which is almost surely. -/
noncomputable def compPathsM (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos) (z0 : U → Config N)
    (δ : ℝ≥0 → Samp U N → Fin N → Pos) (p : Samp U N) :
    Fin N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) :=
  fun i => onePath I T E (z0 p.1 i) (shiftZero (driftPath δ p i))

/-- The compositions of `compPathsM` are measurable. -/
theorem measurable_compPathsM (I : Interaction) {T : ℝ≥0} {E : ℝ → Pos → Pos} {ℓ : ℝ → ℝ}
    (hF : OneField (T : ℝ) E ℓ) (z0 : U → Config N) (hz0 : Measurable z0)
    {δ : ℝ≥0 → Samp U N → Fin N → Pos} {Cδ : ℝ}
    (hδ : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ) :
    Measurable (compPathsM I T E z0 δ) := by
  refine measurable_pi_iff.2 fun i => ?_
  exact (measurable_onePathS I hF).comp
    (((measurable_pi_apply i).comp (hz0.comp measurable_fst)).prodMk
      ((measurable_driftPath hδ hb i).comp measurable_id))

/-- Almost every sample point has noises vanishing at time `0`. -/
theorem ae_zero_samp (hW : IsWienerMeasure W) :
    ∀ᵐ p ∂(Pr (N := N) ν W), ∀ i, p.2 i 0 = 0 := by
  haveI := hW.isProbabilityMeasure
  have h1 : ∀ᵐ w ∂(Measure.pi fun _ : Fin N => W), ∀ i, w i 0 = 0 := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => W) i).ae
      (wiener_ae_zero hW)
  exact (Measure.quasiMeasurePreserving_snd (μ := ν)
    (ν := Measure.pi fun _ : Fin N => W)).ae h1

/-- The comparison paths agree with their measurable version almost surely. -/
theorem compPaths_ae_eq (hW : IsWienerMeasure W) (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos)
    (z0 : U → Config N) {δ : ℝ≥0 → Samp U N → Fin N → Pos} {Cδ : ℝ}
    (hδ : Measurable fun q : ℝ≥0 × Samp U N => δ q.1 q.2) (hb : ∀ u p i, ‖δ u p i‖ ≤ Cδ) :
    compPaths I T E z0 δ =ᵐ[Pr ν W] compPathsM I T E z0 δ := by
  filter_upwards [ae_zero_samp (ν := ν) hW] with p hp
  funext i
  unfold compPaths compPathsM
  rw [shiftZero_of_zero (by rw [driftPath_zero hδ hb]; exact hp i)]

end compPaths

end VPFPChaos.Girsanov

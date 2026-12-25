module

public import ChaosF.Gen.KernelVel
public import RepulsiveChaos.Likelihood.Outer.A04

/-! # Part F, general velocity field: absolute rows of the exterior force (version of `Outer/A04.lean`)

The constants of `gen_outer_centred_rows` are `10 Cs A`, `D = 8 Cs^2 (16 M J + 9 A^2)`, `8 Cs τ^-2` (old: `4 C A`,
`8 C^2 (16 M J + A^2)`, `4 C τ^-2`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter RepulsiveChaos

/-- Integrating a bounded function of position under the mark law equals
integration against the spatial marginal. -/
theorem gen_outer_mark_spatial {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (g : Pos → ℝ) (hg : Measurable g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) :
    (∫ z, g z.1 ∂markLaw f t) = ∫ y, CoulombCutoff.spatialDensity f t y * g y := by
  have hfm : Integrable (f t) (volume : Measure Phase) := (hf.probability t ht).1
  have hint : Integrable (fun z : Phase => f t z * g z.1) (volume : Measure Phase) := by
    refine Integrable.mono' (hfm.mul_const M) ((gen_dens_contDiff hf ht).continuous.aestronglyMeasurable.mul
      (hg.comp measurable_fst).aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hf.positive t ht z).le]
    exact mul_le_mul_of_nonneg_left (hM _) (hf.positive t ht z).le
  rw [gen_markLaw_integral_eq hf ht (fun z => g z.1), Measure.volume_eq_prod,
    integral_prod _ (by rwa [Measure.volume_eq_prod] at hint)]
  congr 1
  funext y
  unfold CoulombCutoff.spatialDensity
  change (∫ v : Pos, f t (y,v) * g y) = (∫ v : Pos, f t (y,v)) * g y
  rw [integral_mul_const]

/-- Uniform first/second absolute moment estimates for the exterior force,
by the Coulomb near/far split and a rescaled integrable fourth-power majorant. -/
theorem gen_outer_force_rows {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {δ σ : ℝ} {N : ℕ} {χ : ℝ → ℝ} (hχ : RadialCutoff χ)
    (hN : 1 ≤ N) (hσ : 0 < σ) (hσ' : σ < 1) :
    let τ := avgTau δ N
    let K := outerForce χ δ σ N
    let M := |C| * (∫ v : Pos, Real.exp (-(c*‖v‖)))
    let J := ∫ w : Pos, (1+‖w‖)^(-(4:ℝ))
    ∀ x, (∫ z, ‖K (x-z.1)‖ ∂markLaw f t) ≤ 4*Real.pi*M+1 ∧
      (∫ z, ‖K (x-z.1)‖^2 ∂markLaw f t) ≤ 16*M*J/τ := by
  dsimp only
  let τ := avgTau δ N
  let K := outerForce χ δ σ N
  let M := |C| * (∫ v : Pos, Real.exp (-(c*‖v‖)))
  let J := ∫ w : Pos, (1+‖w‖)^(-(4:ℝ))
  let ρ := CoulombCutoff.spatialDensity f t
  have hτ : 0 < τ := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hK := outer_kernel_bounds (δ:=δ) hχ hN hσ hσ'
  have hρ0' (y : Pos) : 0 ≤ ∫ v : Pos, f t (y,v) := integral_nonneg (fun v => (hf.positive t ht (y,v)).le)
  have hm : ∀ y, ‖ρ y‖ ≤ M := fun y => by
    change ‖∫ v : Pos, f t (y,v)‖ ≤ M
    rw [Real.norm_of_nonneg (hρ0' y)]
    have h := (gen_density_jets hf ht).2 0 (by norm_num) y
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hρ0' y)] at h
    refine h.trans ?_
    have hI : 0 ≤ ∫ v : Pos, Real.exp (-(c * ‖v‖)) := integral_nonneg fun _ => (Real.exp_pos _).le
    have hC := hf.C_pos
    refine (mul_le_of_le_one_right (mul_nonneg hC.le hI) (Real.exp_le_one_iff.mpr
      (show -(c * ‖y‖) ≤ 0 by nlinarith [hf.c_pos, norm_nonneg y]))).trans_eq ?_
    simp only [M, abs_of_pos hC]
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm 0)
  have hρ0 (y : Pos) : 0 ≤ ρ y := integral_nonneg (fun v => (hf.positive t ht (y,v)).le)
  have hρi : Integrable ρ := by
    have h := (hf.probability t ht).1
    rw [Measure.volume_eq_prod] at h
    exact h.integral_prod_left
  have hρmass : (∫ y, ρ y) = 1 := by
    unfold ρ CoulombCutoff.spatialDensity
    rw [← integral_prod _ (hf.probability t ht).1]
    exact (hf.probability t ht).2
  intro x
  have hKc : Continuous K := hK.1
  have hKbound : ∀ y, ‖K y‖ ≤ τ⁻¹^2 := hK.2.2.2.1
  have hKi (g : Pos → ℝ) (hg : Measurable g) (B : ℝ) (hb : ∀ y, ‖g y‖ ≤ B) :
      Integrable (fun y => ρ y * g y) := by
    refine (hρi.norm.mul_const B).mono' (hρi.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun y => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb y) (norm_nonneg _)
  refine ⟨?_,?_⟩
  · rw [gen_outer_mark_spatial hf ht (fun y => ‖K (x-y)‖)
      (hKc.measurable.comp (measurable_const.sub measurable_id)).norm
      (M := τ⁻¹^2) (fun y => by simpa using hKbound (x-y))]
    have hi := hKi (fun y => ‖K (x-y)‖)
      (hKc.measurable.comp (measurable_const.sub measurable_id)).norm (τ⁻¹^2)
      (fun y => by simpa using hKbound (x-y))
    let g : Pos → ℝ := fun y => ‖CoulombCutoff.coulombKernel 1 (x-y)‖ * (Metric.ball x 1).indicator 1 y
    have hg := CoulombCutoff.aux_near_int 1 (show (0:ℝ) < 1 by norm_num) x
    have hpt (y : Pos) : ρ y * ‖K (x-y)‖ ≤ M*g y + ρ y := by
      have h1 := CoulombCutoff.aux_pointwise 1 (ρ:=ρ)
        (fun y => by simpa [Real.norm_eq_abs] using hm y) (r:=1) one_pos x y
      rw [norm_smul,Real.norm_of_nonneg (hρ0 y)] at h1
      have h2 := mul_le_mul_of_nonneg_left (hK.2.2.1 (x-y)) (hρ0 y)
      exact h2.trans (by simpa [g,abs_of_nonneg (hρ0 y)] using h1)
    calc _ ≤ ∫ y, M*g y + ρ y := integral_mono hi ((hg.const_mul M).add hρi) hpt
      _ = _ := by rw [integral_add (hg.const_mul M) hρi,integral_const_mul,hρmass,
                       CoulombCutoff.aux_near_integral 1 one_pos x]
                  simp; ring
  · have hb2 (y : Pos) : ‖(‖K (x-y)‖^2 : ℝ)‖ ≤ (τ⁻¹^2)^2 := by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hKbound _) 2
    rw [gen_outer_mark_spatial hf ht (fun y => ‖K (x-y)‖^2)
      ((hKc.measurable.comp (measurable_const.sub measurable_id)).norm.pow_const 2) hb2]
    have hi := hKi (fun y => ‖K (x-y)‖^2)
      ((hKc.measurable.comp (measurable_const.sub measurable_id)).norm.pow_const 2) ((τ⁻¹^2)^2) hb2
    let w : Pos → ℝ := fun y => (τ+‖y‖)^(-(4:ℝ))
    have hw : Integrable w := by
      simpa only [w,sub_zero] using CoulombCutoff.integrable_add_norm_rpow (α:=0) (δ:=τ) (by norm_num) hτ
    have hws : Integrable (fun y => w (x-y)) := (volume.measurePreserving_sub_left x).integrable_comp_of_integrable hw
    have hpt (y : Pos) : ρ y * ‖K (x-y)‖^2 ≤ (16*M)*w (x-y) := by
      calc _ ≤ ρ y * (16*w (x-y)) :=
          mul_le_mul_of_nonneg_left (hK.2.2.2.2 _) (hρ0 y)
        _ ≤ M * (16*w (x-y)) := mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_of_nonneg (hρ0 y)] using hm y) (by dsimp [w]; positivity)
        _ = _ := by ring
    calc _ ≤ ∫ y, (16*M)*w (x-y) := integral_mono hi (hws.const_mul _) hpt
      _ = _ := by
        rw [integral_const_mul,integral_sub_left_eq_self]
        have h := CoulombCutoff.integral_add_norm_rpow (α:=0) (δ:=τ) hτ
        simp only [sub_zero,zero_sub,Real.rpow_neg_one] at h
        rw [show (∫ y, w y) = τ⁻¹*J from h]
        ring

/-- Centering preserves the exterior force's absolute row and square row
bounds, with fixed constants depending only on the data. -/
theorem gen_outer_centred_rows {T pad C c Cs : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ → Phase → Pos}
    (hf : DensData T pad C c f) (hs : VelData T pad Cs s) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {δ σ : ℝ} {N : ℕ} {χ : ℝ → ℝ} (hχ : RadialCutoff χ)
    (hN : 1 ≤ N) (hσ : 0 < σ) (hσ' : σ < 1) (hτ1 : avgTau δ N ≤ 1) :
    let τ := avgTau δ N
    let K := outerForce χ δ σ N
    let H := centredS s f K t
    let M := |C| * (∫ v : Pos, Real.exp (-(c*‖v‖)))
    let J := ∫ w : Pos, (1+‖w‖)^(-(4:ℝ))
    let A := 4*Real.pi*M+1
    let D := 8*Cs^2*(16*M*J + 9*A^2)
    (∀ z, ∫ z', |H z z'| ∂markLaw f t ≤ 10*Cs*A) ∧
    (∀ z, ∫ z', H z z'^2 ∂markLaw f t ≤ D/τ) ∧
    (∀ z z', |H z z'| ≤ 8*Cs*τ⁻¹^2) := by
  dsimp only
  have hCs : 0 ≤ Cs := hs.C_nonneg ht
  let τ := avgTau δ N
  let K := outerForce χ δ σ N
  let H := centredS s f K t
  let M := |C| * (∫ v : Pos, Real.exp (-(c*‖v‖)))
  let J := ∫ w : Pos, (1+‖w‖)^(-(4:ℝ))
  let A := 4*Real.pi*M+1
  let D := 8*Cs^2*(16*M*J + 9*A^2)
  have hτ : 0 < τ := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hM : 0 ≤ M := by dsimp [M]; exact mul_nonneg (abs_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hJ : 0 ≤ J := integral_nonneg fun _ => Real.rpow_nonneg (by positivity) _
  have hA : 0 < A := by dsimp [A]; positivity
  have hK := outer_kernel_bounds (δ:=δ) hχ hN hσ hσ'
  have hrows := gen_outer_force_rows hf ht (δ:=δ) hχ hN hσ hσ'
  have hKm : Measurable K := hK.1.measurable
  have hKsup : ∀ x, ‖K x‖ ≤ τ⁻¹^2 := hK.2.2.2.1
  have hKodd : ∀ x, K (-x) = -K x := hK.2.1
  haveI : IsProbabilityMeasure (markLaw f t) := gen_markLaw_prob hf ht
  have hHf := gen_centredS_facts hf hs K hKm hKodd ⟨τ⁻¹^2,by positivity,hKsup⟩ t ht
  have hmean (x : Pos) : ‖forceMean K f t x‖ ≤ A :=
    (norm_integral_le_integral_norm _).trans (hrows x).1
  have hpair (z z' : Phase) : |pairS s K t z z'| ≤ 2*Cs*‖K (z.1-z'.1)‖ := by
    unfold pairS
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [hs.norm_le ht z, hs.norm_le ht z']))
      (norm_nonneg _)
  have hproj (y : Phase) : |projS s f K t y| ≤ 2*Cs*A := by
    rw [← Real.norm_eq_abs]
    unfold projS
    refine (norm_integral_le_integral_norm _).trans ?_
    have hK1 : Integrable (fun a : Phase => ‖K (y.1-a.1)‖) (markLaw f t) :=
      Integrable.of_bound ((hKm.comp (measurable_const.sub measurable_fst)).norm).aestronglyMeasurable
        (τ⁻¹^2) (Eventually.of_forall fun a => by simpa using hKsup (y.1-a.1))
    refine (integral_mono (gen_pair_integrable_right hf hs ht K hKm _ hKsup y).norm (hK1.const_mul (2*Cs))
      (fun a => by rw [Real.norm_eq_abs]; exact hpair y a)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hrows y.1).1 (by positivity)
  have hmeanS : |projMeanS s f K t| ≤ 2*Cs*A := by
    rw [← Real.norm_eq_abs]
    unfold projMeanS
    have h := norm_integral_le_of_norm_le_const (μ := markLaw f t) (C := 2*Cs*A)
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hproj y)
    simpa using h
  have hfour (a b d e : ℝ) : |a - b - d + e| ≤ |a| + |b| + |d| + |e| :=
    (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
  have hpr (z z' : Phase) :
      |H z z'| ≤ 2*Cs*‖K (z.1-z'.1)‖ + 6*Cs*A := by
    change |centredS s f K t z z'| ≤ _
    rw [gen_centred_eq_pieces s f K hKodd]
    refine (hfour _ _ _ _).trans ?_
    linarith [hpair z z', hproj z, hproj z', hmeanS]
  have hsup (z z' : Phase) : |H z z'| ≤ 8*Cs*τ⁻¹^2 := by
    rw [← Real.norm_eq_abs]
    exact gen_centred_norm_le hf hs ht K hKodd _ hKsup z z'
  have hKmrow (z : Phase) : Measurable (fun z' : Phase => ‖K (z.1-z'.1)‖) :=
    (hKm.comp (measurable_const.sub measurable_fst)).norm
  have hKi (z : Phase) : Integrable (fun z' : Phase => ‖K (z.1-z'.1)‖) (markLaw f t) :=
    Integrable.of_bound (hKmrow z).aestronglyMeasurable (τ⁻¹^2)
      (Eventually.of_forall fun z' => by simpa using hKsup (z.1-z'.1))
  have hKi2 (z : Phase) : Integrable (fun z' : Phase => ‖K (z.1-z'.1)‖^2) (markLaw f t) :=
    Integrable.of_bound ((hKmrow z).pow_const 2).aestronglyMeasurable ((τ⁻¹^2)^2)
      (Eventually.of_forall fun z' => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hKsup _) 2)
  have hHi2 (z : Phase) : Integrable (fun z' : Phase => H z z'^2) (markLaw f t) :=
    Integrable.of_bound ((hHf.1.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
      ((8*Cs*τ⁻¹^2)^2) (Eventually.of_forall fun z' => by
        rw [Real.norm_eq_abs,abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hsup _ _) 2)
  refine ⟨?_,?_,hsup⟩
  · intro z
    calc _ ≤ ∫ z', 2*Cs*‖K (z.1-z'.1)‖ + 6*Cs*A ∂markLaw f t :=
        integral_mono ((hHf.2.2.2.2.1 z).1.abs) (((hKi z).const_mul _).add (integrable_const _)) (hpr z)
      _ = 2*Cs*(∫ z', ‖K (z.1-z'.1)‖ ∂markLaw f t)+6*Cs*A := by
        rw [integral_add ((hKi z).const_mul _) (integrable_const _),integral_const_mul,integral_const]; simp
      _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_left (hrows z.1).1 (by positivity : 0 ≤ 2*Cs), mul_nonneg hCs hA.le]
  · intro z
    have hsq (z' : Phase) : H z z'^2 ≤ 8*Cs^2*‖K (z.1-z'.1)‖^2 + 8*Cs^2*(9*A^2) := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) (hpr z z') 2
      rw [sq_abs] at hp
      refine hp.trans ?_
      nlinarith [sq_nonneg (2*Cs*(‖K (z.1-z'.1)‖-3*A))]
    calc _ ≤ ∫ z', 8*Cs^2*‖K (z.1-z'.1)‖^2 + 8*Cs^2*(9*A^2) ∂markLaw f t :=
        integral_mono (hHi2 z) (((hKi2 z).const_mul _).add (integrable_const _)) hsq
      _ = 8*Cs^2*(∫ z', ‖K (z.1-z'.1)‖^2 ∂markLaw f t)+8*Cs^2*(9*A^2) := by
        rw [integral_add ((hKi2 z).const_mul _) (integrable_const _),integral_const_mul,integral_const]; simp
      _ ≤ 8*Cs^2*(16*M*J/τ)+8*Cs^2*(9*A^2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hrows z.1).2 (by positivity)) le_rfl
      _ ≤ D/τ := by
        dsimp [D]
        apply (le_div_iff₀ hτ).mpr
        have ht' : τ ≤ 1 := hτ1
        have hh : 8*Cs^2*(9*A^2)*τ ≤ 8*Cs^2*(9*A^2) := mul_le_of_le_one_right (by positivity) ht'
        field_simp
        nlinarith

end ChaosF

module

public import RieszChaos.ProofsB.S10.S10Rows
public import RieszChaos.ProofsB.S2.S2StatementsProved
public import RieszChaos.ProofsB.S4.S4Scales
public import RieszChaos.ProofsB.DensityBounds
public import RieszChaos.ProofsB.ScalarKernelBound
public import RieszChaos.Proofs.Mass

/-!
# S10 row computation: auxiliary measure and kernel bounds

Auxiliary lemmas for `S10RowWbp.lean`:

* probability normalisation of `vlasovMeasure f s` from `BaseProfile`
  (via mass conservation, without a frame hypothesis);
* pair-evaluation integrability and the Fubini identity for an arbitrary
  integrable jointly measurable `P : Phase → Phase → ℝ` under a product law;
* the uniform bound on `∫ |K(x - z)| d(f_s dz)` and the corresponding
  integrability on `Phase × Phase`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-- Under `eq:base`, every time-`s` Riesz Vlasov measure is a probability
measure.  Mass conservation `∫ f_s = 1` is used directly, so no Vlasov frame
is needed. -/
lemma isProbabilityMeasure_vlasovMeasure_of_base
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    IsProbabilityMeasure (vlasovMeasure f s) := by
  constructor
  rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable (f s) (volume : Measure Phase) :=
    hbase.toC2.classical.integrable s hs
  have hnn : 0 ≤ᵐ[volume] f s :=
    Filter.Eventually.of_forall fun z => (hbase.toC2.positive s hs z).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    RieszChaos.Proofs.pr_mass_one hbase.toC2 s hs]
  simp

/-- Integral of a second-coordinate function under a product law. -/
lemma integral_comp_eval_pi {ι : Type*} [Fintype ι] {μ : Measure Phase}
    [IsProbabilityMeasure μ] (i : ι) {g : Phase → ℝ}
    (hg : AEStronglyMeasurable g μ) :
    ∫ w : (ι → Phase), g (w i) ∂(Measure.pi fun _ : ι => μ) = ∫ z : Phase, g z ∂μ :=
  MeasureTheory.integral_comp_eval (μ := fun _ : ι => μ) (i := i) hg

/-- Integrability of a two-coordinate evaluation under the product law, from
integrability of the pair kernel on `μ.prod μ`. -/
lemma integrable_pair_eval_of_integrable
    {N : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P : Phase → Phase → ℝ}
    (_hP_meas : Measurable (Function.uncurry P))
    (hP_int : Integrable (Function.uncurry P) (μ.prod μ))
    {a b : Fin N} (hab : a ≠ b) :
    Integrable (fun Z : Config N => P (Z a) (Z b))
      (Measure.pi fun _ : Fin N => μ) := by
  classical
  have hN0 : N ≠ 0 := by
    intro h
    subst h
    exact Fin.elim0 a
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Phase) a
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) a
  obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq (show b ≠ a from Ne.symm hab)
  let G : Phase × (Fin m → Phase) → ℝ := fun q => P q.1 (q.2 b')
  have hT : MeasurePreserving
      (fun q : Phase × (Fin m → Phase) => (q.1, q.2 b'))
      (μ.prod (Measure.pi fun _ : Fin m => μ)) (μ.prod μ) := by
    have hid : MeasurePreserving (id : Phase → Phase) μ μ := ⟨measurable_id, by simp⟩
    have heval : MeasurePreserving (fun w : Fin m → Phase => w b')
        (Measure.pi fun _ : Fin m => μ) μ :=
      measurePreserving_eval (fun _ : Fin m => μ) b'
    have h := hid.prod heval
    have hEq : (fun q : Phase × (Fin m → Phase) => (q.1, q.2 b')) =
        Prod.map id (fun w : Fin m → Phase => w b') := rfl
    rw [hEq]
    exact h
  have hG_int : Integrable G (μ.prod (Measure.pi fun _ : Fin m => μ)) := by
    have h := hT.integrable_comp_of_integrable hP_int
    simpa [Function.comp_def, Function.uncurry, G] using h
  have hF_eq : (fun Z : Config (m + 1) => P (Z a) (Z b)) =
      fun Z => G (e Z) := by
    funext Z
    simp [G, e, Fin.removeNth_apply, hb']
  rw [hF_eq]
  exact hmp.integrable_comp_of_integrable hG_int

/-- Fubini identity for a two-coordinate evaluation under the product law,
only assuming joint measurability and integrability of the pair kernel. -/
lemma integral_pair_eval_of_integrable
    {N : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P : Phase → Phase → ℝ}
    (hP_meas : Measurable (Function.uncurry P))
    (hP_int : Integrable (Function.uncurry P) (μ.prod μ))
    {a b : Fin N} (hab : a ≠ b) :
    ∫ Z : Config N, P (Z a) (Z b) ∂(Measure.pi fun _ : Fin N => μ)
      = ∫ z : Phase, ∫ z' : Phase, P z z' ∂μ ∂μ := by
  classical
  have hN0 : N ≠ 0 := by
    intro h
    subst h
    exact Fin.elim0 a
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Phase) a
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) a
  obtain ⟨b', hb'⟩ := Fin.exists_succAbove_eq (show b ≠ a from Ne.symm hab)
  let G : Phase × (Fin m → Phase) → ℝ := fun q => P q.1 (q.2 b')
  have hT : MeasurePreserving
      (fun q : Phase × (Fin m → Phase) => (q.1, q.2 b'))
      (μ.prod (Measure.pi fun _ : Fin m => μ)) (μ.prod μ) := by
    have hid : MeasurePreserving (id : Phase → Phase) μ μ := ⟨measurable_id, by simp⟩
    have heval : MeasurePreserving (fun w : Fin m → Phase => w b')
        (Measure.pi fun _ : Fin m => μ) μ :=
      measurePreserving_eval (fun _ : Fin m => μ) b'
    have h := hid.prod heval
    have hEq : (fun q : Phase × (Fin m → Phase) => (q.1, q.2 b')) =
        Prod.map id (fun w : Fin m → Phase => w b') := rfl
    rw [hEq]
    exact h
  have hG_int : Integrable G (μ.prod (Measure.pi fun _ : Fin m => μ)) := by
    have h := hT.integrable_comp_of_integrable hP_int
    simpa [Function.comp_def, Function.uncurry, G] using h
  have hF_eq : (fun Z : Config (m + 1) => P (Z a) (Z b)) =
      fun Z => G (e Z) := by
    funext Z
    simp [G, e, Fin.removeNth_apply, hb']
  have hfun : (fun y : Fin m → Phase => ∫ x : Phase, G (x, y) ∂μ) =
      fun y => (fun t : Phase => ∫ x : Phase, P x t ∂μ) (y b') := rfl
  have hsm : StronglyMeasurable (fun t : Phase => ∫ x : Phase, P x t ∂μ) :=
    (hP_meas.stronglyMeasurable).integral_prod_left'
  have hce := integral_comp_eval (μ := fun _ : Fin m => μ) (i := b')
    (f := fun t : Phase => ∫ x : Phase, P x t ∂μ) hsm.aestronglyMeasurable
  have hsym : (∫ t : Phase, ∫ x : Phase, P x t ∂μ ∂μ) =
      ∫ z : Phase, ∫ z' : Phase, P z z' ∂μ ∂μ := by
    have hP_int' : Integrable (fun p : Phase × Phase => P p.1 p.2) (μ.prod μ) := hP_int
    calc ∫ t : Phase, ∫ x : Phase, P x t ∂μ ∂μ
        = ∫ p : Phase × Phase, P p.1 p.2 ∂(μ.prod μ) :=
            (integral_prod_symm (fun p : Phase × Phase => P p.1 p.2) hP_int').symm
      _ = ∫ z : Phase, ∫ z' : Phase, P z z' ∂μ ∂μ :=
            integral_prod (fun p : Phase × Phase => P p.1 p.2) hP_int'
  rw [hF_eq, hmp.integral_comp' G, integral_prod_symm G hG_int, hfun, hce]
  exact hsym


/-- Elementary bound `(1 + |y|²)⁻² ≤ 4 (1 + |y|)⁻⁴`. -/
lemma one_add_norm_sq_rpow_neg_two_le (y : Pos) :
    (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) ≤ 4 * (1 + ‖y‖) ^ (-(4 : ℝ)) := by
  set r : ℝ := ‖y‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg y
  have hbase : (1 + r) ^ 2 / 2 ≤ 1 + r ^ 2 := by
    nlinarith [sq_nonneg (r - 1)]
  have hp1 : 0 < (1 + r) ^ 2 / 2 := by positivity
  have hp2 : 0 < 1 + r ^ 2 := by positivity
  have hstep : (1 + r ^ 2) ^ (-2 : ℝ) ≤ ((1 + r) ^ 2 / 2) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hp1 hbase (by norm_num)
  have heq : ((1 + r) ^ 2 / 2) ^ (-2 : ℝ) = 4 * (1 + r) ^ (-(4 : ℝ)) := by
    have hp2' : 0 < 1 + r := by positivity
    rw [Real.rpow_neg (le_of_lt hp1) (2 : ℝ), Real.rpow_neg (le_of_lt hp2') (4 : ℝ)]
    have hsq : ((1 + r) ^ 2 / 2) ^ (2 : ℝ) = (1 + r) ^ 4 / 4 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    have h4 : (1 + r) ^ (4 : ℝ) = (1 + r) ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hsq, h4, inv_div]
    field_simp
  rw [← heq]
  exact hstep

/-- Uniform bound on the first absolute Riesz moment of the one-particle law
for all times `s` in the profile interval and all `1 < α ≤ 2`:
`∫ |K(x - z)| d(f_s dz) ≤ J` uniformly in `s` and `x`. -/
lemma exists_uniform_integral_norm_rieszKernel_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      ∫ z : Phase, ‖rieszKernel α (x - position z)‖ ∂(vlasovMeasure f s) ≤ C := by
  have hC2 : C2Profile α T f := hbase.toC2
  obtain ⟨Cρ, hCρ0, hdec⟩ :=
    RieszChaos.ProofsB.densityPackage_spatialDensity_decay hC2
  have hρ0 : ∀ t ∈ profileTimeInterval T, ∀ y : Pos, 0 ≤ spatialDensity f t y :=
    fun t ht y => RieszChaos.ProofsB.densityPackage_spatialDensity_nonneg hC2 ht y
  have hρdec : ∀ t ∈ profileTimeInterval T, ∀ y : Pos,
      spatialDensity f t y ≤ (4 * Cρ) * (1 + ‖y‖) ^ (-(4 : ℝ)) := by
    intro t ht y
    have h1 := hdec t ht y
    rw [abs_of_nonneg (hρ0 t ht y)] at h1
    have hpow := one_add_norm_sq_rpow_neg_two_le y
    calc spatialDensity f t y ≤ Cρ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := h1
      _ ≤ Cρ * (4 * (1 + ‖y‖) ^ (-(4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow hCρ0
      _ = (4 * Cρ) * (1 + ‖y‖) ^ (-(4 : ℝ)) := by ring
  let w0 : Pos → ℝ := fun y => (4 * Cρ) * (1 + ‖y‖) ^ (-(4 : ℝ))
  have hw0_nonneg : ∀ y : Pos, 0 ≤ w0 y := by
    intro y
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  have hw0_meas : AEStronglyMeasurable w0 volume := by
    have hmeas : Measurable (fun y : Pos => (4 * Cρ) * (1 + ‖y‖) ^ (-(4 : ℝ))) :=
      measurable_const.mul ((measurable_const.add measurable_norm).pow_const _)
    exact hmeas.aestronglyMeasurable
  have hw0_bound : ∀ y : Pos, w0 y ≤ (4 * Cρ) * (1 + ‖y‖) ^ (-(4 : ℝ)) :=
    fun _ => le_rfl
  obtain ⟨J, hJ0, hJ⟩ := RieszChaos.SwarmM10.weighted_riesz_potential_le
    (α := α) (Cw := 4 * Cρ) hα.one_lt hα2 (by positivity) hw0_nonneg hw0_meas hw0_bound
  refine ⟨J, hJ0, fun s hs x => ?_⟩
  have hvol_int : Integrable (fun z : Phase =>
      f s z * ‖rieszKernel α (x - position z)‖) volume := by
    have h1 := (RieszChaos.Proofs.pr_riesz_integrable hC2 hs x).norm
    refine h1.congr (Filter.Eventually.of_forall fun z => ?_)
    change ‖f s z • rieszKernel α (x - z.1)‖ =
      f s z * ‖rieszKernel α (x - position z)‖
    rw [norm_smul, Real.norm_of_nonneg (hC2.positive s hs z).le]
    rfl
  have hEq : (∫ z : Phase, ‖rieszKernel α (x - position z)‖ ∂(vlasovMeasure f s))
      = ∫ y : Pos, spatialDensity f s y * ‖rieszKernel α (x - y)‖ := by
    rw [RieszChaos.ProofsB.densityPackage_vlasov_integral hC2 hs
      (fun z : Phase => ‖rieszKernel α (x - position z)‖)]
    have hcongr : (fun z : Phase => f s z • ‖rieszKernel α (x - position z)‖) =
        fun z : Phase => f s z * ‖rieszKernel α (x - position z)‖ := by
      funext z
      rw [smul_eq_mul]
    rw [hcongr, Measure.volume_eq_prod,
      integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hvol_int)]
    apply integral_congr_ae
    filter_upwards with y
    simp only [position]
    rw [integral_mul_const]
    rfl
  rw [hEq]
  have hsp_int : Integrable (fun y : Pos =>
      spatialDensity f s y * ‖rieszKernel α (x - y)‖) volume := by
    have hvol_prod : Integrable (fun q : Pos × Pos =>
        f s q * ‖rieszKernel α (x - position q)‖) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hvol_int
    have h := hvol_prod.integral_prod_left
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [spatialDensity, position]
    rw [integral_mul_const]
  have hLHS_int : Integrable (fun y : Pos =>
      ‖y - x‖ ^ (-α) * spatialDensity f s y) volume := by
    refine hsp_int.congr (Filter.Eventually.of_forall fun y => ?_)
    change spatialDensity f s y * ‖rieszKernel α (x - y)‖ =
      ‖y - x‖ ^ (-α) * spatialDensity f s y
    rw [RieszChaos.SwarmM10.norm_rieszKernel_eq α (ne_of_gt hα.pos) (x - y),
      norm_sub_rev]
    ring
  have hLHS_eq : (∫ y : Pos, spatialDensity f s y * ‖rieszKernel α (x - y)‖)
      = ∫ y : Pos, ‖y - x‖ ^ (-α) * spatialDensity f s y := by
    apply integral_congr_ae
    filter_upwards with y
    rw [RieszChaos.SwarmM10.norm_rieszKernel_eq α (ne_of_gt hα.pos) (x - y),
      norm_sub_rev]
    ring
  rw [hLHS_eq]
  have hle : (∫ y : Pos, ‖y - x‖ ^ (-α) * spatialDensity f s y)
      ≤ ∫ y : Pos, ‖y - x‖ ^ (-α) * w0 y := by
    refine integral_mono hLHS_int (hJ x).1 fun y => ?_
    exact mul_le_mul_of_nonneg_left (hρdec s hs y)
      (Real.rpow_nonneg (norm_nonneg _) _)
  exact le_trans hle (hJ x).2

end RieszChaos.ProofsB.S10

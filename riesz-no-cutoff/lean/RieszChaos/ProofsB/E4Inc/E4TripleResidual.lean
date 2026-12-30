module
public import RieszChaos.ProofsB.IndEAbs
public import RieszChaos.ProofsB.E4Inc.E4IncTripleKernel
public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalKernelFacts
public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalTriple
public import RieszChaos.ProofsB.E4Inc.E4IncForceRowL2
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace
namespace RieszChaos.ProofsB.E4Inc
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
variable {X : Type*} [MeasurableSpace X]
set_option maxHeartbeats 400000 in
/-- Sharp residual triple bound after subtracting the pair projection. -/
theorem indeA_sub_proj_sq_le {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (m₀ : X → X → X → ℝ) (M : ℝ) (hm : Measurable (fun p : X × X × X => m₀ p.1 p.2.1 p.2.2))
    (hM : ∀ x y z, |m₀ x y z| ≤ M) (hc1 : ∀ x z, ∫ y, m₀ x y z ∂μ = 0)
    (hc2 : ∀ x y, ∫ z, m₀ x y z ∂μ = 0) : ∫ W : Fin N → X,
    (indeA (fun x y z => m₀ x y z - inde_q μ m₀ y z) N W) ^ 2 ∂(Measure.pi fun _ : Fin N => μ) ≤
    6 * (N : ℝ)⁻¹ * ∫ x : Fin 3 → X, m₀ (x 0) (x 1) (x 2) ^ 2 ∂(Measure.pi fun _ : Fin 3 => μ) := by
  classical
  let q : X → X → ℝ := inde_q μ m₀
  let m : X → X → X → ℝ := fun x y z => m₀ x y z - q y z
  have hqm : Measurable (Function.uncurry q) := inde_q_meas μ m₀ hm
  have hqM : ∀ y z, |q y z| ≤ M := fun y z => inde_q_bdd μ m₀ M hM y z
  have hmm : Measurable (fun p : X × X × X => m p.1 p.2.1 p.2.2) := by
    have hqpair : Measurable (fun p : X × X × X => q p.2.1 p.2.2) :=
      hqm.comp ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_snd))
    exact hm.sub hqpair
  have hmM : ∀ x y z, |m x y z| ≤ 2 * M := by
    intro x y z
    have h := abs_sub (m₀ x y z) (q y z)
    calc |m x y z| = |m₀ x y z - q y z| := rfl
      _ ≤ |m₀ x y z| + |q y z| := h
      _ ≤ M + M := add_le_add (hM x y z) (hqM y z)
      _ = 2 * M := by ring
  have hmm3 : Measurable (fun W : Fin 3 → X => m (W 0) (W 1) (W 2)) :=
    inde_meas_tri (N := 3) hmm 0 1 2
  have hm03 : Measurable (fun W : Fin 3 → X => m₀ (W 0) (W 1) (W 2)) :=
    inde_meas_tri (N := 3) hm 0 1 2
  have hI_m2 : Integrable (fun W : Fin 3 → X => m (W 0) (W 1) (W 2) ^ 2)
      (Measure.pi fun _ : Fin 3 => μ) :=
    inde_int_bdd _ _ (hmm3.pow_const 2) ((2 * M) ^ 2)
      (fun W => inde_sq_abs_le (hmM _ _ _))
  have hI_m02 : Integrable (fun W : Fin 3 → X => m₀ (W 0) (W 1) (W 2) ^ 2)
      (Measure.pi fun _ : Fin 3 => μ) :=
    inde_int_bdd _ _ (hm03.pow_const 2) (M ^ 2)
      (fun W => inde_sq_abs_le (hM _ _ _))
  have hqm3 : Measurable (fun W : Fin 3 → X => q (W 1) (W 2)) :=
    inde_meas_pair (N := 3) hqm 1 2
  have hI_q2 : Integrable (fun W : Fin 3 → X => q (W 1) (W 2) ^ 2)
      (Measure.pi fun _ : Fin 3 => μ) :=
    inde_int_bdd _ _ (hqm3.pow_const 2) (M ^ 2)
      (fun W => inde_sq_abs_le (hqM _ _))
  have hI_mq : Integrable (fun W : Fin 3 → X =>
      m (W 0) (W 1) (W 2) * q (W 1) (W 2)) (Measure.pi fun _ : Fin 3 => μ) :=
    inde_int_bdd _ _ (hmm3.mul hqm3) (2 * M * M)
      (fun W => inde_mul_abs_le (hmM _ _ _) (hqM _ _))
  have hc0m : ∀ y z : X, ∫ x, m x y z ∂μ = 0 := by
    intro y z
    have hm0x : Integrable (fun x : X => m₀ x y z) μ :=
      inde_int_bdd μ _ (hm.comp (measurable_id.prodMk
        (measurable_const.prodMk measurable_const))) M (fun x => hM x y z)
    have hqeq : ∫ x, m₀ x y z ∂μ = q y z := rfl
    change ∫ x : X, (m₀ x y z - q y z) ∂μ = 0
    rw [integral_sub hm0x (integrable_const _), hqeq, integral_const, probReal_univ]
    simp
  have hF1 : ∀ z : X, ∫ y, q y z ∂μ = 0 :=
    fun z => inde_F1 μ m₀ hm M hM hc1 z
  have hF2 : ∀ y : X, ∫ z, q y z ∂μ = 0 :=
    fun y => inde_F2 μ m₀ hm M hM hc2 y
  have hc1m : ∀ x z : X, ∫ y, m x y z ∂μ = 0 := by
    intro x z
    have hm0y : Integrable (fun y : X => m₀ x y z) μ :=
      inde_int_bdd μ _ (hm.comp (measurable_const.prodMk
        (measurable_id.prodMk measurable_const))) M (fun y => hM x y z)
    have hqy : Integrable (fun y : X => q y z) μ :=
      inde_int_bdd μ _ (hqm.comp (measurable_id.prodMk measurable_const)) M
        (fun y => hqM y z)
    change ∫ y : X, (m₀ x y z - q y z) ∂μ = 0
    rw [integral_sub hm0y hqy, hc1 x z, hF1 z, sub_zero]
  have hc2m : ∀ x y : X, ∫ z, m x y z ∂μ = 0 := by
    intro x y
    have hm0z : Integrable (fun z : X => m₀ x y z) μ :=
      inde_int_bdd μ _ (hm.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))) M (fun z => hM x y z)
    have hqz : Integrable (fun z : X => q y z) μ :=
      inde_int_bdd μ _ (hqm.comp (measurable_const.prodMk measurable_id)) M
        (fun z => hqM y z)
    change ∫ z : X, (m₀ x y z - q y z) ∂μ = 0
    rw [integral_sub hm0z hqz, hc2 x y, hF2 y, sub_zero]
  have hcross : ∫ W : Fin 3 → X,
      m (W 0) (W 1) (W 2) * q (W 1) (W 2) ∂(Measure.pi fun _ : Fin 3 => μ) = 0 := by
    refine inda_pi_integral_zero μ 0
      (F := fun W : Fin 3 → X => m (W 0) (W 1) (W 2) * q (W 1) (W 2))
      (hmm3.mul hqm3) hI_mq ?_
    intro W
    have e : ∀ y : X, m (Function.update W 0 y 0) (Function.update W 0 y 1)
        (Function.update W 0 y 2) * q (Function.update W 0 y 1)
          (Function.update W 0 y 2) = m y (W 1) (W 2) * q (W 1) (W 2) := by
      intro y
      simp only [Function.update_self,
        Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
        Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
    simp only [e]
    rw [integral_mul_const, hc0m, zero_mul]
  have hfac : ∀ x y z : X, m₀ x y z = m x y z + q y z := by
    intro x y z
    dsimp [m]
    ring
  have hmarg : ∫ W : Fin 3 → X, q (W 1) (W 2) ^ 2 ∂(Measure.pi fun _ : Fin 3 => μ)
      = ∫ p : X × X, q p.1 p.2 ^ 2 ∂(μ.prod μ) := by
    have h1 := inda_integral_marginal μ (fun j : Fin 2 => (Fin.succ j : Fin 3))
      (Fin.succ_injective _) (fun x : Fin 2 → X => q (x 0) (x 1) ^ 2)
      ((inde_meas_pair (N := 2) hqm 0 1).pow_const 2)
    have h2 := inda_two_integral μ (fun p : X × X => q p.1 p.2 ^ 2)
    exact h1.trans h2
  have hsq_rel : ∫ W : Fin 3 → X, m₀ (W 0) (W 1) (W 2) ^ 2
        ∂(Measure.pi fun _ : Fin 3 => μ) =
      ∫ W : Fin 3 → X, m (W 0) (W 1) (W 2) ^ 2
          ∂(Measure.pi fun _ : Fin 3 => μ) +
        ∫ p : X × X, q p.1 p.2 ^ 2 ∂(μ.prod μ) := by
    have e1 : ∫ W : Fin 3 → X, m₀ (W 0) (W 1) (W 2) ^ 2
          ∂(Measure.pi fun _ : Fin 3 => μ) =
        ∫ W : Fin 3 → X, (m (W 0) (W 1) (W 2) ^ 2 +
              (2 * (m (W 0) (W 1) (W 2) * q (W 1) (W 2)) +
                q (W 1) (W 2) ^ 2)) ∂(Measure.pi fun _ : Fin 3 => μ) :=
      integral_congr_ae (Eventually.of_forall fun W => by
        dsimp only
        rw [hfac]
        ring)
    have hA : Integrable (fun W : Fin 3 → X =>
        2 * (m (W 0) (W 1) (W 2) * q (W 1) (W 2)))
        (Measure.pi fun _ : Fin 3 => μ) := hI_mq.const_mul 2
    have hB : Integrable (fun W : Fin 3 → X =>
        2 * (m (W 0) (W 1) (W 2) * q (W 1) (W 2)) + q (W 1) (W 2) ^ 2)
        (Measure.pi fun _ : Fin 3 => μ) := hA.add hI_q2
    rw [e1, integral_add hI_m2 hB, integral_add hA hI_q2, integral_const_mul,
      hcross, mul_zero, zero_add, hmarg]
  have hle3 : ∫ W : Fin 3 → X, m (W 0) (W 1) (W 2) ^ 2
      ∂(Measure.pi fun _ : Fin 3 => μ) ≤
      ∫ x : Fin 3 → X, m₀ (x 0) (x 1) (x 2) ^ 2
        ∂(Measure.pi fun _ : Fin 3 => μ) := by
    rw [hsq_rel]
    have : 0 ≤ ∫ p : X × X, q p.1 p.2 ^ 2 ∂(μ.prod μ) :=
      integral_nonneg fun p => sq_nonneg _
    linarith
  have hA3 := inda_A3 (N := N) μ m hmm3 hI_m2 hc0m hc1m hc2m
  calc ∫ W : Fin N → X,
        (indeA (fun x y z => m₀ x y z - inde_q μ m₀ y z) N W) ^ 2
          ∂(Measure.pi fun _ : Fin N => μ)
      ≤ 6 * (N : ℝ)⁻¹ * ∫ W : Fin 3 → X, m (W 0) (W 1) (W 2) ^ 2
          ∂(Measure.pi fun _ : Fin 3 => μ) := hA3
    _ ≤ 6 * (N : ℝ)⁻¹ * ∫ x : Fin 3 → X, m₀ (x 0) (x 1) (x 2) ^ 2
          ∂(Measure.pi fun _ : Fin 3 => μ) :=
        mul_le_mul_of_nonneg_left hle3 (by positivity)
set_option maxHeartbeats 400000 in
/-- Triple-kernel square integral bound `≤ Rg * Arow`. -/
theorem tripleDot_integral_sq_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    (g L : Phase → Phase → Pos)
    (hgm : Measurable (Function.uncurry g)) (hLm : Measurable (Function.uncurry L))
    {Mg ML Rg Arow : ℝ} (hMg0 : 0 ≤ Mg) (hML0 : 0 ≤ ML) (hg_bd : ∀ x y : Phase, ‖g x y‖ ≤ Mg)
    (hL_bd : ∀ x z : Phase, ‖L x z‖ ≤ ML) (hg_le : ∫ x : Phase, ∫ y : Phase, ‖g x y‖ ^ 2 ∂μ ∂μ ≤ Rg)
    (hL_row : ∀ x : Phase, ∫ z : Phase, ‖L x z‖ ^ 2 ∂μ ≤ Arow) : ∫ x : Fin 3 → Phase,
    (tripleDotKernel g L (x 0) (x 1) (x 2)) ^ 2 ∂(Measure.pi fun _ : Fin 3 => μ) ≤ Rg * Arow := by
  classical
  haveI hprod : IsProbabilityMeasure (μ.prod μ) := inferInstance
  haveI hprod3 : IsProbabilityMeasure (μ.prod (μ.prod μ)) := inferInstance
  let m₀ : Phase → Phase → Phase → ℝ := tripleDotKernel g L
  have hpair_xy : Measurable (fun p : Phase × Phase × Phase => (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hpair_xz : Measurable (fun p : Phase × Phase × Phase => (p.1, p.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hgm3 : Measurable (fun p : Phase × Phase × Phase => g p.1 p.2.1) :=
    hgm.comp hpair_xy
  have hLm3 : Measurable (fun p : Phase × Phase × Phase => L p.1 p.2.2) :=
    hLm.comp hpair_xz
  have hm0' : Measurable (fun p : Phase × Phase × Phase =>
      inner ℝ (g p.1 p.2.1) (L p.1 p.2.2)) :=
    continuous_inner.measurable.comp (hgm3.prodMk hLm3)
  have hm0 : Measurable (fun p : Phase × Phase × Phase => m₀ p.1 p.2.1 p.2.2) := by
    simpa only [m₀, tripleDotKernel] using hm0'
  have hM : ∀ x y z : Phase, |m₀ x y z| ≤ Mg * ML := by
    intro x y z
    simp only [m₀, tripleDotKernel]
    calc |inner ℝ (g x y) (L x z)|
        ≤ ‖g x y‖ * ‖L x z‖ := abs_real_inner_le_norm _ _
      _ ≤ Mg * ML := mul_le_mul (hg_bd x y) (hL_bd x z) (norm_nonneg _) hMg0
  have hGint : Integrable (fun p : Phase × Phase × Phase =>
      m₀ p.1 p.2.1 p.2.2 ^ 2) (μ.prod (μ.prod μ)) :=
    inde_int_bdd _ _ (hm0.pow_const 2) ((Mg * ML) ^ 2)
      (fun p => inde_sq_abs_le (hM p.1 p.2.1 p.2.2))
  have hg2_meas : Measurable (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2) :=
    (hgm.norm).pow_const 2
  have hg2_prod_int : Integrable (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2)
      (μ.prod μ) := by
    refine Integrable.of_bound hg2_meas.aestronglyMeasurable (Mg ^ 2) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hg_bd p.1 p.2) 2
  have hArow0 : 0 ≤ Arow := by
    have h0 := hL_row (0 : Phase)
    have hnonneg : 0 ≤ ∫ z : Phase, ‖L (0 : Phase) z‖ ^ 2 ∂μ :=
      integral_nonneg fun z => sq_nonneg _
    linarith
  have hslice_int : ∀ x : Phase, Integrable (fun p : Phase × Phase =>
      m₀ x p.1 p.2 ^ 2) (μ.prod μ) := by
    intro x
    have hmx : Measurable (fun p : Phase × Phase => m₀ x p.1 p.2) := by
      have h1 : Measurable (fun p : Phase × Phase => g x p.1) :=
        hgm.comp (measurable_const.prodMk measurable_fst)
      have h2 : Measurable (fun p : Phase × Phase => L x p.2) :=
        hLm.comp (measurable_const.prodMk measurable_snd)
      dsimp [m₀, tripleDotKernel]
      exact continuous_inner.measurable.comp (h1.prodMk h2)
    exact inde_int_bdd _ _ (hmx.pow_const 2) ((Mg * ML) ^ 2)
      (fun p => inde_sq_abs_le (hM x p.1 p.2))
  have hslice_g_int : ∀ x : Phase, Integrable (fun y : Phase => ‖g x y‖ ^ 2) μ := by
    intro x
    refine Integrable.of_bound
      (((hgm.comp (measurable_const.prodMk measurable_id)).norm).pow_const 2).aestronglyMeasurable
      (Mg ^ 2) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hg_bd x y) 2
  have hslice_L_int : ∀ x : Phase, Integrable (fun z : Phase => ‖L x z‖ ^ 2) μ := by
    intro x
    refine Integrable.of_bound
      (((hLm.comp (measurable_const.prodMk measurable_id)).norm).pow_const 2).aestronglyMeasurable
      (ML ^ 2) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hL_bd x z) 2
  have hpoint : ∀ x : Phase,
      (∫ p : Phase × Phase, m₀ x p.1 p.2 ^ 2 ∂(μ.prod μ)) ≤
        (∫ y : Phase, ‖g x y‖ ^ 2 ∂μ) * Arow := by
    intro x
    have hprod_mono : (∫ p : Phase × Phase, m₀ x p.1 p.2 ^ 2 ∂(μ.prod μ)) ≤
        ∫ p : Phase × Phase, ‖g x p.1‖ ^ 2 * ‖L x p.2‖ ^ 2 ∂(μ.prod μ) := by
      refine integral_mono (hslice_int x) ?_ (fun p => ?_)
      · exact (hslice_g_int x).mul_prod (hslice_L_int x)
      · dsimp [m₀, tripleDotKernel]
        have h := abs_real_inner_le_norm (g x p.1) (L x p.2)
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [sq_abs, mul_pow] at h2
        exact h2
    have hfactor : (∫ p : Phase × Phase, ‖g x p.1‖ ^ 2 * ‖L x p.2‖ ^ 2
          ∂(μ.prod μ)) =
        (∫ y : Phase, ‖g x y‖ ^ 2 ∂μ) * (∫ z : Phase, ‖L x z‖ ^ 2 ∂μ) :=
      integral_prod_mul (fun y => ‖g x y‖ ^ 2) (fun z => ‖L x z‖ ^ 2)
    rw [hfactor] at hprod_mono
    exact hprod_mono.trans
      (mul_le_mul_of_nonneg_left (hL_row x)
        (integral_nonneg fun y => sq_nonneg _))
  have hGouter : Integrable (fun x : Phase =>
      ∫ p : Phase × Phase, m₀ x p.1 p.2 ^ 2 ∂(μ.prod μ)) μ :=
    hGint.integral_prod_left
  have hRhsInt : Integrable (fun x : Phase =>
      (∫ y : Phase, ‖g x y‖ ^ 2 ∂μ) * Arow) μ :=
    hg2_prod_int.integral_prod_left.mul_const Arow
  calc ∫ x : Fin 3 → Phase,
        (tripleDotKernel g L (x 0) (x 1) (x 2)) ^ 2
          ∂(Measure.pi fun _ : Fin 3 => μ)
      = ∫ p : Phase × Phase × Phase, m₀ p.1 p.2.1 p.2.2 ^ 2
          ∂(μ.prod (μ.prod μ)) := by
        have htri := RieszChaos.Proofs.be_integral_triple
          (μ := μ) (G := fun q : Phase × Phase × Phase =>
            m₀ q.1 q.2.1 q.2.2 ^ 2) (hm0.pow_const 2)
        simpa [m₀, tripleDotKernel] using htri
    _ = ∫ x : Phase, ∫ p : Phase × Phase, m₀ x p.1 p.2 ^ 2
          ∂(μ.prod μ) ∂μ := integral_prod _ hGint
    _ ≤ ∫ x : Phase, (∫ y : Phase, ‖g x y‖ ^ 2 ∂μ) * Arow ∂μ :=
        integral_mono hGouter hRhsInt hpoint
    _ = (∫ x : Phase, ∫ y : Phase, ‖g x y‖ ^ 2 ∂μ ∂μ) * Arow := by
        rw [integral_mul_const]
    _ ≤ Rg * Arow := mul_le_mul_of_nonneg_right hg_le hArow0
theorem measurable_tripleDot_inner {g L : Phase → Phase → Pos}
    (hgm : Measurable (Function.uncurry g)) (hLm : Measurable (Function.uncurry L)) :
    Measurable (fun p : Phase × Phase × Phase => inner ℝ (g p.1 p.2.1) (L p.1 p.2.2)) :=
  Measurable.inner
    (by simpa only [Function.comp_def, Function.uncurry] using
      hgm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    (by simpa only [Function.comp_def, Function.uncurry] using
      hLm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
private noncomputable def residualTripleG (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t t' : ℝ) :
    Phase → Phase → Pos :=
  beG (physIncrementKernel D N s t t')
private noncomputable def residualTripleL (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (a s : ℝ) :
    Phase → Phase → Pos :=
  fun x y : Phase => regularisedForceKernel 2 χ a f s x y
set_option maxHeartbeats 400000 in
theorem physIncrement_tripleResidual_sq_le (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 2 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)] {T s t t' : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc s T) (ht' : t' ∈ Set.Icc t T)
    {Mg Rg : ℝ} (hMg0 : 0 ≤ Mg) (hRg0 : 0 ≤ Rg)
    (hQg_bd : ∀ z z', ‖beG (physIncrementKernel D N s t t') z z'‖ ≤ Mg)
    (hg_int : ∫ x : Phase, ∫ y : Phase, ‖beG (physIncrementKernel D N s t t') x y‖ ^ 2
    ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) ≤ Rg) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
    ∫ W : Fin N → Phase, (indeA (fun x y z => tripleDotKernel (beG (physIncrementKernel D N s t t'))
    (fun x y : Phase => regularisedForceKernel 2 χ a f s x y) x y z -
    triplePairProj (vlasovMeasure f s) (beG (physIncrementKernel D N s t t'))
    (fun x y : Phase => regularisedForceKernel 2 χ a f s x y) y z) N W) ^ 2
    ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s) ≤ C * (N : ℝ)⁻¹ * a ^ (-1 : ℝ) * Rg := by
  classical
  obtain ⟨C0, hC00, hrow⟩ :=
    regularisedForceKernel_row_sq_le D.base.limiting D.base.hT0 D.base.cutoff
  refine ⟨6 * C0, by positivity, fun a ha ha1 => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  have ht0 : t ∈ softTimeInterval T0 := ⟨le_trans hs.1 ht.1, ht.2.trans hT⟩
  have ht'0 : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, ht'.2.trans hT⟩
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) := by
    have hmap := (D.frame.pushes_measure s hs0).map_eq
    rw [← hmap]
    infer_instance
  have hgm : Measurable (Function.uncurry (residualTripleG D N s t t')) := by
    unfold residualTripleG
    exact beG_physIncrementKernel_measurable (N := N) D hs0 ht0 ht'0
  have hLm : Measurable (Function.uncurry (residualTripleL χ f a s)) := by
    unfold residualTripleL
    exact regularisedForceKernel_measurable D hs0 ha
  have hML0 : 0 ≤ 2 * a ^ (-2 : ℝ) := by positivity
  have hG_bd : ∀ z z' : Phase,
      ‖residualTripleG D N s t t' z z'‖ ≤ Mg := by
    intro z z'
    simpa only [residualTripleG] using hQg_bd z z'
  have hL_bd : ∀ x z : Phase,
      ‖residualTripleL χ f a s x z‖ ≤ 2 * a ^ (-2 : ℝ) := by
    intro x z
    exact regularisedForceKernel_norm_le D hs0 ha x z
  have hL_row : ∀ x : Phase,
      ∫ z : Phase, ‖residualTripleL χ f a s x z‖ ^ 2
          ∂(vlasovMeasure f s) ≤ C0 * a ^ (-1 : ℝ) := by
    intro x
    exact hrow a ha ha1 s hs0 x
  have hM2 := tripleDot_integral_sq_le (μ := vlasovMeasure f s)
    (g := residualTripleG D N s t t') (L := residualTripleL χ f a s)
    (hgm := hgm) (hLm := hLm) (hMg0 := hMg0) (hML0 := hML0)
    (hg_bd := hG_bd) (hL_bd := hL_bd) (hg_le := hg_int) (hL_row := hL_row)
  have hm0 := measurable_tripleDot_inner hgm hLm
  have hM_bd : ∀ x y z : Phase,
      |inner ℝ (residualTripleG D N s t t' x y)
          (residualTripleL χ f a s x z)| ≤ Mg * (2 * a ^ (-2 : ℝ)) := by
    intro x y z
    calc |inner ℝ (residualTripleG D N s t t' x y)
            (residualTripleL χ f a s x z)|
        ≤ ‖residualTripleG D N s t t' x y‖ *
            ‖residualTripleL χ f a s x z‖ := abs_real_inner_le_norm _ _
      _ ≤ Mg * (2 * a ^ (-2 : ℝ)) :=
          mul_le_mul (hG_bd x y) (hL_bd x z) (norm_nonneg _) hMg0
  have hg_slice_int : ∀ x : Phase,
      Integrable (fun y : Phase => residualTripleG D N s t t' x y)
        (vlasovMeasure f s) := by
    intro x
    refine Integrable.of_bound
      (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable Mg ?_
    filter_upwards with y
    exact hG_bd x y
  have hL_slice_int : ∀ x : Phase,
      Integrable (fun z : Phase => residualTripleL χ f a s x z)
        (vlasovMeasure f s) := by
    intro x
    refine Integrable.of_bound
      (hLm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (2 * a ^ (-2 : ℝ)) ?_
    filter_upwards with z
    exact hL_bd x z
  have hc1 : ∀ x z : Phase, ∫ y : Phase,
      inner ℝ (residualTripleG D N s t t' x y)
        (residualTripleL χ f a s x z) ∂(vlasovMeasure f s) = 0 := by
    intro x z
    have hgcent_raw := beG_physIncrementKernel_centred (N := N) D hN1 hs0 ht0 ht'0
      hQg_bd x
    have hgcent : ∫ y : Phase, residualTripleG D N s t t' x y
        ∂(vlasovMeasure f s) = 0 := by
      simpa only [residualTripleG] using hgcent_raw
    calc ∫ y : Phase,
          inner ℝ (residualTripleG D N s t t' x y)
            (residualTripleL χ f a s x z) ∂(vlasovMeasure f s)
        = ∫ y : Phase,
            inner ℝ (residualTripleL χ f a s x z)
              (residualTripleG D N s t t' x y) ∂(vlasovMeasure f s) := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          exact (real_inner_comm _ _).symm
      _ = inner ℝ (residualTripleL χ f a s x z)
            (∫ y : Phase, residualTripleG D N s t t' x y
              ∂(vlasovMeasure f s)) :=
          integral_inner (hg_slice_int x) _
      _ = 0 := by rw [hgcent, inner_zero_right]
  have hc2 : ∀ x y : Phase, ∫ z : Phase,
      inner ℝ (residualTripleG D N s t t' x y)
        (residualTripleL χ f a s x z) ∂(vlasovMeasure f s) = 0 := by
    intro x y
    have hLcent : ∫ z : Phase, residualTripleL χ f a s x z
        ∂(vlasovMeasure f s) = 0 := by
      simpa only [residualTripleL] using regularisedForceKernel_centred D hs0 ha x
    calc ∫ z : Phase,
          inner ℝ (residualTripleG D N s t t' x y)
            (residualTripleL χ f a s x z) ∂(vlasovMeasure f s)
        = inner ℝ (residualTripleG D N s t t' x y)
            (∫ z : Phase, residualTripleL χ f a s x z
              ∂(vlasovMeasure f s)) :=
          integral_inner (hL_slice_int x) _
      _ = 0 := by rw [hLcent, inner_zero_right]
  have hres := indeA_sub_proj_sq_le (N := N) (vlasovMeasure f s)
    (fun x y z => inner ℝ (residualTripleG D N s t t' x y)
      (residualTripleL χ f a s x z)) (Mg * (2 * a ^ (-2 : ℝ)))
    hm0 hM_bd hc1 hc2
  have hM2' : ∫ x : Fin 3 → Phase,
        inner ℝ (residualTripleG D N s t t' (x 0) (x 1))
          (residualTripleL χ f a s (x 0) (x 2)) ^ 2
          ∂(Measure.pi fun _ : Fin 3 => vlasovMeasure f s) ≤
      Rg * (C0 * a ^ (-1 : ℝ)) := by
    simpa only [tripleDotKernel] using hM2
  calc ∫ W : Fin N → Phase,
        (indeA (fun x y z =>
            tripleDotKernel (beG (physIncrementKernel D N s t t'))
                (fun x y : Phase => regularisedForceKernel 2 χ a f s x y) x y z -
              triplePairProj (vlasovMeasure f s)
                (beG (physIncrementKernel D N s t t'))
                (fun x y : Phase => regularisedForceKernel 2 χ a f s x y) y z) N W) ^ 2
          ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s)
      ≤ 6 * (N : ℝ)⁻¹ * ∫ x : Fin 3 → Phase,
          inner ℝ (residualTripleG D N s t t' (x 0) (x 1))
            (residualTripleL χ f a s (x 0) (x 2)) ^ 2
            ∂(Measure.pi fun _ : Fin 3 => vlasovMeasure f s) := by
        simpa only [residualTripleG, residualTripleL, tripleDotKernel, triplePairProj,
          inde_q] using hres
    _ ≤ 6 * (N : ℝ)⁻¹ * (Rg * (C0 * a ^ (-1 : ℝ))) :=
        mul_le_mul_of_nonneg_left hM2' (by positivity)
    _ = (6 * C0) * (N : ℝ)⁻¹ * a ^ (-1 : ℝ) * Rg := by ring
end RieszChaos.ProofsB.E4Inc

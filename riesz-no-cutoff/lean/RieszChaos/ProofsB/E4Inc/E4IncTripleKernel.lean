module

public import RieszChaos.ProofsB.E4Inc.E4IncTriple
public import RieszChaos.Proofs.BeTriple
public import RieszChaos.ProofsB.E3.SoftGradA

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.ProofsB

/-- Scalar triple kernel `(z₁,z₂,z₃) ↦ ⟨g(z₁,z₂), L(z₁,z₃)⟩` for the
three-particle increment of TeX 3170. -/
noncomputable def tripleDotKernel (g L : Phase → Phase → Pos)
    (z₁ z₂ z₃ : Phase) : ℝ :=
  inner ℝ (g z₁ z₂) (L z₁ z₃)

/-- The normalized distinct-triple sum of `tripleDotKernel g L`. -/
noncomputable def tripleDotSum (g L : Phase → Phase → Pos)
    (N : ℕ) (W : Fin N → Phase) : ℝ :=
  indeA (tripleDotKernel g L) N W

/-- The pair projection `q(z₂,z₃) = ∫ z₁, ⟨g(z₁,z₂), L(z₁,z₃)⟩ dμ(z₁)`
of the three-particle kernel. -/
noncomputable def triplePairProj (μ : Measure Phase)
    (g L : Phase → Phase → Pos) (z₂ z₃ : Phase) : ℝ :=
  inde_q μ (tripleDotKernel g L) z₂ z₃

/-- **Three-particle increment norm decomposition.**  For a measurable bounded
vector kernel `g` (centred in its second slot) and a measurable bounded force
kernel `L` (centred in its second slot), with `L²` row and column bounds, the
normalized distinct-triple sum of `⟨g(zᵢ,zⱼ), L(zᵢ,zₖ)⟩` satisfies the
second-moment bound obtained by decomposing its pair projection. -/
theorem tripleDot_l2_decomp {N : ℕ} (hN : 2 ≤ N)
    (μ : Measure Phase) [IsProbabilityMeasure μ]
    (g L : Phase → Phase → Pos)
    (hg : Measurable (Function.uncurry g)) (hL : Measurable (Function.uncurry L))
    {Mg ML : ℝ} (hg_bd : ∀ x y, ‖g x y‖ ≤ Mg) (hL_bd : ∀ x z, ‖L x z‖ ≤ ML)
    (hg_cent : ∀ x, ∫ y, g x y ∂μ = 0)
    (hL_cent : ∀ x, ∫ z, L x z ∂μ = 0)
    {Rg Arow Acol : ℝ} (hRg : 0 ≤ Rg) (hArow : 0 ≤ Arow) (hAcol : 0 ≤ Acol)
    (hg_int : ∫ x : Phase, (∫ y : Phase, ‖g x y‖ ^ 2 ∂μ) ∂μ ≤ Rg)
    (hL_row : ∀ x : Phase, ∫ z : Phase, ‖L x z‖ ^ 2 ∂μ ≤ Arow)
    (hL_col : ∀ z : Phase, ∫ x : Phase, ‖L x z‖ ^ 2 ∂μ ≤ Acol) :
    ∫ W : Fin N → Phase, (tripleDotSum g L N W) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) ≤
      (Real.sqrt (6 * (N : ℝ)⁻¹ * (Rg * Arow)) +
        Real.sqrt (2 * (Rg * Acol))) ^ 2 := by
  classical
  have Mg0 : 0 ≤ Mg :=
    le_trans (norm_nonneg (g (0 : Phase) (0 : Phase))) (hg_bd 0 0)
  have ML0 : 0 ≤ ML :=
    le_trans (norm_nonneg (L (0 : Phase) (0 : Phase))) (hL_bd 0 0)
  let m₀ : Phase → Phase → Phase → ℝ := tripleDotKernel g L
  have hpair_xy : Measurable (fun p : Phase × Phase × Phase => (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hpair_xz : Measurable (fun p : Phase × Phase × Phase => (p.1, p.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hgm : Measurable (fun p : Phase × Phase × Phase => g p.1 p.2.1) :=
    hg.comp hpair_xy
  have hLm : Measurable (fun p : Phase × Phase × Phase => L p.1 p.2.2) :=
    hL.comp hpair_xz
  have hm : Measurable (fun p : Phase × Phase × Phase => m₀ p.1 p.2.1 p.2.2) := by
    dsimp [m₀, tripleDotKernel]
    exact continuous_inner.measurable.comp (hgm.prodMk hLm)
  have hM : ∀ x y z, |m₀ x y z| ≤ Mg * ML := by
    intro x y z
    dsimp [m₀, tripleDotKernel]
    calc |inner ℝ (g x y) (L x z)|
        ≤ ‖g x y‖ * ‖L x z‖ := abs_real_inner_le_norm _ _
      _ ≤ Mg * ML := mul_le_mul (hg_bd x y) (hL_bd x z) (norm_nonneg _) Mg0
  have hg_slice : ∀ x : Phase, Integrable (fun y : Phase => g x y) μ := by
    intro x
    refine Integrable.of_bound
      (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable Mg ?_
    filter_upwards with y
    exact hg_bd x y
  have hL_slice : ∀ x : Phase, Integrable (fun z : Phase => L x z) μ := by
    intro x
    refine Integrable.of_bound
      (hL.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ML ?_
    filter_upwards with z
    exact hL_bd x z
  have hg_cent' : ∀ x, ∫ y, g x y ∂μ = 0 := hg_cent
  have hL_cent' : ∀ x, ∫ z, L x z ∂μ = 0 := hL_cent
  have hc1 : ∀ x z, ∫ y, m₀ x y z ∂μ = 0 := by
    intro x z
    calc ∫ y, m₀ x y z ∂μ
        = ∫ y, inner ℝ (L x z) (g x y) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp [m₀, tripleDotKernel]
          exact (real_inner_comm (g x y) (L x z)).symm
      _ = inner ℝ (L x z) (∫ y, g x y ∂μ) := integral_inner (hg_slice x) (L x z)
      _ = 0 := by rw [hg_cent' x, inner_zero_right]
  have hc2 : ∀ x y, ∫ z, m₀ x y z ∂μ = 0 := by
    intro x y
    dsimp [m₀, tripleDotKernel]
    rw [integral_inner (hL_slice x) (g x y), hL_cent' x, inner_zero_right]
  have hm_slice_bdd : ∀ (x y : Phase), |m₀ x y (0 : Phase)| ≤ Mg * ML :=
    fun x y => hM x y 0
  have hM2_real : ∫ x : Fin 3 → Phase, (m₀ (x 0) (x 1) (x 2)) ^ 2
      ∂(Measure.pi fun _ : Fin 3 => μ) ≤ Rg * Arow := by
    let G : Phase × Phase × Phase → ℝ := fun q => (m₀ q.1 q.2.1 q.2.2) ^ 2
    have hGm : Measurable G := hm.pow_const 2
    have hGint_bdd : Integrable G (μ.prod (μ.prod μ)) :=
      inde_int_bdd _ _ hGm ((Mg * ML) ^ 2) (fun q => by
        dsimp [G]
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM q.1 q.2.1 q.2.2) 2)
    have hGint : Integrable (fun q : Phase × Phase × Phase =>
        (m₀ q.1 q.2.1 q.2.2) ^ 2) (μ.prod (μ.prod μ)) := hGint_bdd
    have hlin_sq : ∀ x y : Phase, Integrable (fun z : Phase => (m₀ x y z) ^ 2) μ := by
      intro x y
      refine inde_int_bdd μ (fun z => (m₀ x y z) ^ 2)
        ((hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).pow_const 2)
        ((Mg * ML) ^ 2) (fun z => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM x y z) 2)
    have hL_sq_int : ∀ x : Phase, Integrable (fun z : Phase => ‖L x z‖ ^ 2) μ := by
      intro x
      refine Integrable.of_bound
        (((hL.comp (measurable_const.prodMk measurable_id)).norm).pow_const 2).aestronglyMeasurable
        (ML ^ 2) ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hL_bd x z) 2
    have hinner_bound : ∀ x y : Phase,
        ∫ z : Phase, (m₀ x y z) ^ 2 ∂μ ≤ ‖g x y‖ ^ 2 * Arow := by
      intro x y
      have hpt : ∀ z : Phase, (m₀ x y z) ^ 2 ≤ ‖g x y‖ ^ 2 * ‖L x z‖ ^ 2 := by
        intro z
        dsimp [m₀, tripleDotKernel]
        have h := abs_real_inner_le_norm (g x y) (L x z)
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [sq_abs, mul_pow] at h2
        exact h2
      have hrhs : Integrable (fun z : Phase => ‖g x y‖ ^ 2 * ‖L x z‖ ^ 2) μ :=
        (hL_sq_int x).const_mul (‖g x y‖ ^ 2)
      calc ∫ z : Phase, (m₀ x y z) ^ 2 ∂μ
          ≤ ∫ z : Phase, ‖g x y‖ ^ 2 * ‖L x z‖ ^ 2 ∂μ :=
            integral_mono (hlin_sq x y) hrhs hpt
        _ = ‖g x y‖ ^ 2 * ∫ z : Phase, ‖L x z‖ ^ 2 ∂μ :=
            integral_const_mul _ _
        _ ≤ ‖g x y‖ ^ 2 * Arow :=
            mul_le_mul_of_nonneg_left (hL_row x) (sq_nonneg _)
    have hG_slice_int : ∀ x : Phase, Integrable (fun p : Phase × Phase => G (x, p.1, p.2))
        (μ.prod μ) := by
      intro x
      refine inde_int_bdd _ _ ?_ ((Mg * ML) ^ 2) (fun p => by
        dsimp [G]
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM x p.1 p.2) 2)
      exact hGm.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    have hgl2_meas : Measurable (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2) :=
      (hg.norm).pow_const 2
    have hgl2_prod_int : Integrable (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2)
        (μ.prod μ) := by
      refine Integrable.of_bound hgl2_meas.aestronglyMeasurable (Mg ^ 2) ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hg_bd p.1 p.2) 2
    have hgl2_outer_int : Integrable (fun x : Phase =>
        ∫ y : Phase, ‖g x y‖ ^ 2 ∂μ) μ := hgl2_prod_int.integral_prod_left
    have hgl2_y_int : ∀ x : Phase, Integrable (fun y : Phase => ‖g x y‖ ^ 2) μ := by
      intro x
      refine Integrable.of_bound
        (((hg.comp (measurable_const.prodMk measurable_id)).norm).pow_const 2).aestronglyMeasurable
        (Mg ^ 2) ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hg_bd x y) 2
    have hG_outer_int : Integrable (fun x : Phase =>
        ∫ p : Phase × Phase, G (x, p.1, p.2) ∂(μ.prod μ)) μ :=
      hGint.integral_prod_left
    have hrhs_outer_int : Integrable (fun x : Phase =>
        ∫ y : Phase, ‖g x y‖ ^ 2 * Arow ∂μ) μ := by
      have : (fun x : Phase => ∫ y : Phase, ‖g x y‖ ^ 2 * Arow ∂μ) =
          fun x => (∫ y : Phase, ‖g x y‖ ^ 2 ∂μ) * Arow := by
        funext x
        rw [integral_mul_const]
      rw [this]
      exact hgl2_outer_int.mul_const Arow
    have hpoint_x : ∀ x : Phase,
        ∫ p : Phase × Phase, G (x, p.1, p.2) ∂(μ.prod μ) ≤
          ∫ y : Phase, ‖g x y‖ ^ 2 * Arow ∂μ := by
      intro x
      have hprod_eq : ∫ p : Phase × Phase, G (x, p.1, p.2) ∂(μ.prod μ) =
          ∫ y : Phase, ∫ z : Phase, (m₀ x y z) ^ 2 ∂μ ∂μ := by
        rw [integral_prod (fun p : Phase × Phase => (m₀ x p.1 p.2) ^ 2) (hG_slice_int x)]
      rw [hprod_eq]
      have hrhs_y_int : ∀ y : Phase,
          Integrable (fun z : Phase => (m₀ x y z) ^ 2) μ := fun y => hlin_sq x y
      refine integral_mono ?_ ?_ (fun y => hinner_bound x y)
      · exact (hG_slice_int x).integral_prod_left
      · exact (hgl2_y_int x).mul_const Arow
    calc ∫ x : Fin 3 → Phase, (m₀ (x 0) (x 1) (x 2)) ^ 2
          ∂(Measure.pi fun _ : Fin 3 => μ)
        = ∫ q : Phase × Phase × Phase, (m₀ q.1 q.2.1 q.2.2) ^ 2
            ∂(μ.prod (μ.prod μ)) := RieszChaos.Proofs.be_integral_triple hGm
      _ = ∫ x : Phase, ∫ p : Phase × Phase, (m₀ x p.1 p.2) ^ 2
            ∂(μ.prod μ) ∂μ := integral_prod _ hGint
      _ ≤ ∫ x : Phase, ∫ y : Phase, ‖g x y‖ ^ 2 * Arow ∂μ ∂μ :=
          integral_mono hG_outer_int hrhs_outer_int hpoint_x
      _ = (∫ x : Phase, ∫ y : Phase, ‖g x y‖ ^ 2 ∂μ ∂μ) * Arow := by
          rw [show (fun x : Phase => ∫ y : Phase, ‖g x y‖ ^ 2 * Arow ∂μ) =
              fun x => (∫ y : Phase, ‖g x y‖ ^ 2 ∂μ) * Arow from by
                funext x; rw [integral_mul_const]]
          rw [integral_mul_const]
      _ ≤ Rg * Arow := mul_le_mul_of_nonneg_right hg_int hArow
  have hQ2_real : ∫ p : Phase × Phase, (triplePairProj μ g L p.1 p.2) ^ 2
      ∂(μ.prod μ) ≤ Rg * Acol := by
    let q : Phase → Phase → ℝ := triplePairProj μ g L
    have hqm : Measurable (Function.uncurry q) := by
      dsimp [q, triplePairProj]
      exact inde_q_meas μ m₀ hm
    have hqM : ∀ y z, |q y z| ≤ Mg * ML := by
      intro y z
      dsimp [q, triplePairProj]
      exact inde_q_bdd μ m₀ (Mg * ML) hM y z
    have hq_slice_int : ∀ y : Phase, Integrable (fun z => q y z ^ 2) μ := by
      intro y
      refine inde_int_bdd μ (fun z => q y z ^ 2)
        ((hqm.comp (measurable_const.prodMk measurable_id)).pow_const 2)
        ((Mg * ML) ^ 2) (fun z => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hqM y z) 2)
    have hq_prod_int : Integrable (fun p : Phase × Phase => q p.1 p.2 ^ 2)
        (μ.prod μ) :=
      inde_int_bdd _ _ (hqm.pow_const 2) ((Mg * ML) ^ 2) (fun p => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hqM p.1 p.2) 2)
    have hgl2_meas_q : Measurable (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2) :=
      hg.norm.pow_const 2
    have hgl2_prod_int : Integrable (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2)
        (μ.prod μ) := by
      refine Integrable.of_bound hgl2_meas_q.aestronglyMeasurable (Mg ^ 2) ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hg_bd p.1 p.2) 2
    have hL_sq_col_int : ∀ z : Phase, Integrable (fun x : Phase => ‖L x z‖ ^ 2) μ := by
      intro z
      refine Integrable.of_bound
        (((hL.comp (measurable_id.prodMk measurable_const)).norm).pow_const 2).aestronglyMeasurable
        (ML ^ 2) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hL_bd x z) 2
    have hg_sq_col_int : ∀ y : Phase, Integrable (fun x : Phase => ‖g x y‖ ^ 2) μ := by
      intro y
      refine Integrable.of_bound
        (((hg.comp (measurable_id.prodMk measurable_const)).norm).pow_const 2).aestronglyMeasurable
        (Mg ^ 2) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hg_bd x y) 2
    have hq_point : ∀ y z : Phase, q y z ^ 2 ≤
        (∫ x : Phase, ‖g x y‖ ^ 2 ∂μ) * Acol := by
      intro y z
      let Gy : ℝ := ∫ x : Phase, ‖g x y‖ ^ 2 ∂μ
      let Lz : ℝ := ∫ x : Phase, ‖L x z‖ ^ 2 ∂μ
      have hGy0 : 0 ≤ Gy := integral_nonneg fun x => sq_nonneg _
      have hLz0 : 0 ≤ Lz := integral_nonneg fun x => sq_nonneg _
      have hf_meas : AEMeasurable (fun x : Phase => ‖g x y‖) μ :=
        (hg.comp (measurable_id.prodMk measurable_const)).norm.aemeasurable
      have hh_meas : AEMeasurable (fun x : Phase => ‖L x z‖) μ :=
        (hL.comp (measurable_id.prodMk measurable_const)).norm.aemeasurable
      have hf2_int : Integrable (fun x : Phase => ‖g x y‖ ^ 2) μ := hg_sq_col_int y
      have hh2_int : Integrable (fun x : Phase => ‖L x z‖ ^ 2) μ := hL_sq_col_int z
      have hinner_meas : Measurable (fun x : Phase => inner ℝ (g x y) (L x z)) :=
        continuous_inner.measurable.comp
          ((hg.comp (measurable_id.prodMk measurable_const)).prodMk
            (hL.comp (measurable_id.prodMk measurable_const)))
      have hinner_int : Integrable (fun x : Phase => inner ℝ (g x y) (L x z)) μ := by
        refine Integrable.of_bound hinner_meas.aestronglyMeasurable (Mg * ML) ?_
        filter_upwards with x
        rw [Real.norm_eq_abs]
        calc |inner ℝ (g x y) (L x z)|
            ≤ ‖g x y‖ * ‖L x z‖ := abs_real_inner_le_norm _ _
          _ ≤ Mg * ML := mul_le_mul (hg_bd x y) (hL_bd x z) (norm_nonneg _) Mg0
      have hfh_int : Integrable (fun x : Phase => ‖g x y‖ * ‖L x z‖) μ := by
        refine Integrable.of_bound
          (((hg.comp (measurable_id.prodMk measurable_const)).norm.mul
            (hL.comp (measurable_id.prodMk measurable_const)).norm).aestronglyMeasurable)
          (Mg * ML) ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul (hg_bd x y) (hL_bd x z) (norm_nonneg _) Mg0
      have h2 : |q y z| ≤ ∫ x : Phase, ‖g x y‖ * ‖L x z‖ ∂μ := by
        dsimp [q, triplePairProj, inde_q, m₀, tripleDotKernel]
        refine (abs_integral_le_integral_abs).trans ?_
        refine integral_mono hinner_int.abs hfh_int (fun x => ?_)
        exact abs_real_inner_le_norm _ _
      have hCS := RieszChaos.ProofsB.SoftGrad.real_abs_integral_mul_le
        (μ := μ) hf_meas hh_meas hf2_int hh2_int
      have hfh_nonneg : 0 ≤ ∫ x : Phase, ‖g x y‖ * ‖L x z‖ ∂μ :=
        integral_nonneg fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have h3 : (∫ x : Phase, ‖g x y‖ * ‖L x z‖ ∂μ) ≤
          Real.sqrt Gy * Real.sqrt Lz := by
        rw [← abs_of_nonneg hfh_nonneg]
        exact hCS
      have hq_abs : |q y z| ≤ Real.sqrt Gy * Real.sqrt Lz := h2.trans h3
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hq_abs 2
      have hpow : (Real.sqrt Gy * Real.sqrt Lz) ^ 2 = Gy * Lz := by
        rw [mul_pow, Real.sq_sqrt hGy0, Real.sq_sqrt hLz0]
      have hleGy : q y z ^ 2 ≤ Gy * Lz := by
        rw [← sq_abs]
        exact hsq.trans_eq hpow
      have hLz_le : Lz ≤ Acol := hL_col z
      exact hleGy.trans (mul_le_mul_of_nonneg_left hLz_le hGy0)
    have hinner_q_le : ∀ y : Phase,
        ∫ z : Phase, q y z ^ 2 ∂μ ≤ (∫ x : Phase, ‖g x y‖ ^ 2 ∂μ) * Acol := by
      intro y
      calc ∫ z : Phase, q y z ^ 2 ∂μ
          ≤ ∫ z : Phase, (∫ x : Phase, ‖g x y‖ ^ 2 ∂μ) * Acol ∂μ :=
            integral_mono (hq_slice_int y) (integrable_const _) (fun z => hq_point y z)
        _ = (∫ x : Phase, ‖g x y‖ ^ 2 ∂μ) * Acol := by
            rw [integral_const, probReal_univ]
            simp
    have hgl2_swapped_eq : (∫ y : Phase, ∫ x : Phase, ‖g x y‖ ^ 2 ∂μ ∂μ) =
        ∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μ.prod μ) :=
      (integral_prod_symm (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2) hgl2_prod_int).symm
    have hgl2_prod_le : ∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μ.prod μ) ≤ Rg := by
      rw [integral_prod _ hgl2_prod_int]
      exact hg_int
    calc ∫ p : Phase × Phase, q p.1 p.2 ^ 2 ∂(μ.prod μ)
        = ∫ y : Phase, ∫ z : Phase, q y z ^ 2 ∂μ ∂μ :=
          integral_prod (fun p : Phase × Phase => q p.1 p.2 ^ 2) hq_prod_int
      _ ≤ ∫ y : Phase, (∫ x : Phase, ‖g x y‖ ^ 2 ∂μ) * Acol ∂μ :=
          integral_mono hq_prod_int.integral_prod_left
            ((hgl2_prod_int.integral_prod_right).mul_const Acol) hinner_q_le
      _ = (∫ y : Phase, ∫ x : Phase, ‖g x y‖ ^ 2 ∂μ ∂μ) * Acol := by
          rw [integral_mul_const]
      _ = (∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μ.prod μ)) * Acol := by
          rw [hgl2_swapped_eq]
      _ ≤ Rg * Acol := mul_le_mul_of_nonneg_right hgl2_prod_le hAcol
  have hmain := inde_l2_decomp (N := N) hN μ m₀ (Mg * ML) hm hM hc1 hc2
  rw [show tripleDotSum g L N = indeA m₀ N from rfl]
  refine hmain.trans ?_
  apply pow_le_pow_left₀ (by positivity) _ 2
  apply add_le_add
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hM2_real (by positivity))
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hQ2_real (by positivity))

end RieszChaos.ProofsB.E4Inc

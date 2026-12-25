module

public import RieszChaos.ProofsB.E4Inc.E4IncPhysTripleCore

public import RieszChaos.ProofsB.E4Inc.E4IncPhysRowPair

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
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

set_option maxHeartbeats 790000 in
/-- The fully centred distinct-triple residual of `tripleDotKernel g L` has
squared `L²` norm at most `12 N⁻¹ Rg (Arow + Acol)`. -/
theorem tripleDotSum_centred_residual_sq_le
    {N : ℕ} (hN : 2 ≤ N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (g L : Phase → Phase → Pos)
    (hg : Measurable (Function.uncurry g)) (hL : Measurable (Function.uncurry L))
    {Mg ML Rg Arow Acol : ℝ}
    (hMg0 : 0 ≤ Mg) (hML0 : 0 ≤ ML)
    (hRg : 0 ≤ Rg) (hArow : 0 ≤ Arow) (hAcol : 0 ≤ Acol)
    (hg_bd : ∀ x y, ‖g x y‖ ≤ Mg) (hL_bd : ∀ x z, ‖L x z‖ ≤ ML)
    (hg_cent : ∀ x, ∫ y, g x y ∂μ = 0)
    (hL_cent : ∀ x, ∫ z, L x z ∂μ = 0)
    (hg_int : ∫ x : Phase, (∫ y : Phase, ‖g x y‖ ^ 2 ∂μ) ∂μ ≤ Rg)
    (hL_row : ∀ x : Phase, ∫ z : Phase, ‖L x z‖ ^ 2 ∂μ ≤ Arow)
    (hL_col : ∀ z : Phase, ∫ x : Phase, ‖L x z‖ ^ 2 ∂μ ≤ Acol) :
    ∫ W : Fin N → Phase,
        (indeA (fun x y z => tripleDotKernel g L x y z -
          RieszChaos.ProofsB.inde_q μ (tripleDotKernel g L) y z) N W) ^ 2
          ∂(Measure.pi fun _ : Fin N => μ) ≤
      12 * (N : ℝ)⁻¹ * (Rg * Arow + Rg * Acol) := by
  classical
  let m₀ : Phase → Phase → Phase → ℝ := tripleDotKernel g L
  let q : Phase → Phase → ℝ := RieszChaos.ProofsB.inde_q μ m₀
  let mc : Phase → Phase → Phase → ℝ := fun x y z => m₀ x y z - q y z
  have Mg0 : 0 ≤ Mg := hMg0
  have ML0 : 0 ≤ ML := hML0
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
    have h := abs_real_inner_le_norm (g x y) (L x z)
    exact h.trans (mul_le_mul (hg_bd x y) (hL_bd x z) (norm_nonneg _) Mg0)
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
  have hc1 : ∀ x z, ∫ y, m₀ x y z ∂μ = 0 := by
    intro x z
    have h1 : ∫ y, m₀ x y z ∂μ = ∫ y, inner ℝ (L x z) (g x y) ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      dsimp [m₀, tripleDotKernel]
      exact (real_inner_comm (g x y) (L x z)).symm
    rw [h1, integral_inner (hg_slice x) (L x z), hg_cent x, inner_zero_right]
  have hc2 : ∀ x y, ∫ z, m₀ x y z ∂μ = 0 := by
    intro x y
    dsimp [m₀, tripleDotKernel]
    rw [integral_inner (hL_slice x) (g x y), hL_cent x, inner_zero_right]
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
      have hmono := integral_mono (hlin_sq x y) hrhs hpt
      have hconst : ∫ z : Phase, ‖g x y‖ ^ 2 * ‖L x z‖ ^ 2 ∂μ =
          ‖g x y‖ ^ 2 * ∫ z : Phase, ‖L x z‖ ^ 2 ∂μ := integral_const_mul _ _
      rw [hconst] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left (hL_row x) (sq_nonneg _))
    have hG_slice_int : ∀ x : Phase, Integrable (fun p : Phase × Phase => G (x, p.1, p.2))
        (μ.prod μ) := by
      intro x
      refine inde_int_bdd _ _ ?_ ((Mg * ML) ^ 2) (fun p => by
        dsimp [G]
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM x p.1 p.2) 2)
      exact hGm.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    have hgl2_meas : Measurable (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2) :=
      hg.norm.pow_const 2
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
    have hmain := calc ∫ x : Fin 3 → Phase, (m₀ (x 0) (x 1) (x 2)) ^ 2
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
    exact hmain
  have hqm : Measurable (Function.uncurry q) := by
    dsimp [q, m₀]
    exact inde_q_meas μ (tripleDotKernel g L) hm
  have hqM : ∀ y z, |q y z| ≤ Mg * ML := by
    intro y z
    dsimp [q]
    exact inde_q_bdd μ m₀ (Mg * ML) hM y z
  have hq_prod_int : Integrable (fun p : Phase × Phase => q p.1 p.2 ^ 2)
      (μ.prod μ) :=
    inde_int_bdd _ _ (hqm.pow_const 2) ((Mg * ML) ^ 2) (fun p => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hqM p.1 p.2) 2)
  have hQ2_real : ∫ p : Phase × Phase, q p.1 p.2 ^ 2 ∂(μ.prod μ) ≤ Rg * Acol := by
    have hq_slice_int : ∀ y : Phase, Integrable (fun z => q y z ^ 2) μ := by
      intro y
      refine inde_int_bdd μ (fun z => q y z ^ 2)
        ((hqm.comp (measurable_const.prodMk measurable_id)).pow_const 2)
        ((Mg * ML) ^ 2) (fun z => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hqM y z) 2)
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
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hg_bd x y) (hL_bd x z) (norm_nonneg _) Mg0)
      have hfh_int : Integrable (fun x : Phase => ‖g x y‖ * ‖L x z‖) μ := by
        refine Integrable.of_bound
          (((hg.comp (measurable_id.prodMk measurable_const)).norm.mul
            (hL.comp (measurable_id.prodMk measurable_const)).norm).aestronglyMeasurable)
          (Mg * ML) ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul (hg_bd x y) (hL_bd x z) (norm_nonneg _) Mg0
      have h2 : |q y z| ≤ ∫ x : Phase, ‖g x y‖ * ‖L x z‖ ∂μ := by
        dsimp [q, inde_q, m₀, tripleDotKernel]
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
      exact hleGy.trans (mul_le_mul_of_nonneg_left (hL_col z) hGy0)
    have hinner_q_le : ∀ y : Phase,
        ∫ z : Phase, q y z ^ 2 ∂μ ≤ (∫ x : Phase, ‖g x y‖ ^ 2 ∂μ) * Acol := by
      intro y
      have hmono := integral_mono (hq_slice_int y)
        (integrable_const ((∫ x : Phase, ‖g x y‖ ^ 2 ∂μ) * Acol))
        (fun z => hq_point y z)
      have hconst : ∫ _z : Phase, (∫ x : Phase, ‖g x y‖ ^ 2 ∂μ) * Acol ∂μ =
          (∫ x : Phase, ‖g x y‖ ^ 2 ∂μ) * Acol := by
        rw [integral_const, probReal_univ]
        simp
      rwa [hconst] at hmono
    have hgl2_swapped_eq : (∫ y : Phase, ∫ x : Phase, ‖g x y‖ ^ 2 ∂μ ∂μ) =
        ∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μ.prod μ) :=
      (integral_prod_symm (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2) hgl2_prod_int).symm
    have hgl2_prod_le : ∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μ.prod μ) ≤ Rg := by
      rw [integral_prod _ hgl2_prod_int]
      exact hg_int
    have hmain := calc ∫ p : Phase × Phase, q p.1 p.2 ^ 2 ∂(μ.prod μ)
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
    exact hmain
  -- centring of the pair projection and of the centred residual
  have hq_marg1 : ∀ z : Phase, ∫ y : Phase, q y z ∂μ = 0 := by
    intro z
    dsimp [q, m₀]
    exact inde_F1 μ (tripleDotKernel g L) hm (Mg * ML) hM hc1 z
  have hq_marg2 : ∀ y : Phase, ∫ z : Phase, q y z ∂μ = 0 := by
    intro y
    dsimp [q, m₀]
    exact inde_F2 μ (tripleDotKernel g L) hm (Mg * ML) hM hc2 y
  have hqm_y : ∀ z : Phase, Integrable (fun y : Phase => q y z) μ := by
    intro z
    refine inde_int_bdd μ _ ?_ (Mg * ML) (fun y => hqM y z)
    exact hqm.comp (measurable_id.prodMk measurable_const)
  have hqm_z : ∀ y : Phase, Integrable (fun z : Phase => q y z) μ := by
    intro y
    refine inde_int_bdd μ _ ?_ (Mg * ML) (fun z => hqM y z)
    exact hqm.comp (measurable_const.prodMk measurable_id)
  have hcm_meas : Measurable (fun p : Phase × Phase × Phase => mc p.1 p.2.1 p.2.2) := by
    have hmap_q : Measurable (fun p : Phase × Phase × Phase =>
        (p.2.1, p.2.2)) :=
      (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
    have hqcomp : Measurable (fun p : Phase × Phase × Phase =>
        q p.2.1 p.2.2) := hqm.comp hmap_q
    exact hm.sub hqcomp
  have hcm_bdd : ∀ x y z, |mc x y z| ≤ 2 * (Mg * ML) := by
    intro x y z
    dsimp [mc]
    have h1 := hM x y z
    have h2 := hqM y z
    have := abs_sub (m₀ x y z) (q y z)
    linarith
  have hc0m : ∀ y z, ∫ x, mc x y z ∂μ = 0 := by
    intro y z
    have hm0int : Integrable (fun x => m₀ x y z) μ := by
      refine inde_int_bdd μ _ ?_ (Mg * ML) (fun x => hM x y z)
      exact hm.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))
    have hqint : Integrable (fun _x : Phase => q y z) μ := integrable_const _
    have hsub := integral_sub hm0int hqint
    have hqeq : ∫ x, m₀ x y z ∂μ = q y z := rfl
    have hone : ∫ _x : Phase, q y z ∂μ = q y z := e4_integral_const_prob (q y z)
    rw [show (fun x => mc x y z) = fun x => m₀ x y z - q y z from rfl, hsub,
      hqeq, hone, sub_self]
  have hm0_y_int : ∀ x z, Integrable (fun y => m₀ x y z) μ := by
    intro x z
    refine inde_int_bdd μ _ ?_ (Mg * ML) (fun y => hM x y z)
    exact hm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hm0_z_int : ∀ x y, Integrable (fun z => m₀ x y z) μ := by
    intro x y
    refine inde_int_bdd μ _ ?_ (Mg * ML) (fun z => hM x y z)
    exact hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hc1m : ∀ x z, ∫ y, mc x y z ∂μ = 0 := by
    intro x z
    have hsub := integral_sub (hm0_y_int x z) (hqm_y z)
    rw [show (fun y => mc x y z) = fun y => m₀ x y z - q y z from rfl,
      hsub, hc1 x z, hq_marg1 z, sub_zero]
  have hc2m : ∀ x y, ∫ z, mc x y z ∂μ = 0 := by
    intro x y
    have hsub := integral_sub (hm0_z_int x y) (hqm_z y)
    rw [show (fun z => mc x y z) = fun z => m₀ x y z - q y z from rfl,
      hsub, hc2 x y, hq_marg2 y, sub_zero]
  have hcm3 : Measurable (fun W : Fin 3 → Phase => mc (W 0) (W 1) (W 2)) :=
    RieszChaos.ProofsB.inde_meas_tri (N := 3) hcm_meas 0 1 2
  have hcm_int : Integrable (fun W : Fin 3 → Phase => mc (W 0) (W 1) (W 2) ^ 2)
      (Measure.pi fun _ : Fin 3 => μ) :=
    inde_int_bdd _ _ (hcm3.pow_const 2) ((2 * (Mg * ML)) ^ 2) (fun W => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcm_bdd _ _ _) 2)
  have hq_fin3 : (∫ W : Fin 3 → Phase, q (W 1) (W 2) ^ 2
        ∂(Measure.pi fun _ : Fin 3 => μ)) =
      ∫ p : Phase × Phase, q p.1 p.2 ^ 2 ∂(μ.prod μ) := by
    let gidx : Fin 2 → Fin 3 := ![1, 2]
    have hginj : Function.Injective gidx := by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp [gidx] at h ⊢
    exact RieszChaos.ProofsB.inda_two_marginal μ gidx hginj
      (fun y z => q y z ^ 2) (hqm.pow_const 2)
  have hq_int3 : Integrable (fun W : Fin 3 → Phase =>
      q (W 1) (W 2) ^ 2) (Measure.pi fun _ : Fin 3 => μ) := by
    have hq12 : Measurable (fun W : Fin 3 → Phase => q (W 1) (W 2)) :=
      RieszChaos.ProofsB.inde_meas_pair (N := 3) hqm 1 2
    refine inde_int_bdd _ _ (hq12.pow_const 2) ((Mg * ML) ^ 2) (fun W => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hqM (W 1) (W 2)) 2)
  have hm0_int3 : Integrable (fun W : Fin 3 → Phase =>
      m₀ (W 0) (W 1) (W 2) ^ 2) (Measure.pi fun _ : Fin 3 => μ) := by
    have hm012 : Measurable (fun W : Fin 3 → Phase =>
        m₀ (W 0) (W 1) (W 2)) :=
      RieszChaos.ProofsB.inde_meas_tri (N := 3) hm 0 1 2
    refine inde_int_bdd _ _ (hm012.pow_const 2) ((Mg * ML) ^ 2) (fun W => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM (W 0) (W 1) (W 2)) 2)
  have hM2_mc : (∫ W : Fin 3 → Phase, mc (W 0) (W 1) (W 2) ^ 2
        ∂(Measure.pi fun _ : Fin 3 => μ)) ≤
      2 * (Rg * Arow + Rg * Acol) := by
    have hpt : ∀ W : Fin 3 → Phase,
        mc (W 0) (W 1) (W 2) ^ 2 ≤
          2 * m₀ (W 0) (W 1) (W 2) ^ 2 + 2 * q (W 1) (W 2) ^ 2 := by
      intro W
      dsimp [mc]
      nlinarith [sq_nonneg (m₀ (W 0) (W 1) (W 2) + q (W 1) (W 2))]
    have hrhs_int : Integrable (fun W : Fin 3 → Phase =>
        2 * m₀ (W 0) (W 1) (W 2) ^ 2 + 2 * q (W 1) (W 2) ^ 2)
        (Measure.pi fun _ : Fin 3 => μ) :=
      (hm0_int3.const_mul 2).add (hq_int3.const_mul 2)
    have hmono := integral_mono hcm_int hrhs_int hpt
    have hrhs_val : ∫ W : Fin 3 → Phase,
        (2 * m₀ (W 0) (W 1) (W 2) ^ 2 + 2 * q (W 1) (W 2) ^ 2)
          ∂(Measure.pi fun _ : Fin 3 => μ) =
        2 * (∫ W : Fin 3 → Phase, m₀ (W 0) (W 1) (W 2) ^ 2
            ∂(Measure.pi fun _ : Fin 3 => μ)) +
          2 * (∫ W : Fin 3 → Phase, q (W 1) (W 2) ^ 2
            ∂(Measure.pi fun _ : Fin 3 => μ)) := by
      rw [integral_add (hm0_int3.const_mul 2) (hq_int3.const_mul 2),
        integral_const_mul, integral_const_mul]
    rw [hrhs_val] at hmono
    have hq_le : (∫ W : Fin 3 → Phase, q (W 1) (W 2) ^ 2
          ∂(Measure.pi fun _ : Fin 3 => μ)) ≤ Rg * Acol := by
      rw [hq_fin3]
      exact hQ2_real
    have hsum_le : 2 * (∫ W : Fin 3 → Phase, m₀ (W 0) (W 1) (W 2) ^ 2
          ∂(Measure.pi fun _ : Fin 3 => μ)) +
        2 * (∫ W : Fin 3 → Phase, q (W 1) (W 2) ^ 2
          ∂(Measure.pi fun _ : Fin 3 => μ)) ≤
        2 * (Rg * Arow + Rg * Acol) := by
      nlinarith [hM2_real, hq_le]
    exact hmono.trans hsum_le
  have hA3 := RieszChaos.ProofsB.inda_A3 (N := N) μ mc hcm3 hcm_int hc0m hc1m hc2m
  have hA3' : (∫ W : Fin N → Phase, (indeA mc N W) ^ 2
      ∂(Measure.pi fun _ : Fin N => μ)) ≤
      6 * (N : ℝ)⁻¹ * (∫ W : Fin 3 → Phase, mc (W 0) (W 1) (W 2) ^ 2
        ∂(Measure.pi fun _ : Fin 3 => μ)) := by
    simpa [indeA] using hA3
  have hNinv0 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (by positivity)
  have hstep : 6 * (N : ℝ)⁻¹ * (∫ W : Fin 3 → Phase,
      mc (W 0) (W 1) (W 2) ^ 2 ∂(Measure.pi fun _ : Fin 3 => μ)) ≤
      6 * (N : ℝ)⁻¹ * (2 * (Rg * Arow + Rg * Acol)) :=
    mul_le_mul_of_nonneg_left hM2_mc (mul_nonneg (by norm_num) hNinv0)
  have hfinal : (∫ W : Fin N → Phase, (indeA mc N W) ^ 2
      ∂(Measure.pi fun _ : Fin N => μ)) ≤
      12 * (N : ℝ)⁻¹ * (Rg * Arow + Rg * Acol) := by
    have h1 := hA3'.trans hstep
    have heq : 6 * (N : ℝ)⁻¹ * (2 * (Rg * Arow + Rg * Acol)) =
        12 * (N : ℝ)⁻¹ * (Rg * Arow + Rg * Acol) := by ring
    rwa [heq] at h1
  simpa [mc, m₀] using hfinal


end RieszChaos.ProofsB.E4Inc

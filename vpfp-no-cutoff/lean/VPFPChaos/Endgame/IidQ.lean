module

public import VPFPChaos.Endgame.DefsForce
public import VPFPChaos.Infra.Entropy.Gibbs
public import VPFPChaos.Limit.Field
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Measurability and finite bounds for the thinned-force exponential. -/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Hierarchy (Qf Dd rd)

/-- The assignment law has total mass one. -/
instance instProbabilityAssignLaw : IsProbabilityMeasure assignLaw where
  measure_univ := by
    norm_num [assignLaw, add_apply, smul_apply]
    have he := congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞))
      (show (4 : ℝ≥0)⁻¹ + 4⁻¹ + 2⁻¹ = 1 by norm_num)
    simpa [ENNReal.coe_inv (show (4 : ℝ≥0) ≠ 0 by norm_num),
      ENNReal.coe_inv (show (2 : ℝ≥0) ≠ 0 by norm_num)] using he

/-- Each independent thinning law is a probability. -/
instance instProbabilityThinLaw (N : ℕ) : IsProbabilityMeasure (thinLaw N) := by
  unfold thinLaw
  infer_instance

/-- The sharp far cutoff is Borel, with no continuity claim at its edge. -/
theorem measurable_KD (I : Interaction) (D : ℝ) : Measurable (KD I D) := by
  have hd : Measurable (dper I.geom) := (Metric.continuous_infDist_pt (s := I.geom.periods)).measurable
  exact (kernel_measurable I).ite (measurableSet_le measurable_const hd) measurable_const

/-- The thinned matrix entries are jointly measurable in both samples
and the finite assignment. -/
theorem measurable_Mmat (I : Interaction) (N : ℕ) (D : ℝ) (i j : Fin N) :
    Measurable (fun p : (Fin N → Pos) × ((Fin N → Pos) × (Fin N → Fin 3)) =>
      Mmat I N D p.1 p.2.1 p.2.2 i j) := by
  let P := (Fin N → Pos) × ((Fin N → Pos) × (Fin N → Fin 3))
  have hxi : Measurable (fun p : P => p.1 i) := (measurable_pi_apply i).comp measurable_fst
  have hxj : Measurable (fun p : P => p.1 j) := (measurable_pi_apply j).comp measurable_fst
  have hyj : Measurable (fun p : P => p.2.1 j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
  have hai : Measurable (fun p : P => p.2.2 i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  have haj : Measurable (fun p : P => p.2.2 j) :=
    (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  unfold Mmat
  apply Measurable.ite
    ((measurableSet_eq_fun hai measurable_const).inter (measurableSet_eq_fun haj measurable_const))
    _ measurable_const
  exact (show Measurable (fun _ : P => (N : ℝ)⁻¹) from measurable_const).smul (((measurable_KD I D).comp (hxi.sub hxj)).sub
    ((measurable_KD I D).comp (hxi.sub hyj)))

/-- The row/column event can be used as a measurable sharp cutoff. -/
theorem measurableSet_GoodM (I : Interaction) (N : ℕ) (D CA : ℝ) :
    MeasurableSet {p : (Fin N → Pos) × ((Fin N → Pos) × (Fin N → Fin 3)) |
      GoodM I N D CA p.1 p.2.1 p.2.2} := by
  rw [show {p : (Fin N → Pos) × ((Fin N → Pos) × (Fin N → Fin 3)) |
      GoodM I N D CA p.1 p.2.1 p.2.2} = ((⋂ i : Fin N, {p : (Fin N → Pos) × ((Fin N → Pos) × (Fin N → Fin 3)) |
        (∑ j, ‖Mmat I N D p.1 p.2.1 p.2.2 i j‖) ≤ CA}) ∩
    (⋂ j : Fin N, {p : (Fin N → Pos) × ((Fin N → Pos) × (Fin N → Fin 3)) |
        (∑ i, ‖Mmat I N D p.1 p.2.1 p.2.2 i j‖) ≤ CA})) by
    ext p
    simp [GoodM]]
  exact (MeasurableSet.iInter fun i => measurableSet_le
    (Finset.measurable_sum _ (fun j _ => (measurable_Mmat I N D i j).norm)) measurable_const).inter
    (MeasurableSet.iInter fun j => measurableSet_le
      (Finset.measurable_sum _ (fun i _ => (measurable_Mmat I N D i j).norm)) measurable_const)

/-- The log moment is measurable and bounded, even when no row/column
event is good or the assignment space has zero labels. -/
theorem Vfun_bounded (I : Interaction) (N : ℕ) (D q CA : ℝ) (hq : 0 ≤ q)
    (ρ : Measure Pos) [IsProbabilityMeasure ρ] :
    Measurable (Vfun I N D q CA ρ) ∧ ∀ x, 0 ≤ Vfun I N D q CA ρ x ∧ Vfun I N D q CA ρ x ≤ q * N * CA ^ 2 := by
  classical
  let μ := (Measure.pi fun _ : Fin N => ρ).prod (thinLaw N)
  let F := fun p : (Fin N → Pos) × ((Fin N → Pos) × (Fin N → Fin 3)) =>
    Real.exp (q * (if GoodM I N D CA p.1 p.2.1 p.2.2 then 1 else 0) *
      ∑ i, ‖Mone I N D p.1 p.2.1 p.2.2 i‖^2)
  let B := q * N * CA^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hF : Measurable F := by
    apply Real.measurable_exp.comp
    apply Measurable.mul
    · exact measurable_const.mul (Measurable.ite (measurableSet_GoodM I N D CA)
        measurable_const measurable_const)
    · exact Finset.measurable_sum _ (fun i _ =>
        ((Finset.measurable_sum _ (fun j _ => measurable_Mmat I N D i j)).norm.pow_const 2))
  have hlo p : 1 ≤ F p := by
    apply Real.one_le_exp
    split <;> positivity
  have hhi p : F p ≤ Real.exp B := by
    apply Real.exp_le_exp.mpr
    by_cases hg : GoodM I N D CA p.1 p.2.1 p.2.2
    · rw [ite_eq_left hg,mul_one]
      have hi (i : Fin N) : ‖Mone I N D p.1 p.2.1 p.2.2 i‖ ≤ CA :=
        (norm_sum_le _ _).trans (hg.1 i)
      have hh : ∑ i, ‖Mone I N D p.1 p.2.1 p.2.2 i‖^2 ≤ (N : ℝ) * CA^2 := by
        exact (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hi i) 2).trans_eq (by simp)
      unfold B
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hh hq
    · simpa [hg] using hB
  refine ⟨Real.measurable_log.comp (hF.stronglyMeasurable.integral_prod_right').measurable, ?_⟩
  intro x
  have hFm : Measurable (fun y => F (x,y)) := hF.comp (measurable_const.prodMk measurable_id)
  have hFi : Integrable (fun y => F (x,y)) μ :=
    integrable_of_measurable_bound hFm (fun y => by
      rw [abs_of_nonneg ((show 0 ≤ (1 : ℝ) by norm_num).trans (hlo (x,y)))]
      exact hhi (x,y))
  have hlo' : 1 ≤ ∫ y, F (x,y) ∂μ := by
    simpa using integral_mono (integrable_const (1 : ℝ)) hFi (fun y => hlo (x,y))
  have hhi' : (∫ y, F (x,y) ∂μ) ≤ Real.exp B := by
    simpa using integral_mono hFi (integrable_const (Real.exp B)) (fun y => hhi (x,y))
  change 0 ≤ Real.log (∫ y, F (x,y) ∂μ) ∧ Real.log (∫ y, F (x,y) ∂μ) ≤ B
  exact ⟨Real.log_nonneg hlo', (Real.log_le_log (zero_lt_one.trans_le hlo') hhi').trans_eq (Real.log_exp _)⟩

/-- The near inverse-square profile has a uniform finite Lebesgue
`L^(256/255)` bound on either geometry. -/
private theorem w2_near_q_bound (G : Geometry) (x : Pos) :
    let p : ℝ := 256/255
    let v := 4 * Real.pi * (1/2 : ℝ) ^ (3 - 2*p) / (3 - 2*p)
    let f := fun y : Pos =>
      if dper G (x-y) < 1/2 then ENNReal.ofReal (dper G (x-y)^(-2 : ℝ)) else 0
    Measurable f ∧ (∫⁻ y in G.cell, f y ^ p) = ENNReal.ofReal v := by
  intro p v f
  have hd : Measurable fun y : Pos => dper G (x-y) :=
    ((Metric.continuous_infDist_pt G.periods).comp
      (continuous_const.sub continuous_id)).measurable
  have hd0 (y : Pos) : 0 ≤ dper G (x-y) := Metric.infDist_nonneg
  have hp : 0 < p := by norm_num [p]
  have hpp : 2*p < 3 := by norm_num [p]
  let g := fun y : Pos => if dper G (x-y) < 1/2 then dper G (x-y)^(-(2*p)) else 0
  have hv : 0 < v := by
    dsimp only [v]
    have := Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<1/2) (3-2*p)
    positivity
  have hg : ∫ y in G.cell, g y = v :=
    integral_dper_rpow_near G hpp (by norm_num) le_rfl x
  have hgi : Integrable g (volume.restrict G.cell) := by
    by_contra hc
    exact hv.ne' (hg.symm.trans (integral_undef hc))
  have hgn (y : Pos) : 0 ≤ g y := by
    dsimp only [g]
    split <;> first | exact Real.rpow_nonneg (hd0 y) _ | exact le_rfl
  refine ⟨Measurable.ite (measurableSet_lt hd measurable_const)
    ((hd.pow_const _).ennreal_ofReal) measurable_const, ?_⟩
  have hfg (y : Pos) : f y ^ p = ENNReal.ofReal (g y) := by
    dsimp only [f,g]
    split_ifs with hnear
    · rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hd0 y) _) hp.le, ← Real.rpow_mul (hd0 y)]
      congr 2
      ring
    · rw [ENNReal.zero_rpow_of_pos hp, ENNReal.ofReal_zero]
  simp_rw [hfg]
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall hgn), hg]

/-- Uniform conditional first-moment bound for a partner of any fixed
position. The atom at the centre is not invoked: the position law is
absolutely continuous, and the inverse-square comparison is a.e. -/
theorem iid_Q_row_mean (G : Geometry) (Cρ : ℝ) :
    ∃ C ≥ 0, ∀ (N : ℕ), 1 ≤ N →
      ∀ (ρ : Measure Pos) [IsProbabilityMeasure ρ], PosLaw G ρ Cρ → ∀ x : Pos,
      ∫ y, Qf N (rd G x y) ∂ρ ≤ C := by
  let p : ℝ := 256/255
  let v := 4*Real.pi*(1/2 : ℝ)^(3-2*p)/(3-2*p)
  let K := v^(1/p)
  have hp : 0 < p := by norm_num [p]
  have hv : 0 < v := by
    dsimp only [v]
    have := Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<1/2) (3-2*p)
    have : 0 < 3-2*p := by norm_num [p]
    positivity
  have hK : 0 ≤ K := Real.rpow_nonneg hv.le _
  refine ⟨max Cρ 0 * K + 4, by positivity, ?_⟩
  intro N hN ρ _ hρ x
  obtain ⟨r, hr, hr0, hρr, hL⟩ := hρ.dens
  let μ := volume.restrict G.cell
  let f := fun y : Pos =>
    if dper G (x-y) < 1/2 then ENNReal.ofReal (dper G (x-y)^(-2 : ℝ)) else 0
  obtain ⟨hf,hfp⟩ := w2_near_q_bound G x
  have hrc : ρ = μ.withDensity (fun y => ENNReal.ofReal (r y)) := by
    have he : ρ.restrict G.cell = ρ :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hρ.cell)
    conv_lhs => rw [← he, hρr, restrict_withDensity (measurableSet_cell G)]
  have hrM : Measurable (fun y => ENNReal.ofReal (r y)) := hr.ennreal_ofReal
  have hrnorm (y : Pos) : ENNReal.ofReal (r y) = ‖r y‖ₑ := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hr0 y)]
  have hrone : ∫⁻ y, ENNReal.ofReal (r y) ∂μ = 1 := by
    have hmass := withDensity_apply (μ := μ) (fun y => ENNReal.ofReal (r y)) MeasurableSet.univ
    rw [← hrc, measure_univ, setLIntegral_univ] at hmass
    exact hmass.symm
  have hrLp : (∫⁻ y, ENNReal.ofReal (r y) ^ (256 : ℝ) ∂μ)^((1 : ℝ)/256) ≤ ENNReal.ofReal Cρ := by
    simp_rw [hrnorm]
    have hl := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ)
      (by norm_num : (256 : ℝ≥0∞) ≠ 0) (by norm_num : (256 : ℝ≥0∞) ≠ ⊤)
      hr.aestronglyMeasurable
    norm_num at hl ⊢
    exact hl.symm.trans_le hL
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    (p := 256) (q := p) (Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num [p]⟩)
    hrM.aemeasurable hf.aemeasurable
  have hpow : (∫⁻ y, f y ^ p ∂μ) ^ (1/p) = ENNReal.ofReal K := by
    change (∫⁻ y in G.cell, f y ^ p) ^ (1/p) = _
    rw [hfp, ENNReal.ofReal_rpow_of_nonneg hv.le (by positivity)]
  have hnear : ∫⁻ y, ENNReal.ofReal (r y) * f y ∂μ ≤
      ENNReal.ofReal (max Cρ 0 * K) := by
    refine hH.trans ?_
    rw [hpow, ENNReal.ofReal_mul (le_max_right _ _)]
    exact mul_le_mul_of_nonneg_right (hrLp.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) zero_le
  let g := fun y : Pos => Qf N (rd G x y)
  have hg0 (y : Pos) : 0 ≤ g y := Real.rpow_nonneg (le_trans Metric.infDist_nonneg (le_max_left _ _)) _
  have hgm : Measurable g := by
    unfold g Qf
    exact (((Metric.continuous_infDist_pt G.periods).comp
      (continuous_const.sub continuous_id)).measurable.max measurable_const).pow_const _
  have hgg : ∀ᵐ y ∂μ, ENNReal.ofReal (g y) ≤ f y + 4 := by
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_notMem_periods G x] with y hy
    have hG : G.periods.Nonempty := by
      cases G
      · exact ⟨0, by simp [Geometry.periods]⟩
      · exact ⟨0, fun i => ⟨0, by simp⟩⟩
    have hd : 0 < dper G (x-y) := ((isClosed_periods G).notMem_iff_infDist_pos hG).mp hy
    have hqd : g y ≤ dper G (x-y)^(-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hd (le_max_left _ _) (by norm_num)
    by_cases h : dper G (x-y) < 1/2
    · rw [show f y = ENNReal.ofReal (dper G (x-y)^(-2 : ℝ)) by simp only [f, ite_eq_left h]]
      exact (ENNReal.ofReal_le_ofReal hqd).trans (le_add_right le_rfl)
    · have hh := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ)<1/2)
          (not_lt.mp h) (by norm_num : (-2 : ℝ) ≤ 0)
      have he : (1/2 : ℝ)^(-2 : ℝ) = 4 := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_two]
        norm_num
      rw [he] at hh
      rw [show f y = 0 by simp only [f, ite_eq_right h], zero_add, ← ENNReal.ofReal_ofNat 4]
      exact ENNReal.ofReal_le_ofReal (hqd.trans hh)
  have hgoal : ∫⁻ y, ENNReal.ofReal (g y) ∂ρ ≤ ENNReal.ofReal (max Cρ 0*K+4) := by
    rw [hrc, lintegral_withDensity_eq_lintegral_mul _ hrM hgm.ennreal_ofReal]
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (r y) * f y + ENNReal.ofReal (r y) * 4 ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hgg] with y hy
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hy zero_le
      _ ≤ _ := by
        have hA : AEMeasurable (fun y => ENNReal.ofReal (r y) * f y) μ := (hrM.mul hf).aemeasurable
        rw [lintegral_add_left' hA, lintegral_mul_const _ hrM, hrone, one_mul,
          ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_ofNat]
        exact add_le_add_left hnear _
  have hgi : Integrable g ρ := by
    apply Integrable.mono' (integrable_const ((Dd N)^(-2 : ℝ))) hgm.aestronglyMeasurable
    refine Filter.Eventually.of_forall (fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg0 y)]
    have hh : 0 < Dd N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
    exact Real.rpow_le_rpow_of_nonpos hh (le_max_right _ _) (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall hg0)] at hgoal
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hgoal

/-- Bounded partner weights permit a linear bound for their Laplace
transform before taking the independent product over partners. -/
private theorem w2_iid_mgf_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f)
    {B C : ℝ} (hB : 0 < B) (hf0 : ∀ x, 0 ≤ f x) (hfB : ∀ x, f x ≤ B)
    (hC : ∫ x, f x ∂μ ≤ C) :
    ∫ x, Real.exp (f x / B) ∂μ ≤ Real.exp ((Real.exp 1 - 1) * C / B) := by
  let g := fun x => f x / B
  have hg0 x : 0 ≤ g x := div_nonneg (hf0 x) hB.le
  have hg1 x : g x ≤ 1 := (div_le_one hB).2 (hfB x)
  have hg : Measurable g := hf.div_const B
  have hi : Integrable g μ := integrable_of_measurable_bound hg
    (fun x => by rw [abs_of_nonneg (hg0 x)]; exact hg1 x)
  have he : Integrable (fun x => Real.exp (g x)) μ :=
    integrable_of_measurable_bound (Real.measurable_exp.comp hg) (fun x => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (hg1 x))
  have hpt (x : α) : Real.exp (g x) ≤ 1 + (Real.exp 1 - 1) * g x := by
    have h := convexOn_exp.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (0 : ℝ)) (hg0 x)
      (sub_nonneg.mpr (hg1 x)) (show g x + (1-g x) = 1 by ring)
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, Real.exp_zero] at h
    linarith
  have hEg : (∫ x, g x ∂μ) ≤ C / B := by
    dsimp [g]
    rw [integral_div]
    exact div_le_div_of_nonneg_right hC hB.le
  have hE : 0 ≤ Real.exp 1 - 1 := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  change (∫ x, Real.exp (g x) ∂μ) ≤ _
  calc
    _ ≤ ∫ x, (1+(Real.exp 1-1)*g x) ∂μ := integral_mono he
      ((integrable_const _).add (hi.const_mul _)) hpt
    _ = 1 + (Real.exp 1-1)*(∫ x, g x ∂μ) := by
      rw [integral_add (integrable_const _) (hi.const_mul _),integral_const,integral_const_mul]
      simp
    _ ≤ 1+(Real.exp 1-1)*C/B := by
      rw [mul_div_assoc]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hEg hE) _
    _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp ((Real.exp 1-1)*C/B)

/-- Moment of the whole row, including the prescribed diagonal term:
condition on the tagged mark and use the product over its partners. -/
private theorem w2_iid_mgf_row (G : Geometry) (n : ℕ) (ρ : Measure Pos) [IsProbabilityMeasure ρ]
    (i : Fin (n+1)) (C : ℝ) (hC : ∀ x : Pos, ∫ y, Qf (n+1) (rd G x y) ∂ρ ≤ C) :
    let N : ℝ := (n+1 : ℕ)
    let B := N^(3/4 : ℝ)
    ∫ z, Real.exp ((∑ j, Qf (n+1) (rd G (z i) (z j))) / B)
        ∂(Measure.pi fun _ : Fin (n+1) => ρ)
      ≤ Real.exp (1 + (n : ℝ)*((Real.exp 1-1)*C/B)) := by
  intro N B
  have hN : 0 < N := by dsimp [N]; positivity
  have hd : 0 < Dd (n+1) := Real.rpow_pos_of_pos hN _
  have hB : 0 < B := Real.rpow_pos_of_pos hN _
  have hDB : (Dd (n+1))^(-2 : ℝ) = B := by
    change (N^(-(3/8 : ℝ)))^(-2 : ℝ) = N^(3/4 : ℝ)
    rw [← Real.rpow_mul hN.le]
    congr 1
    norm_num
  have hQ0 x y : 0 ≤ Qf (n+1) (rd G x y) := by
    unfold Qf
    exact Real.rpow_nonneg (hd.le.trans (le_max_right _ _)) _
  have hQB x y : Qf (n+1) (rd G x y) ≤ B := by
    rw [← hDB]
    unfold Qf
    exact Real.rpow_le_rpow_of_nonpos hd (le_max_right _ _) (by norm_num)
  have hdiag (x : Pos) : Qf (n+1) (rd G x x) = B := by
    have hG : (0 : Pos) ∈ G.periods := by
      cases G
      · simp [Geometry.periods]
      · exact fun i => ⟨0, by simp⟩
    have h0 : rd G x x = 0 := by
      unfold rd
      rw [sub_self, Metric.infDist_zero_of_mem hG]
    rw [h0]
    simpa [Qf, max_eq_right hd.le] using hDB
  have hqm : Measurable (fun p : Pos × Pos => Qf (n+1) (rd G p.1 p.2)) := by
    unfold Qf rd
    exact (((Metric.continuous_infDist_pt G.periods).comp (continuous_fst.sub continuous_snd)).measurable.max
      measurable_const).pow_const _
  let F := fun p : Pos × (Fin n → Pos) =>
    Real.exp (1 + ∑ j, Qf (n+1) (rd G p.1 (p.2 j)) / B)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Pos) i
  have hem := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ρ) i
  have hFm : Measurable F := by
    apply Real.measurable_exp.comp
    refine measurable_const.add (Finset.measurable_sum _ fun j _ => ?_)
    exact (hqm.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))).div_const _
  have hFi : Integrable F (ρ.prod (Measure.pi fun _ : Fin n => ρ)) :=
    integrable_of_measurable_bound (C := Real.exp (1+n)) hFm (fun p => by
      rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      apply add_le_add_right _ 1
      calc
        _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ =>
          (div_le_one hB).2 (hQB _ _)
        _ = (n : ℝ) := by simp)
  have hcomp (z : Fin (n+1) → Pos) : F (e z) =
      Real.exp ((∑ j, Qf (n+1) (rd G (z i) (z j))) / B) := by
    rw [Fin.sum_univ_succAbove _ i, hdiag, add_div, div_self hB.ne', Finset.sum_div]
    rfl
  have hconditional (x : Pos) :
      ∫ y : Fin n → Pos, F (x,y) ∂(Measure.pi fun _ => ρ) ≤
        Real.exp (1+(n : ℝ)*((Real.exp 1-1)*C/B)) := by
    rw [show (fun y : Fin n → Pos => F (x,y)) =
      (fun y => Real.exp 1 * ∏ j, Real.exp (Qf (n+1) (rd G x (y j)) / B)) by
        funext y; simp only [F, Real.exp_add, Real.exp_sum],
      integral_const_mul,
      integral_fintype_prod_eq_pow (fun y : Pos => Real.exp (Qf (n+1) (rd G x y)/B)),
      Fintype.card_fin, Real.exp_add, Real.exp_natCast_mul]
    have hh : Measurable (fun y : Pos => Qf (n+1) (rd G x y)) := by
      let J : Pos → Pos × Pos := fun y => (x,y)
      have hJ : Measurable J := measurable_const.prodMk measurable_id
      have hp' : Measurable ((fun p : Pos × Pos => Qf (n+1) (rd G p.1 p.2)) ∘ J) :=
        hqm.comp hJ
      exact hp'
    have hb : (∫ y, Real.exp (Qf (n+1) (rd G x y) / B) ∂ρ) ≤
        Real.exp ((Real.exp 1 - 1)*C / B) :=
      w2_iid_mgf_one (α := Pos) (f := fun y => Qf (n+1) (rd G x y)) ρ hh hB
        (hQ0 x) (hQB x) (hC x)
    have hnon : 0 ≤ ∫ y, Real.exp (Qf (n+1) (rd G x y) / B) ∂ρ :=
      integral_nonneg (fun _ => (Real.exp_pos _).le)
    have hh' := pow_le_pow_left₀ hnon hb n
    exact mul_le_mul_of_nonneg_left hh' (Real.exp_pos (1 : ℝ)).le
  simp_rw [← hcomp]
  rw [show (∫ z, F (e z) ∂(Measure.pi fun _ => ρ)) =
        ∫ p, F p ∂(ρ.prod (Measure.pi fun _ => ρ)) from hem.integral_comp' F,
    integral_prod _ hFi]
  simpa using integral_mono hFi.integral_prod_left (integrable_const _) hconditional

/-- Measurability of the row Laplace test with the label domain explicit. -/
private theorem w2_exp_row_meas (G : Geometry) (N : ℕ) (i : Fin N) (B : ℝ) :
    Measurable (fun z : Fin N → Pos =>
      Real.exp ((∑ j, Qf N (rd G (z i) (z j))) / B)) := by
  let K := fun p : Pos × Pos => Qf N (rd G p.1 p.2)
  have hm : Measurable K := by
    unfold K Qf rd
    exact (((Metric.continuous_infDist_pt G.periods).comp (continuous_fst.sub continuous_snd)).measurable.max
      measurable_const).pow_const _
  have hi : Measurable (fun z : Fin N → Pos => z i) := measurable_pi_apply i
  have hj (j : Fin N) : Measurable (fun z : Fin N → Pos => z j) := measurable_pi_apply j
  let g (j : Fin N) := fun z : Fin N → Pos => K (z i,z j)
  have hgj (j : Fin N) : Measurable (g j) := hm.comp (hi.prodMk (hj j))
  let H : (Fin N → Pos) → ℝ := fun z => (∑ j, g j z) / B
  have hH : Measurable H := (Finset.measurable_sum _ (fun j _ => hgj j)).div_const B
  exact Real.measurable_exp.comp hH

set_option maxHeartbeats 900000 in
/-- The empirical rows exceed a sufficiently large fixed threshold with
probability at most a constant times the inverse tenth power of the
sample size. -/
theorem iid_Q_bound (G : Geometry) (Cρ : ℝ) : ∃ A0s : ℝ, ∀ A0 : ℝ, A0s ≤ A0 → ∃ (C : ℝ) (N0 : ℕ), ∀ (N : ℕ), N0 ≤ N → ∀ (ρ : Measure Pos) [IsProbabilityMeasure ρ],
    PosLaw G ρ Cρ → (Measure.pi fun _ : Fin N => ρ) {x | ∃ i, A0 ≤ QiP G N x i} ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-(10 : ℝ))) := by
  obtain ⟨C,hC0,hC⟩ := iid_Q_row_mean G Cρ
  let k := (Real.exp 1-1)*C
  have hk : 0 ≤ k := mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by norm_num))) hC0
  refine ⟨k+2, fun A hA => ⟨(44 : ℕ).factorial, 1, ?_⟩⟩
  intro N hN ρ _ hr
  obtain ⟨n,rfl⟩ : ∃ n, N = n+1 := ⟨N-1, by omega⟩
  let N : ℝ := (n+1 : ℕ)
  let B := N^(3/4 : ℝ)
  let L := N^(1/4 : ℝ)
  let μ := Measure.pi fun _ : Fin (n+1) => ρ
  have hN1 : 1 ≤ N := by
    change (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)
    exact_mod_cast hN
  have hNp : 0 < N := zero_lt_one.trans_le hN1
  have hB : 0 < B := Real.rpow_pos_of_pos hNp _
  have hL : 1 ≤ L := Real.one_le_rpow hN1 (by norm_num)
  have hBL : N/B = L := by
    dsimp [B,L]
    conv_lhs => lhs; rw [← Real.rpow_one N]
    rw [← Real.rpow_sub hNp]
    congr 1
    norm_num
  have hd : 0 < Dd (n+1) := Real.rpow_pos_of_pos hNp _
  have hDB : (Dd (n+1))^(-2 : ℝ) = B := by
    change (N^(-(3/8 : ℝ)))^(-2 : ℝ) = N^(3/4 : ℝ)
    rw [← Real.rpow_mul hNp.le]
    congr 1
    norm_num
  have hrow (i : Fin (n+1)) : μ {x | A ≤ QiP G (n+1) x i} ≤ ENNReal.ofReal (Real.exp (-L)) := by
    let F := fun z : Fin (n+1) → Pos =>
      Real.exp ((∑ j, Qf (n+1) (rd G (z i) (z j))) / B)
    have hF : Measurable F := w2_exp_row_meas G (n+1) i B
    have hFi : Integrable F μ := by
      refine integrable_of_measurable_bound (C := Real.exp N) hF (fun z => ?_)
      change |Real.exp ((∑ j, Qf (n+1) (rd G (z i) (z j))) / B)| ≤ Real.exp N
      rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp, Finset.sum_div]
      calc
        _ ≤ ∑ _j : Fin (n+1), (1 : ℝ) := Finset.sum_le_sum fun j _ => (div_le_one hB).2 (by
          rw [← hDB]
          exact Real.rpow_le_rpow_of_nonpos hd (le_max_right _ _) (by norm_num))
        _ = N := by simp [N]
    have he (z : Fin (n+1) → Pos) (hz : A ≤ QiP G (n+1) z i) :
        ENNReal.ofReal (Real.exp (A*L)) ≤ ENNReal.ofReal (F z) := by
      have he1 : A*L ≤ (∑ j, Qf (n+1) (rd G (z i) (z j)))/B := by
        rw [← hBL, ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hB.le
        exact (le_div_iff₀ hNp).1 (by simpa [QiP, N, div_eq_inv_mul] using hz)
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr he1)
    have hM := meas_ge_le_lintegral_div (μ := μ) hF.ennreal_ofReal.aemeasurable
      (by positivity : ENNReal.ofReal (Real.exp (A*L)) ≠ 0) ENNReal.ofReal_ne_top
    have hmm := w2_iid_mgf_row G n ρ i C (hC (n+1) hN ρ hr)
    calc
      _ ≤ μ {z | ENNReal.ofReal (Real.exp (A*L)) ≤ ENNReal.ofReal (F z)} :=
        measure_mono (fun z hz => he z hz)
      _ ≤ _ := hM
      _ = ENNReal.ofReal ((∫ z, F z ∂μ) / Real.exp (A*L)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hFi
          (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), ← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        refine (div_le_div_of_nonneg_right hmm (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_sub]
        apply Real.exp_le_exp.mpr
        have H₁ : (n : ℝ)*(k/B) ≤ k*L := by
          rw [← hBL, ← mul_div_assoc, ← mul_div_assoc]
          apply div_le_div_of_nonneg_right _ hB.le
          have hnN : (n : ℝ) ≤ N := by dsimp [N]; push_cast; linarith
          nlinarith [mul_le_mul_of_nonneg_left hnN hk]
        have H₂ := mul_le_mul_of_nonneg_right hA (zero_le_one.trans hL)
        nlinarith only [H₁, H₂, hL]
  have hLpow : L^44 = N^11 := by
    rw [← Real.rpow_natCast L 44]
    change (N^(1/4 : ℝ))^(44 : ℝ) = N^11
    rw [← Real.rpow_mul hNp.le, ← Real.rpow_natCast N 11]
    congr 1
    norm_num
  have hp44 : N^11 / (44 : ℕ).factorial ≤ Real.exp L := by
    rw [← hLpow]
    exact Real.pow_div_factorial_le_exp L (zero_le_one.trans hL) 44
  have hscale : N * Real.exp (-L) ≤ ((44 : ℕ).factorial : ℝ) * N ^ (-(10 : ℝ)) := by
    rw [Real.rpow_neg hNp.le, show N^(10 : ℝ) = N^10 by norm_cast, Real.exp_neg]
    have hf : (0 : ℝ) < (44 : ℕ).factorial := by exact_mod_cast Nat.factorial_pos 44
    have hpp := (div_le_iff₀ hf).1 hp44
    rw [← div_eq_mul_inv, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (Real.exp_pos L) (pow_pos hNp 10)).2
    rw [← pow_succ']
    simpa only [mul_comm (Real.exp L) ((44 : ℕ).factorial : ℝ)] using hpp
  have hset : {x | ∃ i, A ≤ QiP G (n+1) x i} =
      ⋃ i : Fin (n+1), {x | A ≤ QiP G (n+1) x i} := by ext x; simp
  rw [hset]
  refine (measure_iUnion_le _).trans ?_
  calc
    _ ≤ ∑' _i : Fin (n+1), ENNReal.ofReal (Real.exp (-L)) := tsum_le_tsum hrow
    _ = ENNReal.ofReal (N * Real.exp (-L)) := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul hNp.le, ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hscale

end VPFPChaos

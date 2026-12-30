module

public import RieszChaos.ProofsB.E4Disc.TransportAux
public import RieszChaos.ProofsB.IndA2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Disc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E4Inc

variable {X : Type*} [MeasurableSpace X]
variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}


/-! ## Generic integration helpers -/

lemma lintegral_finset_sum_of_measurable {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) (f : β → α → ℝ≥0∞)
    (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
      have hfb : Measurable (f b) := hf b (Finset.mem_insert_self b s)
      have hfs : ∀ i ∈ s, Measurable (f i) := by
        intro i hi
        exact hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert hb]
      rw [lintegral_add_left hfb, ih hfs]

lemma integral_finset_sum_of_integrable {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) (f : β → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
      have hfb : Integrable (f b) μ := hf b (Finset.mem_insert_self b s)
      have hfs : ∀ i ∈ s, Integrable (f i) μ := by
        intro i hi
        exact hf i (Finset.mem_insert_of_mem hi)
      have hsum : Integrable (fun a => ∑ i ∈ s, f i a) μ :=
        integrable_finsetSum s hfs
      simp_rw [Finset.sum_insert hb]
      rw [integral_add hfb hsum, ih hfs]

lemma sum_ennreal_const {α : Type*} (s : Finset α) (x : ℝ≥0∞) :
    (∑ _a ∈ s, x) = (s.card : ℝ≥0∞) * x := by
  rw [Finset.sum_const, nsmul_eq_mul]

/-! ## Measurability of the terminal supremum -/

lemma measurable_terminalSup_norm_sum {N : ℕ} {s L : ℝ}
    (g : ℝ → X → X → RieszChaos.Pos)
    (hg_meas : ∀ t, Measurable (Function.uncurry (g t)))
    (hg_cont : ∀ x y, ContinuousOn (fun t => g t x y) (Set.Icc s (s + L)))
    {i k : Fin N} :
    Measurable (fun W : Fin N → X =>
      sSup (Set.range fun t : Set.Icc s (s + L) =>
        ENNReal.ofReal
          ‖∑ j ∈ (Finset.univ.erase i).erase k, g t.1 (W i) (W j)‖)) := by
  classical
  let S : Finset (Fin N) := (Finset.univ.erase i).erase k
  let E : (Fin N → X) → ℝ → ℝ := fun W t =>
    ‖∑ j ∈ S, g t (W i) (W j)‖
  have hEmeas : ∀ t : ℝ, Measurable (fun W : Fin N → X => E W t) := by
    intro t
    have hsum : Measurable (fun W : Fin N → X => ∑ j ∈ S, g t (W i) (W j)) := by
      refine Finset.measurable_fun_sum S (fun j _ => ?_)
      have hp : Measurable (fun W : Fin N → X => ((W i, W j) : X × X)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      simpa [Function.comp_def, Function.uncurry] using (hg_meas t).comp hp
    exact hsum.norm
  have hEcont : ∀ W : Fin N → X, ContinuousOn (fun t => E W t) (Set.Icc s (s + L)) := by
    intro W
    have hsum : ContinuousOn (fun t : ℝ => ∑ j ∈ S, g t (W i) (W j))
        (Set.Icc s (s + L)) := by
      refine continuousOn_finsetSum _ (fun j _ => ?_)
      exact hg_cont (W i) (W j)
    exact hsum.norm
  let F : Set.Icc s (s + L) → (Fin N → X) → ENNReal :=
    fun t W => ENNReal.ofReal (E W t.1)
  have hmeas : Measurable (⨆ t : Set.Icc s (s + L), F t) := by
    refine measurable_iSup_of_lowerSemicontinuous (f := fun t W => F t W)
      (fun t => ENNReal.measurable_ofReal.comp (hEmeas t.1)) (fun W => ?_)
    have hcomp : Continuous (fun t : Set.Icc s (s + L) => E W t.1) :=
      (hEcont W).domRestrict
    exact (ENNReal.continuous_ofReal.comp hcomp).lowerSemicontinuous
  have heq : (fun W : Fin N → X =>
      sSup (Set.range fun t : Set.Icc s (s + L) => ENNReal.ofReal (E W t.1))) =
      ⨆ t : Set.Icc s (s + L), F t := by
    funext W
    rw [sSup_range]
    simp [F]
  rw [heq]
  exact hmeas

/-! ## Pointwise algebraic bounds -/

lemma abs_forceRepeatedPairSum_le {N : ℕ} (Z : Config N)
    (g L : Phase → Phase → Pos) {Mg : ℝ} (hMg0 : 0 ≤ Mg)
    (hMg : ∀ x y, ‖g x y‖ ≤ Mg) :
    |forceRepeatedPairSum g L N Z| ≤
      Mg * ((N : ℝ)⁻¹) ^ 2 *
        ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then ‖L (Z i) (Z j)‖ else 0 := by
  classical
  unfold forceRepeatedPairSum
  let c : ℝ := ((N : ℝ)⁻¹) ^ 2
  have hc0 : 0 ≤ c := sq_nonneg _
  have hsum : |∑ i : Fin N, ∑ j : Fin N,
      if i ≠ j then inner ℝ (g (Z i) (Z j)) (L (Z i) (Z j)) else 0| ≤
      ∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then Mg * ‖L (Z i) (Z j)‖ else 0 := by
    calc |∑ i : Fin N, ∑ j : Fin N,
          if i ≠ j then inner ℝ (g (Z i) (Z j)) (L (Z i) (Z j)) else 0|
        ≤ ∑ i : Fin N, |∑ j : Fin N,
            if i ≠ j then inner ℝ (g (Z i) (Z j)) (L (Z i) (Z j)) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N,
            |if i ≠ j then inner ℝ (g (Z i) (Z j)) (L (Z i) (Z j)) else 0| := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N,
            if i ≠ j then Mg * ‖L (Z i) (Z j)‖ else 0 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          by_cases hij : i ≠ j
          · rw [ite_eq_left hij, ite_eq_left hij]
            calc |inner ℝ (g (Z i) (Z j)) (L (Z i) (Z j))|
                ≤ ‖g (Z i) (Z j)‖ * ‖L (Z i) (Z j)‖ :=
                  abs_real_inner_le_norm _ _
              _ ≤ Mg * ‖L (Z i) (Z j)‖ :=
                  mul_le_mul_of_nonneg_right (hMg _ _) (norm_nonneg _)
          · rw [ite_eq_right hij, ite_eq_right hij]
            simp
  have hfactor : (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then Mg * ‖L (Z i) (Z j)‖ else 0) =
      Mg * ∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then ‖L (Z i) (Z j)‖ else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j <;> simp [hij]
  calc |c * ∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then inner ℝ (g (Z i) (Z j)) (L (Z i) (Z j)) else 0|
      = c * |∑ i : Fin N, ∑ j : Fin N,
          if i ≠ j then inner ℝ (g (Z i) (Z j)) (L (Z i) (Z j)) else 0| := by
        rw [abs_mul, abs_of_nonneg hc0]
    _ ≤ c * ∑ i : Fin N, ∑ j : Fin N,
          if i ≠ j then Mg * ‖L (Z i) (Z j)‖ else 0 :=
        mul_le_mul_of_nonneg_left hsum hc0
    _ = Mg * ((N : ℝ)⁻¹) ^ 2 *
          ∑ i : Fin N, ∑ j : Fin N,
            if i ≠ j then ‖L (Z i) (Z j)‖ else 0 := by
        rw [hfactor]
        simp only [c]
        ring

lemma tripleDotSum_abs_le (g L : Phase → Phase → Pos) (N : ℕ) (Z : Config N) :
    |tripleDotSum g L N Z| ≤
      ((N : ℝ)⁻¹) ^ 2 *
        ∑ i : Fin N, ∑ k : Fin N,
          if k ≠ i then
            ‖∑ j ∈ (Finset.univ.erase i).erase k, g (Z i) (Z j)‖ *
              ‖L (Z i) (Z k)‖
          else 0 := by
  classical
  rw [tripleDotSum_eq_sum_inner_sum g L Z]
  let c : ℝ := ((N : ℝ)⁻¹) ^ 2
  have hc0 : 0 ≤ c := sq_nonneg _
  rw [abs_mul, abs_of_nonneg hc0]
  refine mul_le_mul_of_nonneg_left ?_ hc0
  calc |∑ i : Fin N, ∑ k : Fin N,
        if k ≠ i then
          inner ℝ (∑ j ∈ (Finset.univ.erase i).erase k, g (Z i) (Z j))
            (L (Z i) (Z k))
        else 0|
      ≤ ∑ i : Fin N, |∑ k : Fin N,
          if k ≠ i then
            inner ℝ (∑ j ∈ (Finset.univ.erase i).erase k, g (Z i) (Z j))
              (L (Z i) (Z k))
          else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, ∑ k : Fin N,
          |if k ≠ i then
            inner ℝ (∑ j ∈ (Finset.univ.erase i).erase k, g (Z i) (Z j))
              (L (Z i) (Z k))
          else 0| := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, ∑ k : Fin N,
          if k ≠ i then
            ‖∑ j ∈ (Finset.univ.erase i).erase k, g (Z i) (Z j)‖ *
              ‖L (Z i) (Z k)‖
          else 0 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        by_cases hki : k ≠ i
        · rw [ite_eq_left hki, ite_eq_left hki]
          exact abs_real_inner_le_norm _ _
        · rw [ite_eq_right hki, ite_eq_right hki]
          simp


lemma measurable_two_coord_eval {N : ℕ} {q : X → X → ℝ}
    (hq : Measurable (Function.uncurry q)) (i j : Fin N) :
    Measurable (fun W : Fin N → X => q (W i) (W j)) := by
  have hp : Measurable (fun W : Fin N → X => ((W i, W j) : X × X)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  exact hq.comp hp

lemma measurable_ofReal_weighted_pair_sum {N : ℕ} {q : X → X → ℝ}
    (hq : Measurable (Function.uncurry q)) (Mg c : ℝ) :
    Measurable (fun W : Fin N → X =>
      ENNReal.ofReal (Mg * c *
        ∑ i : Fin N, ∑ j : Fin N,
          if i ≠ j then q (W i) (W j) else 0)) := by
  classical
  have hcoord : ∀ i j : Fin N,
      Measurable (fun W : Fin N → X => if i ≠ j then q (W i) (W j) else 0) := by
    intro i j
    by_cases hij : i ≠ j
    · have hEq : (fun W : Fin N → X => if i ≠ j then q (W i) (W j) else 0) =
          fun W : Fin N → X => q (W i) (W j) := by
        funext W
        rw [ite_eq_left hij]
      rw [hEq]
      exact measurable_two_coord_eval hq i j
    · have hEq : (fun W : Fin N → X => if i ≠ j then q (W i) (W j) else 0) =
          fun _ : Fin N → X => (0 : ℝ) := by
        funext W
        rw [ite_eq_right hij]
      rw [hEq]
      exact measurable_const
  have hsum : Measurable (fun W : Fin N → X =>
      ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then q (W i) (W j) else 0) := by
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    exact Finset.measurable_sum Finset.univ fun j _ => hcoord i j
  have hreal : Measurable (fun W : Fin N → X =>
      Mg * c * ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then q (W i) (W j) else 0) :=
    (measurable_const : Measurable fun _ : Fin N → X => Mg * c).mul hsum
  exact ENNReal.measurable_ofReal.comp hreal

lemma log_one_div_add_one_nonneg {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) :
    0 ≤ 1 + Real.log (1 / d) := by
  have hge1 : (1 : ℝ) ≤ 1 / d := by
    rw [le_div_iff₀ hd0]
    simpa using hd1
  have hlog := Real.log_nonneg hge1
  linarith

/-- Absorption of the repeated-pair and triple bounds into the discarded-force
factor `(1 + log N) (a d⁻³ + √N a d⁻¹)`. -/
lemma transport_factor_absorb
    {σ : ℝ} {N : ℕ} (hN1 : 1 ≤ N) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    {MP Cρ Ctail Cinc CDyad : ℝ}
    (hMP0 : 0 ≤ MP) (hCρ0 : 0 ≤ Cρ) (hCtail0 : 0 ≤ Ctail)
    (hCinc0 : 0 ≤ Cinc) (hCDyad0 : 0 ≤ CDyad)
    (htail : tailBallR (exactTruncationScale N) = exactTruncationScale N * Ctail) :
    let a := exactTruncationScale N
    let d := softCutoffScale σ N
    (MP / d ^ 3) * (Cρ * tailBallR a) +
        Real.sqrt (N : ℝ) * (Cρ * tailBallR a) *
          ((Cinc * (1 / d)) * (CDyad * (1 + Real.log (1 / d))))
      ≤ max (MP * (Cρ * Ctail)) (Cρ * Ctail * Cinc * CDyad) *
          exactCoulombDiscardFactorLog σ N 1 := by
  intro a d
  let K1 : ℝ := MP * (Cρ * Ctail)
  let K2 : ℝ := Cρ * Ctail * Cinc * CDyad
  let Cbase : ℝ := max K1 K2
  have hNpos : 0 < N := by omega
  have ha0 : 0 < a := exactTruncationScale_pos hNpos
  have hd0 : 0 < d := softCutoffScale_pos hNpos
  have htail' : tailBallR a = a * Ctail := by simpa [a] using htail
  have hK10 : 0 ≤ K1 := by positivity
  have hK20 : 0 ≤ K2 := by positivity
  have hCbase0 : 0 ≤ Cbase := by
    dsimp [Cbase]
    rcases le_total K1 K2 with hle | hle
    · rw [max_eq_right hle]; exact hK20
    · rw [max_eq_left hle]; exact hK10
  have hK1le : K1 ≤ Cbase := le_max_left _ _
  have hK2le : K2 ≤ Cbase := le_max_right _ _
  have hlog_le : Real.log (1 / d) ≤ Real.log (N : ℝ) := by
    dsimp [d]
    exact log_one_div_softCutoffScale_le hσ0 hσ1 hN1
  have hd1 : d ≤ 1 := by
    dsimp [d]
    exact softCutoffScale_le_one hσ0 hN1
  have hge1 : (1 : ℝ) ≤ 1 / d := by
    rw [le_div_iff₀ hd0]
    simpa using hd1
  have hlogd_nonneg : 0 ≤ Real.log (1 / d) := Real.log_nonneg hge1
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := by
    exact Real.log_nonneg (by exact_mod_cast hN1)
  have hlogd0 : 0 ≤ 1 + Real.log (1 / d) := by linarith
  have hlogN1 : 1 ≤ 1 + Real.log (N : ℝ) := by linarith
  have hdm3 : d ^ (-3 : ℝ) = (d ^ 3)⁻¹ := by
    have h : (-3 : ℝ) = -(((3 : ℕ) : ℝ)) := by norm_num
    rw [h, Real.rpow_neg hd0.le, Real.rpow_natCast]
  have hdm1 : d ^ (-1 : ℝ) = d⁻¹ := Real.rpow_neg_one d
  have hfac : exactCoulombDiscardFactorLog σ N 1 =
      (1 + Real.log (N : ℝ)) *
        (a * (d ^ 3)⁻¹ + Real.sqrt (N : ℝ) * a * d⁻¹) := by
    unfold exactCoulombDiscardFactorLog exactCoulombDiscardFactor
    simp only [pow_one, a, d]
    rw [hdm3, hdm1]
  have hR_eq : (MP / d ^ 3) * (Cρ * tailBallR a) =
      K1 * (a * (d ^ 3)⁻¹) := by
    rw [htail']
    dsimp [K1]
    field_simp [hd0.ne']
  have hTri_eq : Real.sqrt (N : ℝ) * (Cρ * tailBallR a) *
        ((Cinc * (1 / d)) * (CDyad * (1 + Real.log (1 / d)))) =
      K2 * (Real.sqrt (N : ℝ) * a * d⁻¹) * (1 + Real.log (1 / d)) := by
    rw [htail']
    dsimp [K2]
    field_simp [hd0.ne']
  have hX0 : 0 ≤ a * (d ^ 3)⁻¹ := mul_nonneg ha0.le (inv_nonneg.mpr (pow_nonneg hd0.le 3))
  have hY0 : 0 ≤ Real.sqrt (N : ℝ) * a * d⁻¹ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) ha0.le) (inv_nonneg.mpr hd0.le)
  have hR_le : K1 * (a * (d ^ 3)⁻¹) ≤
      Cbase * (1 + Real.log (N : ℝ)) * (a * (d ^ 3)⁻¹) := by
    have h1 : K1 * (a * (d ^ 3)⁻¹) ≤ Cbase * (a * (d ^ 3)⁻¹) :=
      mul_le_mul_of_nonneg_right hK1le hX0
    have h2 : Cbase * (a * (d ^ 3)⁻¹) ≤
        Cbase * (1 + Real.log (N : ℝ)) * (a * (d ^ 3)⁻¹) := by
      have hlin : Cbase * 1 ≤ Cbase * (1 + Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hlogN1 hCbase0
      calc Cbase * (a * (d ^ 3)⁻¹)
          = (Cbase * 1) * (a * (d ^ 3)⁻¹) := by ring
        _ ≤ (Cbase * (1 + Real.log (N : ℝ))) * (a * (d ^ 3)⁻¹) :=
            mul_le_mul_of_nonneg_right hlin hX0
    exact le_trans h1 h2
  have hTri_le : K2 * (Real.sqrt (N : ℝ) * a * d⁻¹) * (1 + Real.log (1 / d)) ≤
      Cbase * (Real.sqrt (N : ℝ) * a * d⁻¹) * (1 + Real.log (N : ℝ)) := by
    have hsub1 : K2 * (Real.sqrt (N : ℝ) * a * d⁻¹) * (1 + Real.log (1 / d)) ≤
        Cbase * (Real.sqrt (N : ℝ) * a * d⁻¹) * (1 + Real.log (1 / d)) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK2le hY0) hlogd0
    have hlog_le' : 1 + Real.log (1 / d) ≤ 1 + Real.log (N : ℝ) := by linarith
    have hsub2 : Cbase * (Real.sqrt (N : ℝ) * a * d⁻¹) * (1 + Real.log (1 / d)) ≤
        Cbase * (Real.sqrt (N : ℝ) * a * d⁻¹) * (1 + Real.log (N : ℝ)) := by
      let Y : ℝ := Real.sqrt (N : ℝ) * a * d⁻¹
      have hY0' : 0 ≤ Y := hY0
      have h1 : Y * (1 + Real.log (1 / d)) ≤ Y * (1 + Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le' hY0'
      calc Cbase * Y * (1 + Real.log (1 / d))
          = Cbase * (Y * (1 + Real.log (1 / d))) := by rw [mul_assoc]
        _ ≤ Cbase * (Y * (1 + Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hCbase0
        _ = Cbase * Y * (1 + Real.log (N : ℝ)) := by dsimp [Y]; ring
    exact le_trans hsub1 hsub2
  have hmain : (MP / d ^ 3) * (Cρ * tailBallR a) +
        Real.sqrt (N : ℝ) * (Cρ * tailBallR a) *
          ((Cinc * (1 / d)) * (CDyad * (1 + Real.log (1 / d)))) ≤
      Cbase * (1 + Real.log (N : ℝ)) *
        (a * (d ^ 3)⁻¹ + Real.sqrt (N : ℝ) * a * d⁻¹) := by
    rw [hR_eq, hTri_eq]
    have hsum := add_le_add hR_le hTri_le
    calc K1 * (a * (d ^ 3)⁻¹) +
          K2 * (Real.sqrt (N : ℝ) * a * d⁻¹) * (1 + Real.log (1 / d))
        ≤ Cbase * (1 + Real.log (N : ℝ)) * (a * (d ^ 3)⁻¹) +
            Cbase * (Real.sqrt (N : ℝ) * a * d⁻¹) * (1 + Real.log (N : ℝ)) := hsum
      _ = Cbase * (1 + Real.log (N : ℝ)) *
            (a * (d ^ 3)⁻¹ + Real.sqrt (N : ℝ) * a * d⁻¹) := by ring
  rw [hfac]
  have hmain' : (MP / d ^ 3) * (Cρ * tailBallR a) +
        Real.sqrt (N : ℝ) * (Cρ * tailBallR a) *
          ((Cinc * (1 / d)) * (CDyad * (1 + Real.log (1 / d)))) ≤
      Cbase * ((1 + Real.log (N : ℝ)) *
        (a * (d ^ 3)⁻¹ + Real.sqrt (N : ℝ) * a * d⁻¹)) := by
    calc _ ≤ Cbase * (1 + Real.log (N : ℝ)) *
          (a * (d ^ 3)⁻¹ + Real.sqrt (N : ℝ) * a * d⁻¹) := hmain
      _ = Cbase * ((1 + Real.log (N : ℝ)) *
          (a * (d ^ 3)⁻¹ + Real.sqrt (N : ℝ) * a * d⁻¹)) := by rw [mul_assoc]
  dsimp only [Cbase, K1, K2] at hmain'
  exact hmain'

end RieszChaos.ProofsB.E4Disc

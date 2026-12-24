module
public import ThermalChaos.Paths.Force.FarMoments

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set ProbabilityTheory
open scoped ENNReal

theorem force_scale (N : ℕ) (hN : 2≤N) :
    let b := (N:ℝ)^(-(1/3:ℝ))
    0<b ∧ b≤1 ∧ b^3=q N := by
  dsimp only
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (by omega : 1≤N)
  refine ⟨by positivity,Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num),?_⟩
  rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le]
  norm_num [q,Real.rpow_neg_one]

theorem iid_far_row {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (n : ℕ) (hn : 2≤n+1) (F : α→Pos) (hF : Measurable F) (D : ℝ) (hD : ∀ x,‖F x‖≤D)
    (B : ℝ) (hB : 0<B) (b : ℝ) (hb : 0<b) (hb1 : b≤1) (hbq : b^3=q (n+1))
    (hmean : (∫ y,‖F y‖ ∂μ)≤B) (hvar : (∫ y,‖F y‖^2 ∂μ)≤B/b) :
    ∫⁻ X,ENNReal.ofReal (‖q (n+1) • (∑ j,F (X j))-(∫ y,F y ∂μ)‖)
      ∂Measure.pi (fun _ : Fin n=>μ)≤ENNReal.ofReal ((3*Real.sqrt B+B)*b) := by
  let ν := Measure.pi (fun _ : Fin n=>μ)
  letI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n=>μ)))
  let m := ∫ y,F y ∂μ
  let Q := q (n+1)
  have hQ : 0<Q := by unfold Q q;positivity
  have hQn : Q*((n:ℝ)+1)=1 := by unfold Q q;push_cast;field_simp
  have hmem : MemLp F 2 μ := MemLp.of_bound hF.aestronglyMeasurable _ (ae_of_all _ hD)
  have hm : ‖m‖≤B := (norm_integral_le_integral_norm _).trans hmean
  let S := fun X : Fin n→α=>∑ j,(F (X j)-m)
  have hSm : Measurable S := Finset.measurable_sum _ fun j _=>(hF.comp (measurable_pi_apply j)).sub_const _
  have hSb (X : Fin n→α) : ‖S X‖≤(n:ℝ)*(D+‖m‖) := by
    unfold S
    calc
      _≤∑ j,‖F (X j)-m‖ := norm_sum_le _ _
      _≤∑ _j : Fin n,(D+‖m‖) := Finset.sum_le_sum fun j _=>(norm_sub_le _ _).trans (add_le_add (hD _) le_rfl)
      _=_ := by simp;ring
  have hSI : Integrable S ν := (MemLp.of_bound (p:=1) hSm.aestronglyMeasurable _ (ae_of_all _ hSb)).integrable (by norm_num)
  let R := fun X : Fin n→α=>Q • (∑ j,F (X j))-m
  have he (X : Fin n→α) : R X=Q • S X-Q • m := by
    unfold R S
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_sub,←Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    have hh : Q*(n:ℝ)+Q=1 := by linarith
    rw [←sub_add_eq_sub_sub,←add_smul,hh,one_smul]
  have hRI : Integrable R ν := by
    have hh : R=(fun X=>Q • S X-Q • m) := funext he
    rw [hh]
    have hQS : Integrable (fun X=>Q • S X) ν :=
      (hSI.norm.const_mul Q).mono' (hSm.const_smul Q).aestronglyMeasurable
        (ae_of_all _ fun X=>by rw [norm_smul,Real.norm_of_nonneg hQ.le])
    exact hQS.sub (integrable_const _)
  have hpt (X : Fin n→α) : ‖R X‖≤Q*‖S X‖+Q*B := by
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_of_nonneg hQ.le]
    · rw [norm_smul,Real.norm_of_nonneg hQ.le]
      exact mul_le_mul_of_nonneg_left hm hQ.le
  have hI : ∫ X,‖R X‖ ∂ν≤Q*(∫ X,‖S X‖ ∂ν)+Q*B := by
    have hd : Integrable (fun X=>Q*‖S X‖+Q*B) ν := (hSI.norm.const_mul _).add (integrable_const _)
    have hh := integral_mono hRI.norm hd hpt
    rw [integral_add (hSI.norm.const_mul _) (integrable_const _),integral_const_mul,integral_const] at hh
    simpa using hh
  have hS := iid_vector_centered_mean μ n F hF D hD
  have hS' : ∫ X,‖S X‖ ∂ν≤3*Real.sqrt ((n:ℝ)*(B/b)) :=
    hS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg _))) (by norm_num))
  have hqN : Q*(n:ℝ)≤1 := by linarith
  have hqb : Q≤b := by unfold Q;rw [←hbq];nlinarith [mul_nonneg hb.le (mul_nonneg hb.le (sub_nonneg.mpr hb1))]
  have hsq : Q*Real.sqrt ((n:ℝ)*(B/b))≤Real.sqrt B*b := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hB.le]
    have hh : Q^2*(n:ℝ)*(B/b)≤Q*(B/b) := by nlinarith [mul_le_mul_of_nonneg_right hqN (mul_nonneg hQ.le (div_nonneg hB.le hb.le))]
    rw [←mul_assoc]
    refine hh.trans_eq ?_
    unfold Q
    rw [←hbq]
    field_simp
  change (∫⁻ X,ENNReal.ofReal ‖R X‖ ∂ν)≤_
  rw [←ofReal_integral_eq_lintegral_ofReal hRI.norm (ae_of_all _ fun X=>norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_le_mul_of_nonneg_left hS' hQ.le,mul_le_mul_of_nonneg_right hqb hB.le]

end ThermalChaos.PathsProofs

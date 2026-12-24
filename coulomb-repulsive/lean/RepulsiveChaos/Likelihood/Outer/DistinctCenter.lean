module
public import RepulsiveChaos.Likelihood.Outer.DistinctForce

/-! A07: center the truncated quantized force discrepancy under the fresh mark. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal NNReal

noncomputable def outerTruncatedRow (δ σ : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (N : ℕ) (y : ℝ) (z w : Phase) : Pos :=
  if y < ‖z.1-w.1‖ then
    charge N • coreForce (coreRadius δ N) σ (z.1-w.1) -
      ((N:ℝ)-1)⁻¹ • E f t z.1
  else 0

noncomputable def outerTruncatedMean (δ σ : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (N : ℕ) (y : ℝ) (z : Phase) : Pos :=
  ∫ w, outerTruncatedRow δ σ f t N y z w ∂markLaw f t

noncomputable def outerTruncatedCentered (δ σ : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (N : ℕ) (y : ℝ) (z w : Phase) : Pos :=
  outerTruncatedRow δ σ f t N y z w - outerTruncatedMean δ σ f t N y z

theorem outer_truncatedRow_eq {N : ℕ} (δ σ : ℝ) (f : ℝ → Phase → ℝ) (t y : ℝ)
    (Z : Config N) {i j : Fin N} (hij : i ≠ j) :
    outerTruncatedRow δ σ f t N y (Z i) (Z j) =
      if y < ‖(Z i).1-(Z j).1‖ then forceRow δ σ f t Z i j else 0 := by
  simp [outerTruncatedRow,forceRow,hij]

set_option maxHeartbeats 600000 in
/-- Uniform constants for the centered far row. Both cap and variance are
adapted to the scattering-square truncation radius. -/
theorem outer_truncated_center_bounds (T pad C c : ℝ) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad C c f →
    ∀ t ∈ paddedWindow T pad, ∀ δ σ : ℝ, 0 < σ → σ < 1 →
    ∀ N : ℕ, 2 ≤ N → ∀ y : ℝ, 0 < y → y ≤ 1 →
      charge N ≤ y → coreRadius δ N ^ 2 ≤ y →
      let U := outerTruncatedRow δ σ f t N y
      let m := outerTruncatedMean δ σ f t N y
      let Y := outerTruncatedCentered δ σ f t N y
      Measurable (Function.uncurry U) ∧ Measurable (Function.uncurry Y) ∧
      (∀ z w, ‖U z w‖ ≤ A*charge N/y^2) ∧
      (∀ z, ‖m z‖ ≤ A*charge N*y) ∧
      (∀ z w, ‖Y z w‖ ≤ A*charge N/y^2) ∧
      (∀ z, ∫ w, Y z w ∂markLaw f t = 0) ∧
      (∀ z, ∫ w, ‖Y z w‖^2 ∂markLaw f t ≤ A*charge N^2/y) := by
  let V := ∫ v : Pos, Real.exp (-(c*‖v‖))
  let M := |C| * V
  let J := ∫ w : Pos, (1+‖w‖)^(-(4:ℝ))
  let W := volume.real (Metric.ball (0:Pos) 1)
  let D := 16*Real.pi*M+2*C+2*C*C*W*V
  let B := 1+2*C
  let S := 32*M*J+8*C^2
  let A := 1+B+D+(B+D)+2*S+2*D^2
  have hV : 0 ≤ V := integral_nonneg fun _ => (Real.exp_pos _).le
  have hM : 0 ≤ M := mul_nonneg (abs_nonneg _) hV
  have hJ : 0 ≤ J := integral_nonneg fun _ => Real.rpow_nonneg (by positivity) _
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hAB : B ≤ A := by dsimp [A]; linarith [sq_nonneg D]
  have hAD : D ≤ A := by dsimp [A]; linarith [sq_nonneg D]
  have hABD : B+D ≤ A := by dsimp [A]; linarith [sq_nonneg D]
  have hAS : 2*S+2*D^2 ≤ A := by dsimp [A]; linarith
  refine ⟨A,hA,?_⟩
  intro f hf t ht δ σ hσ hσ' N hN y hy hy1 hqy hεy
  let μ := markLaw f t
  haveI : IsProbabilityMeasure μ := (markLaw_facts hf t ht).1
  let ε := coreRadius δ N
  let q := charge N
  let l := ((N:ℝ)-1)⁻¹
  let U := outerTruncatedRow δ σ f t N y
  let m := outerTruncatedMean δ σ f t N y
  let Y := outerTruncatedCentered δ σ f t N y
  let K := outerTruncatedForce ε σ y
  have hN1 : 1 ≤ N := by omega
  have hn : (0:ℝ)<N := by positivity
  have hn2 : (2:ℝ)≤N := by exact_mod_cast hN
  have hε := coreRadius_pos hN1 δ
  have hq : 0 < q := inv_pos.mpr hn
  have hl : 0 ≤ l := inv_nonneg.mpr (by linarith)
  have hlq : q ≤ l := by dsimp [q,l,charge]; exact inv_anti₀ (by linarith) (by linarith)
  have hl2q : l ≤ 2*q := by
    dsimp [l,q,charge]
    rw [← one_div,← div_eq_mul_inv]
    exact (div_le_div_iff₀ (by linarith : 0<(N:ℝ)-1) hn).2 (by linarith)
  have hdiff : ‖q-l‖ ≤ 2*q^2 := by
    have he : l-q = l*q := by
      dsimp [l,q,charge]; have hN' : (N:ℝ)-1≠0 := by linarith
      field_simp
      <;> ring
    rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hlq),neg_sub,he,pow_two]
    exact (mul_le_mul_of_nonneg_right hl2q hq.le).trans_eq (by ring)
  have hE (z : Phase) : ‖E f t z.1‖ ≤ C := by
    have h := hf.field_score_derivatives t ht z 0 (by norm_num)
    simp only [norm_iteratedFDeriv_zero] at h
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans h
  have hEc : Continuous (E f t) := by
    have hc : Continuous (fun p : ℝ × Pos => E f t p.2) :=
      reference_clamped_field hf (fun _ => t) continuous_const (fun _ => ht)
    have hm : Continuous (fun x : Pos => (t,x)) := continuous_const.prodMk continuous_id
    have hh := hc.comp hm
    change Continuous (fun x : Pos => E f t x) at hh
    exact hh
  have hKm := outer_truncated_caps hε hσ hσ' hy
  have hcore := coreForce_bound hε hσ hσ'
  have hUm : Measurable (Function.uncurry U) := by
    let rmap : Phase × Phase → Pos := fun p => p.1.1-p.2.1
    have hrmap : Measurable rmap := (measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)
    have h1 : Measurable (fun p : Phase × Phase => q • coreForce ε σ (rmap p)) :=
      (show Measurable (fun _ : Phase × Phase => q) from measurable_const).smul (hcore.1.measurable.comp hrmap)
    have h2 : Measurable (fun p : Phase × Phase => l • E f t p.1.1) :=
      (show Measurable (fun _ : Phase × Phase => l) from measurable_const).smul (hEc.measurable.comp (measurable_fst.comp measurable_fst))
    exact Measurable.ite (measurableSet_lt measurable_const hrmap.norm) (h1.sub h2) measurable_const
  have hKcap (x : Pos) : ‖K x‖ ≤ 1/y^2 := by
    have h := hKm.2.1 x
    rwa [inv_pow,← one_div] at h
  have hUy (z w : Phase) : ‖U z w‖ ≤ q*‖K (z.1-w.1)‖+l*C := by
    unfold U outerTruncatedRow K outerTruncatedForce
    split
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_of_nonneg hq.le,Real.norm_of_nonneg hl]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hE z) hl)
    · rw [norm_zero]; positivity
  have hyb : 1 ≤ 1/y^2 := (le_div_iff₀ (by positivity)).2 (by nlinarith)
  have hUcap (z w : Phase) : ‖U z w‖ ≤ B*q/y^2 := by
    calc
      _ ≤ q*(1/y^2)+l*C := (hUy z w).trans (add_le_add (mul_le_mul_of_nonneg_left (hKcap _) hq.le) le_rfl)
      _ ≤ q*(1/y^2)+(2*q*C)*(1/y^2) := add_le_add le_rfl
        ((mul_le_mul_of_nonneg_right hl2q hC.le).trans (le_mul_of_one_le_right (by positivity) hyb))
      _ = _ := by dsimp [B]; ring
  have hUi (z : Phase) : Integrable (U z) μ :=
    Integrable.of_bound (hUm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
      (ae_of_all _ (hUcap z))
  have hKi (z : Phase) : Integrable (fun w : Phase => K (z.1-w.1)) μ :=
    Integrable.of_bound (hKm.1.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable _
      (ae_of_all _ fun w => hKcap _)
  have hmi : Measurable m := (StronglyMeasurable.integral_prod_right' (ν:=μ) (f:=Function.uncurry U) hUm.stronglyMeasurable).measurable
  have hYm : Measurable (Function.uncurry Y) := hUm.sub (hmi.comp measurable_fst)
  have hmass (z : Phase) : (∫ w, shellInd z.1 y w.1 ∂μ) ≤ C*W*V*y := by
    have h := shell_density_ball_bound hf ht z.1 hy.le
    rw [← tp_markLaw_integral_eq hf ht (fun w : Phase => shellInd z.1 y w.1)] at h
    have hy3 : y^3 ≤ y := by nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy1)]
    exact h.trans (by
      change C*(y^3*W*∫ v : Pos, Real.exp (-c*‖v‖)) ≤ _
      rw [show (fun v : Pos => Real.exp (-c*‖v‖)) = fun v => Real.exp (-(c*‖v‖)) by funext v; congr 1; ring]
      calc _ ≤ C*(y*W*V) := by gcongr
        _ = _ := by ring)
  have hmb (z : Phase) : ‖m z‖ ≤ D*q*y := by
    have hW : Integrable (fun w : Phase => shellInd z.1 y w.1 • (l • E f t z.1)) μ :=
      Integrable.of_bound
        (((shellInd_measurable _ _).comp measurable_fst).smul measurable_const).aestronglyMeasurable _
        (ae_of_all _ fun w => by
          rw [norm_smul,Real.norm_of_nonneg (shellInd_nonneg _ _ _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (shellInd_le_one _ _ _))
    have hdecomp (w : Phase) : U z w =
        q • K (z.1-w.1) - l • E f t z.1 + shellInd z.1 y w.1 • (l • E f t z.1) := by
      have he : w.1 ∈ Metric.closedBall z.1 y ↔ ‖z.1-w.1‖ ≤ y := by
        rw [Metric.mem_closedBall,dist_comm,dist_eq_norm]
      unfold U outerTruncatedRow K outerTruncatedForce shellInd
      by_cases hh : y < ‖z.1-w.1‖
      · simp [hh,indicator_of_notMem (fun h => not_le.mpr hh (he.mp h)),q,l,ε]
      · simp [hh,indicator_of_mem (he.mpr (le_of_not_gt hh)),q,l,ε]
    have hme : m z = q • forceMean K f t z.1 - l • E f t z.1 +
        (∫ w, shellInd z.1 y w.1 ∂μ) • (l • E f t z.1) := by
      change (∫ w, U z w ∂μ) = _
      simp_rw [hdecomp]
      have hI1 : Integrable (fun w : Phase => q • K (z.1-w.1)) μ := (hKi z).smul q
      have hI2 : Integrable (fun w : Phase => q • K (z.1-w.1)-l • E f t z.1) μ :=
        hI1.sub (integrable_const _)
      rw [integral_add hI2 hW, integral_sub hI1 (integrable_const _),integral_smul,integral_const,
        integral_smul_const]
      simp [forceMean,measureReal_def,μ]
    rw [hme]
    have hbias := outer_truncated_bias hf ht hε hσ hσ' hy hεy z.1
    have he : q • forceMean K f t z.1-l • E f t z.1 =
        q • (forceMean K f t z.1-E f t z.1)+(q-l) • E f t z.1 := by
      rw [smul_sub,sub_smul]; abel
    rw [he]
    have h1 : ‖q • (forceMean K f t z.1-E f t z.1)‖ ≤ q*(16*Real.pi*M*y) := by
      rw [norm_smul,Real.norm_of_nonneg hq.le]
      exact mul_le_mul_of_nonneg_left hbias hq.le
    have h2 : ‖(q-l) • E f t z.1‖ ≤ 2*q*y*C := by
      rw [norm_smul]
      exact (mul_le_mul hdiff (hE z) (norm_nonneg _) (by positivity)).trans
        (by nlinarith [mul_le_mul_of_nonneg_right hqy (show 0 ≤ 2*q*C by positivity)])
    have h3 : ‖(∫ w, shellInd z.1 y w.1 ∂μ) • (l • E f t z.1)‖ ≤
        (C*W*V*y)*(2*q*C) := by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg hl,
        Real.norm_of_nonneg (integral_nonneg fun _ => shellInd_nonneg _ _ _)]
      exact mul_le_mul (hmass z) (mul_le_mul hl2q (hE z) (norm_nonneg _) (by positivity))
        (by positivity) (by positivity)
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)).trans_eq (by dsimp [D]; ring)
  have hy2 : y^2 ≤ 1 := by nlinarith
  have hy3 : y^3 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hy2 hy.le]
  have hYcap (z w : Phase) : ‖Y z w‖ ≤ (B+D)*q/y^2 := by
    unfold Y outerTruncatedCentered
    calc
      _ ≤ B*q/y^2+D*q*y := (norm_sub_le _ _).trans (add_le_add (hUcap z w) (hmb z))
      _ ≤ B*q/y^2+D*q/y^2 := add_le_add le_rfl ((le_div_iff₀ (by positivity)).2
        (by calc D*q*y*y^2 = D*q*y^3 := by ring
                _ ≤ D*q := mul_le_of_le_one_right (by positivity) hy3))
      _ = _ := by ring
  have hvarU (z : Phase) : (∫ w, ‖U z w‖^2 ∂μ) ≤ S*q^2/y := by
    have hpt (w : Phase) : ‖U z w‖^2 ≤
        2*q^2*‖K (z.1-w.1)‖^2+8*q^2*C^2 := by
      have h := (hUy z w).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hl2q hC.le))
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith [sq_nonneg (q*‖K (z.1-w.1)‖-2*q*C)])
    have hI : Integrable (fun w => ‖K (z.1-w.1)‖^2) μ :=
      Integrable.of_bound ((hKm.1.comp (measurable_const.sub measurable_fst)).norm.pow_const 2).aestronglyMeasurable
        ((1/y^2)^2) (ae_of_all _ fun w => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hKcap _) 2)
    calc
      _ ≤ ∫ w, 2*q^2*‖K (z.1-w.1)‖^2+8*q^2*C^2 ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) ((hI.const_mul _).add (integrable_const _)) (ae_of_all _ hpt)
      _ = 2*q^2*(∫ w, ‖K (z.1-w.1)‖^2 ∂μ)+8*q^2*C^2 := by
        rw [integral_add (hI.const_mul _) (integrable_const _),integral_const_mul,integral_const]
        simp [measureReal_def]
      _ ≤ 2*q^2*(16*M*J/y)+8*q^2*C^2 := add_le_add
        (mul_le_mul_of_nonneg_left (outer_truncated_square_row hf ht hε hσ hσ' hy z.1) (by positivity)) le_rfl
      _ ≤ S*q^2/y := by
        dsimp [S]
        apply (le_div_iff₀ hy).2
        have he : 2*q^2*(16*M*J/y)*y = 32*M*J*q^2 := by field_simp; ring
        rw [add_mul,he]
        nlinarith [mul_le_of_le_one_right (show 0 ≤ 8*q^2*C^2 by positivity) hy1]
  refine ⟨hUm,hYm,fun z w => (hUcap z w).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAB hq.le) (sq_nonneg y)),
    fun z => (hmb z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAD hq.le) hy.le),
    fun z w => (hYcap z w).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hABD hq.le) (sq_nonneg y)),
    ?_,?_⟩
  · intro z
    change (∫ w, U z w-m z ∂μ) = 0
    rw [integral_sub (hUi z) (integrable_const _),integral_const]
    change (∫ w, U z w ∂μ) - μ.real univ • m z = 0
    simp [m,outerTruncatedMean,measureReal_def,U,μ]
  · intro z
    have hI : Integrable (fun w => ‖U z w‖^2) μ :=
      Integrable.of_bound ((hUm.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2).aestronglyMeasurable
        ((B*q/y^2)^2) (ae_of_all _ fun w => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hUcap z w) 2)
    have hpt (w : Phase) : ‖Y z w‖^2 ≤ 2*‖U z w‖^2+2*(D*q*y)^2 := by
      have h := (norm_sub_le (U z w) (m z)).trans (add_le_add le_rfl (hmb z))
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith [sq_nonneg (‖U z w‖-D*q*y)])
    calc
      _ ≤ ∫ w, 2*‖U z w‖^2+2*(D*q*y)^2 ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) ((hI.const_mul _).add (integrable_const _)) (ae_of_all _ hpt)
      _ = 2*(∫ w, ‖U z w‖^2 ∂μ)+2*(D*q*y)^2 := by
        rw [integral_add (hI.const_mul _) (integrable_const _),integral_const_mul,integral_const]; simp [measureReal_def]
      _ ≤ 2*(S*q^2/y)+2*(D*q*y)^2 := add_le_add (mul_le_mul_of_nonneg_left (hvarU z) (by norm_num)) le_rfl
      _ ≤ A*q^2/y := by
        apply (le_div_iff₀ hy).2
        have he : 2*(S*q^2/y)*y = 2*S*q^2 := by field_simp
        rw [add_mul,he]
        have h : 2*(D*q*y)^2*y ≤ 2*D^2*q^2 := by
          calc _ = 2*D^2*q^2*y^3 := by ring
            _ ≤ _ := mul_le_of_le_one_right (by positivity) hy3
        exact (add_le_add le_rfl h).trans ((by ring : 2*S*q^2+2*D^2*q^2 = (2*S+2*D^2)*q^2).le.trans
          (mul_le_mul_of_nonneg_right hAS (sq_nonneg q)))

end RepulsiveChaos

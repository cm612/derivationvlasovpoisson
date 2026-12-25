module
public import ChaosF.Section2.Proofs.ImpAbs
public import ChaosF.Section2.LikelihoodDefs
public import RepulsiveChaos.Likelihood.ProductTestProof

/-! # `triple_sum_test`, the mean part: an abstract two-body estimate (helper prefix `trp_`) -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Off-diagonal sum of a symmetric kernel as twice the ordered sum. -/
theorem trp_sym_sum {N : ℕ} (F : Fin N → Fin N → ℝ) :
    ∑ i, ∑ k ∈ univ.erase i, F i k = ∑ i, ∑ j ∈ Ioi i, (F i j + F j i) := by
  have h1 : ∀ i : Fin N, univ.erase i = Ioi i ∪ Iio i := by
    intro i
    ext k
    simp only [mem_erase, mem_univ, and_true, mem_union, mem_Ioi, mem_Iio]
    exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩
  have h2 : ∑ i : Fin N, ∑ k ∈ Iio i, F i k = ∑ i : Fin N, ∑ j ∈ Ioi i, F j i :=
    sum_comm' fun x y => by simp
  calc ∑ i, ∑ k ∈ univ.erase i, F i k
      = ∑ i, (∑ k ∈ Ioi i, F i k + ∑ k ∈ Iio i, F i k) := by
        refine sum_congr rfl fun i _ => ?_
        rw [h1, sum_union]
        exact disjoint_left.2 fun k hk hk' => lt_asymm (mem_Ioi.1 hk) (mem_Iio.1 hk')
    _ = _ := by
        rw [sum_add_distrib, h2, ← sum_add_distrib]
        simp_rw [sum_add_distrib]

theorem trp_int {μ : Measure Phase} [IsProbabilityMeasure μ] {g : Phase → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : ∀ z, |g z| ≤ B) : Integrable g μ :=
  Integrable.of_bound hg.aestronglyMeasurable B (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hB z)

/-- Degenerate part: the moment bound and Markov. -/
theorem trp_degenerate {N : ℕ} (hN : 1 ≤ N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (H : Phase → Phase → ℝ) (hH : Measurable (Function.uncurry H)) (hsym : ∀ z z', H z z' = H z' z)
    (hcen : ∀ z, ∫ z', H z z' ∂μ = 0) {B M q : ℝ} (hB : 0 < B) (hM : 0 < M) (hq : 2 ≤ q)
    (hbd : ∀ z z', |H z z'| ≤ 8 * B) (hrow : ∀ z, ∫ z', |H z z'| ∂μ ≤ 8 * M) :
    let R := Real.sqrt q * Real.sqrt (B * M) + q * M + q ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (B * M) + q ^ 2 / N * B
    (Measure.pi fun _ : Fin N => μ)
        {Z | Real.exp 1 * (RepulsiveChaos.pcCg * (8 * R)) ≤ |(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Ioi i, H (Z i) (Z j)|} ≤
      ENNReal.ofReal (Real.exp (-q)) := by
  intro R
  have hq0 : 0 < q := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hcol : ∀ z', ∫ z, |H z z'| ∂μ ≤ 8 * M := by
    intro z'
    simp_rw [hsym _ z']
    exact hrow z'
  have hint : ∀ z, Integrable (H z) μ := fun z =>
    trp_int (hH.comp (measurable_const.prodMk measurable_id)) (hbd z)
  obtain ⟨h2, hr, ho, hs⟩ := RepulsiveChaos.pc_kernel_norms (μ := μ) hH (M := 8 * B) (A := 8 * M) (B := 8 * M)
    (by positivity) (by positivity) (by positivity) hbd hrow hcol
  have hsq : Real.sqrt (8 * B * (8 * M)) = 8 * Real.sqrt (B * M) := by
    rw [show 8 * B * (8 * M) = 8 ^ 2 * (B * M) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hsq' : Real.sqrt (8 * M * (8 * M)) = 8 * M := Real.sqrt_mul_self (by positivity)
  rw [hsq] at h2 hr
  rw [hsq'] at ho
  have hR : 0 < R := by
    have h1 : 0 < q * M := by positivity
    have h2 : 0 ≤ Real.sqrt q * Real.sqrt (B * M) := by positivity
    have h3 : 0 ≤ q ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (B * M) := by positivity
    have h4 : 0 ≤ q ^ 2 / N * B := by positivity
    unfold R; linarith
  have hC := RepulsiveChaos.pcCg_pos
  have hmom := RepulsiveChaos.pcCg_glz Phase μ N hN q hq H hH hsym (fun z => ⟨hint z, hcen z⟩)
    ⟨8 * B, by positivity, hbd⟩
  have hXm : Measurable (fun Z : Fin N → Phase => (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Ioi i, H (Z i) (Z j)) := by
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_)
    exact hH.comp (show Measurable (fun Z : Fin N → Phase => (Z i, Z j)) by fun_prop)
  refine RepulsiveChaos.pc_markov_bound (Measure.pi fun _ : Fin N => μ) hXm hq0
    (by positivity : 0 < Real.exp 1 * (RepulsiveChaos.pcCg * (8 * R))) (hmom.trans ?_)
  rw [mul_div_cancel_left₀ _ (Real.exp_pos 1).ne', ENNReal.ofReal_mul hC.le]
  refine mul_le_mul_right ?_ _
  have e : 8 * R = Real.sqrt q * (8 * Real.sqrt (B * M)) + q * (8 * M) +
      q ^ (3 / 2 : ℝ) / Real.sqrt N * (8 * Real.sqrt (B * M)) + q ^ 2 / N * (8 * B) := by unfold R; ring
  rw [e, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ Real.sqrt q),
    ENNReal.ofReal_mul hq0.le, ENNReal.ofReal_mul (by positivity : 0 ≤ q ^ (3 / 2 : ℝ) / Real.sqrt N),
    ENNReal.ofReal_mul (by positivity : 0 ≤ q ^ 2 / N)]
  gcongr

set_option maxHeartbeats 800000 in
/-- **The two-body estimate**: a bounded kernel with small rows, columns and row means. -/
theorem trp_mean (a : ℝ) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (K : Phase → Phase → ℝ), Measurable (Function.uncurry K) →
    ∀ B M β : ℝ, 0 < B → 0 < M → (∀ z z', |K z z'| ≤ B) → (∀ z, ∫ z', |K z z'| ∂μ ≤ M) →
      (∀ z', ∫ z, |K z z'| ∂μ ≤ M) → (∀ z, |∫ z', K z z' ∂μ| ≤ β) →
    ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => μ) G ∧ ∀ Z ∈ G,
      let p := likelihoodScale N
      |∑ i, ∑ k ∈ univ.erase i, K (Z i) (Z k)| ≤ (N : ℝ) ^ 2 * β +
        C * (N * Real.sqrt (N * p) * M + N * (Real.sqrt p * Real.sqrt (B * M) + p * M +
          p ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (B * M) + p ^ 2 / N * B)) := by
  have hC0 := RepulsiveChaos.pcCg_pos
  refine ⟨20 * (a + 3) + Real.exp 1 * RepulsiveChaos.pcCg * 8 * (a + 2) ^ 2,
    by positivity, fun N hN μ _ K hK B M β hB hM hKB hrow hcol hmean => ?_⟩
  set p := likelihoodScale N with hp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp1 : 1 ≤ p := by
    rw [hp]; unfold likelihoodScale
    exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])
  have hKm1 : ∀ z, Measurable (K z) := fun z => hK.comp (measurable_const.prodMk measurable_id)
  have hKm2 : ∀ z', Measurable (fun z => K z z') := fun z' => hK.comp (measurable_id.prodMk measurable_const)
  have hKi1 : ∀ z, Integrable (K z) μ := fun z => trp_int (hKm1 z) (hKB z)
  have hKi2 : ∀ z', Integrable (fun z => K z z') μ := fun z' => trp_int (hKm2 z') fun z => hKB z z'
  have hKi : Integrable (Function.uncurry K) (μ.prod μ) :=
    Integrable.of_bound hK.aestronglyMeasurable B (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hKB x.1 x.2)
  set g : Phase → ℝ := fun z => ∫ z', K z z' ∂μ with hg
  set hh : Phase → ℝ := fun z' => ∫ z, K z z' ∂μ with hhh
  set e : ℝ := ∫ z, g z ∂μ with he
  have hgm : Measurable g := (hK.stronglyMeasurable.integral_prod_right').measurable
  have hhm : Measurable hh := (hK.stronglyMeasurable.integral_prod_left').measurable
  have habs : ∀ (F : Phase → ℝ) (C : ℝ), ∫ z, |F z| ∂μ ≤ C → |∫ z, F z ∂μ| ≤ C := fun F C h =>
    (abs_integral_le_integral_abs).trans h
  have hgB : ∀ z, |g z| ≤ B := fun z => by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := K z) (C := B)
      (ae_of_all _ fun z' => by simpa [Real.norm_eq_abs] using hKB z z')
    simpa [Real.norm_eq_abs] using this
  have hhB : ∀ z, |hh z| ≤ B := fun z => by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun w => K w z) (C := B)
      (ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using hKB w z)
    simpa [Real.norm_eq_abs] using this
  have hgM : ∀ z, |g z| ≤ M := fun z => habs _ _ (hrow z)
  have hhM : ∀ z, |hh z| ≤ M := fun z => habs _ _ (hcol z)
  have hgi : Integrable g μ := trp_int hgm hgM
  have hhi : Integrable hh μ := trp_int hhm hhM
  have heβ : |e| ≤ β := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := β)
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hmean z)
    simpa [Real.norm_eq_abs] using this
  have heM : |e| ≤ M := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := M)
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hgM z)
    simpa [Real.norm_eq_abs] using this
  have heB : |e| ≤ B := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := B)
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hgB z)
    simpa [Real.norm_eq_abs] using this
  have hhe : ∫ z, hh z ∂μ = e := (integral_integral_swap hKi).symm
  set K0 : Phase → Phase → ℝ := fun z z' => K z z' - g z - hh z' + e with hK0
  have hK0m : Measurable (Function.uncurry K0) :=
    ((hK.sub (hgm.comp measurable_fst)).sub (hhm.comp measurable_snd)).add measurable_const
  have hK0B : ∀ z z', |K0 z z'| ≤ 4 * B := by
    intro z z'
    have h1 := abs_le.1 (hKB z z')
    have h2 := abs_le.1 (hgB z)
    have h3 := abs_le.1 (hhB z')
    have h4 := abs_le.1 heB
    rw [abs_le]; simp only [hK0]; constructor <;> linarith
  have hK0c1 : ∀ z, ∫ z', K0 z z' ∂μ = 0 := by
    intro z
    have h1 : Integrable (fun z' => K z z' - g z) μ := (hKi1 z).sub (integrable_const _)
    have h2 : Integrable (fun z' => K z z' - g z - hh z') μ := h1.sub hhi
    change ∫ z', (K z z' - g z - hh z' + e) ∂μ = 0
    rw [integral_add h2 (integrable_const _), integral_sub h1 hhi,
      integral_sub (hKi1 z) (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul, hhe]
    change g z - g z - e + e = 0
    ring
  have hK0c2 : ∀ z', ∫ z, K0 z z' ∂μ = 0 := by
    intro z'
    have h1 : Integrable (fun z => K z z' - g z) μ := (hKi2 z').sub hgi
    have h2 : Integrable (fun z => K z z' - g z - hh z') μ := h1.sub (integrable_const _)
    change ∫ z, (K z z' - g z - hh z' + e) ∂μ = 0
    rw [integral_add h2 (integrable_const _), integral_sub h1 (integrable_const _),
      integral_sub (hKi2 z') hgi]
    simp only [integral_const, probReal_univ, one_smul]
    change hh z' - e - hh z' + e = 0
    ring
  have hK0i1 : ∀ z, Integrable (K0 z) μ := fun z =>
    trp_int (hK0m.comp (measurable_const.prodMk measurable_id)) (hK0B z)
  have hK0i2 : ∀ z', Integrable (fun z => K0 z z') μ := fun z' =>
    trp_int (hK0m.comp (measurable_id.prodMk measurable_const)) fun z => hK0B z z'
  have hK0r : ∀ z, ∫ z', |K0 z z'| ∂μ ≤ 4 * M := by
    intro z
    have h1 : Integrable (fun z' => |K z z'| + |g z|) μ := (hKi1 z).abs.add (integrable_const _)
    have h2 : Integrable (fun z' => |K z z'| + |g z| + |hh z'|) μ := h1.add hhi.abs
    calc ∫ z', |K0 z z'| ∂μ ≤ ∫ z', (|K z z'| + |g z| + |hh z'| + |e|) ∂μ := by
          refine integral_mono (hK0i1 z).abs (h2.add (integrable_const _)) fun z' => ?_
          simp only [hK0]
          exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
      _ = ∫ z', |K z z'| ∂μ + |g z| + ∫ z', |hh z'| ∂μ + |e| := by
          rw [integral_add h2 (integrable_const _), integral_add h1 hhi.abs,
            integral_add (hKi1 z).abs (integrable_const _)]
          simp only [integral_const, probReal_univ, one_smul]
      _ ≤ M + M + M + M := by
          refine add_le_add (add_le_add (add_le_add (hrow z) (hgM z)) ?_) heM
          have := integral_mono hhi.abs (integrable_const M) hhM
          simpa using this
      _ = 4 * M := by ring
  have hK0col : ∀ z', ∫ z, |K0 z z'| ∂μ ≤ 4 * M := by
    intro z'
    have h1 : Integrable (fun z => |K z z'| + |g z|) μ := (hKi2 z').abs.add hgi.abs
    have h2 : Integrable (fun z => |K z z'| + |g z| + |hh z'|) μ := h1.add (integrable_const _)
    calc ∫ z, |K0 z z'| ∂μ ≤ ∫ z, (|K z z'| + |g z| + |hh z'| + |e|) ∂μ := by
          refine integral_mono (hK0i2 z').abs (h2.add (integrable_const _)) fun z => ?_
          simp only [hK0]
          exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
      _ = ∫ z, |K z z'| ∂μ + ∫ z, |g z| ∂μ + |hh z'| + |e| := by
          rw [integral_add h2 (integrable_const _), integral_add h1 (integrable_const _),
            integral_add (hKi2 z').abs hgi.abs]
          simp only [integral_const, probReal_univ, one_smul]
      _ ≤ M + M + M + M := by
          refine add_le_add (add_le_add (add_le_add (hcol z') ?_) (hhM z')) heM
          have := integral_mono hgi.abs (integrable_const M) hgM
          simpa using this
      _ = 4 * M := by ring
  set H : Phase → Phase → ℝ := fun z z' => K0 z z' + K0 z' z with hH
  have hHm : Measurable (Function.uncurry H) := hK0m.add (hK0m.comp measurable_swap)
  have hHsym : ∀ z z', H z z' = H z' z := fun z z' => add_comm _ _
  have hHcen : ∀ z, ∫ z', H z z' ∂μ = 0 := fun z => by
    change ∫ z', (K0 z z' + K0 z' z) ∂μ = 0
    rw [integral_add (hK0i1 z) (hK0i2 z), hK0c1, hK0c2, add_zero]
  have hHB : ∀ z z', |H z z'| ≤ 8 * B := fun z z' =>
    (abs_add_le _ _).trans ((add_le_add (hK0B z z') (hK0B z' z)).trans (by linarith))
  have hHrow : ∀ z, ∫ z', |H z z'| ∂μ ≤ 8 * M := fun z => by
    have hi : Integrable (fun z' => |K0 z z'| + |K0 z' z|) μ := (hK0i1 z).abs.add (hK0i2 z).abs
    refine (integral_mono ((hK0i1 z).add (hK0i2 z)).abs hi fun z' => abs_add_le _ _).trans ?_
    rw [integral_add (hK0i1 z).abs (hK0i2 z).abs]
    linarith [hK0r z, hK0col z]
  set q := (a + 2) * p with hq
  have hq2 : 2 ≤ q := by rw [hq]; nlinarith
  have hdeg := trp_degenerate (show 1 ≤ N by omega) μ H hHm hHsym hHcen hB hM hq2 hHB hHrow
  set Q := (a + 3) * p with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  set u : Pos := EuclideanSpace.single 0 1 with hu
  have hun : ‖u‖ = 1 := by simp [hu]
  set Y : Phase → Phase → Pos := fun _ z => (hh z - e) • u with hY
  have hYn : ∀ x z, ‖Y x z‖ = |hh z - e| := fun x z => by
    simp [hY, norm_smul, hun]
  have hYb : ∀ x z, ‖Y x z‖ ≤ 2 * M := fun x z => by
    rw [hYn x z]; exact (abs_sub _ _).trans (by linarith [hhM z, heM])
  have hYm : ∀ x, Measurable (Y x) := fun x => (hhm.sub_const e).smul_const u
  have hYi : ∀ x, Integrable (Y x) μ := fun x => (hhi.sub (integrable_const e)).smul_const u
  have hYc : ∀ x, ∫ z, Y x z ∂μ = 0 := fun x => by
    change ∫ z, (hh z - e) • u ∂μ = 0
    rw [integral_smul_const, integral_sub hhi (integrable_const _), hhe]
    simp
  have hYv : ∀ x, ∫ z, ‖Y x z‖ ^ 2 ∂μ ≤ (2 * M) ^ 2 := fun x => by
    have hi : Integrable (fun z => ‖Y x z‖ ^ 2) μ :=
      trp_int (B := (2 * M) ^ 2) ((hYm x).norm.pow_const 2) fun z => by
        rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (hYb x z) 2
    have := integral_mono hi (integrable_const ((2 * M) ^ 2))
      fun z => pow_le_pow_left₀ (norm_nonneg _) (hYb x z) 2
    simpa using this
  have hbern := ia_row_fibre (n := N) μ Y hYm hYi hYc (b := 2 * M) (V := (2 * M) ^ 2) (by positivity)
    (by positivity) hYb hYv (t := 3 * Q) (by positivity) univ 0
  set T0 := Real.exp 1 * (RepulsiveChaos.pcCg * (8 * (Real.sqrt q * Real.sqrt (B * M) + q * M +
    q ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (B * M) + q ^ 2 / N * B))) with hT0
  set Bad1 := {Z : Fin N → Phase | T0 ≤ |(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Ioi i, H (Z i) (Z j)|} with hB1
  set Bad2 := {Z : Fin N → Phase | xt_thr N ((2 * M) ^ 2) (2 * M) (3 * Q) ≤ ‖∑ k ∈ univ, Y 0 (Z k)‖} with hB2
  have hB1m : MeasurableSet Bad1 := by
    refine measurableSet_le measurable_const ?_
    refine (measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_)).abs
    exact hHm.comp (show Measurable (fun Z : Fin N → Phase => (Z i, Z j)) by fun_prop)
  have hB2m : MeasurableSet Bad2 := by
    refine measurableSet_le measurable_const ?_
    exact (Finset.measurable_sum _ fun k _ => (hYm 0).comp (measurable_pi_apply k)).norm
  refine ⟨(Bad1 ∪ Bad2)ᶜ, ⟨(hB1m.union hB2m).compl, ?_⟩, ?_⟩
  · rw [compl_compl, one_mul]
    refine (measure_union_le _ _).trans ((add_le_add hdeg hbern).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    change Real.exp (-q) + 6 * Real.exp (-(3 * Q)) ≤ Real.exp (-a * p)
    have h1 : Real.exp (-q) = Real.exp (-a * p) * Real.exp (-(2 * p)) := by
      rw [← Real.exp_add]; congr 1; rw [hq]; ring
    have h2 : Real.exp (-(3 * Q)) = Real.exp (-a * p) * Real.exp (-((2 * a + 9) * p)) := by
      rw [← Real.exp_add]; congr 1; rw [hQ]; ring
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h := Real.exp_one_gt_d9
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have he9 : (128 : ℝ) ≤ Real.exp 9 := by
      have h : Real.exp 9 = Real.exp 1 ^ 9 := by rw [← Real.exp_natCast_mul]; norm_num
      have h2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 9
      rw [h]; exact le_trans (by norm_num) h2
    have h3 : Real.exp (-(2 * p)) ≤ 1 / 4 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (he2.trans (Real.exp_le_exp.2 (by linarith)))
    have h4 : Real.exp (-((2 * a + 9) * p)) ≤ 1 / 128 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (he9.trans (Real.exp_le_exp.2 (by nlinarith)))
    rw [h1, h2]
    have h0 := Real.exp_pos (-a * p)
    nlinarith [mul_le_mul_of_nonneg_left h3 h0.le, mul_le_mul_of_nonneg_left h4 h0.le]
  · intro Z hZ
    have hZ1 : Z ∉ Bad1 := fun h => hZ (Or.inl h)
    have hZ2 : Z ∉ Bad2 := fun h => hZ (Or.inr h)
    simp only [hB1, hB2, Set.mem_setOf_eq, not_le] at hZ1 hZ2
    change _ ≤ (N : ℝ) ^ 2 * β + _ * (N * Real.sqrt (N * p) * M + N * (Real.sqrt p * Real.sqrt (B * M) + p * M +
      p ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (B * M) + p ^ 2 / N * B))
    -- decomposition
    have hcount : ∀ F : Fin N → ℝ, ∑ i : Fin N, ∑ _k ∈ univ.erase i, F i = ((N : ℝ) - 1) * ∑ i, F i := by
      intro F
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by omega)]
      norm_num
    have hcount2 : ∀ F : Fin N → ℝ, ∑ i : Fin N, ∑ k ∈ univ.erase i, F k = ((N : ℝ) - 1) * ∑ i, F i := by
      intro F
      rw [sum_comm' (s' := fun k => univ.erase k) (t' := univ) (fun x y => by simp [ne_comm])]
      exact hcount F
    have hdec : ∑ i, ∑ k ∈ univ.erase i, K (Z i) (Z k) =
        (∑ i, ∑ j ∈ Ioi i, H (Z i) (Z j)) + ((N : ℝ) - 1) * ∑ i, g (Z i) +
          ((N : ℝ) - 1) * ∑ i, (hh (Z i) - e) := by
      have h1 : ∑ i, ∑ k ∈ univ.erase i, K0 (Z i) (Z k) = ∑ i, ∑ j ∈ Ioi i, H (Z i) (Z j) :=
        trp_sym_sum fun i k => K0 (Z i) (Z k)
      rw [← h1, ← hcount fun i => g (Z i), ← hcount2 fun k => hh (Z k) - e, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      simp only [hK0]; ring
    have hsum : ‖∑ k ∈ univ, Y 0 (Z k)‖ = |∑ i, (hh (Z i) - e)| := by
      change ‖∑ k, (hh (Z k) - e) • u‖ = _
      rw [← sum_smul, norm_smul, hun, mul_one, Real.norm_eq_abs]
    rw [hsum] at hZ2
    have hthr := ia_thr_le (n := N) (N := N) le_rfl (V := (2 * M) ^ 2) (B := 2 * M) (Q := Q) (by positivity)
      (by positivity) hQ0
    have hsqrt : Real.sqrt (N * (2 * M) ^ 2 * Q) = 2 * M * Real.sqrt (N * Q) := by
      rw [show (N : ℝ) * (2 * M) ^ 2 * Q = (2 * M) ^ 2 * (N * Q) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    have hsqQ : Real.sqrt (N * Q) ≤ (a + 3) * Real.sqrt (N * p) := by
      rw [show (N : ℝ) * Q = (a + 3) * (N * p) by rw [hQ]; ring, Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      exact (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
    have hb2 : |∑ i, (hh (Z i) - e)| ≤ 10 * (a + 3) * M * (Real.sqrt (N * p) + p) := by
      refine (hZ2.le.trans hthr).trans ?_
      rw [hsqrt]
      have := mul_le_mul_of_nonneg_left hsqQ (show 0 ≤ 10 * M by positivity)
      rw [hQ] at this ⊢
      nlinarith
    have hg' : |∑ i, g (Z i)| ≤ N * β := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum fun i _ => hmean (Z i)).trans_eq ?_
      simp
    have hβ0 : 0 ≤ β := (abs_nonneg _).trans heβ
    have hN1 : 0 ≤ (N : ℝ) - 1 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      linarith
    have hdegb : |∑ i, ∑ j ∈ Ioi i, H (Z i) (Z j)| ≤ N * T0 := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hN0.le), inv_mul_eq_div, div_lt_iff₀ hN0] at hZ1
      rw [mul_comm]; exact hZ1.le
    set W := Real.sqrt p * Real.sqrt (B * M) + p * M +
      p ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (B * M) + p ^ 2 / N * B with hW
    have hT0le : T0 ≤ Real.exp 1 * RepulsiveChaos.pcCg * 8 * (a + 2) ^ 2 * W := by
      have ha2 : 1 ≤ a + 2 := by linarith
      have h1 : Real.sqrt q ≤ (a + 2) ^ 2 * Real.sqrt p := by
        rw [hq, Real.sqrt_mul (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        exact (Real.sqrt_le_left (by positivity)).2 (by nlinarith [pow_le_pow_right₀ ha2 (show 1 ≤ 4 by norm_num)])
      have h2 : q ≤ (a + 2) ^ 2 * p := by
        rw [hq]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      have h3 : q ^ (3 / 2 : ℝ) ≤ (a + 2) ^ 2 * p ^ (3 / 2 : ℝ) := by
        rw [hq, Real.mul_rpow (by positivity) (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (Real.rpow_le_rpow_of_exponent_le ha2 (show (3 / 2 : ℝ) ≤ 2 by norm_num)).trans_eq (Real.rpow_two _)
      have h4 : q ^ 2 = (a + 2) ^ 2 * p ^ 2 := by rw [hq, mul_pow]
      have hq0 : 0 ≤ q := by linarith
      have hsum : Real.sqrt q * Real.sqrt (B * M) + q * M + q ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (B * M) +
          q ^ 2 / N * B ≤ (a + 2) ^ 2 * W := by
        have e1 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (B * M))
        have e2 := mul_le_mul_of_nonneg_right h2 hM.le
        have e3 := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right h3 (Real.sqrt_nonneg N)) (Real.sqrt_nonneg (B * M))
        have e4 : q ^ 2 / N * B = (a + 2) ^ 2 * (p ^ 2 / N * B) := by rw [h4]; ring
        have e5 : (a + 2) ^ 2 * W = (a + 2) ^ 2 * Real.sqrt p * Real.sqrt (B * M) + (a + 2) ^ 2 * p * M +
            (a + 2) ^ 2 * p ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (B * M) + (a + 2) ^ 2 * (p ^ 2 / N * B) := by
          rw [hW]; ring
        linarith
      have := mul_le_mul_of_nonneg_left hsum (show 0 ≤ Real.exp 1 * RepulsiveChaos.pcCg * 8 by positivity)
      rw [hT0]; linarith
    rw [hdec]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hN1]
    have t1 := hdegb.trans (mul_le_mul_of_nonneg_left hT0le hN0.le)
    have t2 : ((N : ℝ) - 1) * |∑ i, g (Z i)| ≤ N ^ 2 * β := by
      have := mul_le_mul (show (N : ℝ) - 1 ≤ N by linarith) hg' (abs_nonneg _) hN0.le
      linarith [show (N : ℝ) * (N * β) = N ^ 2 * β by ring]
    have t3 : ((N : ℝ) - 1) * |∑ i, (hh (Z i) - e)| ≤ N * (10 * (a + 3) * M * (Real.sqrt (N * p) + p)) :=
      mul_le_mul (by linarith) hb2 (abs_nonneg _) hN0.le
    have hpM : p * M ≤ W := by
      have h1 : 0 ≤ Real.sqrt p * Real.sqrt (B * M) := by positivity
      have h3 : 0 ≤ p ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (B * M) := by positivity
      have h4 : 0 ≤ p ^ 2 / N * B := by positivity
      rw [hW]; linarith
    have hW0 : 0 ≤ W := le_trans (by positivity) hpM
    have h5 := mul_le_mul_of_nonneg_left hpM (show 0 ≤ (N : ℝ) * (10 * (a + 3)) by positivity)
    have h6 : 0 ≤ (N : ℝ) * (10 * (a + 3)) * W := by positivity
    have h7 : 0 ≤ (N : ℝ) * Real.sqrt (N * p) * M * (10 * (a + 3)) := by positivity
    have h8 : 0 ≤ Real.exp 1 * RepulsiveChaos.pcCg * 8 * (a + 2) ^ 2 * (N * Real.sqrt (N * p) * M) := by
      positivity
    nlinarith [h5, h6, h7, h8, t1, t2, t3]

end ChaosF.Proofs

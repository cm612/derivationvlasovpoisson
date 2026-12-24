module

public import ChaosF.Section2.Proofs.ExtSum

/-! # Part F, Section 2: an abstract bound for centred pair kernels (file ImpAbs)

Helper prefix `ia_`.  For a probability measure `μ` on `Phase` and a centred bounded pair kernel `Y : Phase → Phase → Pos`
(with `∫ Y z z' dμ(z') = 0`, `L¹` and `L²` bounds in both variables), the rows `∑_{k ∈ S.erase i} Y(Z i, Z k)` are bounded
by a Bernstein threshold outside a set of small measure, and the sum of their squares is bounded by the coloured
mean-field argument of `ExtSum` (generic copies of `xs_row_J`, `xs_ce`, `xs_bad_c`, `xs_total`).
-/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- Bernstein fibre event for one fixed receiver `x` of a centred bounded kernel. -/
lemma ia_row_fibre {n : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (Y : Phase → Phase → Pos)
    (hYm : ∀ x, Measurable (Y x)) (hYi : ∀ x, Integrable (Y x) μ) (hYc : ∀ x, ∫ z, Y x z ∂μ = 0)
    {b V : ℝ} (hb : 0 < b) (hV : 0 ≤ V) (hYb : ∀ x z, ‖Y x z‖ ≤ b)
    (hYv : ∀ x, ∫ z, ‖Y x z‖ ^ 2 ∂μ ≤ V) {t : ℝ} (ht : 0 ≤ t)
    (S : Finset (Fin n)) (x : Phase) :
    Measure.pi (fun _ : Fin n => μ)
        {ω | xt_thr n V b t ≤ ‖∑ k ∈ S, Y x (ω k)‖} ≤ ENNReal.ofReal (6 * Real.exp (-t)) := by
  have hcent : ∀ j : Fin 3, ∫ z, (Y x z).ofLp j ∂μ = 0 := by
    intro j
    have hc := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj j) (hYi x)
    rw [hYc x, map_zero] at hc
    simpa using hc
  have hbd : ∀ (z : Phase) (j : Fin 3), |(Y x z).ofLp j| ≤ b := by
    intro z j
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans (hYb x z)
  unfold xt_thr
  exact RepulsiveChaos.fibre_signed_vector μ (Y x) (hYm x) S hb hV hcent hbd (hYv x) t ht

/-- Good event for the centred row kernel `Y` with receivers in `Phase` (copy of `xt_row_generic`). -/
theorem ia_row_generic {n : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (Y : Phase → Phase → Pos) (hYj : Measurable (fun p : Phase × Phase => Y p.1 p.2))
    (hYm : ∀ x, Measurable (Y x)) (hYi : ∀ x, Integrable (Y x) μ)
    (hYc : ∀ x, ∫ z, Y x z ∂μ = 0) {b V : ℝ} (hb : 0 < b) (hV : 0 ≤ V)
    (hYb : ∀ x z, ‖Y x z‖ ≤ b) (hYv : ∀ x, ∫ z, ‖Y x z‖ ^ 2 ∂μ ≤ V) {t : ℝ} (ht : 0 ≤ t)
    (S : Finset (Fin (n + 1))) :
    ∃ G : Set (Fin (n + 1) → Phase), MeasurableSet G ∧
      Measure.pi (fun _ : Fin (n + 1) => μ) Gᶜ ≤
        ∑ _i : Fin (n + 1), ENNReal.ofReal (6 * Real.exp (-t)) ∧
      ∀ Z ∈ G, ∀ i, ‖∑ j ∈ S.filter (fun j => j ≠ i), Y (Z i) (Z j)‖ < xt_thr n V b t := by
  set rowSet : Fin (n + 1) → Set (Phase × (Fin n → Phase)) := fun i =>
    {p | xt_thr n V b t ≤ ‖∑ k ∈ Finset.univ.filter (fun k => i.succAbove k ∈ S), Y p.1 (p.2 k)‖}
    with hrowSet
  have hrowm : ∀ i, MeasurableSet (rowSet i) := by
    intro i
    show MeasurableSet {p : Phase × (Fin n → Phase) |
      xt_thr n V b t ≤ ‖∑ k ∈ Finset.univ.filter (fun k => i.succAbove k ∈ S), Y p.1 (p.2 k)‖}
    apply measurableSet_le measurable_const
    apply Measurable.norm
    apply Finset.measurable_sum
    intro k _
    exact hYj.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
  have hfib : ∀ i : Fin (n + 1), ∀ x : Phase,
      Measure.pi (fun _ : Fin n => μ) (Prod.mk x ⁻¹' rowSet i) ≤
        ENNReal.ofReal (6 * Real.exp (-t)) := by
    intro i x
    exact ia_row_fibre μ Y hYm hYi hYc hb hV hYb hYv ht _ x
  have hB : ∀ i : Fin (n + 1), Measure.pi (fun _ : Fin (n + 1) => μ)
      {Z : Fin (n + 1) → Phase | xt_thr n V b t ≤ ‖∑ j ∈ S.filter (fun j => j ≠ i), Y (Z i) (Z j)‖}
      ≤ ENNReal.ofReal (6 * Real.exp (-t)) := by
    intro i
    have key := RepulsiveChaos.pi_fibre_le μ i (rowSet i) (hrowm i) _ (hfib i)
    have hset : {Z : Fin (n + 1) → Phase |
        xt_thr n V b t ≤ ‖∑ j ∈ S.filter (fun j => j ≠ i), Y (Z i) (Z j)‖} =
        {Z | (Z i, fun k => Z (i.succAbove k)) ∈ rowSet i} := by
      ext Z
      simp only [Set.mem_setOf_eq, hrowSet]
      rw [RepulsiveChaos.sum_filter_ne_eq, Finset.sum_filter]
    rw [hset]
    exact key
  have hBm : ∀ i : Fin (n + 1), MeasurableSet
      {Z : Fin (n + 1) → Phase |
        xt_thr n V b t ≤ ‖∑ j ∈ S.filter (fun j => j ≠ i), Y (Z i) (Z j)‖} := by
    intro i
    apply measurableSet_le measurable_const
    apply Measurable.norm
    apply Finset.measurable_sum
    intro j _
    have hp : Measurable (fun Z : Fin (n + 1) → Phase => (Z i, Z j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hYj.comp hp
  refine ⟨⋂ i, {Z : Fin (n + 1) → Phase |
      xt_thr n V b t ≤ ‖∑ j ∈ S.filter (fun j => j ≠ i), Y (Z i) (Z j)‖}ᶜ,
    MeasurableSet.iInter fun i => (hBm i).compl, ?_, ?_⟩
  · rw [Set.compl_iInter]
    simp only [compl_compl]
    calc Measure.pi (fun _ : Fin (n + 1) => μ)
          (⋃ i, {Z : Fin (n + 1) → Phase |
            xt_thr n V b t ≤ ‖∑ j ∈ S.filter (fun j => j ≠ i), Y (Z i) (Z j)‖})
        ≤ ∑ i, Measure.pi (fun _ : Fin (n + 1) => μ)
            {Z : Fin (n + 1) → Phase |
              xt_thr n V b t ≤ ‖∑ j ∈ S.filter (fun j => j ≠ i), Y (Z i) (Z j)‖} :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin (n + 1), ENNReal.ofReal (6 * Real.exp (-t)) :=
          Finset.sum_le_sum fun i _ => hB i
  · intro Z hZ i
    have h := Set.mem_iInter.1 hZ i
    exact not_le.mp h

/-- The mass of `n+1` events of mass `x` each. -/
lemma ia_mass (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ _i : Fin (n + 1), ENNReal.ofReal x = ENNReal.ofReal (((n : ℝ) + 1) * x) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

/-- The Bernstein threshold at level `3Q` is at most `5 (√(N V Q) + B Q)`. -/
lemma ia_thr_le {n N : ℕ} (hnN : (n : ℝ) ≤ N) {V B Q : ℝ} (hV : 0 ≤ V) (hB : 0 ≤ B) (hQ : 0 ≤ Q) :
    xt_thr n V B (3 * Q) ≤ 5 * (Real.sqrt (N * V * Q) + B * Q) := by
  unfold xt_thr
  have hN0 : (0 : ℝ) ≤ N := by
    have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith
  have h1 : Real.sqrt (2 * ((n : ℝ) * V) * (3 * Q)) ≤ 5 / 2 * Real.sqrt (N * V * Q) := by
    have hsq : 2 * ((n : ℝ) * V) * (3 * Q) ≤ (5 / 2 * Real.sqrt (N * V * Q)) ^ 2 := by
      have hs := Real.sq_sqrt (show 0 ≤ (N : ℝ) * V * Q from by positivity)
      have hnV : (n : ℝ) * V ≤ N * V := mul_le_mul_of_nonneg_right hnN hV
      nlinarith [mul_nonneg hV hQ, Real.sqrt_nonneg ((N : ℝ) * V * Q)]
    calc Real.sqrt (2 * ((n : ℝ) * V) * (3 * Q))
        ≤ Real.sqrt ((5 / 2 * Real.sqrt (N * V * Q)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 5 / 2 * Real.sqrt (N * V * Q) := Real.sqrt_sq (by positivity)
  have h2 : Real.sqrt 3 * (Real.sqrt (2 * ((n : ℝ) * V) * (3 * Q)) + 2 / 3 * B * (3 * Q)) ≤
      5 * (Real.sqrt (N * V * Q) + B * Q) := by
    have s3 : Real.sqrt 3 ≤ 7 / 4 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hs0 := Real.sqrt_nonneg (2 * ((n : ℝ) * V) * (3 * Q))
    have hsN := Real.sqrt_nonneg ((N : ℝ) * V * Q)
    have hBQ : 0 ≤ B * Q := mul_nonneg hB hQ
    nlinarith [mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 3), mul_nonneg hBQ (Real.sqrt_nonneg 3),
      mul_le_mul_of_nonneg_right s3 (add_nonneg hs0 (by positivity : (0:ℝ) ≤ 2 / 3 * B * (3 * Q)))]
  linarith

/-- Row event for a source set `J` and receivers `I` (disjoint from `J`) with the Bernstein threshold at level `3Q`:
the mass is at most `exp(-2Q)` when `log (6N) ≤ Q`. -/
lemma ia_row_J (μ : Measure Phase) [IsProbabilityMeasure μ] (Y : Phase → Phase → Pos)
    (hYj : Measurable (fun p : Phase × Phase => Y p.1 p.2))
    (hYi : ∀ x, Integrable (Y x) μ) (hYc : ∀ x, ∫ z, Y x z ∂μ = 0)
    {B v : ℝ} (hB : 0 < B) (hv : 0 ≤ v) (hYb : ∀ x z, ‖Y x z‖ ≤ B)
    (hYv : ∀ x, ∫ z, ‖Y x z‖ ^ 2 ∂μ ≤ v)
    {N : ℕ} (hN : 2 ≤ N) {Q : ℝ} (hQ : 0 < Q) (hlog : Real.log (6 * (N : ℝ)) ≤ Q)
    (J I : Finset (Fin N)) (hIJ : ∀ k ∈ J, k ∉ I) :
    ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (-(2 * Q))) ∧
      ∀ Z ∈ G, ∀ i ∈ I, ‖∑ k ∈ J, Y (Z i) (Z k)‖ ≤
        5 * (Real.sqrt (N * v * Q) + B * Q) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hYm : ∀ x, Measurable (Y x) := fun x => hYj.comp (measurable_const.prodMk measurable_id)
  obtain ⟨G, hGm, hGmass, hGgood⟩ := ia_row_generic μ Y hYj hYm hYi hYc hB hv hYb hYv
    (t := 3 * Q) (by linarith) J
  refine ⟨G, hGm, ?_, ?_⟩
  · refine hGmass.trans ?_
    rw [ia_mass n (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hlog' : Real.log (6 * ((n : ℝ) + 1)) ≤ Q := by push_cast at hlog; exact hlog
    have hexp : 6 * ((n : ℝ) + 1) ≤ Real.exp Q :=
      (Real.log_le_iff_le_exp (by positivity)).1 hlog'
    have he : Real.exp (-(2 * Q)) = Real.exp Q * Real.exp (-(3 * Q)) := by
      rw [← Real.exp_add]; ring_nf
    rw [he]
    have hpos3 : 0 ≤ Real.exp (-(3 * Q)) := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right hexp hpos3]
  · intro Z hZ i hi
    have hg := hGgood Z hZ i
    have hfilt : J.filter (fun j => j ≠ i) = J :=
      Finset.filter_true_of_mem (fun j hj hji => hIJ j hj (hji ▸ hi))
    rw [hfilt] at hg
    exact hg.le.trans (ia_thr_le (N := n + 1) (by push_cast; linarith) hv hB.le hQ.le)

/-- Integrability of a bounded kernel section. -/
lemma ia_int_Y (μ : Measure Phase) [IsProbabilityMeasure μ] {Y : Phase → Phase → Pos}
    (hYj : Measurable (fun p : Phase × Phase => Y p.1 p.2)) {B : ℝ} (hB : ∀ z z', ‖Y z z'‖ ≤ B)
    (x : Phase) : Integrable (Y x) μ :=
  Integrable.of_bound (hYj.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
    (ae_of_all _ fun z => hB x z)

/-- Coordinates of a centred kernel: the scalar hypotheses of `XsMeanProp` for `e`-th coordinate. -/
lemma ia_scalarise (μ : Measure Phase) [IsProbabilityMeasure μ] {Y : Phase → Phase → Pos}
    (hYj : Measurable (fun p : Phase × Phase => Y p.1 p.2)) {B M v : ℝ}
    (hB : ∀ z z', ‖Y z z'‖ ≤ B) (hc : ∀ z, ∫ z', Y z z' ∂μ = 0)
    (hM1 : ∀ z, ∫ z', ‖Y z z'‖ ∂μ ≤ M) (hM2 : ∀ z', ∫ z, ‖Y z z'‖ ∂μ ≤ M)
    (hv1 : ∀ z, ∫ z', ‖Y z z'‖ ^ 2 ∂μ ≤ v) (hv2 : ∀ z', ∫ z, ‖Y z z'‖ ^ 2 ∂μ ≤ v) (e : Fin 3) :
    Measurable (Function.uncurry fun z z' => Y z z' e) ∧ (∀ z z', |Y z z' e| ≤ B) ∧
      (∀ z, ∫ z', Y z z' e ∂μ = 0) ∧ (∀ z, ∫ z', |Y z z' e| ∂μ ≤ M) ∧
      (∀ z', ∫ z, |Y z z' e| ∂μ ≤ M) ∧ (∀ z, ∫ z', Y z z' e ^ 2 ∂μ ≤ v) ∧
      (∀ z', ∫ z, Y z z' e ^ 2 ∂μ ≤ v) := by
  have hm_z : ∀ z, Measurable (fun z' => Y z z') := fun z => hYj.comp (measurable_const.prodMk measurable_id)
  have hm_z' : ∀ z', Measurable (fun z => Y z z') := fun z' => hYj.comp (measurable_id.prodMk measurable_const)
  have hnorm_int : ∀ z, Integrable (fun z' => ‖Y z z'‖) μ := fun z =>
    xm_int_of_bdd (C := B) (hm_z z).norm (fun z' => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact hB z z')
  have hnorm_int' : ∀ z', Integrable (fun z => ‖Y z z'‖) μ := fun z' =>
    xm_int_of_bdd (C := B) (hm_z' z').norm (fun z => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact hB z z')
  have hsq_int : ∀ z, Integrable (fun z' => ‖Y z z'‖ ^ 2) μ := fun z =>
    xm_int_of_bdd (C := B ^ 2) ((hm_z z).norm.pow_const 2) (fun z' => by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (hB z z') 2)
  have hsq_int' : ∀ z', Integrable (fun z => ‖Y z z'‖ ^ 2) μ := fun z' =>
    xm_int_of_bdd (C := B ^ 2) ((hm_z' z').norm.pow_const 2) (fun z => by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_left₀ (norm_nonneg _) (hB z z') 2)
  have hcoord : ∀ z z', |Y z z' e| ≤ ‖Y z z'‖ := fun z z' => xt_coord_le _ e
  refine ⟨(EuclideanSpace.proj e : Pos →L[ℝ] ℝ).continuous.measurable.comp hYj, fun z z' =>
    (hcoord z z').trans (hB z z'), fun z => ?_, fun z => ?_, fun z' => ?_, fun z => ?_, fun z' => ?_⟩
  · have hc2 := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj e)
      (ia_int_Y μ hYj hB z)
    rw [hc z, map_zero] at hc2
    simpa using hc2
  · exact (integral_mono_of_nonneg (ae_of_all _ fun z' => abs_nonneg _) (hnorm_int z)
      (ae_of_all _ fun z' => hcoord z z')).trans (hM1 z)
  · exact (integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) (hnorm_int' z')
      (ae_of_all _ fun z => hcoord z z')).trans (hM2 z')
  · exact (integral_mono_of_nonneg (ae_of_all _ fun z' => sq_nonneg _) (hsq_int z)
      (ae_of_all _ fun z' => by
        have := pow_le_pow_left₀ (abs_nonneg (Y z z' e)) (hcoord z z') 2
        rwa [sq_abs] at this)).trans (hv1 z)
  · exact (integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) (hsq_int' z')
      (ae_of_all _ fun z => by
        have := pow_le_pow_left₀ (abs_nonneg (Y z z' e)) (hcoord z z') 2
        rwa [sq_abs] at this)).trans (hv2 z')

/-- `min (x²) (R²) = x²` when `|x| ≤ R`. -/
lemma ia_min_id {x R : ℝ} (h : |x| ≤ R) : min (x ^ 2) (R ^ 2) = x ^ 2 := by
  apply min_eq_left
  have := pow_le_pow_left₀ (abs_nonneg x) h 2
  rwa [sq_abs] at this

/-- Scalar conditional Bernstein bound for one coordinate, one receiver set `I` and sources `J`
(copy of `xs_ce` for a general scalar kernel). The truncation level is `R²`. -/
lemma ia_ce (μ : Measure Phase) [IsProbabilityMeasure μ] {U : Phase → Phase → ℝ}
    (hU : Measurable (Function.uncurry U)) {B M v : ℝ} (hB : ∀ z z', |U z z'| ≤ B) (hB0 : 0 ≤ B)
    (hc : ∀ z, ∫ z', U z z' ∂μ = 0) (hM1 : ∀ z, ∫ z', |U z z'| ∂μ ≤ M)
    (hM2 : ∀ z', ∫ z, |U z z'| ∂μ ≤ M) (hv1 : ∀ z, ∫ z', U z z' ^ 2 ∂μ ≤ v)
    (hv2 : ∀ z', ∫ z, U z z' ^ 2 ∂μ ≤ v) (hM0 : 0 < M) (hv0 : 0 < v) (Kg : ℝ) (hKg : 0 ≤ Kg)
    (hKP : XsMeanProp Kg) {N : ℕ} (hN : 2 ≤ N) {Λ R : ℝ} (hΛ : 2 ≤ Λ) (hR : 0 < R)
    (I J : Finset (Fin N)) (hIJ : ∀ k ∈ J, k ∉ I) :
    ∃ Bad : Set (Fin N → Phase), MeasurableSet Bad ∧
      Measure.pi (fun _ : Fin N => μ) Bad ≤
        ENNReal.ofReal (Real.exp (-Λ)) + ENNReal.ofReal (Real.exp (-Λ)) ∧
      ∀ Z : Fin N → Phase, Z ∉ Bad →
        (∀ i ∈ I, |∑ k ∈ J, U (Z i) (Z k)| ≤ R) →
        ∑ i ∈ I, (∑ k ∈ J, U (Z i) (Z k)) ^ 2 ≤ 2 * N * xs_bound Kg N Λ M v B + Λ * R ^ 2 := by
  have hA0 : 0 ≤ Λ := by linarith
  obtain ⟨Gs, hGm, hGmass, hGbd⟩ := hKP hU hB hc hM1 hM2 hv1 hv2 hM0 hv0 N J Λ hΛ
  have hm0 : 0 ≤ xs_bound Kg N Λ M v B :=
    xs_bound_nonneg hKg (Nat.cast_nonneg N) hA0 hM0.le hv0.le hB0
  have hcard : ((I.card : ℕ) : ℝ) ≤ N := by
    have h := Finset.card_le_univ I
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hMt : 0 < R ^ 2 := by positivity
  set m0 : ℝ := xs_bound Kg N Λ M v B with hm0_def
  set L : ℝ := 2 * (N : ℝ) * m0 + Λ * R ^ 2 with hL_def
  have hmean : ∀ Z ∈ Gs, ∫ z, min ((∑ k ∈ J, U z (Z k)) ^ 2) (R ^ 2) ∂μ ≤ m0 := by
    intro Z hZ
    obtain ⟨hint1, hint2⟩ := xs_int_min_le (μ := μ) hU hB hB0 J Z (R ^ 2) hMt.le
    calc ∫ z, min ((∑ k ∈ J, U z (Z k)) ^ 2) (R ^ 2) ∂μ
        ≤ ∫ z, (∑ k ∈ J, U z (Z k)) ^ 2 ∂μ :=
          integral_mono hint1 hint2 (fun z => min_le_left _ _)
      _ ≤ m0 := hGbd Z hZ
  have hxb := xb_cond μ hU I J hIJ Gs hGm (M := R ^ 2) (m0 := m0) (L := L) hMt hmean
  have hexp : 2 * ((I.card : ℕ) : ℝ) * m0 / R ^ 2 - L / R ^ 2 ≤ -Λ :=
    xs_exp_le hMt hm0 hcard hL_def
  have hE1 := hxb.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hexp))
  refine ⟨Gsᶜ ∪ {Z : Fin N → Phase | Z ∈ Gs ∧ L ≤ ∑ i ∈ I,
      min ((∑ k ∈ J, U (Z i) (Z k)) ^ 2) (R ^ 2)},
    hGm.compl.union (xs_E_meas (μ := μ) hU I J hGm (R ^ 2) L), ?_, ?_⟩
  · calc _ ≤ _ := measure_union_le _ _
      _ ≤ _ := add_le_add hGmass hE1
  · intro Z hZ hrow
    have hZG : Z ∈ Gs := by
      by_contra h
      exact hZ (Or.inl h)
    have hlt : ∑ i ∈ I, min ((∑ k ∈ J, U (Z i) (Z k)) ^ 2) (R ^ 2) < L := by
      by_contra h
      exact hZ (Or.inr ⟨hZG, not_lt.mp h⟩)
    have heq : ∑ i ∈ I, (∑ k ∈ J, U (Z i) (Z k)) ^ 2
        = ∑ i ∈ I, min ((∑ k ∈ J, U (Z i) (Z k)) ^ 2) (R ^ 2) :=
      Finset.sum_congr rfl fun i hi => (ia_min_id (hrow i hi)).symm
    rw [heq]
    exact hlt.le

/-- Per colouring of the sources and the receivers: the coordinate pair kernels. -/
lemma ia_bad (μ : Measure Phase) [IsProbabilityMeasure μ] {Y : Phase → Phase → Pos}
    (hYj : Measurable (fun p : Phase × Phase => Y p.1 p.2)) {B M v : ℝ} (hB : ∀ z z', ‖Y z z'‖ ≤ B)
    (hB0 : 0 < B) (hc : ∀ z, ∫ z', Y z z' ∂μ = 0)
    (hM1 : ∀ z, ∫ z', ‖Y z z'‖ ∂μ ≤ M) (hM2 : ∀ z', ∫ z, ‖Y z z'‖ ∂μ ≤ M)
    (hv1 : ∀ z, ∫ z', ‖Y z z'‖ ^ 2 ∂μ ≤ v) (hv2 : ∀ z', ∫ z, ‖Y z z'‖ ^ 2 ∂μ ≤ v)
    (hM0 : 0 < M) (hv0 : 0 < v) (Kg : ℝ) (hKg : 0 ≤ Kg) (hKP : XsMeanProp Kg)
    {N : ℕ} (hN : 2 ≤ N) {Q : ℝ} (hQ : 1 ≤ Q) (hlog : Real.log (6 * (N : ℝ)) ≤ Q)
    (S : Finset (Fin N)) (c : Fin N → Bool) :
    ∃ Bad : Set (Fin N → Phase), MeasurableSet Bad ∧
      Measure.pi (fun _ : Fin N => μ) Bad ≤ 7 * ENNReal.ofReal (Real.exp (-(2 * Q))) ∧
      ∀ Z : Fin N → Phase, Z ∉ Bad →
        ∑ e : Fin 3, ∑ i ∈ Finset.univ.filter (fun i => c i = true),
          (∑ k ∈ S.filter (fun k => c k = false), Y (Z i) (Z k) e) ^ 2
          ≤ 3 * (2 * N * xs_bound Kg N (2 * Q) M v B + (2 * Q) * (5 * (Real.sqrt (N * v * Q) + B * Q)) ^ 2) := by
  have hdisj := xs_disj c S
  have hR : 0 < 5 * (Real.sqrt (N * v * Q) + B * Q) := by
    have : 0 < Q := by linarith
    have hv' : 0 ≤ (N : ℝ) * v * Q := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      positivity
    positivity
  have hYi : ∀ x, Integrable (Y x) μ := fun x => ia_int_Y μ hYj hB x
  have hdisj' : ∀ k ∈ S.filter (fun k => c k = false), k ∉ Finset.univ.filter (fun i => c i = true) :=
    fun k hk hkI => xs_disj c S k hkI hk
  obtain ⟨G, hGm, hGmass, hGgood⟩ := ia_row_J μ Y hYj hYi hc hB0 hv0.le hB hv1 hN
    (by linarith : (0 : ℝ) < Q) hlog (S.filter (fun k => c k = false))
    (Finset.univ.filter (fun i => c i = true)) hdisj'
  have hsc := fun e : Fin 3 => ia_scalarise μ hYj hB hc hM1 hM2 hv1 hv2 e
  choose Bd hBdm hBdmass hBdgood using fun e : Fin 3 =>
    ia_ce μ (hsc e).1 (hsc e).2.1 hB0.le (hsc e).2.2.1 (hsc e).2.2.2.1 (hsc e).2.2.2.2.1
      (hsc e).2.2.2.2.2.1 (hsc e).2.2.2.2.2.2 hM0 hv0 Kg hKg hKP hN (Λ := 2 * Q)
      (R := 5 * (Real.sqrt (N * v * Q) + B * Q)) (by linarith) hR
      (Finset.univ.filter (fun i => c i = true)) (S.filter (fun k => c k = false)) hdisj'
  refine ⟨Gᶜ ∪ ⋃ e, Bd e, hGm.compl.union (MeasurableSet.iUnion hBdm), ?_, ?_⟩
  · have hU3 : Measure.pi (fun _ : Fin N => μ) (⋃ e, Bd e) ≤
        ∑ e : Fin 3, Measure.pi (fun _ : Fin N => μ) (Bd e) :=
      measure_iUnion_fintype_le _ _
    calc _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-(2 * Q))) + ∑ e : Fin 3, Measure.pi (fun _ : Fin N => μ) (Bd e) :=
          add_le_add hGmass hU3
      _ ≤ ENNReal.ofReal (Real.exp (-(2 * Q))) +
          ∑ _e : Fin 3, (ENNReal.ofReal (Real.exp (-(2 * Q))) + ENNReal.ofReal (Real.exp (-(2 * Q)))) :=
          add_le_add le_rfl (Finset.sum_le_sum fun e _ => hBdmass e)
      _ = 7 * ENNReal.ofReal (Real.exp (-(2 * Q))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  · intro Z hZ
    have hZG : Z ∈ G := by
      by_contra h
      exact hZ (Or.inl h)
    have hZB : ∀ e, Z ∉ Bd e := fun e h => hZ (Or.inr (Set.mem_iUnion.mpr ⟨e, h⟩))
    have hrowU : ∀ e : Fin 3, ∀ i ∈ Finset.univ.filter (fun i => c i = true),
        |∑ k ∈ S.filter (fun k => c k = false), Y (Z i) (Z k) e| ≤
          5 * (Real.sqrt (N * v * Q) + B * Q) := by
      intro e i hi
      calc |∑ k ∈ S.filter (fun k => c k = false), Y (Z i) (Z k) e|
          = |(∑ k ∈ S.filter (fun k => c k = false), Y (Z i) (Z k)) e| := by rw [xs_sum_coord]
        _ ≤ ‖∑ k ∈ S.filter (fun k => c k = false), Y (Z i) (Z k)‖ := xt_coord_le _ e
        _ ≤ _ := hGgood Z hZG i hi
    have hg : ∀ e : Fin 3, ∑ i ∈ Finset.univ.filter (fun i => c i = true),
        (∑ k ∈ S.filter (fun k => c k = false), Y (Z i) (Z k) e) ^ 2 ≤
          2 * N * xs_bound Kg N (2 * Q) M v B + (2 * Q) * (5 * (Real.sqrt (N * v * Q) + B * Q)) ^ 2 :=
      fun e => hBdgood e Z (hZB e) (hrowU e)
    rw [Fin.sum_univ_three]
    linarith [hg 0, hg 1, hg 2]

/-- The squared norm of a vector row, in coordinates. -/
lemma ia_norm_sq {N : ℕ} (Y : Phase → Phase → Pos) (Z : Fin N → Phase) (T : Fin N → Finset (Fin N)) :
    ∑ i, ‖∑ k ∈ T i, Y (Z i) (Z k)‖ ^ 2 =
      ∑ e : Fin 3, ∑ i, (∑ k ∈ T i, Y (Z i) (Z k) e) ^ 2 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [xs_sum_coord, Real.norm_eq_abs, sq_abs]

/-- The sum of squares of the centred rows, for all `N ≥ 2` and the full set of receivers. -/
lemma ia_total (μ : Measure Phase) [IsProbabilityMeasure μ] {Y : Phase → Phase → Pos}
    (hYj : Measurable (fun p : Phase × Phase => Y p.1 p.2)) {B M v : ℝ} (hB : ∀ z z', ‖Y z z'‖ ≤ B)
    (hB0 : 0 < B) (hc : ∀ z, ∫ z', Y z z' ∂μ = 0)
    (hM1 : ∀ z, ∫ z', ‖Y z z'‖ ∂μ ≤ M) (hM2 : ∀ z', ∫ z, ‖Y z z'‖ ∂μ ≤ M)
    (hv1 : ∀ z, ∫ z', ‖Y z z'‖ ^ 2 ∂μ ≤ v) (hv2 : ∀ z', ∫ z, ‖Y z z'‖ ^ 2 ∂μ ≤ v)
    (hM0 : 0 < M) (hv0 : 0 < v) (Kg : ℝ) (hKg : 0 ≤ Kg) (hKP : XsMeanProp Kg)
    {N : ℕ} (hN : 2 ≤ N) {Q : ℝ} (hQ : 1 ≤ Q) (hlog : Real.log (6 * (N : ℝ)) ≤ Q)
    (S : Finset (Fin N)) :
    ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (7 * Real.exp (-Q)) ∧
      ∀ Z ∈ G, ∑ i, ‖∑ k ∈ S.erase i, Y (Z i) (Z k)‖ ^ 2 ≤
        16 * (3 * (2 * N * xs_bound Kg N (2 * Q) M v B +
            (2 * Q) * (5 * (Real.sqrt (N * v * Q) + B * Q)) ^ 2) +
          Real.exp (-Q) * (3 * ((N : ℝ) * ((N : ℝ) * B) ^ 2))) := by
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hBnn : 0 ≤ B := hB0.le
  have hm0' : 0 ≤ xs_bound Kg N (2 * Q) M v B :=
    xs_bound_nonneg hKg (Nat.cast_nonneg N) (by linarith) hM0.le hv0.le hBnn
  have hL0 : 0 ≤ 2 * (N : ℝ) * xs_bound Kg N (2 * Q) M v B + (2 * Q) * (5 * (Real.sqrt (N * v * Q) + B * Q)) ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hNpos.le) hm0') (mul_nonneg (by linarith) (sq_nonneg _))
  have hSup0 : 0 ≤ 3 * ((N : ℝ) * ((N : ℝ) * B) ^ 2) := by positivity
  choose Bad hBm hBmass hBgood using fun c : Fin N → Bool =>
    ia_bad μ hYj hB hB0 hc hM1 hM2 hv1 hv2 hM0 hv0 Kg hKg hKP hN hQ hlog S c
  have hm0 : 0 ≤ 7 * Real.exp (-(2 * Q)) := by positivity
  have hθ : 0 < Real.exp (-Q) := Real.exp_pos _
  have hmass : ∀ c, Measure.pi (fun _ : Fin N => μ) (Bad c) ≤
      ENNReal.ofReal (7 * Real.exp (-(2 * Q))) := fun c =>
    (hBmass c).trans (le_of_eq (xs_seven_ofReal _ (Real.exp_nonneg _)))
  obtain ⟨G, hGm, hGmass, hGcount⟩ := xs_markov (Measure.pi fun _ : Fin N => μ)
    Bad hBm hm0 hθ hmass
  refine ⟨G, hGm, ?_, ?_⟩
  · have hratio : 7 * Real.exp (-(2 * Q)) / Real.exp (-Q) = 7 * Real.exp (-Q) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    rw [hratio] at hGmass
    exact hGmass
  · intro Z hZ
    have hcardN : (Fintype.card (Fin N → Bool) : ℝ) = 2 ^ N := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_num
    have hcount := hGcount Z hZ
    rw [hcardN] at hcount
    have hsum1 := xs_count_sum (N := N)
      (fun c => ∑ e : Fin 3, ∑ i ∈ Finset.univ.filter (fun i => c i = true),
        (∑ k ∈ S.filter (fun k => c k = false), Y (Z i) (Z k) e) ^ 2)
      (fun c => Z ∈ Bad c)
      (L := 2 * (N : ℝ) * xs_bound Kg N (2 * Q) M v B + (2 * Q) * (5 * (Real.sqrt (N * v * Q) + B * Q)) ^ 2)
      (Sup := 3 * ((N : ℝ) * ((N : ℝ) * B) ^ 2))
      (δ := Real.exp (-Q)) hL0 hSup0
      (fun c hc => by
        have := hBgood c Z hc
        linarith)
      (fun c => by
        have hT := xs_T_bound (N := N)
          (fun e i k => Y (Z i) (Z k) e)
          (Finset.univ.filter (fun i => c i = true)) (S.filter (fun k => c k = false)) hBnn
          (fun e i k => (xt_coord_le _ e).trans (hB (Z i) (Z k)))
        exact hT)
      hcount
    have hid := xs_colour_identity hN S (fun e i k => Y (Z i) (Z k) e)
    have hnorm := ia_norm_sq Y Z (fun i => S.erase i)
    calc ∑ i, ‖∑ k ∈ S.erase i, Y (Z i) (Z k)‖ ^ 2
        = ∑ e : Fin 3, ∑ i, (∑ k ∈ S.erase i, Y (Z i) (Z k) e) ^ 2 := hnorm
      _ ≤ 16 * ((2 : ℝ) ^ N)⁻¹ * ∑ c : Fin N → Bool, ∑ e : Fin 3,
          ∑ i ∈ Finset.univ.filter (fun i => c i = true),
            (∑ k ∈ S.filter (fun k => c k = false), Y (Z i) (Z k) e) ^ 2 := hid
      _ ≤ 16 * ((2 : ℝ) ^ N)⁻¹ * ((2 : ℝ) ^ N *
          (3 * (2 * (N : ℝ) * xs_bound Kg N (2 * Q) M v B +
              (2 * Q) * (5 * (Real.sqrt (N * v * Q) + B * Q)) ^ 2) +
            Real.exp (-Q) * (3 * ((N : ℝ) * ((N : ℝ) * B) ^ 2)))) :=
        mul_le_mul_of_nonneg_left hsum1 (by positivity)
      _ = 16 * (3 * (2 * (N : ℝ) * xs_bound Kg N (2 * Q) M v B +
              (2 * Q) * (5 * (Real.sqrt (N * v * Q) + B * Q)) ^ 2) +
            Real.exp (-Q) * (3 * ((N : ℝ) * ((N : ℝ) * B) ^ 2))) := by
        field_simp

/-- Row event for all rows of the full source set `S` (the rows `∑_{k ∈ S.erase i}`), level `3Q`. -/
lemma ia_row_all (μ : Measure Phase) [IsProbabilityMeasure μ] {Y : Phase → Phase → Pos}
    (hYj : Measurable (fun p : Phase × Phase => Y p.1 p.2))
    {B v : ℝ} (hB : ∀ z z', ‖Y z z'‖ ≤ B) (hB0 : 0 < B) (hc : ∀ z, ∫ z', Y z z' ∂μ = 0)
    (hv0 : 0 < v) (hv1 : ∀ z, ∫ z', ‖Y z z'‖ ^ 2 ∂μ ≤ v)
    {N : ℕ} (hN : 2 ≤ N) {Q : ℝ} (hQ : 0 < Q) (hlog : Real.log (6 * (N : ℝ)) ≤ Q)
    (S : Finset (Fin N)) :
    ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (Real.exp (-(2 * Q))) ∧
      ∀ Z ∈ G, ∀ i, ‖∑ k ∈ S.erase i, Y (Z i) (Z k)‖ ≤ 5 * (Real.sqrt (N * v * Q) + B * Q) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hYi : ∀ x, Integrable (Y x) μ := fun x => ia_int_Y μ hYj hB x
  have hYm : ∀ x, Measurable (Y x) := fun x => hYj.comp (measurable_const.prodMk measurable_id)
  obtain ⟨G, hGm, hGmass, hGgood⟩ := ia_row_generic μ Y hYj hYm hYi (fun x => hc x) hB0 hv0.le
    (fun x z => hB x z) hv1 (t := 3 * Q) (by linarith) S
  refine ⟨G, hGm, ?_, ?_⟩
  · refine hGmass.trans ?_
    rw [ia_mass n (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hlog' : Real.log (6 * ((n : ℝ) + 1)) ≤ Q := by push_cast at hlog; exact hlog
    have hexp : 6 * ((n : ℝ) + 1) ≤ Real.exp Q :=
      (Real.log_le_iff_le_exp (by positivity)).1 hlog'
    have he : Real.exp (-(2 * Q)) = Real.exp Q * Real.exp (-(3 * Q)) := by
      rw [← Real.exp_add]; ring_nf
    rw [he]
    have hpos3 : 0 ≤ Real.exp (-(3 * Q)) := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right hexp hpos3]
  · intro Z hZ i
    have hg := hGgood Z hZ i
    have hfilt : S.filter (fun j => j ≠ i) = S.erase i := Finset.filter_ne' S i
    rw [hfilt] at hg
    exact hg.le.trans (ia_thr_le (N := n + 1) (by push_cast; linarith) hv0.le hB0.le hQ.le)

/-- **Abstract bound** (JOB 1). For a centred bounded pair kernel `Y` under a probability measure `μ`, with
`L¹` and `L²` bounds in both variables, and `log(6N) ≤ Q`, `Q ≥ 1`: outside a set of mass at most `8 exp(-Q)`,
every centred row `∑_{k ∈ S.erase i} Y(Z i, Z k)` has norm at most `R := 5 (√(N v Q) + B Q)`, and the sum of the
squared row norms is at most `96 (N · xs_bound Kg N (2Q) M v B + Q·R²)`-type, precisely
`16 (3 (2N · xs_bound Kg N (2Q) M v B + 2Q R²) + e^{-Q} · 3 N (N B)²)`.  `Kg` is a numerical constant. -/
theorem ia_main (μ : Measure Phase) [IsProbabilityMeasure μ] {Y : Phase → Phase → Pos}
    (hYj : Measurable (fun p : Phase × Phase => Y p.1 p.2)) {B M v : ℝ} (hB : ∀ z z', ‖Y z z'‖ ≤ B)
    (hB0 : 0 < B) (hc : ∀ z, ∫ z', Y z z' ∂μ = 0)
    (hM1 : ∀ z, ∫ z', ‖Y z z'‖ ∂μ ≤ M) (hM2 : ∀ z', ∫ z, ‖Y z z'‖ ∂μ ≤ M)
    (hv1 : ∀ z, ∫ z', ‖Y z z'‖ ^ 2 ∂μ ≤ v) (hv2 : ∀ z', ∫ z, ‖Y z z'‖ ^ 2 ∂μ ≤ v)
    (hM0 : 0 < M) (hv0 : 0 < v)
    {N : ℕ} (hN : 2 ≤ N) {Q : ℝ} (hQ : 1 ≤ Q) (hlog : Real.log (6 * (N : ℝ)) ≤ Q)
    (Kg : ℝ) (hKg : 0 ≤ Kg) (hKP : XsMeanProp Kg) (S : Finset (Fin N)) :
    ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (8 * Real.exp (-Q)) ∧
      ∀ Z ∈ G, (∀ i, ‖∑ k ∈ S.erase i, Y (Z i) (Z k)‖ ≤ 5 * (Real.sqrt (N * v * Q) + B * Q)) ∧
        ∑ i, ‖∑ k ∈ S.erase i, Y (Z i) (Z k)‖ ^ 2 ≤
          16 * (3 * (2 * N * xs_bound Kg N (2 * Q) M v B +
              (2 * Q) * (5 * (Real.sqrt (N * v * Q) + B * Q)) ^ 2) +
            Real.exp (-Q) * (3 * ((N : ℝ) * ((N : ℝ) * B) ^ 2))) := by
  obtain ⟨Gr, hGrm, hGrmass, hGrgood⟩ := ia_row_all μ hYj hB hB0 hc hv0 hv1 hN
    (by linarith : (0 : ℝ) < Q) hlog S
  obtain ⟨Gs, hGsm, hGsmass, hGsgood⟩ := ia_total μ hYj hB hB0 hc hM1 hM2 hv1 hv2 hM0 hv0 Kg hKg hKP
    hN hQ hlog S
  refine ⟨Gr ∩ Gs, hGrm.inter hGsm, ?_, ?_⟩
  · rw [Set.compl_inter]
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add hGrmass hGsmass).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hle : Real.exp (-(2 * Q)) ≤ Real.exp (-Q) := Real.exp_le_exp.2 (by linarith)
    linarith
  · intro Z hZ
    exact ⟨fun i => hGrgood Z hZ.1 i, hGsgood Z hZ.2⟩

end ChaosF.Proofs

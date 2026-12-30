module

public import RieszChaos.ProofsB.S11.Fields.TinySupport
public import RieszChaos.ProofsB.S11Inputs
public import RieszChaos.ProofsB.S11Scale

/-!
# m2: the `tiny_regular` and `tiny_delta` fields of `S11Input`

Unconditional proofs of two remaining S11 fields, using only the
hypotheses of the frozen `eq:transcost` statement.  No S9, S10 row input,
B4 or S5 uniformity hypothesis is used.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Elementary integral comparisons -/

lemma m2_integral_le_of_pointwise_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hfg : ∀ x, f x ≤ g x) (hg0 : ∀ x, 0 ≤ g x)
    (hg : Integrable g μ) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ := by
  by_cases hf : Integrable f μ
  · exact integral_mono hf hg hfg
  · rw [integral_undef hf]
    exact integral_nonneg (fun x => hg0 x)

lemma m2_intervalIntegral_le_of_pointwise_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ u ∈ Set.Icc a b, f u ≤ g u) (hg0 : ∀ u ∈ Set.Icc a b, 0 ≤ g u)
    (hg : IntervalIntegrable g volume a b) :
    ∫ u in a..b, f u ≤ ∫ u in a..b, g u := by
  by_cases hf : IntervalIntegrable f volume a b
  · exact intervalIntegral.integral_mono_on hab hf hg hfg
  · rw [intervalIntegral.integral_undef hf]
    exact intervalIntegral.integral_nonneg hab hg0

lemma m2_goodInd_mem_Icc {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} (Z : Config N) :
    0 ≤ goodInd α T f χ flow s N Z ∧ goodInd α T f χ flow s N Z ≤ 1 := by
  unfold goodInd
  split_ifs <;> norm_num

lemma m2_goodInd_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    (hmeas : MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z}) :
    Measurable (goodInd α T f χ flow s N) := by
  classical
  unfold goodInd
  exact Measurable.ite hmeas measurable_const measurable_const

lemma m2_goodInd_mul_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    (hmeas : MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z})
    {F : Config N → ℝ} (hF : Integrable F (productLaw f s N)) :
    Integrable (fun Z => goodInd α T f χ flow s N Z * F Z) (productLaw f s N) := by
  have hgm : AEStronglyMeasurable (goodInd α T f χ flow s N) (productLaw f s N) :=
    (m2_goodInd_measurable hmeas).aestronglyMeasurable
  have hb : ∀ᵐ Z ∂(productLaw f s N), ‖goodInd α T f χ flow s N Z‖ ≤ 1 := by
    filter_upwards with Z
    rw [Real.norm_eq_abs, abs_of_nonneg (m2_goodInd_mem_Icc Z).1]
    exact (m2_goodInd_mem_Icc Z).2
  have := hF.bdd_mul hgm hb
  refine this.congr (Filter.Eventually.of_forall (fun Z => ?_))
  ring

/-! ## Pointwise bounds for `derivFactor` -/

lemma m2_derivFactor_le {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu0 : 0 ≤ u) (Y : Pos) :
    derivFactor row N u Y ≤
      u * (signA row N) ^ (-3 + (row.d : ℝ)) +
        (signA row N) ^ (-2 + (row.d : ℝ)) := by
  have hApos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hdlt : (row.d : ℝ) < 1 := predictionRow_d_lt_one row hrow
  have hexp3 : -3 + (row.d : ℝ) ≤ 0 := by linarith
  have hexp2 : -2 + (row.d : ℝ) ≤ 0 := by linarith
  have hbase : signA row N ≤ signA row N + ‖Y‖ := by linarith [norm_nonneg Y]
  have h3 : (signA row N + ‖Y‖) ^ (-3 + (row.d : ℝ)) ≤
      (signA row N) ^ (-3 + (row.d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hApos hbase hexp3
  have h2 : (signA row N + ‖Y‖) ^ (-2 + (row.d : ℝ)) ≤
      (signA row N) ^ (-2 + (row.d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hApos hbase hexp2
  have hpow3_nonneg : 0 ≤ (signA row N) ^ (-3 + (row.d : ℝ)) :=
    Real.rpow_nonneg hApos.le _
  have hpow2_nonneg : 0 ≤ (signA row N) ^ (-2 + (row.d : ℝ)) :=
    Real.rpow_nonneg hApos.le _
  unfold derivFactor truncKernel
  have ht3 : (signA row N + ‖Y‖) ^ (-3 + (row.d : ℝ)) *
      (if ‖Y‖ ≤ 2 * signRstar row N then (1 : ℝ) else 0) ≤
      (signA row N) ^ (-3 + (row.d : ℝ)) := by
    split_ifs
    · simpa using h3
    · simpa using hpow3_nonneg
  have ht2 : (signA row N + ‖Y‖) ^ (-2 + (row.d : ℝ)) *
      (if ‖Y‖ ≤ 2 * signRstar row N then (1 : ℝ) else 0) ≤
      (signA row N) ^ (-2 + (row.d : ℝ)) := by
    split_ifs
    · simpa using h2
    · simpa using hpow2_nonneg
  have hstep1 : u * ((signA row N + ‖Y‖) ^ (-3 + (row.d : ℝ)) *
      (if ‖Y‖ ≤ 2 * signRstar row N then (1 : ℝ) else 0)) ≤
      u * (signA row N) ^ (-3 + (row.d : ℝ)) :=
    mul_le_mul_of_nonneg_left ht3 hu0
  have hstep2 : (signA row N + ‖Y‖) ^ (-2 + (row.d : ℝ)) *
      (if ‖Y‖ ≤ 2 * signRstar row N then (1 : ℝ) else 0) ≤
      (signA row N) ^ (-2 + (row.d : ℝ)) := ht2
  nlinarith

lemma m2_signA_rpow_le {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) :
    (signA row N) ^ (-3 + (row.d : ℝ)) ≤ (N : ℝ) ^ 3 ∧
    (signA row N) ^ (-2 + (row.d : ℝ)) ≤ (N : ℝ) ^ 2 := by
  have hN0 : 0 ≤ (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha0 : 0 ≤ (row.a : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have ha1 : (row.a : ℝ) ≤ 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hdlt : (row.d : ℝ) < 1 := predictionRow_d_lt_one row hrow
  have hEq3 : (signA row N) ^ (-3 + (row.d : ℝ)) =
      (N : ℝ) ^ ((row.a : ℝ) * (3 - (row.d : ℝ))) := by
    unfold signA lengthScale
    rw [← Real.rpow_mul hN0]
    congr 1
    ring
  have hEq2 : (signA row N) ^ (-2 + (row.d : ℝ)) =
      (N : ℝ) ^ ((row.a : ℝ) * (2 - (row.d : ℝ))) := by
    unfold signA lengthScale
    rw [← Real.rpow_mul hN0]
    congr 1
    ring
  have hexp3 : (row.a : ℝ) * (3 - (row.d : ℝ)) ≤ 3 := by
    have h3d : 3 - (row.d : ℝ) ≤ 3 := by linarith
    have h3d0 : 0 ≤ 3 - (row.d : ℝ) := by linarith
    nlinarith
  have hexp2 : (row.a : ℝ) * (2 - (row.d : ℝ)) ≤ 2 := by
    have h2d : 2 - (row.d : ℝ) ≤ 2 := by linarith
    have h2d0 : 0 ≤ 2 - (row.d : ℝ) := by linarith
    nlinarith
  have hpow1 : (N : ℝ) ^ ((row.a : ℝ) * (3 - (row.d : ℝ))) ≤
      (N : ℝ) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 hexp3
  have hpow2 : (N : ℝ) ^ ((row.a : ℝ) * (2 - (row.d : ℝ))) ≤
      (N : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 hexp2
  have hcast3 : (N : ℝ) ^ (3 : ℝ) = (N : ℝ) ^ 3 := Real.rpow_natCast _ 3
  have hcast2 : (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ 2 := Real.rpow_natCast _ 2
  exact ⟨by simpa [hEq3, hcast3] using hpow1, by simpa [hEq2, hcast2] using hpow2⟩

/-! ## The per-pair tiny integral bound -/

lemma m2_pair_tiny_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (N : ℕ) (hN : 1 ≤ N) (i j : Fin N) (CΔ : ℝ) (hCΔ0 : 0 ≤ CΔ)
    (hΔ : ∀ k : Fin N,
      Integrable (fun Z : Config N => ‖predictionDelta α f s N Z k‖)
          (productLaw f s N) ∧
        (∫ Z : Config N, ‖predictionDelta α f s N Z k‖
            ∂(productLaw f s N)) ≤ CΔ) :
    (∫ u in (0 : ℝ)..(signH row N),
      ∫ Z : Config N, goodTinyTerm α T f χ row flow n s N i j u Z
        ∂(productLaw f s N)) ≤
      signH row N *
        ((signH row N * (signA row N) ^ (-3 + (row.d : ℝ)) +
            (signA row N) ^ (-2 + (row.d : ℝ))) *
          (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ)) := by
  classical
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hHpos : 0 < signH row N := signH_pos'' row hN
  have hHnonneg : 0 ≤ signH row N := hHpos.le
  have hN100nonneg : 0 ≤ (N : ℝ) ^ (-100 : ℝ) := Real.rpow_nonneg hNpos.le _
  let c1 : ℝ := (signA row N) ^ (-3 + (row.d : ℝ))
  let c2 : ℝ := (signA row N) ^ (-2 + (row.d : ℝ))
  have hc1pos : 0 < c1 := by
    dsimp [c1]
    exact Real.rpow_pos_of_pos (lengthScale_pos (row.a : ℝ) hN) _
  have hc2pos : 0 < c2 := by
    dsimp [c2]
    exact Real.rpow_pos_of_pos (lengthScale_pos (row.a : ℝ) hN) _
  have hc10 : 0 ≤ c1 := hc1pos.le
  have hc20 : 0 ≤ c2 := hc2pos.le
  let M : ℝ → ℝ := fun u => u * c1 + c2
  have hinner : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      (∫ Z : Config N, goodTinyTerm α T f χ row flow n s N i j u Z
        ∂(productLaw f s N)) ≤ M u * (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ) := by
    intro u hu
    let Δi : Config N → ℝ := fun Z => ‖predictionDelta α f s N Z i‖
    let Δj : Config N → ℝ := fun Z => ‖predictionDelta α f s N Z j‖
    let tiny : Config N → ℝ := fun Z =>
      (N : ℝ) ^ (-100 : ℝ) * (Δi Z + Δj Z)
    have htiny_nonneg : ∀ Z, 0 ≤ tiny Z := by
      intro Z
      dsimp [tiny, Δi, Δj]
      exact mul_nonneg hN100nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hΔsum_int : Integrable (fun Z => Δi Z + Δj Z) (productLaw f s N) :=
      (hΔ i).1.add (hΔ j).1
    have htiny_int : Integrable tiny (productLaw f s N) :=
      hΔsum_int.const_mul ((N : ℝ) ^ (-100 : ℝ))
    have hgInt : Integrable (fun Z => M u * tiny Z) (productLaw f s N) :=
      htiny_int.const_mul (M u)
    have hM0 : 0 ≤ M u := by
      dsimp [M]
      exact add_nonneg (mul_nonneg hu.1 hc10) hc20
    have hgnn : ∀ Z, 0 ≤ M u * tiny Z := fun Z =>
      mul_nonneg hM0 (htiny_nonneg Z)
    have hderiv_le : ∀ Z : Config N,
        derivFactor row N u (predRelPos χ row flow n s N i j u Z) ≤ M u := by
      intro Z
      dsimp [M, c1, c2]
      exact m2_derivFactor_le hrow hN hu.1 _
    have hpoint : ∀ Z : Config N,
        goodTinyTerm α T f χ row flow n s N i j u Z ≤ M u * tiny Z := by
      intro Z
      have hD0 : 0 ≤ derivFactor row N u (predRelPos χ row flow n s N i j u Z) :=
        derivFactor_nonneg (row := row) hN hu.1 _
      have hDle := hderiv_le Z
      have hgI := m2_goodInd_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
        (flow := flow) (s := s) (N := N) Z
      unfold goodTinyTerm
      dsimp [tiny, Δi, Δj]
      have htinyZ0 : 0 ≤ (N : ℝ) ^ (-100 : ℝ) *
          (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖) :=
        htiny_nonneg Z
      have hmul1 : derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          ((N : ℝ) ^ (-100 : ℝ) *
            (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖)) ≤
          M u * ((N : ℝ) ^ (-100 : ℝ) *
            (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖)) :=
        mul_le_mul_of_nonneg_right hDle htinyZ0
      have hnonneg : 0 ≤ derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          ((N : ℝ) ^ (-100 : ℝ) *
            (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖)) :=
        mul_nonneg hD0 htinyZ0
      calc goodInd α T f χ flow s N Z *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              ((N : ℝ) ^ (-100 : ℝ) *
                (‖predictionDelta α f s N Z i‖ +
                  ‖predictionDelta α f s N Z j‖)))
          ≤ 1 * (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
              ((N : ℝ) ^ (-100 : ℝ) *
                (‖predictionDelta α f s N Z i‖ +
                  ‖predictionDelta α f s N Z j‖))) :=
            mul_le_mul_of_nonneg_right hgI.2 hnonneg
        _ ≤ M u * ((N : ℝ) ^ (-100 : ℝ) *
              (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖)) := by
            simpa using hmul1
        _ = M u * tiny Z := rfl
    have hint_le := m2_integral_le_of_pointwise_le hpoint hgnn hgInt
    have htiny_eq : (∫ Z : Config N, tiny Z ∂(productLaw f s N)) =
        (N : ℝ) ^ (-100 : ℝ) *
          ((∫ Z : Config N, Δi Z ∂(productLaw f s N)) +
            (∫ Z : Config N, Δj Z ∂(productLaw f s N))) := by
      dsimp [tiny]
      rw [integral_const_mul, integral_add (hΔ i).1 (hΔ j).1]
    have hMj_eq : (∫ Z : Config N, M u * tiny Z ∂(productLaw f s N)) =
        M u * ∫ Z : Config N, tiny Z ∂(productLaw f s N) :=
      integral_const_mul _ _
    have hsum_le : (∫ Z : Config N, Δi Z ∂(productLaw f s N)) +
        (∫ Z : Config N, Δj Z ∂(productLaw f s N)) ≤ 2 * CΔ := by
      have hi := (hΔ i).2
      have hj := (hΔ j).2
      linarith
    have hstep : (∫ Z : Config N, goodTinyTerm α T f χ row flow n s N i j u Z
        ∂(productLaw f s N)) ≤
        M u * ((N : ℝ) ^ (-100 : ℝ) * (2 * CΔ)) := by
      calc (∫ Z : Config N, goodTinyTerm α T f χ row flow n s N i j u Z
            ∂(productLaw f s N))
          ≤ ∫ Z : Config N, M u * tiny Z ∂(productLaw f s N) := hint_le
        _ = M u * ∫ Z : Config N, tiny Z ∂(productLaw f s N) := hMj_eq
        _ = M u * ((N : ℝ) ^ (-100 : ℝ) *
              ((∫ Z : Config N, Δi Z ∂(productLaw f s N)) +
                (∫ Z : Config N, Δj Z ∂(productLaw f s N)))) := by rw [htiny_eq]
        _ ≤ M u * ((N : ℝ) ^ (-100 : ℝ) * (2 * CΔ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsum_le hN100nonneg) hM0
    calc (∫ Z : Config N, goodTinyTerm α T f χ row flow n s N i j u Z
          ∂(productLaw f s N))
        ≤ M u * ((N : ℝ) ^ (-100 : ℝ) * (2 * CΔ)) := hstep
      _ = M u * (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ) := by ring
  let Mmax : ℝ := signH row N * c1 + c2
  have hMmax0 : 0 ≤ Mmax := by
    dsimp [Mmax]
    exact add_nonneg (mul_nonneg hHnonneg hc10) hc20
  have hconst0 : 0 ≤ Mmax * (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ) := by
    have : 0 ≤ 2 * CΔ := by linarith
    positivity
  have hle : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      (∫ Z : Config N, goodTinyTerm α T f χ row flow n s N i j u Z
        ∂(productLaw f s N)) ≤ Mmax * (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ) := by
    intro u hu
    have hMu_le : M u ≤ Mmax := by
      dsimp [M, Mmax]
      have : u * c1 ≤ signH row N * c1 :=
        mul_le_mul_of_nonneg_right hu.2 hc10
      linarith
    calc (∫ Z : Config N, goodTinyTerm α T f χ row flow n s N i j u Z
          ∂(productLaw f s N))
        ≤ M u * (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ) := hinner u hu
      _ ≤ Mmax * (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ) := by
          gcongr
  have hgU0 : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      0 ≤ Mmax * (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ) := fun _ _ => hconst0
  have hinterval := m2_intervalIntegral_le_of_pointwise_le hHnonneg hle hgU0
    (intervalIntegrable_const (c := Mmax * (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ)))
  have hval : (∫ _u in (0 : ℝ)..(signH row N),
      Mmax * (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ)) =
      signH row N * (Mmax * (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ)) := by
    rw [intervalIntegral.integral_const]
    simp
  calc (∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N, goodTinyTerm α T f χ row flow n s N i j u Z
          ∂(productLaw f s N))
      ≤ ∫ _u in (0 : ℝ)..(signH row N),
          Mmax * (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ) := hinterval
    _ = signH row N * (Mmax * (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ)) := hval
    _ = signH row N *
        ((signH row N * c1 + c2) * (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ)) := rfl
    _ = signH row N *
        ((signH row N * (signA row N) ^ (-3 + (row.d : ℝ)) +
            (signA row N) ^ (-2 + (row.d : ℝ))) *
          (N : ℝ) ^ (-100 : ℝ) * (2 * CΔ)) := by rfl


end RieszChaos.ProofsB.S11

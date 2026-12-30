module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.ProofsB.S11.OneRow.OneRowGood
public import RieszChaos.ProofsB.S11.OneRow.OneRowTranscostSplit

/-!
# General-`D` transport parts and `K_N`-polynomial absorption

Definitions for the final assembly of `cut_transport_at D` in the general
symbol/density form of ORDERS 20:50 and 21:06:

* `cutGoodPart`, `cutBadPart`: the split of
  `cut_transcost D.flow (D.F N) (D.a N) D.χ D.row n N s` along the one-row
  good event `PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N`;
* `cutTinyPart`: the `N^{-100}|Δ|` tail of the governed `eq:trpred` estimate
  for the generating profile `D.g`;
* `cut_transcost_split_of_fields`: the exact split identity from the
  m3 pointwise `Z`-integrability and good/bad interval-integrability fields;
* `SubpolyBound` and `absorb_poly_K`: subpolynomial `K_N ≤ C_η N^η` and the
  absorption of a `K_N`-polynomial loss with exponent `η/2` into `N^η`.

The numbered-job input structure and the `cut_transport_at` assembly are in
`CutTransportInput.lean`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.CutAssembly

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

/-! ## The general-`D` good, bad and tail parts -/

/-- Contribution of the one-row good event `PredictionGoodRow 1` to
`cut_transcost D.flow (D.F N) (D.a N) D.χ D.row n N s`. -/
noncomputable def cutGoodPart (D : CutTrial) (n : ℕ) (s : ℝ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH D.row N),
        ∫ Z : Config N,
          goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
            ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
              |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
          ∂(productLaw (D.F N) s N)

/-- Contribution of the complement of the one-row good event to
`cut_transcost D.flow (D.F N) (D.a N) D.χ D.row n N s`. -/
noncomputable def cutBadPart (D : CutTrial) (n : ℕ) (s : ℝ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH D.row N),
        ∫ Z : Config N,
          (1 - goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z) *
            ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
              |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
          ∂(productLaw (D.F N) s N)

/-- The `N^{-100}|Δ|` tail of the governed `eq:trpred` estimate for the
general trial `D`: the good-event average of the derivative factor times the
initial acceleration discrepancy of the generating profile `g`. -/
noncomputable def cutTinyPart (D : CutTrial) (n : ℕ) (s : ℝ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH D.row N),
        ∫ Z : Config N,
          goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
            (derivFactor D.row N u (predRelPos D.χ D.row D.flow n s N i j u Z) *
              ((N : ℝ) ^ (-100 : ℝ) *
                (‖predictionDelta D.α D.g s N Z i‖ +
                  ‖predictionDelta D.α D.g s N Z j‖)))
          ∂(productLaw (D.F N) s N)

/-! ## Measurable-multiplier integrability for an arbitrary law -/

lemma m8_goodIndRow_mul_integrable
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    (hmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z})
    {μ : Measure (Config N)} {G : Config N → ℝ} (hG : Integrable G μ) :
    Integrable (fun Z => goodIndRow α T f χ row flow s N Z * G Z) μ := by
  have hgm : AEStronglyMeasurable (goodIndRow α T f χ row flow s N) μ :=
    (goodIndRow_measurable hmeas).aestronglyMeasurable
  have hb : ∀ᵐ Z ∂μ, ‖goodIndRow α T f χ row flow s N Z‖ ≤ 1 := by
    filter_upwards with Z
    rw [Real.norm_eq_abs, abs_of_nonneg (goodIndRow_mem_Icc (α := α) (T := T)
      (f := f) (χ := χ) (row := row) (flow := flow) (s := s) (N := N) Z).1]
    exact (goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (s := s) (N := N) Z).2
  exact (hG.bdd_mul hgm hb).congr (Filter.Eventually.of_forall (fun Z => by ring))

lemma m8_one_sub_goodIndRow_mul_integrable
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    (hmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z})
    {μ : Measure (Config N)} {G : Config N → ℝ} (hG : Integrable G μ) :
    Integrable (fun Z => (1 - goodIndRow α T f χ row flow s N Z) * G Z) μ := by
  have hgm : AEStronglyMeasurable
      (fun Z : Config N => 1 - goodIndRow α T f χ row flow s N Z) μ :=
    (measurable_const.sub (goodIndRow_measurable hmeas)).aestronglyMeasurable
  have hb : ∀ᵐ Z ∂μ, ‖1 - goodIndRow α T f χ row flow s N Z‖ ≤ 1 := by
    filter_upwards with Z
    have h := goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (s := s) (N := N) Z
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [h.1])]
    linarith [h.2]
  exact (hG.bdd_mul hgm hb).congr (Filter.Eventually.of_forall (fun Z => by ring))

/-! ## Splitting `cut_transcost` along the one-row good event -/

lemma cut_transcost_split_of_fields (D : CutTrial)
    (hgood : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      MeasurableSet {Z : Config N |
        PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z})
    (hInt : ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      ∀ (i j : Fin N), i ≠ j → ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N),
        Integrable (fun Z : Config N =>
          (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
            |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
          (productLaw (D.F N) s N))
    (hIInt : ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      ∀ (i j : Fin N), i ≠ j →
        IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
            goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
              ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
                |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
            ∂(productLaw (D.F N) s N)) volume 0 (signH D.row N) ∧
        IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
            (1 - goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z) *
              ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
                |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
            ∂(productLaw (D.F N) s N)) volume 0 (signH D.row N)) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      cut_transcost D.flow (D.F N) (D.a N) D.χ D.row n N s =
        cutGoodPart D n s N + cutBadPart D n s N := by
  filter_upwards [hInt, hIInt] with n hIntN hIIntN
  filter_upwards [hIntN, hIIntN, hgood, eventually_ge_atTop (1 : ℕ)]
    with N hIntN hIIntN hgoodN hN1
  intro s hs
  have hh0 : 0 ≤ signH D.row N := (signH_pos'' D.row hN1).le
  have hgoodmeas : MeasurableSet {Z : Config N |
      PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z} := hgoodN s hs
  have hterm : ∀ (i j : Fin N), i ≠ j →
      (∫ u in (0 : ℝ)..(signH D.row N),
        ∫ Z : Config N,
          (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
            |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|
          ∂(productLaw (D.F N) s N)) =
      (∫ u in (0 : ℝ)..(signH D.row N),
        ∫ Z : Config N,
          goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
            ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
              |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
          ∂(productLaw (D.F N) s N)) +
      (∫ u in (0 : ℝ)..(signH D.row N),
        ∫ Z : Config N,
          (1 - goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z) *
            ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
              |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
          ∂(productLaw (D.F N) s N)) := by
    intro i j hij
    have hu_eq : ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N),
        (∫ Z : Config N,
          (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
            |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|
          ∂(productLaw (D.F N) s N)) =
        (∫ Z : Config N,
          goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
            ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
              |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
          ∂(productLaw (D.F N) s N)) +
        (∫ Z : Config N,
          (1 - goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z) *
            ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
              |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
          ∂(productLaw (D.F N) s N)) := by
      intro u hu
      let F : Config N → ℝ := fun Z =>
        (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
          |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|
      have hIntTotal : Integrable F (productLaw (D.F N) s N) := hIntN s hs i j hij u hu
      have hIntGood : Integrable (fun Z : Config N =>
          goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z * F Z)
          (productLaw (D.F N) s N) :=
        m8_goodIndRow_mul_integrable (f := D.g) (flow := D.flow) hgoodmeas hIntTotal
      have hIntBad : Integrable (fun Z : Config N =>
          (1 - goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z) * F Z)
          (productLaw (D.F N) s N) :=
        m8_one_sub_goodIndRow_mul_integrable (f := D.g) (flow := D.flow) hgoodmeas hIntTotal
      have heq : F = fun Z : Config N =>
          goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z * F Z +
            (1 - goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z) * F Z := by
        funext Z; ring
      calc (∫ Z : Config N, F Z ∂(productLaw (D.F N) s N))
          = ∫ Z : Config N, goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z * F Z +
              (1 - goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z) * F Z
              ∂(productLaw (D.F N) s N) := by conv_lhs => rw [heq]
        _ = _ := integral_add hIntGood hIntBad
    have hint := hIIntN s hs i j hij
    rw [S11.oneRow_intervalIntegral_congr_Icc hh0 hu_eq,
      intervalIntegral.integral_add hint.1 hint.2]
  have hsum_eq : (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ∫ u in (0 : ℝ)..(signH D.row N),
          ∫ Z : Config N,
            (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
              |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|
            ∂(productLaw (D.F N) s N)) =
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ∫ u in (0 : ℝ)..(signH D.row N),
          ∫ Z : Config N,
            goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
              ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
                |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
            ∂(productLaw (D.F N) s N)) +
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
        ∫ u in (0 : ℝ)..(signH D.row N),
          ∫ Z : Config N,
            (1 - goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z) *
              ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
                |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
            ∂(productLaw (D.F N) s N)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hijlt : i < j := (Finset.mem_filter.mp hj).2
    exact hterm i j (ne_of_lt hijlt)
  unfold cut_transcost cutGoodPart cutBadPart
  rw [hsum_eq]
  ring


/-! ## Subpolynomial `K_N` and polynomial-loss absorption -/

/-- The parameter `K_N` of the general symbol/density hypotheses: a
nonnegative sequence absorbing every subpower loss,
`K_N ≤ C_η N^η` for every `η > 0`. -/
structure SubpolyBound (K : ℕ → ℝ) : Prop where
  nonneg : ∀ N : ℕ, 0 ≤ K N
  growth : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ N : ℕ in atTop, K N ≤ C * (N : ℝ) ^ η

/-- A `K_N`-polynomial loss with exponent `η / 2` absorbs into the arbitrary
`N^η` loss.  The extra summand `T N s` is untouched (it is the tiny tail in
the good-part bound). -/
lemma absorb_poly_K
    {K : ℕ → ℝ} (hK : SubpolyBound K)
    {η : ℝ} (hη : 0 < η) {c : ℝ} (hc : 0 ≤ c) (k : ℕ)
    {S : Set ℝ} {A : ℕ → ℝ → ℝ} {B : ℕ → ℝ} {T : ℕ → ℝ → ℝ}
    (hB : ∀ᶠ N : ℕ in atTop, 0 ≤ B N)
    (h : ∀ᶠ N : ℕ in atTop, ∀ s ∈ S,
      A N s ≤ c * (K N + 1) ^ k * (N : ℝ) ^ (η / 2) * B N + T N s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ S,
      A N s ≤ C * (N : ℝ) ^ η * B N + T N s := by
  have hη' : 0 < η / (2 * ((k : ℝ) + 1)) := by positivity
  obtain ⟨CK, hCK0, hKev⟩ := hK.growth _ hη'
  refine ⟨c * (CK + 1) ^ k, mul_nonneg hc (pow_nonneg (by linarith) k), ?_⟩
  filter_upwards [h, hKev, hB, eventually_ge_atTop (1 : ℕ)]
    with N hN hKN hBN hN1
  intro s hs
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hNge1
  have h1le : (1 : ℝ) ≤ (N : ℝ) ^ (η / (2 * ((k : ℝ) + 1))) :=
    Real.one_le_rpow hNge1 (le_of_lt hη')
  have hKN1 : K N + 1 ≤ (CK + 1) * (N : ℝ) ^ (η / (2 * ((k : ℝ) + 1))) := by
    nlinarith [hKN, hCK0, h1le]
  have hKN1_nonneg : 0 ≤ K N + 1 := by linarith [hK.nonneg N]
  have hpow : (K N + 1) ^ k ≤
      ((CK + 1) * (N : ℝ) ^ (η / (2 * ((k : ℝ) + 1)))) ^ k :=
    pow_le_pow_left₀ hKN1_nonneg hKN1 k
  have hpow_eq : ((CK + 1) * (N : ℝ) ^ (η / (2 * ((k : ℝ) + 1)))) ^ k
      = (CK + 1) ^ k * (N : ℝ) ^ ((k : ℝ) * (η / (2 * ((k : ℝ) + 1)))) := by
    rw [mul_pow]
    congr 1
    calc ((N : ℝ) ^ (η / (2 * ((k : ℝ) + 1)))) ^ k
        = ((N : ℝ) ^ (η / (2 * ((k : ℝ) + 1)))) ^ (k : ℝ) :=
            (Real.rpow_natCast _ _).symm
      _ = (N : ℝ) ^ ((η / (2 * ((k : ℝ) + 1))) * (k : ℝ)) :=
            (Real.rpow_mul hN0 _ _).symm
      _ = (N : ℝ) ^ ((k : ℝ) * (η / (2 * ((k : ℝ) + 1)))) := by ring_nf
  have hpow' : (K N + 1) ^ k ≤
      (CK + 1) ^ k * (N : ℝ) ^ ((k : ℝ) * (η / (2 * ((k : ℝ) + 1)))) := by
    rwa [hpow_eq] at hpow
  have hexp_le : (η / 2) + (k : ℝ) * (η / (2 * ((k : ℝ) + 1))) ≤ η := by
    have hkden : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfrac : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hkden]; linarith
    have hmul := mul_le_mul_of_nonneg_left hfrac
      (le_of_lt (show (0 : ℝ) < η / 2 by positivity))
    have hrewrite : (k : ℝ) * (η / (2 * ((k : ℝ) + 1))) =
        (η / 2) * ((k : ℝ) / ((k : ℝ) + 1)) := by
      field_simp [ne_of_gt hkden]
    rw [hrewrite]
    linarith
  have hexp_nonneg : 0 ≤ (k : ℝ) * (η / (2 * ((k : ℝ) + 1))) := by positivity
  have hterm : c * (K N + 1) ^ k * (N : ℝ) ^ (η / 2) * B N
      ≤ c * (CK + 1) ^ k * (N : ℝ) ^ η * B N := by
    calc c * (K N + 1) ^ k * (N : ℝ) ^ (η / 2) * B N
        ≤ c * ((CK + 1) ^ k * (N : ℝ) ^ ((k : ℝ) * (η / (2 * ((k : ℝ) + 1)))))
            * (N : ℝ) ^ (η / 2) * B N := by
              gcongr
      _ = c * (CK + 1) ^ k *
            (N : ℝ) ^ ((k : ℝ) * (η / (2 * ((k : ℝ) + 1))) + η / 2) * B N := by
              rw [Real.rpow_add hNpos]; ring
      _ ≤ c * (CK + 1) ^ k * (N : ℝ) ^ η * B N := by
              gcongr
              linarith [hexp_le]
  calc A N s ≤ c * (K N + 1) ^ k * (N : ℝ) ^ (η / 2) * B N + T N s := hN s hs
    _ ≤ c * (CK + 1) ^ k * (N : ℝ) ^ η * B N + T N s := by
        linarith [hterm]

end RieszChaos.ProofsB.CutAssembly

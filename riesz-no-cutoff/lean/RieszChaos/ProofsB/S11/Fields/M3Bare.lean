module

public import RieszChaos.ProofsB.S11.Fields.M3Good

/-!
# m3 S11 integrability: bare propagation and good-term integrability
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Measurability and integrability of the bare propagated vector -/

lemma m3_measurable_wbpKPair_eval (α : ℝ) {N : ℕ} (a b : Fin N) :
    Measurable (fun Z : Config N => wbpKPair α (Z a) (Z b)) := by
  have hpair : Measurable (fun Z : Config N => (Z a, Z b)) :=
    (measurable_pi_apply a).prodMk (measurable_pi_apply b)
  have h := (measurable_wbpKPair_uncurry α).comp hpair
  have hfun : (fun Z : Config N => wbpKPair α (Z a) (Z b)) =
      Function.uncurry (wbpKPair α) ∘ fun Z : Config N => (Z a, Z b) := rfl
  rw [hfun]
  exact h

lemma m3_measurable_predictionVerrBare
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {n : ℕ} {N : ℕ}
    (hN : 1 ≤ N) (i j : Fin N) (C0 : ℝ) :
    ∀ k : Fin N, Measurable (fun Z : Config N =>
      predictionVerrBare α χ row N flow.Φ s n i j Z C0 k) := by
  classical
  intro k
  let I := predictionIndexSet i j
  let J0 : Config N → Fin N → Fin N → ℝ := fun Z a b =>
    RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s a b Z
  let J1 : Config N → Fin N → Fin N → ℝ := fun Z a b =>
    RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) flow.Φ s a b Z
  let v : Config N → Fin N → ℝ := fun Z p =>
    (1 / (N : ℝ)) * wbpKPair α (Z p) (Z j)
  have hJ0 : ∀ a b, Measurable (fun Z : Config N => J0 Z a b) := by
    intro a b
    exact measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) a b
  have hJ1 : ∀ a b, Measurable (fun Z : Config N => J1 Z a b) := by
    intro a b
    exact measurable_predictionJMatrix_entry flow s row N hN (signBPrime_pos' row hN) a b
  have hv : ∀ p : Fin N, Measurable (fun Z : Config N => v Z p) := by
    intro p
    exact (m3_measurable_wbpKPair_eval α p j).const_mul (1 / (N : ℝ))
  have hpow (r : ℕ) (k' : Fin N) : Measurable (fun Z : Config N =>
      predictionBStarPow (J0 Z) I r (v Z) k') :=
    m2_measurable_BStarPow (I := I) (J := J0) (v := v) hJ0 hv r k'
  have hsumMeas : ∀ p : Fin N, Measurable (fun Z : Config N =>
      ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow (J0 Z) I r (v Z) p) := by
    intro p
    exact Finset.measurable_sum _ fun r _ => hpow r p
  have hB1 : Measurable (fun Z : Config N =>
      predictionBStar (J1 Z) I
        (fun p => ∑ r ∈ Finset.range (n - 1),
          predictionBStarPow (J0 Z) I r (v Z) p) k) :=
    m2_measurable_BStar (I := I) (J := J1)
      (v := fun Z p => ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow (J0 Z) I r (v Z) p) hJ1 hsumMeas k
  have hpowD := hpow (n - 1) k
  have hBt : Measurable (fun Z : Config N =>
      predictionBStar (J1 Z) I
        (fun p => predictionBStarPow (J0 Z) I (n - 1) (v Z) p) k) :=
    m2_measurable_BStar (I := I) (J := J1)
      (v := fun Z p => predictionBStarPow (J0 Z) I (n - 1) (v Z) p)
      hJ1 (fun p => hpow (n - 1) p) k
  unfold predictionVerrBare
  dsimp only
  change Measurable (fun Z : Config N =>
    v Z k +
      predictionBStar (J1 Z) I
        (fun p => ∑ r ∈ Finset.range (n - 1),
          predictionBStarPow (J0 Z) I r (v Z) p) k +
      C0 * predictionBStar (J1 Z) I
        (predictionBStarPow (J0 Z) I (n - 1) (v Z)) k)
  have hBtC : Measurable (fun Z : Config N =>
      C0 * predictionBStar (J1 Z) I
        (fun p => predictionBStarPow (J0 Z) I (n - 1) (v Z) p) k) := by
    simpa [mul_comm] using hBt.const_mul C0
  exact ((hv k).add hB1).add hBtC

lemma m3_integrable_predictionVerrBare
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {n : ℕ} {N : ℕ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hN : 1 ≤ N) (i j : Fin N) (C0 : ℝ) :
    ∀ k, k ∈ predictionIndexSet i j →
      Integrable (fun Z : Config N =>
        predictionVerrBare α χ row N flow.Φ s n i j Z C0 k)
        (productLaw f s N) := by
  classical
  intro k hk
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  let I := predictionIndexSet i j
  let J0 : Config N → Fin N → Fin N → ℝ := fun Z a b =>
    RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s a b Z
  let J1 : Config N → Fin N → Fin N → ℝ := fun Z a b =>
    RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) flow.Φ s a b Z
  let v : Config N → Fin N → ℝ := fun Z p =>
    (1 / (N : ℝ)) * wbpKPair α (Z p) (Z j)
  have hJ0meas : ∀ a b, Measurable (fun Z : Config N => J0 Z a b) := by
    intro a b
    exact measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) a b
  have hJ1meas : ∀ a b, Measurable (fun Z : Config N => J1 Z a b) := by
    intro a b
    exact measurable_predictionJMatrix_entry flow s row N hN (signBPrime_pos' row hN) a b
  let Cj0 : ℝ := 65 * (signH row N / (N : ℝ)) *
    (signH row N * (1 + (signB row N) ^ (-3 + (row.d : ℝ))))
  let Cj1 : ℝ := 65 * (signH row N / (N : ℝ)) *
    (signH row N * (1 + (signBPrime row N) ^ (-3 + (row.d : ℝ))))
  have hCj00 : 0 ≤ Cj0 :=
    m2_predictionJMatrix_bound_nonneg row hN (signB_pos' row hN) _
  have hCj10 : 0 ≤ Cj1 :=
    m2_predictionJMatrix_bound_nonneg row hN (signBPrime_pos' row hN) _
  have hJ0bd : ∀ a b (Z : Config N), ‖J0 Z a b‖ ≤ Cj0 := by
    intro a b Z
    simpa [J0, Cj0, predictionJMatrix] using
      m2_predictionJMatrix_bound (flow := flow) hframe hrow hN (Or.inl rfl) hs a b Z
  have hJ1bd : ∀ a b (Z : Config N), ‖J1 Z a b‖ ≤ Cj1 := by
    intro a b Z
    simpa [J1, Cj1, predictionJMatrix] using
      m2_predictionJMatrix_bound (flow := flow) hframe hrow hN (Or.inr rfl) hs a b Z
  haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hsprof
  have hKint : Integrable (Function.uncurry (wbpKPair α))
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    wbpKPair_pair_integrable hbase hα hα2 hsprof
  have hvInt : ∀ p, p ∈ I → Integrable (fun Z : Config N => v Z p) (productLaw f s N) := by
    intro p hp
    have hpj : p ≠ j := (mem_predictionIndexSet.mp hp).2
    have h := integrable_pair_eval_of_integrable (μ := vlasovMeasure f s)
      (measurable_wbpKPair_uncurry α) hKint hpj
    rw [productLaw_eq_pi]
    simpa only [v, Function.comp_def] using h.const_mul (1 / (N : ℝ))
  have hpowW : ∀ r : ℕ, ∀ k', k' ∈ I → Integrable (fun Z : Config N =>
      predictionBStarPow (J0 Z) I r (v Z) k') (productLaw f s N) :=
    fun r => m2_integrable_BStarPow (I := I) (J := J0) (v := v)
      hJ0meas Cj0 hCj00 hJ0bd hvInt r
  have hsumInt : ∀ p, p ∈ I → Integrable (fun Z : Config N =>
      ∑ r ∈ Finset.range (n - 1),
        predictionBStarPow (J0 Z) I r (v Z) p)
      (productLaw f s N) := by
    intro p hp
    exact integrable_finset_sum' (Finset.range (n - 1))
      (fun r _ => hpowW r p hp)
  have hB1Int := m2_integrable_BStar (I := I) (J := J1)
    (v := fun Z p => ∑ r ∈ Finset.range (n - 1),
      predictionBStarPow (J0 Z) I r (v Z) p)
    hJ1meas Cj1 hCj10 hJ1bd hsumInt hk
  have hpowD := m2_integrable_BStarPow (I := I) (J := J0) (v := v)
    hJ0meas Cj0 hCj00 hJ0bd hvInt (n - 1)
  have hBtInt := m2_integrable_BStar (I := I) (J := J1)
    (v := fun Z p => predictionBStarPow (J0 Z) I (n - 1) (v Z) p)
    hJ1meas Cj1 hCj10 hJ1bd (fun p hp => hpowD p hp) hk
  have hint : Integrable (fun Z : Config N =>
      v Z k +
        predictionBStar (J1 Z) I
          (fun p => ∑ r ∈ Finset.range (n - 1),
            predictionBStarPow (J0 Z) I r (v Z) p) k +
        C0 * predictionBStar (J1 Z) I
          (fun p => predictionBStarPow (J0 Z) I (n - 1) (v Z) p) k)
      (productLaw f s N) :=
    ((hvInt k hk).add hB1Int).add (hBtInt.const_mul C0)
  unfold predictionVerrBare
  dsimp only
  exact hint

lemma m3_trpredBare_measurable
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (i j : Fin N) (C0 : ℝ) :
    Measurable (fun Z : Config N => trpredBare α f χ row N flow.Φ s n i j Z C0) := by
  classical
  unfold trpredBare sourceBare
  have hsrc : Measurable (fun Z : Config N =>
      (1 / (N : ℝ)) * wbpKPair α (Z i) (Z j)) :=
    (m3_measurable_wbpKPair_eval α i j).const_mul (1 / (N : ℝ))
  refine hsrc.add ?_
  refine Finset.measurable_sum (predictionIndexSet i j) fun k _ => ?_
  have hJ : Measurable (fun Z : Config N =>
      RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z) :=
    measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) i k
  have hV := m3_measurable_predictionVerrBare (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (flow := flow) (s := s) (n := n)
    hN i j C0 k
  exact hJ.mul hV

lemma m3_trpredBare_integrable
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hN : 1 ≤ N) (i j : Fin N) (hij : i ≠ j)
    (C0 : ℝ) :
    Integrable (fun Z : Config N => trpredBare α f χ row N flow.Φ s n i j Z C0)
      (productLaw f s N) := by
  classical
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hsprof
  have hKint : Integrable (Function.uncurry (wbpKPair α))
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    wbpKPair_pair_integrable hbase hα hα2 hsprof
  have hsrc : Integrable (fun Z : Config N =>
      (1 / (N : ℝ)) * wbpKPair α (Z i) (Z j)) (productLaw f s N) := by
    have h := integrable_pair_eval_of_integrable (μ := vlasovMeasure f s)
      (measurable_wbpKPair_uncurry α) hKint hij
    rw [productLaw_eq_pi]
    simpa only [Function.comp_def] using h.const_mul (1 / (N : ℝ))
  let Cj0 : ℝ := 65 * (signH row N / (N : ℝ)) *
    (signH row N * (1 + (signB row N) ^ (-3 + (row.d : ℝ))))
  let J0 : Config N → Fin N → Fin N → ℝ := fun Z a b =>
    RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s a b Z
  have hCj00 : 0 ≤ Cj0 :=
    m2_predictionJMatrix_bound_nonneg row hN (signB_pos' row hN) _
  have hJmeas : ∀ a b, Measurable (fun Z : Config N => J0 Z a b) := by
    intro a b
    exact measurable_predictionJMatrix_entry flow s row N hN (signB_pos' row hN) a b
  have hJbd : ∀ a b (Z : Config N), ‖J0 Z a b‖ ≤ Cj0 := by
    intro a b Z
    simpa [J0, Cj0, predictionJMatrix] using
      m2_predictionJMatrix_bound (flow := flow) hframe hrow hN (Or.inl rfl) hs a b Z
  have hterm : ∀ k ∈ predictionIndexSet i j,
      Integrable (fun Z : Config N =>
        RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
          predictionVerrBare α χ row N flow.Φ s n i j Z C0 k)
        (productLaw f s N) := by
    intro k hk
    have hV := m3_integrable_predictionVerrBare (α := α) (T := T) (f := f)
      (χ := χ) (row := row) (flow := flow) (n := n) (s := s)
      hbase hframe hrow hα hα2 hs hN i j C0 k hk
    have hprod := hV.bdd_mul (hJmeas i k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun Z => hJbd i k Z)
    refine hprod.congr (Filter.Eventually.of_forall fun Z => ?_)
    ring
  unfold trpredBare
  exact hsrc.add (integrable_finset_sum' _ hterm)


/-! ## Integrability and interval integrability of good-term blocks -/

lemma m3_goodTerm_eq_ext
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hχ : SmoothCutoff χ) (hN : 1 ≤ N) (i j : Fin N)
    {u : ℝ} (hu0 : 0 ≤ u) (A : Config N → ℝ) (Z : Config N) :
    goodTerm α T f χ row flow n s N i j u A Z =
      m3_goodTermExt α T f χ row flow n s N i j u A Z := by
  unfold goodTerm m3_goodTermExt
  rw [← m3_transEtaExt_eq hχ row hN hu0]

set_option maxHeartbeats 400000 in
lemma m3_integrable_goodTerm
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hN : 1 ≤ N) (i j : Fin N) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    {A : Config N → ℝ} (hAmeas : Measurable A)
    (hAint : Integrable A (productLaw f s N)) (hA0 : ∀ Z, 0 ≤ A Z) :
    Integrable (goodTerm α T f χ row flow n s N i j u A)
      (productLaw f s N) := by
  classical
  let c1 : ℝ := (signA row N) ^ (-3 + (row.d : ℝ))
  let c2 : ℝ := (signA row N) ^ (-2 + (row.d : ℝ))
  have hApos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hc10 : 0 ≤ c1 := Real.rpow_nonneg hApos.le _
  have hc20 : 0 ≤ c2 := Real.rpow_nonneg hApos.le _
  have hH0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  let M : ℝ := signH row N * c1 + c2
  have hM0 : 0 ≤ M := add_nonneg (mul_nonneg hH0 hc10) hc20
  have hExtmeas : Measurable (fun Z : Config N =>
      m3_goodTermExt α T f χ row flow n s N i j u A Z) := by
    have hgood : Measurable (fun Z : Config N => goodInd α T f χ flow s N Z) :=
      m3_goodInd_measurable
        (measurableSet_predictionGood 1 hα hbase.toC2 hχ flow hs N)
    have hcut : Measurable (fun Z : Config N =>
        1 - m3_transEtaExt χ row N u * switchCij χ row N i j Z) :=
      measurable_const.sub
        (measurable_const.mul (m3_measurable_switchCij hχ row hN i j))
    have hD : Measurable (fun Z : Config N =>
        derivFactor row N u (predRelPos χ row flow n s N i j u Z)) :=
      m2_measurable_D (α := α) (T := T) (f := f) (χ := χ) (row := row)
        (flow := flow) (n := n) (s := s) hχ N i j u
    unfold m3_goodTermExt
    exact hgood.mul (hcut.mul (hD.mul hAmeas))
  have hGoodmeas : Measurable (fun Z : Config N =>
      goodTerm α T f χ row flow n s N i j u A Z) := by
    have heq : (fun Z : Config N => goodTerm α T f χ row flow n s N i j u A Z) =
        fun Z : Config N => m3_goodTermExt α T f χ row flow n s N i j u A Z := by
      funext Z
      exact m3_goodTerm_eq_ext hχ hN i j hu.1 A Z
    rw [heq]
    exact hExtmeas
  have hAintM : Integrable (fun Z : Config N => M * A Z) (productLaw f s N) :=
    hAint.const_mul M
  refine hAintM.mono' hGoodmeas.aestronglyMeasurable ?_
  filter_upwards with Z
  have h := m3_goodTermExt_nonneg_le (α := α) (T := T) (f := f) (χ := χ)
    (row := row) (flow := flow) (n := n) (s := s) (N := N)
    hχ hrow hN i j hA0 hu Z
  have hEq := m3_goodTerm_eq_ext (α := α) (T := T) (f := f) (χ := χ)
    (row := row) (flow := flow) (n := n) (s := s) (N := N)
    hχ hN i j hu.1 A Z
  have hnn : 0 ≤ goodTerm α T f χ row flow n s N i j u A Z := by
    rw [hEq]; exact h.1
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  rw [hEq]
  simpa [M, c1, c2] using h.2

lemma m3_intervalIntegrable_tiny
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hN : 1 ≤ N) (i j : Fin N) :
    IntervalIntegrable (fun u : ℝ =>
      ∫ Z : Config N,
        goodInd α T f χ flow s N Z *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            ((N : ℝ) ^ (-100 : ℝ) *
              (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖)))
        ∂(productLaw f s N)) volume 0 (signH row N) := by
  classical
  have hH0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hprob_v : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hsprof
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := hprob_v
  have hprob : IsProbabilityMeasure (productLaw f s N) := by
    rw [productLaw_eq_pi]
    infer_instance
  haveI : IsProbabilityMeasure (productLaw f s N) := hprob
  let c1 : ℝ := (signA row N) ^ (-3 + (row.d : ℝ))
  let c2 : ℝ := (signA row N) ^ (-2 + (row.d : ℝ))
  have hApos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hc10 : 0 ≤ c1 := Real.rpow_nonneg hApos.le _
  have hc20 : 0 ≤ c2 := Real.rpow_nonneg hApos.le _
  let M : ℝ := signH row N * c1 + c2
  have hM0 : 0 ≤ M := add_nonneg (mul_nonneg hH0 hc10) hc20
  obtain ⟨CΔ, hCΔ0, hΔunif⟩ := m2_predictionDelta_L1_uniform hbase hα hα2
  have hΔi := hΔunif s hsprof N i hs
  have hΔj := hΔunif s hsprof N j hs
  let A : Config N → ℝ := fun Z =>
    (N : ℝ) ^ (-100 : ℝ) *
      (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖)
  have hAmeas : Measurable A := by
    have hi := m2_measurable_predictionDelta_norm (hbase := hbase) hs N i
    have hj := m2_measurable_predictionDelta_norm (hbase := hbase) hs N j
    exact (hi.add hj).const_mul _
  have hAint : Integrable A (productLaw f s N) :=
    (hΔi.1.add hΔj.1).const_mul _
  have hA0 : ∀ Z : Config N, 0 ≤ A Z := by
    intro Z
    dsimp [A]
    have hNnonneg : (0 : ℝ) ≤ (N : ℝ) ^ (-100 : ℝ) :=
      Real.rpow_nonneg (by positivity) _
    exact mul_nonneg hNnonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hgood : Measurable (fun p : Config N × ℝ =>
      goodInd α T f χ flow s N p.1) := by
    have hgm := m3_goodInd_measurable
      (measurableSet_predictionGood 1 hα hbase.toC2 hχ flow hs N)
    exact hgm.comp measurable_fst
  have hD := m3_measurable_derivFactor_joint (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (flow := flow) (n := n) (s := s) (N := N) hχ hN i j
  have hA' : Measurable (fun p : Config N × ℝ => A p.1) := hAmeas.comp measurable_fst
  have hFmeas : Measurable (fun p : Config N × ℝ =>
      goodInd α T f χ flow s N p.1 *
        (derivFactor row N p.2 (predRelPos χ row flow n s N i j p.2 p.1) * A p.1)) :=
    hgood.mul (hD.mul hA')
  have hbound : ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N), ∀ Z : Config N,
      0 ≤ goodInd α T f χ flow s N Z *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * A Z) ∧
        goodInd α T f χ flow s N Z *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * A Z) ≤ M * A Z := by
    intro u hu Z
    have hg := m3_goodInd_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
      (flow := flow) (s := s) (N := N) Z
    have hD0 := m3_derivFactor_nonneg row hN hu.1.le
      (predRelPos χ row flow n s N i j u Z)
    have hDle := m2_derivFactor_le hrow hN hu.1.le
      (predRelPos χ row flow n s N i j u Z)
    have hDM : derivFactor row N u (predRelPos χ row flow n s N i j u Z) ≤ M := by
      dsimp [M]
      calc derivFactor row N u (predRelPos χ row flow n s N i j u Z)
          ≤ u * c1 + c2 := hDle
        _ ≤ signH row N * c1 + c2 := by
            have := mul_le_mul_of_nonneg_right hu.2 hc10
            linarith
        _ = signH row N * c1 + c2 := rfl
    have hAZ := hA0 Z
    constructor
    · exact mul_nonneg hg.1 (mul_nonneg hD0 hAZ)
    · have hprod0 : 0 ≤ derivFactor row N u
          (predRelPos χ row flow n s N i j u Z) * A Z :=
        mul_nonneg hD0 hAZ
      have h1 : derivFactor row N u (predRelPos χ row flow n s N i j u Z) * A Z ≤
          M * A Z := mul_le_mul_of_nonneg_right hDM hAZ
      have h2 : (1 : ℝ) * (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * A Z) ≤
          1 * (M * A Z) := by
        simpa using mul_le_mul_of_nonneg_left h1 zero_le_one
      calc goodInd α T f χ flow s N Z *
            (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * A Z)
          ≤ 1 * (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * A Z) :=
            mul_le_mul_of_nonneg_right hg.2 hprod0
        _ ≤ M * A Z := by simpa using h1
  exact m3_intervalIntegrable_inner_of_dom (μ := productLaw f s N)
    (F := fun Z u => goodInd α T f χ flow s N Z *
      (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * A Z))
    (A := A) (H := signH row N) (M := M)
    hH0 hM0 hFmeas hAint hA0 hbound
end RieszChaos.ProofsB.S11

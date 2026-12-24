module

public import RepulsiveChaos.Step.Exterior.Conjunct1
public import RepulsiveChaos.Likelihood.Outer.Defs

/-!
E3 assembly: the row decomposition, the bias bound, and the good event for conjunct 1.
-/

@[expose] public section

namespace RepulsiveChaos

open MeasureTheory ProbabilityTheory Set

variable {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- The exterior row, unfolded: this is definitionally `exteriorStepRow` of `Step/Geometry`. -/
noncomputable def rowExpr {N : ℕ} (χ : ℝ → ℝ) (δ σ d : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (Z : Config N) (J : Finset (Fin N)) (i : Fin N) : Pos :=
  ∑ j ∈ J.filter (fun j => j ≠ i),
    (forceRow δ σ f t Z i j -
      charge N • radialForce χ (coreForce (coreRadius δ N) σ) (d / 4) ((Z i).1 - (Z j).1))

/-- Measurability of a centred summand evaluated along measurable labels. -/
lemma cenVec_comp_measurable (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (ε σ r c : ℝ) {β : Type*} [MeasurableSpace β]
    {g : β → Pos} {h : β → Phase} (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun b => cenVec χ ε σ r f t c (g b) (h b)) := by
  unfold cenVec
  exact (((measurable_nearCut hχ ε σ r).comp (hg.sub (measurable_fst.comp hh))).sub
    ((measurable_meanCut hχ hf ht ε σ r).comp hg)).const_smul c

/-- The mean-correction vector of a row: `c • meanCut x - e • E x`. -/
noncomputable def biasVec (χ : ℝ → ℝ) (ε σ r : ℝ) (f : ℝ → Phase → ℝ) (t c e : ℝ) (x : Pos) :
    Pos :=
  c • meanCut χ ε σ r f t x - e • E f t x

/-- The self-field is bounded by the field constant `Cd`. -/
lemma E_norm_le (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (x : Pos) : ‖E f t x‖ ≤ Cd := by
  have h := hf.field_score_derivatives t ht (x, 0) 0 (Nat.zero_le _)
  simp only [norm_iteratedFDeriv_zero] at h
  linarith [norm_nonneg (score f t (x, 0))]

/-- Decomposition of one row into a centred sum over `J \ {i}` and a bias term. -/
lemma row_decomp {N : ℕ} (δ σ d : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (χ : ℝ → ℝ)
    (Z : Config N) (J : Finset (Fin N)) (i : Fin N) :
    rowExpr χ δ σ d f t Z J i =
      ∑ j ∈ J.filter (fun j => j ≠ i),
          cenVec χ (coreRadius δ N) σ (d / 4) f t (charge N) (Z i).1 (Z j) +
        (J.filter (fun j => j ≠ i)).card •
          biasVec χ (coreRadius δ N) σ (d / 4) f t (charge N) ((N : ℝ) - 1)⁻¹ (Z i).1 := by
  have hsum : ∑ j ∈ J.filter (fun j => j ≠ i),
          cenVec χ (coreRadius δ N) σ (d / 4) f t (charge N) (Z i).1 (Z j) +
        (J.filter (fun j => j ≠ i)).card •
          biasVec χ (coreRadius δ N) σ (d / 4) f t (charge N) ((N : ℝ) - 1)⁻¹ (Z i).1 =
      ∑ j ∈ J.filter (fun j => j ≠ i),
          (cenVec χ (coreRadius δ N) σ (d / 4) f t (charge N) (Z i).1 (Z j) +
            biasVec χ (coreRadius δ N) σ (d / 4) f t (charge N) ((N : ℝ) - 1)⁻¹ (Z i).1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const]
  rw [hsum]
  unfold rowExpr
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := (Finset.mem_filter.1 hj).2
  unfold forceRow cenVec biasVec
  rw [if_neg (Ne.symm hji)]
  simp only [nearCut, smul_sub]
  abel

/-- Norm bound on the bias vector, from `mean_bias`. -/
lemma biasVec_norm_le (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ε σ r : ℝ} (hr : ε ≤ r) (hr0 : 0 < r) {N : ℕ} (hN : 2 ≤ N)
    (y : Pos) :
    ‖biasVec χ ε σ r f t ((N : ℝ)⁻¹) (((N : ℝ) - 1)⁻¹) y‖ ≤
      (N : ℝ)⁻¹ * (rhoBound Cd cd * (3 * ballVol * (2 * r))) +
        (((N : ℝ) - 1)⁻¹ - (N : ℝ)⁻¹) * Cd := by
  have hmb : ‖(N : ℝ)⁻¹ • meanCut χ ε σ r f t y - (N : ℝ)⁻¹ • E f t y‖ ≤
      (N : ℝ)⁻¹ * (rhoBound Cd cd * (3 * ballVol * (2 * r))) :=
    mean_bias hχ hf ht hr hr0 N y
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hc0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have hce : (N : ℝ)⁻¹ ≤ ((N : ℝ) - 1)⁻¹ :=
    inv_anti₀ (by linarith) (by linarith)
  have hsplit : biasVec χ ε σ r f t ((N : ℝ)⁻¹) (((N : ℝ) - 1)⁻¹) y =
      ((N : ℝ)⁻¹ • meanCut χ ε σ r f t y - (N : ℝ)⁻¹ • E f t y) +
        (((N : ℝ) - 1)⁻¹ - (N : ℝ)⁻¹) • (-(E f t y)) := by
    unfold biasVec
    simp only [smul_neg, sub_smul]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add hmb ?_)
  rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  exact mul_le_mul_of_nonneg_left (E_norm_le hf ht y)
    (by linarith)

/-- The bad event for row `i`: the centred sum over `J \ {i}` reaches the Bernstein threshold. -/
noncomputable def rowBad (n : ℕ) (χ : ℝ → ℝ) (ε σ r : ℝ) (f : ℝ → Phase → ℝ) (t c Cd cd t' : ℝ)
    (J : Finset (Fin (n + 1))) (i : Fin (n + 1)) : Set (Fin (n + 1) → Phase) :=
  {Z | rowThr n Cd cd r c t' ≤
    ‖∑ j ∈ J.filter (fun j => j ≠ i), cenVec χ ε σ r f t c (Z i).1 (Z j)‖}

lemma rowBad_measurable (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (ε σ r c t' : ℝ) {n : ℕ} (J : Finset (Fin (n + 1)))
    (i : Fin (n + 1)) :
    MeasurableSet (rowBad n χ ε σ r f t c Cd cd t' J i) := by
  show MeasurableSet {Z : Fin (n + 1) → Phase | rowThr n Cd cd r c t' ≤
    ‖∑ j ∈ J.filter (fun j => j ≠ i), cenVec χ ε σ r f t c (Z i).1 (Z j)‖}
  apply measurableSet_le
  · exact measurable_const
  · apply Measurable.norm
    apply Finset.measurable_sum
    intro j _
    exact cenVec_comp_measurable hχ hf ht ε σ r c
      (measurable_fst.comp (measurable_pi_apply i)) (measurable_pi_apply j)

/-- Good event for conjunct 1: outside a set of mass `(n+1) 6 e^{-t'}` every row centred sum is
below the Bernstein threshold. -/
lemma row_good_event (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ε σ r : ℝ} (hr : ε ≤ r) (hr0 : 0 < r) {c : ℝ} (hc : 0 < c)
    {n : ℕ} (J : Finset (Fin (n + 1))) {t' : ℝ} (ht' : 0 ≤ t') :
    ∃ G : Set (Fin (n + 1) → Phase), MeasurableSet G ∧
      Measure.pi (fun _ : Fin (n + 1) => phaseLaw f t) Gᶜ ≤
        ((n + 1 : ℕ) : ENNReal) * ENNReal.ofReal (6 * Real.exp (-t')) ∧
      ∀ Z ∈ G, ∀ i, ‖∑ j ∈ J.filter (fun j => j ≠ i), cenVec χ ε σ r f t c (Z i).1 (Z j)‖ <
        rowThr n Cd cd r c t' := by
  haveI := phaseLaw_isProb hf ht
  have hG : MeasurableSet (⋂ i, (rowBad n χ ε σ r f t c Cd cd t' J i)ᶜ) :=
    MeasurableSet.iInter fun i => (rowBad_measurable hχ hf ht ε σ r c t' J i).compl
  refine ⟨⋂ i, (rowBad n χ ε σ r f t c Cd cd t' J i)ᶜ, hG, ?_, ?_⟩
  · have hc' : (⋂ i, (rowBad n χ ε σ r f t c Cd cd t' J i)ᶜ)ᶜ =
        ⋃ i, rowBad n χ ε σ r f t c Cd cd t' J i := by
      rw [Set.compl_iInter]
      simp only [compl_compl]
    rw [hc']
    calc Measure.pi (fun _ : Fin (n + 1) => phaseLaw f t)
          (⋃ i, rowBad n χ ε σ r f t c Cd cd t' J i)
        ≤ ∑ i, Measure.pi (fun _ : Fin (n + 1) => phaseLaw f t)
            (rowBad n χ ε σ r f t c Cd cd t' J i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin (n + 1), ENNReal.ofReal (6 * Real.exp (-t')) :=
          Finset.sum_le_sum fun i _ => row_prob hχ hf ht hr hr0 hc J i ht'
      _ = ((n + 1 : ℕ) : ENNReal) * ENNReal.ofReal (6 * Real.exp (-t')) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  · intro Z hZ i
    have h := Set.mem_iInter.1 hZ i
    exact not_le.mp h

/-- Row bound: `‖row_i‖ ≤ ‖centred sum‖ + N · ‖bias‖` with the explicit bias bound. -/
lemma row_norm_bound {N : ℕ} (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (δ σ d : ℝ) (hN : 2 ≤ N) (hd : coreRadius δ N ≤ d / 4)
    (hd0 : 0 < d / 4) (Z : Config N) (J : Finset (Fin N)) (i : Fin N) :
    ‖rowExpr χ δ σ d f t Z J i‖ ≤
      ‖∑ j ∈ J.filter (fun j => j ≠ i), cenVec χ (coreRadius δ N) σ (d / 4) f t
        (charge N) (Z i).1 (Z j)‖ +
      (N : ℝ) * ((N : ℝ)⁻¹ * (rhoBound Cd cd * (3 * ballVol * (2 * (d / 4)))) +
        (((N : ℝ) - 1)⁻¹ - (N : ℝ)⁻¹) * Cd) := by
  rw [row_decomp]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine norm_nsmul_le.trans ?_
  have hcard : ((J.filter (fun j => j ≠ i)).card : ℝ) ≤ (N : ℝ) := by
    have h1 := Finset.card_le_univ (J.filter (fun j => j ≠ i))
    rw [Fintype.card_fin] at h1
    exact_mod_cast h1
  have hb := biasVec_norm_le (σ := σ) hχ hf ht hd hd0 hN (Z i).1
  have hnn : 0 ≤ ‖biasVec χ (coreRadius δ N) σ (d / 4) f t ((N : ℝ)⁻¹) (((N : ℝ) - 1)⁻¹)
      (Z i).1‖ := norm_nonneg _
  have hN0 : (0 : ℝ) ≤ N := by positivity
  exact (mul_le_mul_of_nonneg_right hcard hnn).trans (mul_le_mul_of_nonneg_left hb hN0)

end RepulsiveChaos

module

public import RieszChaos.ProofsB.S5.Limit.S5LimitSummand

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace Matrix Interval

namespace RieszChaos

lemma scaledPath_const_apply (b h : ℝ) (B : ℝ → Phase) (r : ℝ) (w : Phase) :
    scaledPath b h (fun q _ => B q) r w = scalePhase b h (B r) := by
  simp [scaledPath]


set_option maxHeartbeats 790000 in
lemma scaledPath_testedFamily_succ_eq
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (i j start : Fin N)
    (Z : Config N) {t : ℕ} (hstart : start = i ∨ start = j)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (signH row N)) (w₂ : Fin N → Phase) (z : Phase)
    (hQcont : ∀ k ∈ predictionIndexSet i j, ContinuousOn
      (fun q : ℝ => predictionQ α χ row N (signB row N)
        (position (testedFamily α χ row Φ n s N i j start Z t q
            (unscalePhase (signBPrime row N) (signH row N) z) -
          backgroundPath α χ row Φ n s N i j n k q Z))
        (velocity (testedFamily α χ row Φ n s N i j start Z t q
            (unscalePhase (signBPrime row N) (signH row N) z) -
          backgroundPath α χ row Φ n s N i j n k q Z)))
      (Set.Icc (0 : ℝ) r)) :
    scaledPath (signBPrime row N) (signH row N)
      (testedFamily α χ row Φ n s N i j start Z (t + 1)) r z =
      freeScaled (signH row N) r z +
        ∑ k ∈ predictionIndexSet i j,
          scaledSummandUpdate α χ row N (signB row N) (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z t)
            (fun q _ => backgroundPath α χ row Φ n s N i j n k q Z) r (z, w₂ k) := by
  have hb : signBPrime row N ≠ 0 := (signBPrime_pos' row hN).ne'
  have hh : signH row N ≠ 0 := (signH_pos'' row hN).ne'
  have hmain := scaledPath_sumUpdatePath (predictionIndexSet i j) α χ row N (signB row N)
    (testedFamily α χ row Φ n s N i j start Z t)
    (fun k q => backgroundPath α χ row Φ n s N i j n k q Z)
    (b := signBPrime row N) (h := signH row N) (u := r) hb hh hr.1 z w₂ hQcont
  have hsucc := testedFamily_succ (α := α) (χ := χ) (row := row)
    (Φ := Φ) (n := n) (s := s) (N := N) (i := i) (j := j) (start := start)
    (Z := Z) (t := t) hstart
  rw [hsucc]
  exact hmain


noncomputable def fderivScaledSummandUpdate
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {b h : ℝ} {γ : ℝ → Phase → Phase} {B : ℝ → Phase} {w₂ : Phase}
    (u : ℝ) (z : Phase) : Phase →L[ℝ] Phase :=
  (((h)⁻¹ • ∫ r in (0 : ℝ)..u, (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r,
      (fderiv ℝ (fun p : Phase => scaledPredictionQ α χ row N lval b h p)
        (scaledRelativePath b h γ (fun r _ => B r) q (z, w₂))).comp
      (fderiv ℝ (scaledPath b h γ q) z))).prod
    ((N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u,
      (fderiv ℝ (fun p : Phase => scaledPredictionQ α χ row N lval b h p)
        (scaledRelativePath b h γ (fun r _ => B r) q (z, w₂))).comp
      (fderiv ℝ (scaledPath b h γ q) z))

set_option maxHeartbeats 790000 in

lemma hasFDerivAt_scaledPath_testedFamily_succ
    {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (i j start : Fin N)
    (Z : Config N) {t : ℕ} (hstart : start = i ∨ start = j)
    (hQ : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) (signB row N)
      (testedFamily α χ row Φ n s N i j start Z t) 1)
    (hγ₁cont : ∀ x : Phase, ContinuousOn (fun r : ℝ =>
      scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) r x)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hJ₁cont : ∀ x : Phase, ContinuousOn (fun r : ℝ =>
      fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) r) x)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hBcont : ∀ k : Fin N, ContinuousOn (fun r : ℝ =>
      backgroundPath α χ row Φ n s N i j n k r Z) (Set.Icc (0 : ℝ) (signH row N)))
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (signH row N)) (z : Phase) :
    HasFDerivAt
      (fun z' : Phase => scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z (t + 1)) r z')
      (freeScaledCLM (signH row N) r +
        ∑ k ∈ predictionIndexSet i j,
          fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := signB row N) (b := signBPrime row N) (h := signH row N)
            (γ := testedFamily α χ row Φ n s N i j start Z t)
            (B := fun q => backgroundPath α χ row Φ n s N i j n k q Z)
            (w₂ := (0 : Phase)) r z) z := by
  have hb : signBPrime row N ≠ 0 := (signBPrime_pos' row hN).ne'
  have hh : signH row N ≠ 0 := (signH_pos'' row hN).ne'
  have hfun : (fun z' : Phase => scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z (t + 1)) r z') =
      fun z' : Phase => freeScaled (signH row N) r z' +
        ∑ k ∈ predictionIndexSet i j,
          scaledSummandUpdate α χ row N (signB row N) (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z t)
            (fun q _ => backgroundPath α χ row Φ n s N i j n k q Z) r (z', 0) := by
    funext z'
    have hQcont : ∀ k ∈ predictionIndexSet i j, ContinuousOn
        (fun q : ℝ => predictionQ α χ row N (signB row N)
          (position (testedFamily α χ row Φ n s N i j start Z t q
              (unscalePhase (signBPrime row N) (signH row N) z') -
            backgroundPath α χ row Φ n s N i j n k q Z))
          (velocity (testedFamily α χ row Φ n s N i j start Z t q
              (unscalePhase (signBPrime row N) (signH row N) z') -
            backgroundPath α χ row Φ n s N i j n k q Z)))
        (Set.Icc (0 : ℝ) r) := by
      intro k hk
      have h1 : ContinuousOn (fun q : ℝ =>
          testedFamily α χ row Φ n s N i j start Z t q
            (unscalePhase (signBPrime row N) (signH row N) z'))
          (Set.Icc (0 : ℝ) r) := by
        have hx : ContinuousOn (fun q : ℝ =>
            scaledPath (signBPrime row N) (signH row N)
              (testedFamily α χ row Φ n s N i j start Z t) q z')
            (Set.Icc (0 : ℝ) r) :=
          (hγ₁cont z').mono (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩)
        have hcomp := (continuous_unscalePhase (signBPrime row N) (signH row N)).comp_continuousOn hx
        convert hcomp using 1
        funext q
        simp only [Function.comp_apply, scaledPath]
        rw [unscalePhase_scalePhase hb hh]
      have h2 : ContinuousOn (fun q : ℝ =>
          backgroundPath α χ row Φ n s N i j n k q Z) (Set.Icc (0 : ℝ) r) :=
        (hBcont k).mono (fun q hq => ⟨hq.1, le_trans hq.2 hr.2⟩)
      have hrel := h1.sub h2
      have hQc := continuous_predictionQ (α := α) hχ row N (signB row N)
      exact hQc.comp_continuousOn
        (((ContinuousLinearMap.fst ℝ Pos Pos).continuous.comp_continuousOn hrel).prodMk
          ((ContinuousLinearMap.snd ℝ Pos Pos).continuous.comp_continuousOn hrel))
    exact scaledPath_testedFamily_succ_eq hN Φ n s i j start Z hstart hr
      (fun _ : Fin N => (0 : Phase)) z' hQcont
  rw [hfun]
  have hfree : HasFDerivAt (fun z' : Phase => freeScaled (signH row N) r z')
      (freeScaledCLM (signH row N) r) z := by
    have hclm : HasFDerivAt (fun z' : Phase => freeScaled (signH row N) r z')
        (freeScaledCLM (signH row N) r) z := by
      have h0 := (freeScaledCLM (signH row N) r).hasFDerivAt (x := z)
      convert h0 using 1
      funext z'
      exact (freeScaledCLM_apply (signH row N) r z').symm
    exact hclm
  have hterm : ∀ k ∈ predictionIndexSet i j,
      HasFDerivAt
        (fun z' : Phase => scaledSummandUpdate α χ row N (signB row N)
          (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z t)
          (fun q _ => backgroundPath α χ row Φ n s N i j n k q Z) r (z', 0))
        (fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
          (lval := signB row N) (b := signBPrime row N) (h := signH row N)
          (γ := testedFamily α χ row Φ n s N i j start Z t)
          (B := fun q => backgroundPath α χ row Φ n s N i j n k q Z)
          (w₂ := (0 : Phase)) r z) z := by
    intro k hk
    have hγ₂cont : ContinuousOn (fun q : ℝ =>
        scaledPath (signBPrime row N) (signH row N)
          (fun q _ => backgroundPath α χ row Φ n s N i j n k q Z) q (0 : Phase))
        (Set.Icc (0 : ℝ) (signH row N)) := by
      have hc := (continuous_scalePhase (signBPrime row N) (signH row N)).comp_continuousOn
        (hBcont k)
      convert hc using 1
      funext q
      exact scaledPath_const_apply (signBPrime row N) (signH row N)
        (fun q => backgroundPath α χ row Φ n s N i j n k q Z) q 0
    have hder := hasFDerivAt_scaledSummandUpdate_fst
      (γ₁ := testedFamily α χ row Φ n s N i j start Z t)
      (γ₂ := fun q _ => backgroundPath α χ row Φ n s N i j n k q Z)
      (w₂ := (0 : Phase))
      hχ hrow hd hN (Or.inl rfl) (signBPrime_le_signB_le_signH row hrow hN).2 hQ h₁
      hr.1 hr.2 hγ₁cont hγ₂cont hJ₁cont z
    simpa [fderivScaledSummandUpdate] using hder
  have hsum := HasFDerivAt.sum hterm
  have hsum' : HasFDerivAt
      (fun z' : Phase => ∑ k ∈ predictionIndexSet i j,
        scaledSummandUpdate α χ row N (signB row N) (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z t)
          (fun q _ => backgroundPath α χ row Φ n s N i j n k q Z) r (z', 0))
      (∑ k ∈ predictionIndexSet i j,
        fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
          (lval := signB row N) (b := signBPrime row N) (h := signH row N)
          (γ := testedFamily α χ row Φ n s N i j start Z t)
          (B := fun q => backgroundPath α χ row Φ n s N i j n k q Z)
          (w₂ := (0 : Phase)) r z) z := by
    refine hsum.congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun z' => by
      rw [Finset.sum_apply]
  have hboth := hfree.add hsum'
  convert hboth using 1


lemma exists_tendsto_of_geometric_norm {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → E} {K L : ℝ} (hK : 0 ≤ K) (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hdiff : ∀ t : ℕ, ‖f (t + 1) - f t‖ ≤ K * L ^ t) :
    ∃ a : E, Tendsto f atTop (𝓝 a) ∧
      ∀ t : ℕ, ‖f t - a‖ ≤ K * L ^ t / (1 - L) := by
  have hcauchy : CauchySeq f :=
    cauchySeq_of_le_geometric L K hL1 (fun n => by
      simpa [dist_eq_norm, norm_sub_rev] using hdiff n)
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨a, ha, ?_⟩
  intro t
  have hsum : Summable (fun m : ℕ => K * L ^ m) :=
    (summable_geometric_of_lt_one hL0 hL1).mul_left K
  have hsum_shift : Summable (fun m : ℕ => K * L ^ (t + m)) :=
    by simpa [add_comm] using (summable_nat_add_iff t).mpr hsum
  have hbound := dist_le_tsum_of_dist_le_of_tendsto (f := f)
    (d := fun m : ℕ => K * L ^ m) (fun n => by
      simpa [dist_eq_norm, norm_sub_rev] using hdiff n) hsum ha t
  have htsum : ∑' m : ℕ, K * L ^ (t + m) = K * L ^ t / (1 - L) := by
    have h1 : (fun m : ℕ => K * L ^ (t + m)) = fun m : ℕ => (K * L ^ t) * L ^ m := by
      funext m
      rw [pow_add]
      ring
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hL0 hL1]
    field_simp [sub_ne_zero.mpr hL1.ne]
  rw [htsum] at hbound
  simpa [dist_eq_norm] using hbound


lemma tendsto_intervalIntegral_of_dominated
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℕ → ℝ → E} {f : ℝ → E} {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hmeas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioc a b)))
    (hbound : ∀ n : ℕ, ∀ q ∈ Set.Ioc a b, ‖F n q‖ ≤ C)
    (hlim : ∀ q ∈ Set.Ioc a b, Tendsto (fun n : ℕ => F n q) atTop (𝓝 (f q))) :
    Tendsto (fun n : ℕ => ∫ q in a..b, F n q) atTop (𝓝 (∫ q in a..b, f q)) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioc a b)) (F := F) (f := f) (bound := fun _ => C)
    ?_ (MeasureTheory.integrableOn_const) ?_ ?_
  · intro n
    exact hmeas n
  · intro n
    exact ae_restrict_of_forall_mem measurableSet_Ioc (fun q hq => hbound n q hq)
  · exact ae_restrict_of_forall_mem measurableSet_Ioc (fun q hq => hlim q hq)


lemma tendsto_clm_comp {A : ℕ → Phase →L[ℝ] Pos} {A₀ : Phase →L[ℝ] Pos}
    {B : ℕ → Phase →L[ℝ] Phase} {B₀ : Phase →L[ℝ] Phase}
    (hA : Tendsto A atTop (𝓝 A₀)) (hB : Tendsto B atTop (𝓝 B₀)) :
    Tendsto (fun t : ℕ => (A t).comp (B t)) atTop (𝓝 (A₀.comp B₀)) := by
  have hcont : Continuous (fun p : (Phase →L[ℝ] Pos) × (Phase →L[ℝ] Phase) =>
      (p.1).comp p.2) := by fun_prop
  have hpair := Tendsto.prodMk_nhds hA hB
  have hcomp := (hcont.tendsto (A₀, B₀)).comp hpair
  simpa [Function.comp_def] using hcomp


set_option maxHeartbeats 790000 in

lemma tendsto_integral_comp_fderivQ
    {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1)
    {lval : ℝ} (hlpos : 0 < lval) (hlh : lval ≤ signH row N)
    (hQ : PredictionScaledForceDerivInput α χ row N lval 1)
    {γ : ℕ → ℝ → Phase → Phase} {B : ℝ → Phase}
    {Slim : ℝ → Phase → Phase} {Jlim : ℝ → Phase → (Phase →L[ℝ] Phase)}
    {D1 : ℝ} (hD1 : 0 ≤ D1)
    (hSlim : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      Tendsto (fun t : ℕ => scaledPath (signBPrime row N) (signH row N) (γ t) q z) atTop (𝓝 (Slim q z)))
    (hJlim : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      Tendsto (fun t : ℕ => fderiv ℝ (scaledPath (signBPrime row N) (signH row N) (γ t) q) z)
        atTop (𝓝 (Jlim q z)))
    (hJbound : ∀ t : ℕ, ∀ q ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N) (γ t) q) z‖ ≤ D1)
    (hScont : ∀ t : ℕ, ∀ z : Phase,
      ContinuousOn (fun q : ℝ => scaledPath (signBPrime row N) (signH row N) (γ t) q z)
        (Set.Icc (0 : ℝ) (signH row N)))
    (hJcont : ∀ t : ℕ, ∀ z : Phase,
      ContinuousOn (fun q : ℝ => fderiv ℝ (scaledPath (signBPrime row N) (signH row N) (γ t) q) z)
        (Set.Icc (0 : ℝ) (signH row N)))
    (hBcont : ContinuousOn (fun q : ℝ => B q) (Set.Icc (0 : ℝ) (signH row N)))
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) (z : Phase) :
    Tendsto (fun t : ℕ => ∫ q in (0 : ℝ)..u,
        (fderiv ℝ (fun p : Phase => scaledPredictionQ α χ row N lval
            (signBPrime row N) (signH row N) p)
          (scaledRelativePath (signBPrime row N) (signH row N)
            (γ t) (fun r _ => B r) q (z, 0))).comp
        (fderiv ℝ (scaledPath (signBPrime row N) (signH row N) (γ t) q) z))
      atTop (𝓝 (∫ q in (0 : ℝ)..u,
        (fderiv ℝ (fun p : Phase => scaledPredictionQ α χ row N lval
            (signBPrime row N) (signH row N) p)
          (Slim q z - scalePhase (signBPrime row N) (signH row N) (B q))).comp
        (Jlim q z))) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let Q : Phase → Pos := fun p => scaledPredictionQ α χ row N lval b h p
  have hhpos : 0 < h := signH_pos'' row hN
  have hQcd : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_scaledPredictionQ' hχ row N hN hlpos
  have hdfQ : Continuous (fderiv ℝ Q) := hQcd.continuous_fderiv (by simp)
  let Mbar0 : ℝ := 1 + max 1 (lval ^ (-(3 - (row.d : ℝ))))
  have hMbar0 : 0 ≤ Mbar0 := by
    dsimp [Mbar0]
    have h1 : (0 : ℝ) ≤ lval ^ (-(3 - (row.d : ℝ))) := Real.rpow_nonneg hlpos.le _
    positivity
  have hderivQ : ∀ p : Phase, ‖fderiv ℝ Q p‖ ≤ hQ.C 1 * h * Mbar0 := by
    intro p
    have hq := hQ.deriv 1 le_rfl le_rfl p
    rw [norm_iteratedFDeriv_one] at hq
    have hpow : (signBPrime row N / lval) ^ (1 - 1 : ℕ) = 1 := by rw [pow_zero]
    rw [hpow, mul_one] at hq
    have hM : predictionMScaled row N lval b h p ≤ Mbar0 := by
      dsimp [Mbar0]
      exact predictionMScaled_le_Mbar row hd hN hlpos hlh b h p
    exact hq.trans (mul_le_mul_of_nonneg_left hM
      (mul_nonneg (hQ.C_nonneg 1) hhpos.le))
  let Cbound : ℝ := hQ.C 1 * h * Mbar0 * D1
  have hCbound0 : 0 ≤ Cbound := by
    have hC : 0 ≤ hQ.C 1 := hQ.C_nonneg 1
    dsimp [Cbound]
    positivity
  have hcontF : ∀ t : ℕ, ContinuousOn (fun q : ℝ =>
      (fderiv ℝ Q (scaledRelativePath b h (γ t) (fun r _ => B r) q (z, 0))).comp
        (fderiv ℝ (scaledPath b h (γ t) q) z)) (Set.Icc (0 : ℝ) u) := by
    intro t
    have hrel : ContinuousOn (fun q : ℝ =>
        scaledRelativePath b h (γ t) (fun r _ => B r) q (z, 0)) (Set.Icc (0 : ℝ) h) := by
      have h2 : ContinuousOn (fun q : ℝ => scalePhase b h (B q)) (Set.Icc (0 : ℝ) h) :=
        (continuous_scalePhase b h).comp_continuousOn hBcont
      have hsub := (hScont t z).sub h2
      convert hsub using 1
      funext q
      simp [scaledRelativePath, scaledPath_const_apply, b, h]
    have hA : ContinuousOn (fun q : ℝ =>
        fderiv ℝ Q (scaledRelativePath b h (γ t) (fun r _ => B r) q (z, 0)))
        (Set.Icc (0 : ℝ) h) := hdfQ.comp_continuousOn hrel
    have hcomp := hA.clm_comp (hJcont t z)
    exact hcomp.mono (fun q hq => ⟨hq.1, le_trans hq.2 hu.2⟩)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun q : ℝ =>
      (fderiv ℝ Q (scaledRelativePath b h (γ n) (fun r _ => B r) q (z, 0))).comp
        (fderiv ℝ (scaledPath b h (γ n) q) z)) (volume.restrict (Set.Ioc (0 : ℝ) u)) := by
    intro n
    refine ((hcontF n).mono ?_).aestronglyMeasurable measurableSet_Ioc
    intro q hq
    exact ⟨le_of_lt hq.1, hq.2⟩
  have hbound : ∀ n : ℕ, ∀ q ∈ Set.Ioc (0 : ℝ) u,
      ‖(fderiv ℝ Q (scaledRelativePath b h (γ n) (fun r _ => B r) q (z, 0))).comp
        (fderiv ℝ (scaledPath b h (γ n) q) z)‖ ≤ Cbound := by
    intro n q hq
    have hqIcc : q ∈ Set.Icc (0 : ℝ) h := ⟨le_of_lt hq.1, le_trans hq.2 hu.2⟩
    have hcomp := ContinuousLinearMap.opNorm_comp_le
      (fderiv ℝ Q (scaledRelativePath b h (γ n) (fun r _ => B r) q (z, 0)))
      (fderiv ℝ (scaledPath b h (γ n) q) z)
    have h1 := hderivQ (scaledRelativePath b h (γ n) (fun r _ => B r) q (z, 0))
    have h2 := hJbound n q hqIcc z
    calc ‖(fderiv ℝ Q (scaledRelativePath b h (γ n) (fun r _ => B r) q (z, 0))).comp
          (fderiv ℝ (scaledPath b h (γ n) q) z)‖
        ≤ ‖fderiv ℝ Q (scaledRelativePath b h (γ n) (fun r _ => B r) q (z, 0))‖ *
            ‖fderiv ℝ (scaledPath b h (γ n) q) z‖ := hcomp
      _ ≤ (hQ.C 1 * h * Mbar0) * D1 :=
          mul_le_mul h1 h2 (norm_nonneg _)
            (mul_nonneg (mul_nonneg (hQ.C_nonneg 1) hhpos.le) hMbar0)
      _ = Cbound := by dsimp [Cbound]
  have hlim : ∀ q ∈ Set.Ioc (0 : ℝ) u, Tendsto (fun n : ℕ =>
      (fderiv ℝ Q (scaledRelativePath b h (γ n) (fun r _ => B r) q (z, 0))).comp
        (fderiv ℝ (scaledPath b h (γ n) q) z)) atTop
      (𝓝 ((fderiv ℝ Q (Slim q z - scalePhase b h (B q))).comp (Jlim q z))) := by
    intro q hq
    have hqIcc : q ∈ Set.Icc (0 : ℝ) h := ⟨le_of_lt hq.1, le_trans hq.2 hu.2⟩
    have hrel_lim : Tendsto (fun n : ℕ =>
        scaledRelativePath b h (γ n) (fun r _ => B r) q (z, 0)) atTop
        (𝓝 (Slim q z - scalePhase b h (B q))) := by
      have h1 := hSlim q hqIcc z
      have hfun : (fun n : ℕ => scaledRelativePath b h (γ n) (fun r _ => B r) q (z, 0)) =
          fun n => scaledPath b h (γ n) q z - scalePhase b h (B q) := by
        funext n
        simp [scaledRelativePath, scaledPath_const_apply, b, h]
      rw [hfun]
      simpa using h1.sub tendsto_const_nhds
    have hDQ := (hdfQ.tendsto (Slim q z - scalePhase b h (B q))).comp hrel_lim
    have hJ := hJlim q hqIcc z
    exact tendsto_clm_comp hDQ hJ
  exact tendsto_intervalIntegral_of_dominated hu.1 hCbound0 hmeas hbound hlim


end RieszChaos

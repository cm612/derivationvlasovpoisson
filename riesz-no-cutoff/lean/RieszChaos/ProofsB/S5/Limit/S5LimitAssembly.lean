module

public import RieszChaos.ProofsB.S5.Limit.S5LimitVariational

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace Matrix Interval

namespace RieszChaos

set_option maxHeartbeats 790000 in
lemma exists_geometric_limit_family {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {h K L : ℝ} (hK : 0 ≤ K) (hL0 : 0 ≤ L) (hL1 : L < 1)
    {F : ℕ → ℝ → Phase → E}
    (hgeom : ∀ t : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
      ‖F (t + 1) r z - F t r z‖ ≤ K * L ^ t)
    (hcont : ∀ t : ℕ, ∀ z : Phase,
      ContinuousOn (fun q : ℝ => F t q z) (Set.Icc (0 : ℝ) h)) :
    ∃ Flim : ℝ → Phase → E,
      (∀ r ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
        Tendsto (fun t : ℕ => F t r z) atTop (𝓝 (Flim r z))) ∧
      (∀ t : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
        ‖F t r z - Flim r z‖ ≤ K * L ^ t / (1 - L)) ∧
      (∀ z : Phase, ContinuousOn (fun q : ℝ => Flim q z) (Set.Icc (0 : ℝ) h)) := by
  let Flim : ℝ → Phase → E := fun r z => atTop.limUnder (fun t : ℕ => F t r z)
  have hlim : ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
      Tendsto (fun t : ℕ => F t r z) atTop (𝓝 (Flim r z)) := by
    intro r hr z
    have hEx : ∃ a : E, Tendsto (fun t : ℕ => F t r z) atTop (𝓝 a) := by
      obtain ⟨a, ha, _⟩ := exists_tendsto_of_geometric_norm (f := fun t : ℕ => F t r z) hK hL0 hL1 (fun t => hgeom t r hr z)
      exact ⟨a, ha⟩
    exact tendsto_nhds_limUnder hEx
  have htail : ∀ t : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
      ‖F t r z - Flim r z‖ ≤ K * L ^ t / (1 - L) := by
    intro t r hr z
    obtain ⟨a, ha, hbound⟩ :=
      exists_tendsto_of_geometric_norm (f := fun t : ℕ => F t r z) hK hL0 hL1
        (fun t => hgeom t r hr z)
    have hFeq : Flim r z = a := by
      simpa [Flim] using Filter.Tendsto.limUnder_eq ha
    rw [hFeq]
    exact hbound t
  have hunif : ∀ z : Phase,
      TendstoUniformlyOn (fun (t : ℕ) (q : ℝ) => F t q z)
        (fun q : ℝ => Flim q z) atTop (Set.Icc (0 : ℝ) h) := by
    intro z
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hLt : Tendsto (fun t : ℕ => K * L ^ t / (1 - L)) atTop (𝓝 0) := by
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hL0 hL1).const_mul (K / (1 - L))
      have heq : (fun t : ℕ => K / (1 - L) * L ^ t) =
          fun t : ℕ => K * L ^ t / (1 - L) := by
        funext t; ring
      rw [heq] at h0
      simpa using h0
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hLt ε hε
    filter_upwards [Filter.eventually_ge_atTop N] with t ht q hq
    have hb := htail t q hq z
    have hb' : K * L ^ t / (1 - L) < ε := by
      have hdist := hN t ht
      rw [Real.dist_eq, sub_zero] at hdist
      have hnn : 0 ≤ K * L ^ t / (1 - L) := by
        have hLt : 0 ≤ L ^ t := pow_nonneg hL0 t
        have hden : 0 < 1 - L := sub_pos.mpr hL1
        positivity
      rwa [abs_of_nonneg hnn] at hdist
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt hb hb'
  refine ⟨Flim, hlim, htail, ?_⟩
  intro z
  exact (hunif z).continuousOn ((Filter.Eventually.of_forall fun t => hcont t z).frequently)


noncomputable def predictionDelta (row : ScalesRow) : ℝ :=
  predictionA0 row - predictionA1 row - 3 * predictionKappa


lemma predictionDelta_pos (row : ScalesRow) (hrow : IsSignScaleRow row) :
    0 < predictionDelta row :=
  predictionContractionDelta_pos row hrow

set_option maxHeartbeats 790000 in

lemma final_one_particle_limit
    {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (i j start : Fin N)
    (Z : Config N) (hstart : start = i ∨ start = j)
    (hQ : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (h₁ : ∀ t : ℕ, ScaledPathDerivInput (signBPrime row N) (signH row N)
      (signB row N) (testedFamily α χ row Φ n s N i j start Z t) 1)
    (hScont : ∀ t : ℕ, ∀ z : Phase, ContinuousOn (fun q : ℝ =>
      scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) q z)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hJcont : ∀ t : ℕ, ∀ z : Phase, ContinuousOn (fun q : ℝ =>
      fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) q) z)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hBcont : ∀ k : Fin N, ContinuousOn (fun q : ℝ =>
      backgroundPath α χ row Φ n s N i j n k q Z) (Set.Icc (0 : ℝ) (signH row N)))
    (hzero : ∀ t : ℕ, ∀ z : Phase,
      scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) 0 z = z)
    {D1 Kp Kj L : ℝ} (hD1 : 0 ≤ D1) (hKp : 0 ≤ Kp) (hKj : 0 ≤ Kj)
    (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hJbound : ∀ t : ℕ, ∀ q ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) q) z‖ ≤ D1)
    (hpath_geom : ∀ t : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z (t + 1)) r z -
        scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z t) r z‖ ≤ Kp * L ^ t)
    (hJ_geom : ∀ t : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z (t + 1)) r) z -
          fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z t) r) z‖ ≤ Kj * L ^ t) :
    ∃ Slim : ℝ → Phase → Phase,
    ∃ Jlim : ℝ → Phase → (Phase →L[ℝ] Phase),
      (∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
        Tendsto (fun t : ℕ => scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z t) r z) atTop (𝓝 (Slim r z))) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
        Tendsto (fun t : ℕ => fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z t) r) z) atTop (𝓝 (Jlim r z))) ∧
      (∀ t : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
        ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
            (testedFamily α χ row Φ n s N i j start Z t) r) z - Jlim r z‖ ≤
          Kj * L ^ t / (1 - L)) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) (signH row N), ∀ z : Phase,
        ∀ ia ib : Sum (Fin 3) (Fin 3),
        HasDerivAt (fun q : ℝ => clmMatrix (Jlim q z) ia ib)
          (((scaledVarMatrix (α := α) (χ := χ) (row := row) (N := N)
              (lval := signB row N) (b := signBPrime row N) (h := signH row N)
              (S := predictionIndexSet i j)
              (fun k => fun q => backgroundPath α χ row Φ n s N i j n k q Z)
              Slim r z) * clmMatrix (Jlim r z)) ia ib) r) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) (signH row N), ∀ z : Phase,
        (scaledVarMatrix (α := α) (χ := χ) (row := row) (N := N)
            (lval := signB row N) (b := signBPrime row N) (h := signH row N)
            (S := predictionIndexSet i j)
            (fun k => fun q => backgroundPath α χ row Φ n s N i j n k q Z)
            Slim r z).trace = 0) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
        (clmMatrix (Jlim r z)).det = 1) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hhpos : 0 < h := signH_pos'' row hN
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hlpos : 0 < signB row N := signB_pos' row hN
  have hlh : signB row N ≤ h := (signBPrime_le_signB_le_signH row hrow hN).2
  let Sfam : ℕ → ℝ → Phase → Phase := fun t r z =>
    scaledPath b h (testedFamily α χ row Φ n s N i j start Z t) r z
  let Jfam : ℕ → ℝ → Phase → (Phase →L[ℝ] Phase) := fun t r z =>
    fderiv ℝ (scaledPath b h (testedFamily α χ row Φ n s N i j start Z t) r) z
  have hSgeom : ∀ t : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
      ‖Sfam (t + 1) r z - Sfam t r z‖ ≤ Kp * L ^ t := by
    intro t r hr z
    simpa [Sfam, b, h] using hpath_geom t r hr z
  have hJgeom : ∀ t : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
      ‖Jfam (t + 1) r z - Jfam t r z‖ ≤ Kj * L ^ t := by
    intro t r hr z
    simpa [Jfam, b, h] using hJ_geom t r hr z
  have hScont' : ∀ t : ℕ, ∀ z : Phase,
      ContinuousOn (fun q : ℝ => Sfam t q z) (Set.Icc (0 : ℝ) h) := by
    intro t z; simpa [Sfam, b, h] using hScont t z
  have hJcont' : ∀ t : ℕ, ∀ z : Phase,
      ContinuousOn (fun q : ℝ => Jfam t q z) (Set.Icc (0 : ℝ) h) := by
    intro t z; simpa [Jfam, b, h] using hJcont t z
  obtain ⟨Slim, hSlim_tend, hSlim_tail, hSlim_cont⟩ :=
    exists_geometric_limit_family (E := Phase) (h := h) hKp hL0 hL1 hSgeom hScont'
  obtain ⟨Jlim, hJlim_tend, hJlim_tail, hJlim_cont⟩ :=
    exists_geometric_limit_family (E := Phase →L[ℝ] Phase) (h := h) hKj hL0 hL1 hJgeom hJcont'
  -- limit integral equation
  have hIntEq : ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
      Jlim r z = freeScaledCLM h r +
        ∑ k ∈ predictionIndexSet i j,
          JSummandUpdateLim (α := α) (χ := χ) (row := row) (N := N)
            (lval := signB row N) (b := b) (h := h) Slim Jlim
            (fun q => backgroundPath α χ row Φ n s N i j n k q Z) r z := by
    intro r hr z
    have hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1 := by
      simpa [b, h] using hQ
    have h₁' : ∀ t : ℕ, ScaledPathDerivInput b h (signB row N)
        (testedFamily α χ row Φ n s N i j start Z t) 1 := by
      intro t; simpa [b, h] using h₁ t
    have hSlim' : ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
        Tendsto (fun t : ℕ => scaledPath b h
          (testedFamily α χ row Φ n s N i j start Z t) r z) atTop (𝓝 (Slim r z)) := by
      intro r hr z; simpa [Sfam, b, h] using hSlim_tend r hr z
    have hJlim' : ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
        Tendsto (fun t : ℕ => fderiv ℝ (scaledPath b h
          (testedFamily α χ row Φ n s N i j start Z t) r) z) atTop (𝓝 (Jlim r z)) := by
      intro r hr z; simpa [Jfam, b, h] using hJlim_tend r hr z
    have hJbound' : ∀ t : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
        ‖fderiv ℝ (scaledPath b h
          (testedFamily α χ row Φ n s N i j start Z t) r) z‖ ≤ D1 := by
      intro t r hr z; simpa [b, h] using hJbound t r hr z
    have hScont'' : ∀ t : ℕ, ∀ z : Phase, ContinuousOn (fun q : ℝ =>
        scaledPath b h (testedFamily α χ row Φ n s N i j start Z t) q z)
        (Set.Icc (0 : ℝ) h) := by
      intro t z; simpa [b, h] using hScont t z
    have hJcont'' : ∀ t : ℕ, ∀ z : Phase, ContinuousOn (fun q : ℝ =>
        fderiv ℝ (scaledPath b h (testedFamily α χ row Φ n s N i j start Z t) q) z)
        (Set.Icc (0 : ℝ) h) := by
      intro t z; simpa [b, h] using hJcont t z
    have hBcont' : ∀ k : Fin N, ContinuousOn (fun q : ℝ =>
        backgroundPath α χ row Φ n s N i j n k q Z) (Set.Icc (0 : ℝ) h) := by
      intro k; simpa [h] using hBcont k
    exact limit_J_integral_eq (α := α) (χ := χ) hχ (row := row) (N := N) hN hrow hd
      Φ n s i j start Z hstart hQ0 h₁' hScont'' hJcont'' hBcont' hD1 hSlim' hJlim' hJbound'
      hr z
  -- continuity of the integrand family G_k
  let Qfun : Phase → Pos := fun p => scaledPredictionQ α χ row N (signB row N) b h p
  have hQcd : ContDiff ℝ (⊤ : ℕ∞) Qfun := contDiff_scaledPredictionQ' hχ row N hN hlpos
  have hdfQ : Continuous (fderiv ℝ Qfun) := hQcd.continuous_fderiv (by simp)
  have hGcont : ∀ z : Phase, ∀ k ∈ predictionIndexSet i j, ContinuousOn (fun u : ℝ =>
      (fderiv ℝ Qfun (Slim u z - scalePhase b h
          (backgroundPath α χ row Φ n s N i j n k u Z))).comp (Jlim u z))
      (Set.Icc (0 : ℝ) h) := by
    intro z k hk
    have h1 : ContinuousOn (fun u : ℝ => Slim u z) (Set.Icc (0 : ℝ) h) :=
      hSlim_cont z
    have h2 : ContinuousOn (fun u : ℝ => scalePhase b h
        (backgroundPath α χ row Φ n s N i j n k u Z)) (Set.Icc (0 : ℝ) h) :=
      (continuous_scalePhase b h).comp_continuousOn (by simpa [h] using hBcont k)
    have hrel : ContinuousOn (fun u : ℝ => Slim u z - scalePhase b h
        (backgroundPath α χ row Φ n s N i j n k u Z)) (Set.Icc (0 : ℝ) h) :=
      h1.sub h2
    have hA : ContinuousOn (fun u : ℝ => fderiv ℝ Qfun (Slim u z - scalePhase b h
        (backgroundPath α χ row Φ n s N i j n k u Z))) (Set.Icc (0 : ℝ) h) :=
      hdfQ.comp_continuousOn hrel
    exact hA.clm_comp (hJlim_cont z)
  let Aclm : ℝ → Phase → (Phase →L[ℝ] Phase) := fun tau z =>
    ((((h)⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ Pos Pos).prod
      (∑ k ∈ predictionIndexSet i j, ((N : ℝ)⁻¹) • fderiv ℝ Qfun
        (Slim tau z - scalePhase b h
          (backgroundPath α χ row Φ n s N i j n k tau Z))))
  -- variational equation at CLM level
  have hVar : ∀ u ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
      HasDerivWithinAt (fun r : ℝ => Jlim r z) ((Aclm u z).comp (Jlim u z))
        (Set.Icc (0 : ℝ) h) u := by
    intro u hu z
    have h0 := hasDerivWithinAt_Jlim_integral (α := α) (χ := χ) (row := row) (N := N)
      (lval := signB row N) (b := b) (h := h) (S := predictionIndexSet i j)
      (B := fun k => fun q => backgroundPath α χ row Φ n s N i j n k q Z)
      (Slim := Slim) (Jlim := Jlim) hhpos (by
        intro r hr z'
        have h := hIntEq r hr z'
        simpa [Qfun] using h) (by simpa [Qfun] using hGcont) hu z
    simpa [Aclm, Qfun] using h0
  refine ⟨Slim, Jlim, hSlim_tend, hJlim_tend, hJlim_tail, ?_, ?_, ?_⟩
  · intro r hr z ia ib
    have hder := hVar r ⟨hr.1.le, hr.2.le⟩ z
    have hderAt : HasDerivAt (fun q : ℝ => Jlim q z) ((Aclm r z).comp (Jlim r z)) r :=
      hder.hasDerivAt (Icc_mem_nhds hr.1 hr.2)
    have hentry := clmMatrix_deriv_entry (hderAt.hasDerivWithinAt (s := Set.Icc (0 : ℝ) h)) ia ib
    rw [clmMatrix_comp] at hentry
    have hentryAt := hentry.hasDerivAt (Icc_mem_nhds hr.1 hr.2)
    have hAeq : clmMatrix (Aclm r z) = scaledVarMatrix (α := α) (χ := χ) (row := row)
        (N := N) (lval := signB row N) (b := b) (h := h) (S := predictionIndexSet i j)
        (fun k => fun q => backgroundPath α χ row Φ n s N i j n k q Z) Slim r z := rfl
    rw [hAeq] at hentryAt
    simpa [Qfun, b, h] using hentryAt
  · intro r hr z
    have htr := trace_scaledVarMatrix_zero (α := α) (χ := χ) (S := predictionIndexSet i j)
      hχ row hN hlpos hbpos.ne' hhpos.ne'
      (fun k => fun q => backgroundPath α χ row Φ n s N i j n k q Z) Slim r z
    simpa [b, h] using htr
  · intro r hr z
    let JMat : ℝ → Matrix (Sum (Fin 3) (Fin 3)) (Sum (Fin 3) (Fin 3)) ℝ :=
      fun tau => clmMatrix (Jlim tau z)
    let AMat : ℝ → Matrix (Sum (Fin 3) (Fin 3)) (Sum (Fin 3) (Fin 3)) ℝ :=
      fun tau => scaledVarMatrix (α := α) (χ := χ) (row := row) (N := N)
        (lval := signB row N) (b := signBPrime row N) (h := signH row N)
        (S := predictionIndexSet i j)
        (fun k => fun q => backgroundPath α χ row Φ n s N i j n k q Z) Slim tau z
    have hJ0 : JMat 0 = 1 := by
      have hconst : Tendsto (fun t : ℕ => Jfam t 0 z) atTop
          (𝓝 (ContinuousLinearMap.id ℝ Phase)) := by
        have heq : (fun t : ℕ => Jfam t 0 z) =
            fun _ : ℕ => ContinuousLinearMap.id ℝ Phase := by
          funext t
          have hfun : scaledPath b h
              (testedFamily α χ row Φ n s N i j start Z t) 0 = id := by
            funext z'
            simpa [b, h] using hzero t z'
          simp [Jfam, hfun]
        rw [heq]
        exact tendsto_const_nhds
      have hlim0 : Jlim 0 z = ContinuousLinearMap.id ℝ Phase :=
        tendsto_nhds_unique (hJlim_tend 0 ⟨le_rfl, hhpos.le⟩ z) hconst
      change clmMatrix (Jlim 0 z) = 1
      rw [hlim0, clmMatrix_id]
    have hJcont_mat : ∀ ia ib : Sum (Fin 3) (Fin 3),
        ContinuousOn (fun tau : ℝ => JMat tau ia ib) (Set.Icc 0 h) :=
      fun ia ib => continuousOn_clmMatrix_entry (hJlim_cont z) ia ib
    have hJderiv_mat : ∀ tau ∈ Set.Ioo (0 : ℝ) h, ∀ ia ib : Sum (Fin 3) (Fin 3),
        HasDerivAt (fun q : ℝ => JMat q ia ib) ((AMat tau * JMat tau) ia ib) tau := by
      intro tau htau ia ib
      have hder := hVar tau ⟨htau.1.le, htau.2.le⟩ z
      have hderAt : HasDerivAt (fun q : ℝ => Jlim q z) ((Aclm tau z).comp (Jlim tau z)) tau :=
        hder.hasDerivAt (Icc_mem_nhds htau.1 htau.2)
      have hentry := clmMatrix_deriv_entry
        (hderAt.hasDerivWithinAt (s := Set.Icc (0 : ℝ) h)) ia ib
      rw [clmMatrix_comp] at hentry
      have hentryAt := hentry.hasDerivAt (Icc_mem_nhds htau.1 htau.2)
      have hAeq : clmMatrix (Aclm tau z) = AMat tau := rfl
      rw [hAeq] at hentryAt
      simpa [JMat, b, h] using hentryAt
    have htrace_mat : ∀ tau ∈ Set.Ioo (0 : ℝ) h, (AMat tau).trace = 0 := by
      intro tau htau
      have htr := trace_scaledVarMatrix_zero (α := α) (χ := χ)
        (S := predictionIndexSet i j) hχ row hN hlpos hbpos.ne' hhpos.ne'
        (fun k => fun q => backgroundPath α χ row Φ n s N i j n k q Z) Slim tau z
      simpa [AMat, b, h] using htr
    exact det_eq_one_of_trace_zero_flow_Ioo (J := JMat) (A := AMat)
      hhpos.le hJ0 hJcont_mat hJderiv_mat htrace_mat r hr


end RieszChaos

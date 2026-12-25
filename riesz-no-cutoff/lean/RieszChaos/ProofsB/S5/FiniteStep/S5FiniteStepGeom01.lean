module

public import RieszChaos.ProofsB.S5.Limit.S5LimitDetBound
public import RieszChaos.ProofsB.S5.Base.S5BaseUpdate
public import RieszChaos.ProofsB.S4.S4S1First
public import RieszChaos.ProofsB.S5.Regularity.S5CharacteristicRegularity
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepDeriv

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-- Continuity in time of the unscaled tested-family path at any initial phase. -/
lemma continuousOn_testedFamily_apply
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (Z : Config N) (t : ℕ) (w : Phase) :
    ContinuousOn (fun r : ℝ =>
      testedFamily α χ row Φ n s N i j start Z t r w)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hbne : b ≠ 0 := (signBPrime_pos' row hN).ne'
  have hhne : h ≠ 0 := (signH_pos'' row hN).ne'
  have hsc := continuousOn_scaledPath_testedFamily (Φ := Φ) hΦ hχ hrow hN hs hT
    n i j start Z t (scalePhase b h w)
  have hunc := (continuous_unscalePhase b h).comp_continuousOn hsc
  refine hunc.congr ?_
  intro r hr
  simp only [Function.comp_apply]
  have hw : unscalePhase b h (scalePhase b h w) = w :=
    unscalePhase_scalePhase hbne hhne w
  have hfun : scaledPath b h (testedFamily α χ row Φ n s N i j start Z t) r
      (scalePhase b h w) =
      scalePhase b h (testedFamily α χ row Φ n s N i j start Z t r w) := by
    simp [scaledPath, hw, b, h]
  rw [hfun, unscalePhase_scalePhase hbne hhne]

/-- Continuity in `r` of `freeScaledCLM`. -/
lemma continuousOn_freeScaledCLM (h : ℝ) :
    ContinuousOn (fun r : ℝ => freeScaledCLM h r) (Set.Icc (0 : ℝ) 1) := by
  let fstCLM : Phase →L[ℝ] Pos := ContinuousLinearMap.fst ℝ Pos Pos
  let sndCLM : Phase →L[ℝ] Pos := ContinuousLinearMap.snd ℝ Pos Pos
  have hlin : ContinuousOn (fun r : ℝ => fstCLM + (r / h) • sndCLM) (Set.Icc (0 : ℝ) 1) := by
    have h1 : Continuous (fun r : ℝ => (r / h) • sndCLM) := by fun_prop
    exact (continuous_const.add h1).continuousOn
  have hpair : ContinuousOn (fun r : ℝ => (fstCLM + (r / h) • sndCLM, sndCLM))
      (Set.Icc (0 : ℝ) 1) := hlin.prodMk continuousOn_const
  have hcont := (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp_continuousOn hpair
  change ContinuousOn (fun r : ℝ => (fstCLM + (r / h) • sndCLM).prod sndCLM) _
  exact hcont

/-- One-step propagation of the order-one derivative input and of the
continuity of the spatial derivative for the tested family. -/
lemma testedFamily_step_inputs
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (Z : Config N)
    (hstart : start = i ∨ start = j)
    (hQ : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    {t : ℕ}
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) (signB row N)
      (testedFamily α χ row Φ n s N i j start Z t) 1)
    (hJcont : ∀ z : Phase, ContinuousOn (fun q : ℝ =>
      fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) q) z)
      (Set.Icc (0 : ℝ) (signH row N))) :
    ∃ _h' : ScaledPathDerivInput (signBPrime row N) (signH row N) (signB row N)
      (testedFamily α χ row Φ n s N i j start Z (t + 1)) 1,
      ∀ z : Phase, ContinuousOn (fun q : ℝ =>
      fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z (t + 1)) q) z)
      (Set.Icc (0 : ℝ) (signH row N)) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let lval : ℝ := signB row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  have hlpos : 0 < lval := signB_pos' row hN
  have hlh : lval ≤ signH row N := (signBPrime_le_signB_le_signH row hrow hN).2
  have hlval : lval = signB row N ∨ lval = signBPrime row N := Or.inl rfl
  have hScont : ∀ u : ℕ, ∀ z : Phase, ContinuousOn (fun q : ℝ =>
      scaledPath b h (testedFamily α χ row Φ n s N i j start Z u) q z)
      (Set.Icc (0 : ℝ) (signH row N)) :=
    continuousOn_scaledPath_testedFamily (Φ := Φ) hΦ hχ hrow hN hs hT n i j start Z
  have hBcont : ∀ k : Fin N, ContinuousOn (fun q : ℝ =>
      backgroundPath α χ row Φ n s N i j n k q Z)
      (Set.Icc (0 : ℝ) (signH row N)) :=
    continuousOn_backgroundPath_final (Φ := Φ) hΦ hχ hrow hN hs hT n i j Z
  let S : Finset (Fin N) := predictionIndexSet i j
  let B : Fin N → ℝ → Phase := fun k q =>
    backgroundPath α χ row Φ n s N i j n k q Z
  let w₂ : Fin N → Phase := fun k => scalePhase b h (Z k)
  have hw₂ : ∀ k ∈ S, unscalePhase b h (w₂ k) = Z k := by
    intro k _
    exact unscalePhase_scalePhase hbpos.ne' hhpos.ne' (Z k)
  let Qs : ContDiff ℝ (1 : ℕ∞) (fun q : Phase =>
      scaledPredictionQ α χ row N lval b h q) :=
    contDiff_scaledPredictionQ_of_le (α := α) (row := row) hχ hN hlpos b h 1
  have hQmeasAll : ∀ k ∈ S, ∀ m, m ≤ 1 → ∀ w : Phase × Phase,
      ContinuousOn (fun q : ℝ =>
        iteratedFDeriv ℝ m
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval b h
              (scaledRelativePath b h (testedFamily α χ row Φ n s N i j start Z t)
                (fun q _ => B k q) q w')) w)
        (Set.Icc (0 : ℝ) (signH row N)) := by
    intro k _ m hm w
    exact continuousOn_iteratedFDeriv_scaledPredictionQ_gen_one
      (α := α) (χ := χ) (row := row) (N := N) (lval := lval) (b := b) (h := h)
      hχ hN hlpos (hScont t) h₁.contDiff hJcont (hBcont k) w m hm
  have hMcompAll : ∀ k ∈ S, ∀ z : Phase,
      MajorantComparable row N lval b h
        (1 + max 1 (lval ^ (-(3 - (row.d : ℝ))))) Φ
        (testedFamily α χ row Φ n s N i j start Z t)
        (fun q _ => B k q) s (z, w₂ k) := by
    intro k _ z
    exact majorantComparable_global (row := row) hd hN hlpos hlh
      (testedFamily α χ row Φ n s N i j start Z t)
      (fun q _ => B k q) s (z, w₂ k)
  have hMcompAll' : ∀ k ∈ S, ∀ z : Phase,
      MajorantComparable row N lval b h
        (1 + max 1 (lval ^ (-(3 - (row.d : ℝ))))) Φ
        (testedFamily α χ row Φ n s N i j start Z t)
        (fun q _ => B k q) s (z, w₂ k) := hMcompAll
  have hMcontAll : ∀ k ∈ S, ∀ z : Phase,
      ContinuousOn (fun q : ℝ => predictionMAt row N lval Φ s q
        (unscalePhase b h z) (unscalePhase b h (w₂ k)))
        (Set.Icc (0 : ℝ) (signH row N)) := by
    intro k _ z
    exact continuousOn_predictionMAt_all hΦ hs hT hhle row N lval hN hlpos
      (unscalePhase b h z) (unscalePhase b h (w₂ k))
  have hVcontDiffAll : ∀ k ∈ S, ∀ r ∈ Set.Icc (0 : ℝ) h,
      ContDiff ℝ (1 : ℕ∞)
        (fun w : Phase × Phase =>
          scaledVelocitySummand α χ row N lval b h
            (testedFamily α χ row Φ n s N i j start Z t)
            (fun q _ => B k q) r w) := by
    intro k hk r hr
    exact contDiff_scaledVelocitySummand (j := 1) (by norm_num)
      hα hχ hrow hd hN hlval hlh hQ h₁
      (scaledPathDerivInput_const (B k) b h lval 1)
      Qs (hQmeasAll k hk) hr
  have hVmeasAll : ∀ k ∈ S, ∀ m, m ≤ 1 → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ m
          (fun w' : Phase × Phase =>
            scaledVelocitySummand α χ row N lval b h
              (testedFamily α χ row Φ n s N i j start Z t)
              (fun q _ => B k q) r w') w)
        (Set.Icc (0 : ℝ) (signH row N)) := by
    intro k hk m hm w
    exact continuousOn_iteratedFDeriv_scaledVelocitySummand (j := 1) (by norm_num)
      hα hχ hrow hd hN hlval hlh hQ h₁
      (scaledPathDerivInput_const (B k) b h lval 1)
      Qs (hQmeasAll k hk) hm w
  have hQcontAll : ∀ z : Phase, ∀ k ∈ S,
      ContinuousOn (fun r : ℝ => predictionQ α χ row N lval
        (position (testedFamily α χ row Φ n s N i j start Z t r
          (unscalePhase b h z) - B k r))
        (velocity (testedFamily α χ row Φ n s N i j start Z t r
          (unscalePhase b h z) - B k r)))
        (Set.Icc (0 : ℝ) (signH row N)) := by
    intro z k hk
    exact continuousOn_predictionQ_sub_paths hχ
      (continuousOn_testedFamily_apply (Φ := Φ) hΦ hχ hrow hN hs hT
        n i j start Z t (unscalePhase b h z))
      (hBcont k)
  let R : ℕ → ℝ := rowBoundUniform hQ h₁ S
  have hRnonneg : ∀ m, 0 ≤ R m :=
    rowBoundUniform_nonneg hN hlpos hQ h₁ S
  have hRow : ∀ m (hm1 : 1 ≤ m) (hmj : m ≤ 1) (z : Phase),
      (∑ k ∈ S,
        predictionLinkConstant (forceDerivRestrict hQ hmj) (pathDerivRestrict h₁ hmj)
          (scaledPathDerivInput_const (B k) b h lval m) *
        predictionHAt row N lval Φ s
          (unscalePhase b h z) (unscalePhase b h (w₂ k))) ≤ R m := by
    intro m hm1 hmj z
    exact rowBound_uniform hΦ hs hT hrow hN hhle hlpos hlh hQ h₁ S w₂ m hm1 hmj z
  have hstep := scaledPathDerivInput_sumUpdate (S := S) (T := T) (f := f) (Φ := Φ)
    (s := s) (j := 1) (by norm_num) hα hχ hrow hd hN hlval hlh
    (testedFamily α χ row Φ n s N i j start Z t) B hQ h₁
    (by
      have hpow : 0 ≤ lval ^ (-(3 - (row.d : ℝ))) := Real.rpow_nonneg hlpos.le _
      positivity)
    w₂ hMcompAll' hMcontAll Qs hQmeasAll hVcontDiffAll hVmeasAll hQcontAll
    R hRnonneg hRow
  have hEq : (fun r z0 => sumUpdatePath S α χ row N lval
      (testedFamily α χ row Φ n s N i j start Z t) B z0 r) =
      testedFamily α χ row Φ n s N i j start Z (t + 1) := by
    funext r z0
    have hsucc := testedFamily_succ α χ row Φ n s N i j start Z (t := t) hstart
    rw [hsucc]
  have h₁' : ScaledPathDerivInput b h lval
      (testedFamily α χ row Φ n s N i j start Z (t + 1)) 1 := by
    simpa [hEq, b, h, lval] using hstep
  refine ⟨h₁', ?_⟩
  -- continuity of the spatial derivative of the successor
  intro z
  have hderiv_eq : ∀ r ∈ Set.Icc (0 : ℝ) h,
      fderiv ℝ (scaledPath b h
        (testedFamily α χ row Φ n s N i j start Z (t + 1)) r) z =
      freeScaledCLM h r +
        ∑ k ∈ S,
          fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := lval) (b := b) (h := h)
            (γ := testedFamily α χ row Φ n s N i j start Z t)
            (B := B k) (w₂ := (0 : Phase)) r z := by
    intro r hr
    have hder := hasFDerivAt_scaledPath_testedFamily_succ (α := α) (χ := χ) hχ
      (row := row) (N := N) hN hrow hd Φ n s i j start Z hstart hQ h₁
      (hScont t) hJcont hBcont hr z
    simpa [b, h, lval, S, B] using hder.fderiv
  have hfree : ContinuousOn (fun r : ℝ => freeScaledCLM h r) (Set.Icc (0 : ℝ) h) := by
    have hc := continuousOn_freeScaledCLM h
    exact hc.mono (by intro r hr; exact ⟨hr.1, le_trans hr.2 hhle⟩)
  have hsum : ContinuousOn (fun r : ℝ =>
      ∑ k ∈ S,
        fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
          (lval := lval) (b := b) (h := h)
          (γ := testedFamily α χ row Φ n s N i j start Z t)
          (B := B k) (w₂ := (0 : Phase)) r z)
      (Set.Icc (0 : ℝ) h) := by
    refine continuousOn_finsetSum S (fun k _ => ?_)
    exact continuousOn_fderivScaledSummandUpdate (α := α) (χ := χ) (row := row)
      (N := N) (lval := lval) (b := b) (h := h) hχ hN hlpos hhpos
      (γ := testedFamily α χ row Φ n s N i j start Z t)
      (B := B k) (w₂ := (0 : Phase)) (hScont t) h₁.contDiff hJcont (hBcont k) z
  have hcont : ContinuousOn (fun r : ℝ =>
      freeScaledCLM h r +
        ∑ k ∈ S,
          fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := lval) (b := b) (h := h)
            (γ := testedFamily α χ row Φ n s N i j start Z t)
            (B := B k) (w₂ := (0 : Phase)) r z)
      (Set.Icc (0 : ℝ) h) := hfree.add hsum
  refine hcont.congr ?_
  intro r hr
  exact hderiv_eq r hr



/-- All tested iterates satisfy the order-one derivative input and the
spatial derivative is continuous in time, on the whole phase. -/
theorem testedFamily_step_inputs_all
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} (hα : IsRieszExponent α) (hχ : SmoothCutoff χ)
    (hf : StrongProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (n : ℕ) (i j start : Fin N) (Z : Config N)
    (hstart : start = i ∨ start = j) :
    ∃ _H : ∀ t : ℕ, ScaledPathDerivInput (signBPrime row N) (signH row N)
        (signB row N) (testedFamily α χ row Φ n s N i j start Z t) 1,
      ∀ t : ℕ, ∀ z : Phase, ContinuousOn (fun q : ℝ =>
        fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
          (testedFamily α χ row Φ n s N i j start Z t) q) z)
        (Set.Icc (0 : ℝ) (signH row N)) := by
  classical
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  have hlpos : 0 < signB row N := signB_pos' row hN
  obtain ⟨hQ⟩ := exists_predictionScaledForceDerivInput_signB (α := α) hα hχ hrow hd hdα hN
  -- base step: the independent characteristic family
  have hfun_eq : testedFamily α χ row Φ n s N i j start Z 0 =
      fun r z => independentPath Φ s r z := by
    funext r z
    exact testedFamily_zero α χ row Φ n s N i j start Z r z
  have h₁₀ : ScaledPathDerivInput b h (signB row N)
      (testedFamily α χ row Φ n s N i j start Z 0) 1 := by
    rw [hfun_eq]
    exact scaledPathDerivInput_independent_of_strongProfile hα hf hΦ (j := 1)
      (by norm_num) hs hbpos hlpos hhle
  have hJ₀ : ∀ z : Phase, ContinuousOn (fun q : ℝ =>
      fderiv ℝ (scaledPath b h
        (testedFamily α χ row Φ n s N i j start Z 0) q) z)
      (Set.Icc (0 : ℝ) h) := by
    intro z
    have hjoint := continuousOn_fderiv_scaledPath_independent (Φ := Φ) hΦ hs hT hhpos hhle b
    have hfixed : ContinuousOn (fun r : ℝ =>
        fderiv ℝ (scaledPath b h (fun r z => independentPath Φ s r z) r) z)
        (Set.Icc (0 : ℝ) h) := by
      have hmap : ContinuousOn (fun r : ℝ => (r, z)) (Set.Icc (0 : ℝ) h) :=
        continuousOn_id.prodMk continuousOn_const
      have hcomp := hjoint.comp hmap (fun r hr => ⟨hr, mem_univ _⟩)
      simpa [Function.comp_def] using hcomp
    have hfun2 : (fun q : ℝ => fderiv ℝ (scaledPath b h
        (testedFamily α χ row Φ n s N i j start Z 0) q) z) =
        fun r : ℝ => fderiv ℝ (scaledPath b h
          (fun r z => independentPath Φ s r z) r) z := by
      funext r
      rw [hfun_eq]
    rw [hfun2]
    exact hfixed
  -- induction
  have hstepExists : ∀ t : ℕ,
      ∃ h₁ : ScaledPathDerivInput b h (signB row N)
        (testedFamily α χ row Φ n s N i j start Z t) 1,
        ∀ z : Phase, ContinuousOn (fun q : ℝ =>
          fderiv ℝ (scaledPath b h
            (testedFamily α χ row Φ n s N i j start Z t) q) z)
          (Set.Icc (0 : ℝ) h) := by
    intro t
    induction t with
    | zero => exact ⟨h₁₀, hJ₀⟩
    | succ t ih =>
        obtain ⟨h₁t, hJt⟩ := ih
        exact testedFamily_step_inputs (α := α) (T := T) (f := f) (Φ := Φ)
          (χ := χ) hα hχ hΦ hrow hd hN hs hT n i j start Z hstart hQ h₁t hJt
  refine ⟨fun t => Classical.choose (hstepExists t), ?_⟩
  intro t z
  exact (Classical.choose_spec (hstepExists t)) z

/-! ## Global derivative bounds for the scaled force -/

/-- Uniform bound for `M^l` in scaled coordinates. -/
noncomputable def predMbar (row : ScalesRow) (_N : ℕ) (lval : ℝ) : ℝ :=
  1 + max 1 (lval ^ (-(3 - (row.d : ℝ))))

lemma predMbar_nonneg (row : ScalesRow) {N : ℕ} {lval : ℝ} (hl : 0 < lval) :
    0 ≤ predMbar row N lval := by
  unfold predMbar
  have h : 0 ≤ lval ^ (-(3 - (row.d : ℝ))) := Real.rpow_nonneg hl.le _
  positivity

/-- Global bound of the first derivative of `scaledPredictionQ` in the phase
variable, from the order-one force input and the global majorant bound. -/
lemma norm_fderiv_scaledPredictionQ_global_le
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    (_hχ : SmoothCutoff χ) (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (hQ : PredictionScaledForceDerivInput α χ row N lval 1) (p : Phase) :
    ‖fderiv ℝ (fun q : Phase =>
        scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q) p‖ ≤
      hQ.C 1 * signH row N * predMbar row N lval := by
  have h1 := hQ.deriv 1 le_rfl le_rfl p
  rw [norm_iteratedFDeriv_one] at h1
  rw [pow_zero, mul_one] at h1
  have hM := predictionMScaled_le_Mbar row hd hN hl hlh
    (signBPrime row N) (signH row N) p
  have hM' : predictionMScaled row N lval (signBPrime row N) (signH row N) p ≤
      predMbar row N lval := by
    simpa [predMbar] using hM
  have hC := hQ.C_nonneg 1
  have hh : 0 ≤ signH row N := (signH_pos'' row hN).le
  calc ‖fderiv ℝ (fun q : Phase =>
          scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q) p‖
      ≤ hQ.C 1 * signH row N *
          predictionMScaled row N lval (signBPrime row N) (signH row N) p := h1
    _ ≤ hQ.C 1 * signH row N * predMbar row N lval := by gcongr


end RieszChaos

module

public import RieszChaos.ProofsB.S5.Limit.S5LimitFlow

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace Matrix Interval

namespace RieszChaos

noncomputable def JSummandUpdateLim
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {b h : ℝ} (Slim : ℝ → Phase → Phase)
    (Jlim : ℝ → Phase → (Phase →L[ℝ] Phase)) (B : ℝ → Phase)
    (u : ℝ) (z : Phase) : Phase →L[ℝ] Phase :=
  (((h)⁻¹ • ∫ r in (0 : ℝ)..u, (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r,
      (fderiv ℝ (fun p : Phase => scaledPredictionQ α χ row N lval b h p)
        (Slim q z - scalePhase b h (B q))).comp (Jlim q z))).prod
    ((N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u,
      (fderiv ℝ (fun p : Phase => scaledPredictionQ α χ row N lval b h p)
        (Slim q z - scalePhase b h (B q))).comp (Jlim q z))

set_option maxHeartbeats 790000 in

lemma tendsto_fderivScaledSummandUpdate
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
    Tendsto (fun t : ℕ =>
      fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
        (lval := lval) (b := signBPrime row N) (h := signH row N)
        (γ := γ t) (B := B) (w₂ := (0 : Phase)) u z)
      atTop (𝓝 (JSummandUpdateLim (α := α) (χ := χ) (row := row) (N := N)
        (lval := lval) (b := signBPrime row N) (h := signH row N)
        Slim Jlim B u z)) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let Q : Phase → Pos := fun p => scaledPredictionQ α χ row N lval b h p
  have hhpos : 0 < h := signH_pos'' row hN
  let Mbar0 : ℝ := 1 + max 1 (lval ^ (-(3 - (row.d : ℝ))))
  have hMbar0 : 0 ≤ Mbar0 := by
    dsimp [Mbar0]
    have h1 : (0 : ℝ) ≤ lval ^ (-(3 - (row.d : ℝ))) := Real.rpow_nonneg hlpos.le _
    positivity
  have hQcd : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_scaledPredictionQ' hχ row N hN hlpos
  have hdfQ : Continuous (fderiv ℝ Q) := hQcd.continuous_fderiv (by simp)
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
    dsimp [Cbound]; positivity
  let Gt : ℕ → ℝ → (Phase →L[ℝ] Pos) := fun t q =>
    (fderiv ℝ Q (scaledRelativePath b h (γ t) (fun r _ => B r) q (z, 0))).comp
      (fderiv ℝ (scaledPath b h (γ t) q) z)
  let Glim : ℝ → (Phase →L[ℝ] Pos) := fun q =>
    (fderiv ℝ Q (Slim q z - scalePhase b h (B q))).comp (Jlim q z)
  have hGcont : ∀ t : ℕ, ContinuousOn (fun q : ℝ => Gt t q) (Set.Icc (0 : ℝ) h) := by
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
    exact hA.clm_comp (hJcont t z)
  have hinner_bound : ∀ t : ℕ, ∀ q ∈ Set.Icc (0 : ℝ) h,
      ‖(N : ℝ)⁻¹ • ∫ p in (0 : ℝ)..q, Gt t p‖ ≤ (N : ℝ)⁻¹ * (h * Cbound) := by
    intro t q hq
    have hq0 : 0 ≤ q := hq.1
    have hqbound : ∀ p ∈ Set.uIoc (0 : ℝ) q, ‖Gt t p‖ ≤ Cbound := by
      intro p hp
      rw [Set.uIoc_of_le hq0] at hp
      have hpIcc : p ∈ Set.Icc (0 : ℝ) h := ⟨le_of_lt hp.1, le_trans hp.2 hq.2⟩
      have hcomp := ContinuousLinearMap.opNorm_comp_le
        (fderiv ℝ Q (scaledRelativePath b h (γ t) (fun r _ => B r) p (z, 0)))
        (fderiv ℝ (scaledPath b h (γ t) p) z)
      have h1 := hderivQ (scaledRelativePath b h (γ t) (fun r _ => B r) p (z, 0))
      have h2 := hJbound t p hpIcc z
      calc ‖Gt t p‖
          ≤ ‖fderiv ℝ Q (scaledRelativePath b h (γ t) (fun r _ => B r) p (z, 0))‖ *
              ‖fderiv ℝ (scaledPath b h (γ t) p) z‖ := hcomp
        _ ≤ (hQ.C 1 * h * Mbar0) * D1 :=
            mul_le_mul h1 h2 (norm_nonneg _)
              (mul_nonneg (mul_nonneg (hQ.C_nonneg 1) hhpos.le) hMbar0)
        _ = Cbound := by dsimp [Cbound]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun p : ℝ => Gt t p) (a := (0 : ℝ)) (b := q)
      (C := Cbound) hqbound
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ q - 0), sub_zero] at hint
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by exact_mod_cast (show 0 < N by omega)))]
    have hle : Cbound * q ≤ h * Cbound := by nlinarith [hCbound0, hq.2]
    exact mul_le_mul_of_nonneg_left (hint.trans hle)
      (inv_nonneg.mpr (Nat.cast_nonneg N))
  have hinner_cont : ∀ t : ℕ, ContinuousOn (fun r : ℝ =>
      (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, Gt t q) (Set.Icc (0 : ℝ) h) := by
    intro t
    have hGint : IntervalIntegrable (fun q : ℝ => Gt t q) volume (0 : ℝ) h := by
      have h' : ContinuousOn (fun q : ℝ => Gt t q) (Set.uIcc (0 : ℝ) h) := by
        simpa [uIcc_of_le hhpos.le] using hGcont t
      exact h'.intervalIntegrable
    have hprim := intervalIntegral.continuousOn_primitive_interval' hGint
      (left_mem_uIcc (a := (0 : ℝ)) (b := h))
    have hprim' : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, Gt t q) (Set.Icc (0 : ℝ) h) := by
      simpa [uIcc_of_le hhpos.le] using hprim
    exact hprim'.const_smul ((N : ℝ)⁻¹)
  have hinner_lim : ∀ r ∈ Set.Ioc (0 : ℝ) u, Tendsto (fun t : ℕ =>
      (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, Gt t q) atTop
      (𝓝 ((N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, Glim q)) := by
    intro r hr
    have hrIcc : r ∈ Set.Icc (0 : ℝ) h := ⟨le_of_lt hr.1, le_trans hr.2 hu.2⟩
    have h := tendsto_integral_comp_fderivQ (α := α) (χ := χ) hχ (row := row) (N := N)
      hN hrow hd hlpos hlh hQ (γ := γ) (B := B) (Slim := Slim) (Jlim := Jlim)
      hD1 hSlim hJlim hJbound hScont hJcont hBcont hrIcc z
    simpa [Gt, Glim, b, h, Q] using h.const_smul ((N : ℝ)⁻¹)
  have hinner_meas : ∀ t : ℕ, AEStronglyMeasurable (fun r : ℝ =>
      (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, Gt t q) (volume.restrict (Set.Ioc (0 : ℝ) u)) := by
    intro t
    refine ((hinner_cont t).mono ?_).aestronglyMeasurable measurableSet_Ioc
    intro r hr
    exact ⟨le_of_lt hr.1, le_trans hr.2 hu.2⟩
  let Couter : ℝ := (N : ℝ)⁻¹ * (h * Cbound)
  have hCouter0 : 0 ≤ Couter := by
    dsimp [Couter]
    have := hCbound0
    positivity
  have houter_bound : ∀ t : ℕ, ∀ r ∈ Set.Ioc (0 : ℝ) u,
      ‖(N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, Gt t q‖ ≤ Couter := by
    intro t r hr
    have hrIcc : r ∈ Set.Icc (0 : ℝ) h := ⟨le_of_lt hr.1, le_trans hr.2 hu.2⟩
    exact hinner_bound t r hrIcc
  have hpos_lim := tendsto_intervalIntegral_of_dominated (E := Phase →L[ℝ] Pos) (F := fun t r =>
      (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, Gt t q) (f := fun r =>
      (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, Glim q) (a := (0 : ℝ)) (b := u)
      (C := Couter) hu.1 hCouter0 hinner_meas houter_bound hinner_lim
  have hvel_lim : Tendsto (fun t : ℕ =>
      (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, Gt t q) atTop
      (𝓝 ((N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, Glim q)) := by
    have h := tendsto_integral_comp_fderivQ (α := α) (χ := χ) hχ (row := row) (N := N)
      hN hrow hd hlpos hlh hQ (γ := γ) (B := B) (Slim := Slim) (Jlim := Jlim)
      hD1 hSlim hJlim hJbound hScont hJcont hBcont hu z
    simpa [Gt, Glim, b, h, Q] using h.const_smul ((N : ℝ)⁻¹)
  have hpos_lim' := hpos_lim.const_smul ((h : ℝ)⁻¹)
  have hpair := Tendsto.prodMk_nhds hpos_lim' hvel_lim
  have hcont_prod : Continuous (fun p : (Phase →L[ℝ] Pos) × (Phase →L[ℝ] Pos) =>
      p.1.prod p.2) := (ContinuousLinearMap.prodL ℝ).continuous
  have hprodlim := (hcont_prod.tendsto
    (((h : ℝ)⁻¹ • ∫ r in (0 : ℝ)..u, (N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..r, Glim q),
      ((N : ℝ)⁻¹ • ∫ q in (0 : ℝ)..u, Glim q))).comp hpair
  convert hprodlim using 1
  · funext t
    simp [fderivScaledSummandUpdate, Gt, b, h, Q]
  · simp [JSummandUpdateLim, Glim, b, h, Q]


lemma tendsto_finset_sum' {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {s : Finset ι} {f : ι → ℕ → E} {a : ι → E}
    (h : ∀ k ∈ s, Tendsto (fun t : ℕ => f k t) atTop (𝓝 (a k))) :
    Tendsto (fun t : ℕ => ∑ k ∈ s, f k t) atTop (𝓝 (∑ k ∈ s, a k)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (tendsto_const_nhds (x := (0 : E)) (f := atTop))
  | @insert x s hx ih =>
      have hxterm := h x (Finset.mem_insert_self x s)
      have hs := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
      have hsum := hxterm.add hs
      simpa [Finset.sum_insert hx] using hsum

set_option maxHeartbeats 790000 in

lemma limit_J_integral_eq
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
    {Slim : ℝ → Phase → Phase} {Jlim : ℝ → Phase → (Phase →L[ℝ] Phase)}
    {D1 : ℝ} (hD1 : 0 ≤ D1)
    (hSlim : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      Tendsto (fun t : ℕ => scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) r z) atTop (𝓝 (Slim r z)))
    (hJlim : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      Tendsto (fun t : ℕ => fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) r) z) atTop (𝓝 (Jlim r z)))
    (hJbound : ∀ t : ℕ, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N), ∀ z : Phase,
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z t) r) z‖ ≤ D1)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (signH row N)) (z : Phase) :
    Jlim r z = freeScaledCLM (signH row N) r +
      ∑ k ∈ predictionIndexSet i j,
        JSummandUpdateLim (α := α) (χ := χ) (row := row) (N := N)
          (lval := signB row N) (b := signBPrime row N) (h := signH row N)
          Slim Jlim (fun q => backgroundPath α χ row Φ n s N i j n k q Z) r z := by
  have hlpos : 0 < signB row N := signB_pos' row hN
  have hlh : signB row N ≤ signH row N := (signBPrime_le_signB_le_signH row hrow hN).2
  have hstep : ∀ t : ℕ,
      fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z (t + 1)) r) z =
      freeScaledCLM (signH row N) r +
        ∑ k ∈ predictionIndexSet i j,
          fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := signB row N) (b := signBPrime row N) (h := signH row N)
            (γ := testedFamily α χ row Φ n s N i j start Z t)
            (B := fun q => backgroundPath α χ row Φ n s N i j n k q Z)
            (w₂ := (0 : Phase)) r z := by
    intro t
    have hfa := hasFDerivAt_scaledPath_testedFamily_succ
      (α := α) (χ := χ) hχ (row := row) (N := N) hN hrow hd
      (Φ := Φ) (n := n) (s := s) (i := i) (j := j) (start := start) (Z := Z)
      (t := t) hstart hQ (h₁ t) (hScont t) (hJcont t) hBcont hr z
    exact hfa.fderiv
  have hLHS : Tendsto (fun t : ℕ =>
      fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z (t + 1)) r) z) atTop (𝓝 (Jlim r z)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr (hJlim r hr z)
  have hterms : ∀ k ∈ predictionIndexSet i j,
      Tendsto (fun t : ℕ =>
        fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
          (lval := signB row N) (b := signBPrime row N) (h := signH row N)
          (γ := testedFamily α χ row Φ n s N i j start Z t)
          (B := fun q => backgroundPath α χ row Φ n s N i j n k q Z)
          (w₂ := (0 : Phase)) r z) atTop
        (𝓝 (JSummandUpdateLim (α := α) (χ := χ) (row := row) (N := N)
          (lval := signB row N) (b := signBPrime row N) (h := signH row N)
          Slim Jlim (fun q => backgroundPath α χ row Φ n s N i j n k q Z) r z)) := by
    intro k hk
    exact tendsto_fderivScaledSummandUpdate (α := α) (χ := χ) hχ (row := row) (N := N)
      hN hrow hd hlpos hlh hQ (γ := fun t => testedFamily α χ row Φ n s N i j start Z t)
      (B := fun q => backgroundPath α χ row Φ n s N i j n k q Z)
      (Slim := Slim) (Jlim := Jlim) hD1 hSlim hJlim hJbound hScont hJcont (hBcont k) hr z
  have hsum := tendsto_finset_sum' hterms
  have hRHS := hsum.const_add (freeScaledCLM (signH row N) r)
  have heq : (fun t : ℕ => fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j start Z (t + 1)) r) z) =
      fun t : ℕ => freeScaledCLM (signH row N) r +
        ∑ k ∈ predictionIndexSet i j,
          fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
            (lval := signB row N) (b := signBPrime row N) (h := signH row N)
            (γ := testedFamily α χ row Φ n s N i j start Z t)
            (B := fun q => backgroundPath α χ row Φ n s N i j n k q Z)
            (w₂ := (0 : Phase)) r z := by
    funext t
    exact hstep t
  rw [heq] at hLHS
  exact tendsto_nhds_unique hLHS hRHS


end RieszChaos

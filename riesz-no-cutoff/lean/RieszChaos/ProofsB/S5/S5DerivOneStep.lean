module

public import RieszChaos.ProofsB.S5.S5Induction
public import RieszChaos.ProofsB.S5.S5Majorant
public import RieszChaos.ProofsB.S4.S4Scales
public import RieszChaos.ProofsB.S4.S4Step
public import RieszChaos.ProofsB.S4.S4GoodLinks
public import RieszChaos.ProofsB.S1.Divergence

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-- Free transport `(x,v) ↦ (x + u v, v)` at time `u`. -/
noncomputable def predictionFreeFlow (u : ℝ) (z : Phase) : Phase :=
  (position z + u • velocity z, velocity z)

/-- Free transport in scaled coordinates `(X,hV)/b`: `(X,V) ↦ (X + (u/h) V, V)`. -/
noncomputable def freeScaled (h u : ℝ) (z : Phase) : Phase :=
  (position z + (u / h) • velocity z, velocity z)

lemma scalePhase_freeFlow {b h : ℝ} (hb : b ≠ 0) (hh : h ≠ 0) (u : ℝ) (z : Phase) :
    scalePhase b h (predictionFreeFlow u z) = freeScaled h u (scalePhase b h z) := by
  rcases z with ⟨x, v⟩
  apply Prod.ext
  · simp only [scalePhase, predictionFreeFlow, freeScaled, position, velocity]
    rw [smul_add, smul_smul, smul_smul]
    have hscalar : b⁻¹ * u = u / h * (h / b) := by field_simp [hb, hh]
    rw [hscalar]
  · simp [scalePhase, predictionFreeFlow, freeScaled, position, velocity]

/-- An integrated update with initial phase `z0` splits as free transport of `z0`
plus the integrated update with zero initial phase. -/
lemma integralUpdate_eq_freeFlow_add_zero (rhs : ℝ → Pos) (z0 : Phase) {u : ℝ}
    (hu0 : 0 ≤ u) (hcont : ContinuousOn rhs (Set.Icc (0 : ℝ) u)) :
    integralUpdate rhs z0 u = predictionFreeFlow u z0 + integralUpdate rhs (0 : Phase) u := by
  rcases z0 with ⟨x, v⟩
  have hint_rhs : IntervalIntegrable rhs volume (0 : ℝ) u := by
    have h' : ContinuousOn rhs (Set.uIcc (0 : ℝ) u) := by
      rwa [uIcc_of_le hu0]
    exact h'.intervalIntegrable
  have hint_prim : IntervalIntegrable (fun r : ℝ => ∫ q in (0 : ℝ)..r, rhs q)
      volume (0 : ℝ) u := by
    have hcont_prim : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, rhs q)
        (Set.Icc (0 : ℝ) u) := by
      have h' := intervalIntegral.continuousOn_primitive_interval' hint_rhs
        (left_mem_uIcc (a := (0 : ℝ)) (b := u))
      rwa [uIcc_of_le hu0] at h'
    have h' : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, rhs q)
        (Set.uIcc (0 : ℝ) u) := by rwa [uIcc_of_le hu0]
    exact h'.intervalIntegrable
  have hint_const : IntervalIntegrable (fun _ : ℝ => v) volume (0 : ℝ) u :=
    intervalIntegrable_const
  have hpos_int : (∫ r in (0 : ℝ)..u, (v + ∫ q in (0 : ℝ)..r, rhs q)) =
      (∫ r in (0 : ℝ)..u, v) + (∫ r in (0 : ℝ)..u, ∫ q in (0 : ℝ)..r, rhs q) :=
    intervalIntegral.integral_add hint_const hint_prim
  have hconst_int : (∫ r in (0 : ℝ)..u, v) = u • v := by
    rw [intervalIntegral.integral_const]
    simp [sub_eq_add_neg]
  apply Prod.ext
  · simp only [integralUpdate, predictionFreeFlow, position, velocity, Prod.fst_add, Prod.snd_add,
      Prod.fst_zero, Prod.snd_zero, zero_add, Prod.smul_fst]
    rw [hpos_int, hconst_int]
    abel
  · simp [integralUpdate, predictionFreeFlow, position, velocity]

lemma scaledRelativePath_const_apply {b h : ℝ} (hb : b ≠ 0) (hh : h ≠ 0)
    (γ : ℝ → Phase → Phase) (B : ℝ → Phase) (z0 w₂ : Phase) (r : ℝ) :
    scaledRelativePath b h γ (fun r _ => B r) r (scalePhase b h z0, w₂) =
      scalePhase b h (γ r z0 - B r) := by
  unfold scaledRelativePath scaledPath
  simp only [unscalePhase_scalePhase hb hh]
  rw [← scalePhase_sub]

lemma scaledVelocitySummand_const_eq
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval b h : ℝ}
    (hb : b ≠ 0) (hh : h ≠ 0)
    (γ : ℝ → Phase → Phase) (B : ℝ → Phase) (z0 w₂ : Phase) (u : ℝ) :
    scaledVelocitySummand α χ row N lval b h γ (fun r _ => B r) u
        (scalePhase b h z0, w₂) =
      (h / b : ℝ) • ∫ r in (0 : ℝ)..u,
        (((N : ℝ)⁻¹) • predictionQ α χ row N lval
          (position (γ r z0 - B r)) (velocity (γ r z0 - B r))) := by
  unfold scaledVelocitySummand
  rw [intervalIntegral.integral_smul]
  have hcongr : (fun r : ℝ => scaledPredictionQ α χ row N lval b h
        (scaledRelativePath b h γ (fun r _ => B r) r
          (scalePhase b h z0, w₂))) =
      fun r => (h / b : ℝ) • predictionQ α χ row N lval
          (position (γ r z0 - B r)) (velocity (γ r z0 - B r)) := by
    funext r
    rw [scaledRelativePath_const_apply hb hh (w₂ := w₂), scaledPredictionQ_scalePhase hb hh]
    rfl
  rw [hcongr]
  rw [intervalIntegral.integral_smul]
  rw [smul_comm ((N : ℝ)⁻¹) ((h / b : ℝ))]

lemma scaledSummandUpdate_const_eq
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval b h : ℝ}
    (hb : b ≠ 0) (hh : h ≠ 0)
    (γ : ℝ → Phase → Phase) (B : ℝ → Phase) (z0 w₂ : Phase) (u : ℝ) :
    scaledSummandUpdate α χ row N lval b h γ (fun r _ => B r) u
        (scalePhase b h z0, w₂) =
      (((b⁻¹ : ℝ)) • ∫ r in (0 : ℝ)..u, ∫ q in (0 : ℝ)..r,
          (((N : ℝ)⁻¹) • predictionQ α χ row N lval
            (position (γ q z0 - B q)) (velocity (γ q z0 - B q))),
       ((h / b : ℝ)) • ∫ r in (0 : ℝ)..u,
          (((N : ℝ)⁻¹) • predictionQ α χ row N lval
            (position (γ r z0 - B r)) (velocity (γ r z0 - B r)))) := by
  apply Prod.ext
  · unfold scaledSummandUpdate
    simp only [Prod.fst_smul]
    have hfun : (fun r : ℝ => scaledVelocitySummand α χ row N lval b h γ
        (fun r _ => B r) r (scalePhase b h z0, w₂)) =
        fun r => (h / b : ℝ) • ∫ q in (0 : ℝ)..r,
          (((N : ℝ)⁻¹) • predictionQ α χ row N lval
            (position (γ q z0 - B q)) (velocity (γ q z0 - B q))) := by
      funext r
      exact scaledVelocitySummand_const_eq (lval := lval) hb hh γ B z0 w₂ r
    rw [hfun, intervalIntegral.integral_smul, smul_smul]
    congr 1
    field_simp [hb, hh]
  · unfold scaledSummandUpdate
    simp only [Prod.snd_smul]
    exact scaledVelocitySummand_const_eq (lval := lval) hb hh γ B z0 w₂ u

lemma scalePhase_integralUpdate_zero_eq_sum
    {ι : Type*} (S : Finset ι) (Q : ι → ℝ → Pos) {u b h : ℝ}
    (hu0 : 0 ≤ u) (hb : b ≠ 0) (hh : h ≠ 0)
    (hQcont : ∀ k ∈ S, ContinuousOn (Q k) (Set.Icc (0 : ℝ) u)) :
    scalePhase b h (integralUpdate (fun r => ∑ k ∈ S, Q k r) (0 : Phase) u) =
      ∑ k ∈ S, (((b⁻¹ : ℝ)) • ∫ r in (0 : ℝ)..u, ∫ q in (0 : ℝ)..r, Q k q,
        ((h / b : ℝ)) • ∫ r in (0 : ℝ)..u, Q k r) := by
  have hQint : ∀ k ∈ S, IntervalIntegrable (Q k) volume (0 : ℝ) u := by
    intro k hk
    have h' : ContinuousOn (Q k) (Set.uIcc (0 : ℝ) u) := by
      simpa [uIcc_of_le hu0] using hQcont k hk
    exact h'.intervalIntegrable
  have hGint : ∀ k ∈ S, IntervalIntegrable (fun r : ℝ => ∫ q in (0 : ℝ)..r, Q k q)
      volume (0 : ℝ) u := by
    intro k hk
    have hcont : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, Q k q)
        (Set.Icc (0 : ℝ) u) := by
      have h' := intervalIntegral.continuousOn_primitive_interval' (hQint k hk)
        (left_mem_uIcc (a := (0 : ℝ)) (b := u))
      rwa [uIcc_of_le hu0] at h'
    have h' : ContinuousOn (fun r : ℝ => ∫ q in (0 : ℝ)..r, Q k q)
        (Set.uIcc (0 : ℝ) u) := by simpa [uIcc_of_le hu0] using hcont
    exact h'.intervalIntegrable
  have hvel : (∫ r in (0 : ℝ)..u, ∑ k ∈ S, Q k r) =
      ∑ k ∈ S, ∫ r in (0 : ℝ)..u, Q k r :=
    intervalIntegral.integral_finsetSum hQint
  have hpos_eq : (∫ r in (0 : ℝ)..u, ∫ q in (0 : ℝ)..r, ∑ k ∈ S, Q k q) =
      ∫ r in (0 : ℝ)..u, ∑ k ∈ S, ∫ q in (0 : ℝ)..r, Q k q := by
    refine intervalIntegral.integral_congr ?_
    intro r hr
    rw [uIcc_of_le hu0] at hr
    have hint_r : ∀ k ∈ S, IntervalIntegrable (Q k) volume (0 : ℝ) r := by
      intro k hk
      have hsub : Set.uIcc (0 : ℝ) r ⊆ Set.uIcc (0 : ℝ) u := by
        rw [uIcc_of_le hr.1, uIcc_of_le hu0]
        intro x hx
        exact ⟨hx.1, le_trans hx.2 hr.2⟩
      exact (hQint k hk).mono_set hsub
    exact intervalIntegral.integral_finsetSum hint_r
  have hpos : (∫ r in (0 : ℝ)..u, ∫ q in (0 : ℝ)..r, ∑ k ∈ S, Q k q) =
      ∑ k ∈ S, ∫ r in (0 : ℝ)..u, ∫ q in (0 : ℝ)..r, Q k q := by
    rw [hpos_eq]
    exact intervalIntegral.integral_finsetSum hGint
  apply Prod.ext
  · simp only [scalePhase, integralUpdate, position, velocity, Prod.fst_sum,
      Prod.smul_fst, Prod.fst_add, Prod.fst_zero, Prod.snd_zero, zero_add]
    rw [hpos]
    simp only [Finset.smul_sum, Prod.fst_sum]
  · simp only [scalePhase, integralUpdate, position, velocity, Prod.snd_sum,
      Prod.smul_snd, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, zero_add]
    rw [hvel]
    simp only [Finset.smul_sum, Prod.snd_sum]

/-- Decomposition of one scaled update step into free scaled transport plus the
sum of the single-summand `scaledSummandUpdate` increments. -/
lemma scalePhase_integralUpdate_eq_free_add_sum
    {ι : Type*} (S : Finset ι) (γ : ℝ → Phase → Phase) (B : ι → ℝ → Phase)
    (z0 : Phase) (w₂ : ι → Phase) {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval b h u : ℝ}
    (hu0 : 0 ≤ u) (hb : b ≠ 0) (hh : h ≠ 0)
    (hQcont : ∀ k ∈ S, ContinuousOn
      (fun r : ℝ => predictionQ α χ row N lval
        (position (γ r z0 - B k r)) (velocity (γ r z0 - B k r)))
      (Set.Icc (0 : ℝ) u)) :
    scalePhase b h (integralUpdate
        (fun r : ℝ => ∑ k ∈ S, ((N : ℝ)⁻¹) • predictionQ α χ row N lval
          (position (γ r z0 - B k r)) (velocity (γ r z0 - B k r))) z0 u) =
      freeScaled h u (scalePhase b h z0) +
        ∑ k ∈ S, scaledSummandUpdate α χ row N lval b h γ (fun r _ => B k r) u
          (scalePhase b h z0, w₂ k) := by
  let Q : ι → ℝ → Pos := fun k r =>
    ((N : ℝ)⁻¹) • predictionQ α χ row N lval
      (position (γ r z0 - B k r)) (velocity (γ r z0 - B k r))
  have hQcont' : ∀ k ∈ S, ContinuousOn (Q k) (Set.Icc (0 : ℝ) u) := by
    intro k hk
    exact (hQcont k hk).const_smul ((N : ℝ)⁻¹)
  have hsumcont : ContinuousOn (fun r : ℝ => ∑ k ∈ S, Q k r) (Set.Icc (0 : ℝ) u) :=
    continuousOn_finsetSum S hQcont'
  have hsplit := integralUpdate_eq_freeFlow_add_zero (fun r => ∑ k ∈ S, Q k r) z0 hu0 hsumcont
  have hscale := congrArg (scalePhase b h) hsplit
  rw [scalePhase_add, scalePhase_freeFlow hb hh] at hscale
  rw [hscale]
  congr 1
  have hsum := scalePhase_integralUpdate_zero_eq_sum S Q hu0 hb hh hQcont'
  rw [hsum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  exact (scaledSummandUpdate_const_eq (lval := lval) hb hh γ (B k) z0 (w₂ k) u).symm

/-- Fixing the second variable does not increase the norm of an iterated
derivative. -/
lemma norm_iteratedFDeriv_fix_snd_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Phase × Phase → E} {j : ℕ} (hF : ContDiff ℝ (j : ℕ∞) F) (z w : Phase) :
    ‖iteratedFDeriv ℝ j (fun z' : Phase => F (z', w)) z‖ ≤
      ‖iteratedFDeriv ℝ j F (z, w)‖ := by
  let g : Phase →L[ℝ] Phase × Phase := ContinuousLinearMap.inl ℝ Phase Phase
  let a : Phase × Phase := ((0 : Phase), w)
  let Fs : Phase × Phase → E := fun u => F (u + a)
  have hFs : ContDiff ℝ (j : ℕ∞) Fs := by
    have htrans : ContDiff ℝ (j : ℕ∞) (fun u : Phase × Phase => u + a) :=
      contDiff_id.add contDiff_const
    exact hF.comp htrans
  have hcomp := g.iteratedFDeriv_comp_right (f := Fs) (n := (j : ℕ∞)) hFs z
    (le_rfl : (j : WithTop ℕ∞) ≤ (j : WithTop ℕ∞))
  have hfun : (fun z' : Phase => F (z', w)) = Fs ∘ g := by
    funext z'
    simp [Fs, a, g]
  rw [hfun, hcomp]
  have hshift : iteratedFDeriv ℝ j Fs (g z) = iteratedFDeriv ℝ j F (g z + a) := by
    simpa [Fs] using (iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := F) (n := j) (a := a)
      (x := g z))
  have hgz : g z + a = (z, w) := by simp [g, a]
  rw [hshift, hgz]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hgle1 : ‖g‖ ≤ 1 := by
    simpa using ContinuousLinearMap.norm_inl_le_one (𝕜 := ℝ) (E := Phase) (F := Phase)
  have hprod : (∏ _ : Fin j, ‖g‖) ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg g) hgle1
  calc ‖iteratedFDeriv ℝ j F (z, w)‖ * ∏ _ : Fin j, ‖g‖
      ≤ ‖iteratedFDeriv ℝ j F (z, w)‖ * 1 := by gcongr
    _ = ‖iteratedFDeriv ℝ j F (z, w)‖ := mul_one _

/-- Smoothness in the pair variable of the scaled single-summand update, from
the S4 regularity inputs and the global velocity-summand bounds. -/
lemma contDiff_scaledSummandUpdate
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {lval : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {j : ℕ} (hj : 1 ≤ j)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N)
    (hlval : lval = signB row N ∨ lval = signBPrime row N)
    (hlh : lval ≤ signH row N)
    {γ₁ γ₂ : ℝ → Phase → Phase}
    (hQ : PredictionScaledForceDerivInput α χ row N lval j)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ j)
    (h₂ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₂ j)
    {s u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hQsmooth : ContDiff ℝ (j : ℕ∞)
      (fun q : Phase =>
        scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q))
    (hQmeas : ∀ i, i ≤ j → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N)
              (scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w')) w)
        (Set.Icc (0 : ℝ) (signH row N)))
    (hVcontDiff : ∀ r ∈ Set.Icc (0 : ℝ) u, ContDiff ℝ (j : ℕ∞)
      (fun w : Phase × Phase =>
        scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
          γ₁ γ₂ r w))
    (hVmeas : ∀ i, i ≤ j → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
              γ₁ γ₂ r w') w)
        (Set.Icc (0 : ℝ) u)) :
    ContDiff ℝ (j : ℕ∞)
      (fun w : Phase × Phase =>
        scaledSummandUpdate α χ row N lval (signBPrime row N) (signH row N)
          γ₁ γ₂ u w) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hhpos : 0 < h := signH_pos'' row hN
  have hu0 : 0 ≤ u := hu.1
  obtain ⟨BV, hVglobal, hBVint⟩ := scaledVelocitySummand_global (T := T) (f := f)
    (Φ := Φ) (s := s) (j := j) hj hα hχ hrow hd hN hlval hlh hQ h₁ h₂ hu
    hQsmooth hQmeas
  let Vp : (Phase × Phase) → ℝ → Pos :=
    fun w r => (h : ℝ)⁻¹ • scaledVelocitySummand α χ row N lval (signBPrime row N)
      (signH row N) γ₁ γ₂ r w
  have hVpcd : ∀ r ∈ Set.Icc (0 : ℝ) u, ContDiff ℝ (j : WithTop ℕ∞)
      (fun w : Phase × Phase => Vp w r) := by
    intro r hr
    have hcd := hVcontDiff r hr
    exact ContDiff.const_smul (c := (h : ℝ)⁻¹) (by simpa using hcd)
  have hVpmeas : ∀ i, i ≤ j → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i (fun w' : Phase × Phase => Vp w' r) w)
        (Set.Icc (0 : ℝ) u) := by
    intro i hij w
    have hmle : (i : WithTop ℕ∞) ≤ (j : WithTop ℕ∞) := by exact_mod_cast hij
    have hcontV : ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
              γ₁ γ₂ r w') w)
        (Set.Icc (0 : ℝ) u) := hVmeas i hij w
    have hcontSMul : ContinuousOn (fun r : ℝ =>
        (h : ℝ)⁻¹ • iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
              γ₁ γ₂ r w') w) (Set.Icc (0 : ℝ) u) :=
      hcontV.const_smul ((h : ℝ)⁻¹)
    refine hcontSMul.congr ?_
    intro r hr
    have hcd : ContDiff ℝ (j : WithTop ℕ∞)
        (fun w' : Phase × Phase =>
          scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
            γ₁ γ₂ r w') := by simpa using hVcontDiff r hr
    exact iteratedFDeriv_const_smul_apply' ((hcd.of_le hmle).contDiffAt)
  let BVp : ℕ → ℝ := fun i => (h : ℝ)⁻¹ * BV i
  have hVpglobal : ∀ i, i ≤ j → ∀ r ∈ Set.Icc (0 : ℝ) u, ∀ w : Phase × Phase,
      ‖iteratedFDeriv ℝ i (fun w' : Phase × Phase => Vp w' r) w‖ ≤ BVp i := by
    intro i hij r hr w
    have hmle : (i : WithTop ℕ∞) ≤ (j : WithTop ℕ∞) := by exact_mod_cast hij
    have hcd : ContDiff ℝ (j : WithTop ℕ∞)
        (fun w' : Phase × Phase =>
          scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
            γ₁ γ₂ r w') := by simpa using hVcontDiff r hr
    have hCDi : ContDiffAt ℝ (i : WithTop ℕ∞)
        (fun w' : Phase × Phase =>
          scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
            γ₁ γ₂ r w') w := (hcd.of_le hmle).contDiffAt
    have hVps : (fun w' : Phase × Phase => Vp w' r) =
        fun w' : Phase × Phase => (h : ℝ)⁻¹ •
          scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
            γ₁ γ₂ r w' := rfl
    rw [hVps, iteratedFDeriv_const_smul_apply' hCDi, norm_smul]
    have hhnorm : ‖(h : ℝ)⁻¹‖ = (h : ℝ)⁻¹ := by
      rw [norm_inv, Real.norm_eq_abs, abs_of_pos hhpos]
    rw [hhnorm]
    exact mul_le_mul_of_nonneg_left (hVglobal i hij r hr w)
      (inv_nonneg.mpr hhpos.le)
  have hBVpint : ∀ i, i ≤ j →
      IntegrableOn (fun _ : ℝ => BVp i) (Set.Ioc (0 : ℝ) u) := by
    intro i _
    exact integrableOn_const (C := BVp i) (s := Set.Ioc (0 : ℝ) u)
  have hP'cd : ContDiff ℝ (j : WithTop ℕ∞)
      (fun w : Phase × Phase => ∫ r in (0 : ℝ)..u, Vp w r) :=
    contDiff_intervalIntegral hu0 hVpcd hVpmeas hVpglobal hBVpint
  have hVucd : ContDiff ℝ (j : WithTop ℕ∞)
      (fun w : Phase × Phase =>
        scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
          γ₁ γ₂ u w) := by
    simpa using hVcontDiff u ⟨hu0, le_rfl⟩
  have hpair : (fun w : Phase × Phase =>
      scaledSummandUpdate α χ row N lval (signBPrime row N) (signH row N)
        γ₁ γ₂ u w) =
      fun w => ((∫ r in (0 : ℝ)..u, Vp w r),
        scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
          γ₁ γ₂ u w) := by
    funext w
    apply Prod.ext
    · simp only [scaledSummandUpdate, Vp]
      rw [intervalIntegral.integral_smul]
    · simp [scaledSummandUpdate, Vp]
  rw [hpair]
  exact hP'cd.prodMk hVucd

/-- One-variable form of `eq:links` for a single scaled summand update: the
pair-variable estimate of `prediction_eq_links_step` restricted to the first
scaled initial phase. -/
theorem prediction_eq_links_step_fst
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {lval : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {j : ℕ} (hj : 1 ≤ j)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N)
    (hlval : lval = signB row N ∨ lval = signBPrime row N)
    (hlh : lval ≤ signH row N)
    {γ₁ γ₂ : ℝ → Phase → Phase}
    (hQ : PredictionScaledForceDerivInput α χ row N lval j)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ j)
    (h₂ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₂ j)
    {K_M : ℝ} (hKM : 0 ≤ K_M)
    {s u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (z w : Phase)
    (hMcomp : MajorantComparable row N lval (signBPrime row N) (signH row N) K_M
      Φ γ₁ γ₂ s (z, w))
    (hMcont : ContinuousOn
      (fun r : ℝ => predictionMAt row N lval Φ s r
        (unscalePhase (signBPrime row N) (signH row N) z)
        (unscalePhase (signBPrime row N) (signH row N) w))
      (Set.Icc (0 : ℝ) (signH row N)))
    (hQsmooth : ContDiff ℝ (j : ℕ∞)
      (fun q : Phase =>
        scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q))
    (hQmeas : ∀ i, i ≤ j → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N)
              (scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w')) w)
        (Set.Icc (0 : ℝ) (signH row N)))
    (hVcontDiff : ∀ r ∈ Set.Icc (0 : ℝ) u, ContDiff ℝ (j : ℕ∞)
      (fun w : Phase × Phase =>
        scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
          γ₁ γ₂ r w))
    (hVmeas : ∀ i, i ≤ j → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
              γ₁ γ₂ r w') w)
        (Set.Icc (0 : ℝ) u)) :
    ‖iteratedFDeriv ℝ j
        (fun z' : Phase =>
          scaledSummandUpdate α χ row N lval (signBPrime row N) (signH row N)
            γ₁ γ₂ u (z', w)) z‖ ≤
      K_M * predictionLinkConstant hQ h₁ h₂ *
        (signBPrime row N / lval) ^ (j - 1) *
        predictionHAt row N lval Φ s
          (unscalePhase (signBPrime row N) (signH row N) z)
          (unscalePhase (signBPrime row N) (signH row N) w) := by
  have hFcd : ContDiff ℝ (j : ℕ∞)
      (fun w : Phase × Phase =>
        scaledSummandUpdate α χ row N lval (signBPrime row N) (signH row N)
          γ₁ γ₂ u w) :=
    contDiff_scaledSummandUpdate (T := T) (f := f) (Φ := Φ) (s := s) hj hα hχ hrow hd
      hN hlval hlh hQ h₁ h₂ hu hQsmooth hQmeas hVcontDiff hVmeas
  have hS4 := prediction_eq_links_step (T := T) (f := f) (Φ := Φ) (s := s)
    hj hα hχ hrow hd hN hlval hlh hQ h₁ h₂ hKM hu (z, w)
    hMcomp hMcont hQsmooth hQmeas hVcontDiff hVmeas
  have hinl := norm_iteratedFDeriv_fix_snd_le (F := fun w : Phase × Phase =>
    scaledSummandUpdate α χ row N lval (signBPrime row N) (signH row N)
      γ₁ γ₂ u w) hFcd z w
  exact hinl.trans hS4

end RieszChaos

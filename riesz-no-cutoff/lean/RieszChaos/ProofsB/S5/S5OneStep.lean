module

public import RieszChaos.ProofsB.S5.S5OneStepCore

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

noncomputable def predictionIndependentForceRhs
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (N : ℕ) (lval : ℝ)
    (i j₁ j₂ : Fin N) (Z : Config N) (r : ℝ) : Pos :=
  ((N : ℝ)⁻¹) • (∑ l ∈ predictionOmitIndex i j₁ j₂,
    predictionQ α χ row N lval
      (position (independentRel flow.Φ s r (Z i) (Z l)))
      (velocity (independentRel flow.Φ s r (Z i) (Z l))))

lemma predictionForceProcess_eq_integral
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {N : ℕ} {lval : ℝ} (i j₁ j₂ : Fin N) (Z : Config N)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hhle : signH row N ≤ 1) :
    predictionForceProcess α T χ f row flow s N lval i j₁ j₂ u Z =
      ∫ r in (0 : ℝ)..u,
        (predictionIndependentForceRhs (χ := χ) (row := row) flow s N lval i j₁ j₂ Z r -
          rieszField α f (s + r)
            (position (independentPath flow.Φ s r (Z i)))) := by
  unfold predictionForceProcess
  refine intervalIntegral.integral_congr ?_
  intro r hr
  rw [uIcc_of_le hu.1] at hr
  have hsr : s + r ∈ profileTimeInterval T := by
    unfold profileTimeInterval
    constructor
    · linarith [hs.1, hr.1]
    · linarith [hs.2, hr.2, hu.2, hhle]
  simp only [predictionForceIntegrand, profileRieszField, predictionForceSum,
    predictionIndependentForceRhs, independentRel, independentPath, position, velocity, one_div]
  rw [if_pos hsr]
  simp only [if_pos hsr]

/-- Forcing estimate for one prediction update: the update at the independent
relative marks differs from the independent Vlasov characteristic by at most
`(l/b') C N^{...}` in scaled coordinates, by `eq:good`. -/
theorem update_forcing_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hgood : PredictionGood C α T f χ flow s N Z)
    (j : Fin 2)
    (c a a' : Fin N)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hEcont : ContinuousOn
      (fun r : ℝ => rieszField α f (s + r)
        (position (independentPath flow.Φ s r (Z c))))
      (Set.Icc (0 : ℝ) (signH row N))) :
    ‖scalePhase (signBPrime row N) (signH row N)
      (integralUpdate
          (fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ predictionOmitIndex c a a',
            predictionQ α χ row N (predictionRadii row N j)
              (position (independentPath flow.Φ s r (Z c) -
                independentPath flow.Φ s r (Z p')))
              (velocity (independentPath flow.Φ s r (Z c) -
                independentPath flow.Φ s r (Z p'))))
          (Z c) u -
        independentPath flow.Φ s u (Z c))‖ ≤
      (predictionRadii row N j / signBPrime row N) *
        (C * predictionTarget row N j) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let lval : ℝ := predictionRadii row N j
  let S : Finset (Fin N) := predictionOmitIndex c a a'
  let I : Fin N → ℝ → Phase := fun k r => independentPath flow.Φ s r (Z k)
  let rhsI : ℝ → Pos := fun r => (N : ℝ)⁻¹ • ∑ p' ∈ S,
    predictionQ α χ row N lval
      (position (I c r - I p' r)) (velocity (I c r - I p' r))
  let rhsE : ℝ → Pos := fun r =>
    rieszField α f (s + r) (position (I c r))
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  have hrowb := signBPrime_le_signB_le_signH row hrow hN
  have hlval : lval = signB row N ∨ lval = signBPrime row N := by
    fin_cases j <;> simp [lval, predictionRadii]
  have hlpos : 0 < lval := by
    rcases hlval with hv | hv <;> rw [hv]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have hlh : lval ≤ h := by
    rcases hlval with hv | hv <;> rw [hv]
    · exact hrowb.2
    · exact le_trans hrowb.1 hrowb.2
  have hu_h : u ≤ h := hu.2
  have hIcont : ∀ k : Fin N, ContinuousOn (fun r : ℝ => I k r) (Set.Icc (0 : ℝ) h) := by
    intro k
    exact continuousOn_independentPath flow.characteristic hs hT hhle (Z k)
  have hQcont_ind : ContinuousOn (fun r : ℝ => ∑ p' ∈ S,
      predictionQ α χ row N lval (position (I c r - I p' r))
        (velocity (I c r - I p' r))) (Set.Icc (0 : ℝ) h) := by
    refine continuousOn_finsetSum S (fun p' hp' => ?_)
    exact continuousOn_predictionQ_comp hχ ((hIcont c).sub (hIcont p'))
  have hcontI_h : ContinuousOn rhsI (Set.Icc (0 : ℝ) h) := by
    have hsum_smul := continuousOn_smul_const_fun hQcont_ind (N : ℝ)⁻¹
    change ContinuousOn (fun r : ℝ => (N : ℝ)⁻¹ • ∑ p' ∈ S,
      predictionQ α χ row N lval (position (I c r - I p' r))
        (velocity (I c r - I p' r))) (Set.Icc (0 : ℝ) h) at hsum_smul
    exact hsum_smul
  have hcontI : ContinuousOn rhsI (Set.Icc (0 : ℝ) u) := by
    refine hcontI_h.mono ?_
    intro r hr
    exact ⟨hr.1, le_trans hr.2 hu_h⟩
  have hcontE_h : ContinuousOn rhsE (Set.Icc (0 : ℝ) h) := by
    simpa [rhsE, I] using hEcont
  have hcontE : ContinuousOn rhsE (Set.Icc (0 : ℝ) u) := by
    refine hcontE_h.mono ?_
    intro r hr
    exact ⟨hr.1, le_trans hr.2 hu_h⟩
  have hIeq : independentPath flow.Φ s u (Z c) = integralUpdate rhsE (Z c) u := by
    have hcontE_u : ContinuousOn
        (fun r : ℝ => rieszField α f (s + r)
          (position (independentPath flow.Φ s r (Z c)))) (Set.Icc (0 : ℝ) u) := by
      refine hEcont.mono ?_
      intro r hr
      exact ⟨hr.1, le_trans hr.2 hu_h⟩
    exact independentPath_eq_integralUpdate flow.characteristic hs hT hu.1
      (le_trans hu.2 hhle) (Z c) hcontE_u
  -- force-process bound from `eq:good`
  have hprocess_bound : ∀ r ∈ Set.Icc (0 : ℝ) u,
      ‖∫ q in (0 : ℝ)..r, (rhsI q - rhsE q)‖ ≤ (lval / h) * (C * predictionTarget row N j) := by
    intro r hr
    have hru_h : r ≤ h := le_trans hr.2 hu_h
    have hrint : ∫ q in (0 : ℝ)..r, (rhsI q - rhsE q) =
        predictionForceProcess α T χ f row flow s N lval c a a' r Z := by
      have h := predictionForceProcess_eq_integral (α := α) (T := T) (f := f) (χ := χ)
        (flow := flow) (row := row) (s := s) (N := N) (lval := lval)
        hs hT c a a' Z (u := r) ⟨hr.1, hru_h⟩ hhle
      rw [h]
      rfl
    rw [hrint]
    obtain ⟨r0, hr0⟩ := (isSignScaleRow_iff_exists).1 hrow
    have hrowGood := hgood r0 j c a a'
    unfold PredictionRowGoodAt at hrowGood
    have hru0 : r ≤ signH (signRowOf r0) N := by simpa [hr0] using hru_h
    have hgoodAt := hrowGood r ⟨hr.1, hru0⟩
    have hlpos0 : 0 < predictionRadii (signRowOf r0) N j := by simpa [hr0] using hlpos
    have hlh0 : predictionRadii (signRowOf r0) N j ≤ signH (signRowOf r0) N := by
      simpa [hr0] using hlh
    have hsum_nn : 0 ≤ predictionHSum (signRowOf r0) N
        (predictionRadii (signRowOf r0) N j) flow.Φ s c a a' Z :=
      predictionHSum_nonneg (signRowOf r0) N (predictionRadii (signRowOf r0) N j)
        flow.Φ s c a a' Z hN hlpos0 hlh0
    have hgood' : predictionHSum row N lval flow.Φ s c a a' Z +
        (h / lval) * ‖predictionForceProcess α T χ f row flow s N lval c a a' r Z‖ ≤
        C * predictionTarget row N j := by
      simpa [hr0, lval, h, b] using hgoodAt
    have hsum_nn' : 0 ≤ predictionHSum row N lval flow.Φ s c a a' Z := by
      simpa [hr0, lval] using hsum_nn
    have hle : (h / lval) * ‖predictionForceProcess α T χ f row flow s N lval c a a' r Z‖ ≤
        C * predictionTarget row N j := by linarith
    have hcoef : (lval / h) * (h / lval) = 1 := by
      field_simp [hhpos.ne', hlpos.ne']
    calc ‖predictionForceProcess α T χ f row flow s N lval c a a' r Z‖
        = (lval / h) * ((h / lval) *
            ‖predictionForceProcess α T χ f row flow s N lval c a a' r Z‖) := by
          rw [← mul_assoc, hcoef, one_mul]
      _ ≤ (lval / h) * (C * predictionTarget row N j) := by
          gcongr
  have hbound := scaled_integralUpdate_sub_of_forcing
    (rhsI := rhsI) (rhsE := rhsE) (z0 := Z c) (Ipath := independentPath flow.Φ s u (Z c))
    (u := u) (b := b) (h := h) (M := (lval / h) * (C * predictionTarget row N j))
    hu.1 hu_h hbpos hhpos hcontI hcontE hIeq hprocess_bound
  calc ‖scalePhase b h (integralUpdate rhsI (Z c) u - independentPath flow.Φ s u (Z c))‖
      ≤ (h / b) * ((lval / h) * (C * predictionTarget row N j)) := hbound
    _ = (lval / b) * (C * predictionTarget row N j) := by
        field_simp [hbpos.ne', hhpos.ne']

/-- **The one-step iterate closeness statement of S5 (TeX 1377–1455).**  If the
input paths `γ k` are within `ε` of the independent characteristics in the
scaled coordinates `(X,hV)/b'` on `[0,h]`, then one update at radius
`predictionRadii row N j` differs from the independent characteristic by at
most the forcing term `(l/b') C target` plus the `eq:links` contraction
`18 C_1 C target ε`. -/
theorem prediction_update_step_close
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hgood : PredictionGood C α T f χ flow s N Z)
    (j : Fin 2)
    (hQ : PredictionScaledForceDerivInput α χ row N (predictionRadii row N j) 1)
    (c a a' : Fin N)
    (γ : Fin N → ℝ → Phase)
    (hγcont : ∀ k : Fin N, ContinuousOn (γ k) (Set.Icc (0 : ℝ) (signH row N)))
    {ε u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hε0 : 0 ≤ ε)
    (hγclose : ∀ k : Fin N, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scalePhase (signBPrime row N) (signH row N)
        (γ k r - independentPath flow.Φ s r (Z k))‖ ≤ ε)
    (hεmaj : signBPrime row N * (2 * ε) * (predictionP row + 1) ≤
      predictionRadii row N j / 2)
    (hEcont : ContinuousOn
      (fun r : ℝ => rieszField α f (s + r)
        (position (independentPath flow.Φ s r (Z c))))
      (Set.Icc (0 : ℝ) (signH row N))) :
    ‖scalePhase (signBPrime row N) (signH row N)
      (integralUpdate
          (fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ predictionOmitIndex c a a',
            predictionQ α χ row N (predictionRadii row N j)
              (position (γ c r - γ p' r)) (velocity (γ c r - γ p' r)))
          (Z c) u - independentPath flow.Φ s u (Z c))‖ ≤
      (predictionRadii row N j / signBPrime row N) *
          (C * predictionTarget row N j) +
        18 * (hQ.C 1) * (C * predictionTarget row N j) * ε := by
  let U := integralUpdate
    (fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ predictionOmitIndex c a a',
      predictionQ α χ row N (predictionRadii row N j)
        (position (γ c r - γ p' r)) (velocity (γ c r - γ p' r))) (Z c) u
  let UI := integralUpdate
    (fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ predictionOmitIndex c a a',
      predictionQ α χ row N (predictionRadii row N j)
        (position (independentPath flow.Φ s r (Z c) - independentPath flow.Φ s r (Z p')))
        (velocity (independentPath flow.Φ s r (Z c) - independentPath flow.Φ s r (Z p'))))
    (Z c) u
  let Ipath := independentPath flow.Φ s u (Z c)
  have hcontr := update_contraction_bound (flow := flow) (s := s) (C := C) (N := N) (Z := Z)
    hχ hrow hd hN hs hT hC hgood j hQ c a a' γ hγcont hu hε0 hγclose hεmaj
  have hforce := update_forcing_bound (flow := flow) (s := s) (C := C) (N := N) (Z := Z)
    hχ hrow hd hN hs hT hC hgood j c a a' hu hEcont
  have hlin : scalePhase (signBPrime row N) (signH row N) (U - Ipath) =
      scalePhase (signBPrime row N) (signH row N) (U - UI) +
        scalePhase (signBPrime row N) (signH row N) (UI - Ipath) := by
    have hEq : U - Ipath = (U - UI) + (UI - Ipath) := by abel
    rw [hEq, scalePhase_add]
  rw [hlin]
  calc ‖scalePhase (signBPrime row N) (signH row N) (U - UI) +
          scalePhase (signBPrime row N) (signH row N) (UI - Ipath)‖
      ≤ ‖scalePhase (signBPrime row N) (signH row N) (U - UI)‖ +
          ‖scalePhase (signBPrime row N) (signH row N) (UI - Ipath)‖ := norm_add_le _ _
    _ ≤ 18 * (hQ.C 1) * (C * predictionTarget row N j) * ε +
          (predictionRadii row N j / signBPrime row N) * (C * predictionTarget row N j) :=
        add_le_add hcontr hforce
    _ = (predictionRadii row N j / signBPrime row N) * (C * predictionTarget row N j) +
          18 * (hQ.C 1) * (C * predictionTarget row N j) * ε := by ring


end RieszChaos

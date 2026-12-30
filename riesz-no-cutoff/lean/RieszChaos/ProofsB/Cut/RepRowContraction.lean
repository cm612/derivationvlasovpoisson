module

public import RieszChaos.ProofsB.S5.S5OneStepCore
public import RieszChaos.ProofsB.S3.GoodRowDefs

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

theorem cut_repeat_update_contraction_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hgood : PredictionGoodRow C α T f χ row flow s N Z)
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
      predictionRadii row N j / 2) :
    ‖scalePhase (signBPrime row N) (signH row N)
      (integralUpdate
          (fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ predictionOmitIndex c a a',
            predictionQ α χ row N (predictionRadii row N j)
              (position (γ c r - γ p' r)) (velocity (γ c r - γ p' r)))
          (Z c) u -
        integralUpdate
          (fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ predictionOmitIndex c a a',
            predictionQ α χ row N (predictionRadii row N j)
              (position (independentPath flow.Φ s r (Z c) -
                independentPath flow.Φ s r (Z p')))
              (velocity (independentPath flow.Φ s r (Z c) -
                independentPath flow.Φ s r (Z p'))))
          (Z c) u)‖ ≤
      18 * (hQ.C 1) * (C * predictionTarget row N j) * ε := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  let lval : ℝ := predictionRadii row N j
  let S : Finset (Fin N) := predictionOmitIndex c a a'
  let ind : ℝ → Phase → Phase := fun r z => independentPath flow.Φ s r z
  let I : Fin N → ℝ → Phase := fun k r => independentPath flow.Φ s r (Z k)
  let rhsA : ℝ → Pos := fun r => (N : ℝ)⁻¹ • ∑ p' ∈ S,
    predictionQ α χ row N lval (position (γ c r - γ p' r)) (velocity (γ c r - γ p' r))
  let rhsI : ℝ → Pos := fun r => (N : ℝ)⁻¹ • ∑ p' ∈ S,
    predictionQ α χ row N lval (position (I c r - I p' r)) (velocity (I c r - I p' r))
  let Qact : Fin N → ℝ → Pos := fun p' r =>
    predictionQ α χ row N lval (position (γ c r - γ p' r)) (velocity (γ c r - γ p' r))
  let Qind : Fin N → ℝ → Pos := fun p' r =>
    predictionQ α χ row N lval (position (I c r - I p' r)) (velocity (I c r - I p' r))
  let diff : Fin N → ℝ → Pos := fun p' r => (N : ℝ)⁻¹ • Qact p' r - (N : ℝ)⁻¹ • Qind p' r
  let bnd : Fin N → ℝ := fun p' =>
    18 * (hQ.C 1) * predictionH row N lval flow.Φ s c p' Z * ε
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
  have hun₁ : unscalePhase b h (scalePhase b h (Z c)) = Z c :=
    unscalePhase_scalePhase hbpos.ne' hhpos.ne' (Z c)
  have hun₂ : ∀ p' : Fin N, unscalePhase b h (scalePhase b h (Z p')) = Z p' :=
    fun p' => unscalePhase_scalePhase hbpos.ne' hhpos.ne' (Z p')
  -- Step 1: each summand contract bound
  have hsummand_bound : ∀ p' ∈ S, ∀ r ∈ Set.Icc (0 : ℝ) h,
      ‖scaledVelocitySummand α χ row N lval b h
          (fun r _ => γ c r) (fun r _ => γ p' r) r
          (scalePhase b h (Z c), scalePhase b h (Z p')) -
        scaledVelocitySummand α χ row N lval b h ind ind r
          (scalePhase b h (Z c), scalePhase b h (Z p'))‖ ≤
        18 * (hQ.C 1) * predictionH row N lval flow.Φ s c p' Z * ε := by
    intro p' hp' r hr
    have hclose_pair : ∀ r ∈ Set.Icc (0 : ℝ) h,
        ‖scaledRelativePath b h (fun r _ => γ c r) (fun r _ => γ p' r) r
              (scalePhase b h (Z c), scalePhase b h (Z p')) -
            scaledRelativePath b h ind ind r
              (scalePhase b h (Z c), scalePhase b h (Z p'))‖ ≤ 2 * ε := by
      intro r' hr'
      rw [scaledRelativePath_const, scaledRelativePath_ind]
      simp only [hun₁, hun₂ p']
      have hEq : scalePhase b h (γ c r' - γ p' r') -
          scalePhase b h (independentPath flow.Φ s r' (Z c) -
            independentPath flow.Φ s r' (Z p')) =
          scalePhase b h (γ c r' - independentPath flow.Φ s r' (Z c)) -
          scalePhase b h (γ p' r' - independentPath flow.Φ s r' (Z p')) := by
        rw [← scalePhase_sub, ← scalePhase_sub]
        congr 1
        abel
      rw [hEq]
      calc ‖scalePhase b h (γ c r' - independentPath flow.Φ s r' (Z c)) -
            scalePhase b h (γ p' r' - independentPath flow.Φ s r' (Z p'))‖
          ≤ ‖scalePhase b h (γ c r' - independentPath flow.Φ s r' (Z c))‖ +
              ‖scalePhase b h (γ p' r' - independentPath flow.Φ s r' (Z p'))‖ :=
            norm_sub_le _ _
        _ ≤ ε + ε := add_le_add (hγclose c r' hr') (hγclose p' r' hr')
        _ = 2 * ε := by ring
    have hcont_act_pair : ContinuousOn
        (fun r : ℝ => scaledRelativePath b h (fun r _ => γ c r) (fun r _ => γ p' r) r
          (scalePhase b h (Z c), scalePhase b h (Z p'))) (Set.Icc (0 : ℝ) h) := by
      have heq : (fun r : ℝ => scaledRelativePath b h (fun r _ => γ c r)
            (fun r _ => γ p' r) r (scalePhase b h (Z c), scalePhase b h (Z p'))) =
          fun r => scalePhase b h (γ c r - γ p' r) := by
        funext r
        exact scaledRelativePath_const b h (γ c) (γ p') r _
      rw [heq]
      exact (continuous_scalePhase b h).comp_continuousOn ((hγcont c).sub (hγcont p'))
    have hcont_ind_pair := continuousOn_independent_scaledRelativePath
      (hΦ := flow.characteristic) (s := s) (h := h) (b := b) hs hT hhle
      (scalePhase b h (Z c), scalePhase b h (Z p'))
    have hMcont_pair : ContinuousOn
        (fun r : ℝ => predictionMAt row N lval flow.Φ s r
          (unscalePhase b h (scalePhase b h (Z c)))
          (unscalePhase b h (scalePhase b h (Z p')))) (Set.Icc (0 : ℝ) h) :=
      continuousOn_predictionMAt_ind flow.characteristic hs hT hhle row N lval hN hlpos _ _
    have hbound := scaledVelocitySummand_diff_le (s := s) (Φ := flow.Φ)
      (lval := lval) (γ₁ := fun r _ => γ c r) (γ₂ := fun r _ => γ p' r)
      (w₀ := (scalePhase b h (Z c), scalePhase b h (Z p')))
      (ε := 2 * ε) (u := r) hχ hrow hd hN hlval hlh hQ hr
      (by positivity) hεmaj hclose_pair hcont_act_pair hcont_ind_pair hMcont_pair
    rw [hun₁, hun₂ p', ← predictionH_eq_predictionHAt row N lval flow.Φ s c p' Z] at hbound
    calc ‖scaledVelocitySummand α χ row N lval b h (fun r _ => γ c r)
          (fun r _ => γ p' r) r (scalePhase b h (Z c), scalePhase b h (Z p')) -
        scaledVelocitySummand α χ row N lval b h ind ind r
          (scalePhase b h (Z c), scalePhase b h (Z p'))‖
        ≤ 9 * (hQ.C 1) * predictionH row N lval flow.Φ s c p' Z * (2 * ε) := hbound
      _ = 18 * (hQ.C 1) * predictionH row N lval flow.Φ s c p' Z * ε := by ring
  -- Step 2: summand primitive bounds
  have hQcont_act : ∀ p' : Fin N, ContinuousOn (fun r : ℝ => Qact p' r)
      (Set.Icc (0 : ℝ) h) := by
    intro p'
    have hγsub : ContinuousOn (fun r : ℝ => γ c r - γ p' r) (Set.Icc (0 : ℝ) h) :=
      (hγcont c).sub (hγcont p')
    exact continuousOn_predictionQ_comp hχ hγsub
  have hIcont : ∀ k : Fin N, ContinuousOn (fun r : ℝ => I k r) (Set.Icc (0 : ℝ) h) := by
    intro k
    exact continuousOn_independentPath flow.characteristic hs hT hhle (Z k)
  have hQcont_ind : ∀ p' : Fin N, ContinuousOn (fun r : ℝ => Qind p' r)
      (Set.Icc (0 : ℝ) h) := by
    intro p'
    have hIsub : ContinuousOn (fun r : ℝ => I c r - I p' r) (Set.Icc (0 : ℝ) h) :=
      (hIcont c).sub (hIcont p')
    exact continuousOn_predictionQ_comp hχ hIsub
  have hprim : ∀ p' ∈ S, ∀ r ∈ Set.Icc (0 : ℝ) u,
      ‖∫ q in (0 : ℝ)..r, diff p' q‖ ≤ (b / h) * bnd p' := by
    intro p' hp' r hr
    have hru_h : r ≤ h := le_trans hr.2 hu_h
    have hsub_u : Set.uIcc (0 : ℝ) r ⊆ Set.uIcc (0 : ℝ) h := by
      rw [uIcc_of_le hr.1, uIcc_of_le hhpos.le]
      intro x hx
      exact ⟨hx.1, le_trans hx.2 hru_h⟩
    have hQa_int : IntervalIntegrable (fun q : ℝ => (N : ℝ)⁻¹ • Qact p' q) volume (0 : ℝ) r := by
      have hcont : ContinuousOn (fun q : ℝ => (N : ℝ)⁻¹ • Qact p' q) (Set.Icc (0 : ℝ) h) :=
        continuousOn_smul_const_fun (hQcont_act p') _
      have h' : ContinuousOn (fun q : ℝ => (N : ℝ)⁻¹ • Qact p' q) (Set.uIcc (0 : ℝ) r) := by
        rw [uIcc_of_le hr.1]
        exact hcont.mono (by
          intro x hx; exact ⟨hx.1, le_trans hx.2 hru_h⟩)
      exact h'.intervalIntegrable
    have hQi_int : IntervalIntegrable (fun q : ℝ => (N : ℝ)⁻¹ • Qind p' q) volume (0 : ℝ) r := by
      have hcont : ContinuousOn (fun q : ℝ => (N : ℝ)⁻¹ • Qind p' q) (Set.Icc (0 : ℝ) h) :=
        continuousOn_smul_const_fun (hQcont_ind p') _
      have h' : ContinuousOn (fun q : ℝ => (N : ℝ)⁻¹ • Qind p' q) (Set.uIcc (0 : ℝ) r) := by
        rw [uIcc_of_le hr.1]
        exact hcont.mono (by
          intro x hx; exact ⟨hx.1, le_trans hx.2 hru_h⟩)
      exact h'.intervalIntegrable
    have hint_eq : (∫ q in (0 : ℝ)..r, diff p' q) =
        (∫ q in (0 : ℝ)..r, (N : ℝ)⁻¹ • Qact p' q) -
          ∫ q in (0 : ℝ)..r, (N : ℝ)⁻¹ • Qind p' q :=
      intervalIntegral.integral_sub hQa_int hQi_int
    have hact_eq : (∫ q in (0 : ℝ)..r, (N : ℝ)⁻¹ • Qact p' q) =
        (b / h : ℝ) • scaledVelocitySummand α χ row N lval b h
          (fun r _ => γ c r) (fun r _ => γ p' r) r
          (scalePhase b h (Z c), scalePhase b h (Z p')) := by
      rw [← smul_scaledVelocitySummand_const (α := α) (χ := χ) (row := row) (N := N)
        (lval := lval) hbpos.ne' hhpos.ne' (γ c) (γ p') _ r]
    have hind_eq : (∫ q in (0 : ℝ)..r, (N : ℝ)⁻¹ • Qind p' q) =
        (b / h : ℝ) • scaledVelocitySummand α χ row N lval b h ind ind r
          (scalePhase b h (Z c), scalePhase b h (Z p')) := by
      have hQind_fun : (fun q : ℝ => (N : ℝ)⁻¹ • Qind p' q) =
          fun q => (N : ℝ)⁻¹ • predictionQ α χ row N lval
            (position (independentRel flow.Φ s q (Z c) (Z p')))
            (velocity (independentRel flow.Φ s q (Z c) (Z p'))) := by
        funext q
        rfl
      rw [hQind_fun, ← smul_scaledVelocitySummand_ind (α := α) (χ := χ) (row := row) (N := N)
        (lval := lval) hbpos.ne' hhpos.ne' flow.Φ s (Z c) (Z p') r]
    rw [hint_eq, hact_eq, hind_eq]
    have hEqSmul : (b / h : ℝ) • scaledVelocitySummand α χ row N lval b h
          (fun r _ => γ c r) (fun r _ => γ p' r) r
          (scalePhase b h (Z c), scalePhase b h (Z p')) -
        (b / h : ℝ) • scaledVelocitySummand α χ row N lval b h ind ind r
          (scalePhase b h (Z c), scalePhase b h (Z p')) =
        (b / h : ℝ) • (scaledVelocitySummand α χ row N lval b h
          (fun r _ => γ c r) (fun r _ => γ p' r) r
          (scalePhase b h (Z c), scalePhase b h (Z p')) -
          scaledVelocitySummand α χ row N lval b h ind ind r
          (scalePhase b h (Z c), scalePhase b h (Z p'))) := by
      rw [smul_sub]
    rw [hEqSmul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hbpos hhpos)]
    calc (b / h) * ‖scaledVelocitySummand α χ row N lval b h
            (fun r _ => γ c r) (fun r _ => γ p' r) r
            (scalePhase b h (Z c), scalePhase b h (Z p')) -
          scaledVelocitySummand α χ row N lval b h ind ind r
            (scalePhase b h (Z c), scalePhase b h (Z p'))‖
        ≤ (b / h) * (18 * (hQ.C 1) * predictionH row N lval flow.Φ s c p' Z * ε) := by
          gcongr
          exact hsummand_bound p' hp' r ⟨hr.1, hru_h⟩
      _ = (b / h) * bnd p' := rfl
  -- Step 3: continuity of the summand differences
  have hdiff_cont : ∀ p' ∈ S, ContinuousOn (fun r : ℝ => diff p' r)
      (Set.Icc (0 : ℝ) u) := by
    intro p' hp'
    have hQa : ContinuousOn (fun r : ℝ => (N : ℝ)⁻¹ • Qact p' r) (Set.Icc (0 : ℝ) u) := by
      refine continuousOn_smul_const_fun ((hQcont_act p').mono ?_) _
      intro r hr
      exact ⟨hr.1, le_trans hr.2 hu_h⟩
    have hQi : ContinuousOn (fun r : ℝ => (N : ℝ)⁻¹ • Qind p' r) (Set.Icc (0 : ℝ) u) := by
      refine continuousOn_smul_const_fun ((hQcont_ind p').mono ?_) _
      intro r hr
      exact ⟨hr.1, le_trans hr.2 hu_h⟩
    exact hQa.sub hQi
  -- Step 4: continuity of the two sums
  have hcontA : ContinuousOn rhsA (Set.Icc (0 : ℝ) u) := by
    have hsum : ContinuousOn (fun r : ℝ => ∑ p' ∈ S, Qact p' r) (Set.Icc (0 : ℝ) u) := by
      refine continuousOn_finsetSum S (fun p' hp' => ?_)
      exact (hQcont_act p').mono (by
        intro r hr; exact ⟨hr.1, le_trans hr.2 hu_h⟩)
    exact continuousOn_smul_const_fun hsum _
  have hcontI : ContinuousOn rhsI (Set.Icc (0 : ℝ) u) := by
    have hsum : ContinuousOn (fun r : ℝ => ∑ p' ∈ S, Qind p' r) (Set.Icc (0 : ℝ) u) := by
      refine continuousOn_finsetSum S (fun p' hp' => ?_)
      exact (hQcont_ind p').mono (by
        intro r hr; exact ⟨hr.1, le_trans hr.2 hu_h⟩)
    exact continuousOn_smul_const_fun hsum _
  have hsplit : ∀ r : ℝ, rhsA r - rhsI r = ∑ p' ∈ S, diff p' r := by
    intro r
    simp only [rhsA, rhsI, diff, Qact, Qind, Finset.smul_sum, Finset.sum_sub_distrib, smul_sub]
  have hbound := scalePhase_integralUpdate_sub_le_finset
    (ι := Fin N) S rhsA rhsI diff (Z c) (u := u) (b := b) (h := h)
    hu.1 hu_h hbpos hhpos hcontA hcontI hdiff_cont hsplit bnd
    (fun p' _ => by
      have hC1 : 0 ≤ hQ.C 1 := hQ.C_nonneg 1
      have hH : 0 ≤ predictionH row N lval flow.Φ s c p' Z :=
        predictionH_nonneg row N lval flow.Φ s c p' Z hN hlpos hlh
      positivity) hprim
  -- Step 5: row sum bound
  have hrow_bound : predictionHSum row N lval flow.Φ s c a a' Z ≤
      C * predictionTarget row N j := by
    have hgoodAt := hgood j c a a'
    unfold PredictionRowGoodAt at hgoodAt
    have h0 := hgoodAt 0 ⟨le_rfl, hhpos.le⟩
    have hproc : predictionForceProcess α T χ f row flow s N lval c a a' 0 Z = 0 := by
      simp [predictionForceProcess]
    change predictionHSum row N lval flow.Φ s c a a' Z +
        (h / lval) * ‖predictionForceProcess α T χ f row flow s N lval c a a' 0 Z‖ ≤
        C * predictionTarget row N j at h0
    simpa [hproc] using h0
  have hsum_bound : (∑ p' ∈ S, bnd p') ≤ 18 * (hQ.C 1) * (C * predictionTarget row N j) * ε := by
    have hS : (∑ p' ∈ S, bnd p') =
        18 * (hQ.C 1) * ε * ∑ p' ∈ S, predictionH row N lval flow.Φ s c p' Z := by
      simp only [bnd]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro p' hp'
      ring
    rw [hS]
    have hC1 : 0 ≤ hQ.C 1 := hQ.C_nonneg 1
    have hsumH : (∑ p' ∈ S, predictionH row N lval flow.Φ s c p' Z) =
        predictionHSum row N lval flow.Φ s c a a' Z := rfl
    rw [hsumH]
    have hprod : 0 ≤ 18 * (hQ.C 1) * ε := by positivity
    calc 18 * (hQ.C 1) * ε * predictionHSum row N lval flow.Φ s c a a' Z
        ≤ 18 * (hQ.C 1) * ε * (C * predictionTarget row N j) := by
          gcongr
      _ = 18 * (hQ.C 1) * (C * predictionTarget row N j) * ε := by ring
  exact hbound.trans hsum_bound

end RieszChaos.ProofsB

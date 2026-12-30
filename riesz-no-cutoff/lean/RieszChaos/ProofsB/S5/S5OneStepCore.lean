module

public import RieszChaos.ProofsB.S5.S5Core

/-!
# S5 one-step update closeness

The one-step contraction and forcing estimates and the main theorem
`prediction_update_step_close`: an update of the prediction recursion
differs from the independent Vlasov characteristic by its `eq:good`
forcing term plus the `eq:links` contraction of the input displacement.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

lemma continuousOn_smul_const_fun {X : Type*} [TopologicalSpace X] {s : Set X}
    {f : X → Pos} (h : ContinuousOn f s) (c : ℝ) :
    ContinuousOn (fun x => c • f x) s := by
  have h' := h.const_smul c
  change ContinuousOn (fun x => c • f x) s at h'
  exact h'

lemma scalePhase_add (b h : ℝ) (z z' : Phase) :
    scalePhase b h (z + z') = scalePhase b h z + scalePhase b h z' := by
  rcases z with ⟨x, v⟩; rcases z' with ⟨x', v'⟩
  apply Prod.ext <;> ext i <;> simp [scalePhase, smul_add]

lemma scalePhase_sub_apply (b h : ℝ) (z z' : Phase) :
    scalePhase b h (z - z') = scalePhase b h z - scalePhase b h z' :=
  scalePhase_sub b h z z'

lemma scaledPredictionQ_scalePhase {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ}
    {lval b h : ℝ} (hb : b ≠ 0) (hh : h ≠ 0) (q : Phase) :
    scaledPredictionQ α χ row N lval b h (scalePhase b h q) =
      (h / b : ℝ) • predictionQ α χ row N lval q.1 q.2 := by
  unfold scaledPredictionQ
  have h1 : b • ((b⁻¹ : ℝ) • q.1) = q.1 := by
    rw [smul_smul, mul_inv_cancel₀ hb, one_smul]
  have h2 : ((b / h : ℝ)) • (((h / b : ℝ)) • q.2) = q.2 := by
    rw [smul_smul]
    have : (b / h : ℝ) * (h / b : ℝ) = 1 := by field_simp [hb, hh]
    rw [this, one_smul]
  simp only [scalePhase]
  rw [h1, h2]

lemma scaledRelativePath_const (b h : ℝ) (γ₁ γ₂ : ℝ → Phase) (r : ℝ)
    (w : Phase × Phase) :
    scaledRelativePath b h (fun r _ => γ₁ r) (fun r _ => γ₂ r) r w =
      scalePhase b h (γ₁ r - γ₂ r) := by
  unfold scaledRelativePath scaledPath
  simp only
  rw [← scalePhase_sub]

lemma scaledRelativePath_ind (b h : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s r : ℝ)
    (w : Phase × Phase) :
    scaledRelativePath b h
        (fun r z => independentPath Φ s r z)
        (fun r z => independentPath Φ s r z) r w =
      scalePhase b h
        (independentPath Φ s r (unscalePhase b h w.1) -
          independentPath Φ s r (unscalePhase b h w.2)) := by
  unfold scaledRelativePath scaledPath
  simp only
  rw [← scalePhase_sub]

/-- The scaled velocity summand for constant input paths is the integral of
the unscaled regularised force. -/
lemma smul_scaledVelocitySummand_const {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ}
    {lval b h : ℝ} (hb : b ≠ 0) (hh : h ≠ 0)
    (γ₁ γ₂ : ℝ → Phase) (w : Phase × Phase) (u : ℝ) :
    (b / h : ℝ) • scaledVelocitySummand α χ row N lval b h
        (fun r _ => γ₁ r) (fun r _ => γ₂ r) u w =
      ∫ r in (0 : ℝ)..u,
        ((N : ℝ)⁻¹ • predictionQ α χ row N lval
          (position (γ₁ r - γ₂ r)) (velocity (γ₁ r - γ₂ r))) := by
  unfold scaledVelocitySummand
  rw [smul_comm (b / h : ℝ) ((N : ℝ)⁻¹)]
  have hsmul : (b / h : ℝ) * (h / b : ℝ) = 1 := by field_simp [hb, hh]
  have hcongr : (fun r : ℝ => scaledPredictionQ α χ row N lval b h
        (scaledRelativePath b h (fun r _ => γ₁ r) (fun r _ => γ₂ r) r w)) =
      fun r => (h / b : ℝ) • predictionQ α χ row N lval
        (position (γ₁ r - γ₂ r)) (velocity (γ₁ r - γ₂ r)) := by
    funext r
    rw [scaledRelativePath_const, scaledPredictionQ_scalePhase hb hh]
    rfl
  rw [hcongr, intervalIntegral.integral_smul]
  simp only [smul_smul, mul_assoc, hsmul, mul_one]
  rw [← intervalIntegral.integral_smul]

/-- The scaled velocity summand for the independent path families is the
integral of the unscaled force at the independent relative marks. -/
lemma smul_scaledVelocitySummand_ind {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ}
    {lval b h : ℝ} (hb : b ≠ 0) (hh : h ≠ 0)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z₁ z₂ : Phase) (u : ℝ) :
    (b / h : ℝ) • scaledVelocitySummand α χ row N lval b h
        (fun r z => independentPath Φ s r z)
        (fun r z => independentPath Φ s r z) u
        (scalePhase b h z₁, scalePhase b h z₂) =
      ∫ r in (0 : ℝ)..u,
        ((N : ℝ)⁻¹ • predictionQ α χ row N lval
          (position (independentRel Φ s r z₁ z₂)) (velocity (independentRel Φ s r z₁ z₂))) := by
  unfold scaledVelocitySummand
  rw [smul_comm (b / h : ℝ) ((N : ℝ)⁻¹)]
  have hsmul : (b / h : ℝ) * (h / b : ℝ) = 1 := by field_simp [hb, hh]
  have hun₁ : unscalePhase b h (scalePhase b h z₁) = z₁ :=
    unscalePhase_scalePhase hb hh z₁
  have hun₂ : unscalePhase b h (scalePhase b h z₂) = z₂ :=
    unscalePhase_scalePhase hb hh z₂
  have hcongr : (fun r : ℝ => scaledPredictionQ α χ row N lval b h
        (scaledRelativePath b h
          (fun r z => independentPath Φ s r z)
          (fun r z => independentPath Φ s r z) r
          (scalePhase b h z₁, scalePhase b h z₂))) =
      fun r => (h / b : ℝ) • predictionQ α χ row N lval
        (position (independentRel Φ s r z₁ z₂)) (velocity (independentRel Φ s r z₁ z₂)) := by
    funext r
    rw [scaledRelativePath_ind]
    simp only [hun₁, hun₂]
    rw [scaledPredictionQ_scalePhase hb hh]
    rfl
  rw [hcongr, intervalIntegral.integral_smul]
  simp only [smul_smul, mul_assoc, hsmul, mul_one]
  rw [← intervalIntegral.integral_smul]

/-- `H^l_{ik} ≥ 0`. -/
lemma predictionH_nonneg (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i k : Fin N) (Z : Config N)
    (hN : 1 ≤ N) (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    0 ≤ predictionH row N lval Φ s i k Z := by
  unfold predictionH predictionMAt predictionM
  have hhpos : 0 < signH row N := signH_pos'' row hN
  refine mul_nonneg (div_nonneg hhpos.le (Nat.cast_nonneg N)) ?_
  refine intervalIntegral.integral_nonneg hhpos.le (fun r hr => ?_)
  have hbase : 0 < predictionRadius row N lval
      (velocity (independentRel Φ s r (Z i) (Z k))) +
      ‖position (independentRel Φ s r (Z i) (Z k))‖ :=
    add_pos_of_pos_of_nonneg (predictionRadius_pos row hN hl _) (norm_nonneg _)
  have hpow := Real.rpow_nonneg hbase.le (-3 + (row.d : ℝ))
  linarith

lemma predictionHSum_nonneg (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i j₁ j₂ : Fin N) (Z : Config N)
    (hN : 1 ≤ N) (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    0 ≤ predictionHSum row N lval Φ s i j₁ j₂ Z := by
  unfold predictionHSum
  exact Finset.sum_nonneg fun k _ => predictionH_nonneg row N lval Φ s i k Z hN hl hlh

lemma continuousOn_predictionQ_comp {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ}
    {lval : ℝ} (hχ : SmoothCutoff χ) {f : ℝ → Phase} {s : Set ℝ}
    (hf : ContinuousOn f s) :
    ContinuousOn (fun r : ℝ => predictionQ α χ row N lval
      (position (f r)) (velocity (f r))) s := by
  have hQ : Continuous (fun q : Phase => predictionQ α χ row N lval q.1 q.2) := by
    simpa [position, velocity] using continuous_predictionQ hχ row N lval
  exact hQ.comp_continuousOn hf

/-- Contraction estimate for one prediction update: if the input paths are
close to the independent paths in the scaled coordinates, then the update due
to the force sum at the actual paths differs from the update at the
independent relative marks by the `eq:links` row contraction. -/
theorem update_contraction_bound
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
    obtain ⟨r0, hr0⟩ := (isSignScaleRow_iff_exists).1 hrow
    have hb := prediction_good_row_bound hC flow s N Z hgood r0 j c a a'
    simpa [hr0, lval] using hb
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


end RieszChaos

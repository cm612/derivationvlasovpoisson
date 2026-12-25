module

public import RieszChaos.ProofsB.S5.Local.S5LocalDiffFderiv

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

set_option maxHeartbeats 400000 in
/-- Data produced by the pointwise `9`-comparability of the majorant on a
segment between two relative paths close to the independent relative path. -/
lemma local_majorant_data
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    {γ₁ γ₂ : ℝ → Phase → Phase} {B : ℝ → Phase} {w : Phase × Phase} {ε : ℝ}
    (hclose₁ : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scaledRelativePath (signBPrime row N) (signH row N) γ₁
          (fun r _ => B r) q w -
        scaledRelativePath (signBPrime row N) (signH row N)
          (fun r z => independentPath Φ s r z)
          (fun r z => independentPath Φ s r z) q w‖ ≤ ε)
    (hclose₂ : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scaledRelativePath (signBPrime row N) (signH row N) γ₂
          (fun r _ => B r) q w -
        scaledRelativePath (signBPrime row N) (signH row N)
          (fun r z => independentPath Φ s r z)
          (fun r z => independentPath Φ s r z) q w‖ ≤ ε)
    (hε : signBPrime row N * ε * (predictionP row + 1) ≤ lval / 2) :
    let b : ℝ := signBPrime row N
    let h : ℝ := signH row N
    let z₁ : Phase := unscalePhase b h w.1
    let z₂ : Phase := unscalePhase b h w.2
    let M : ℝ → ℝ := fun q => 9 * predictionMAt row N lval Φ s q z₁ z₂
    (∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      predictionMScaled row N lval (signBPrime row N) (signH row N)
        (scaledRelativePath (signBPrime row N) (signH row N) γ₂
          (fun r _ => B r) q w) ≤ M q) ∧
    (∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ∀ x ∈ segment ℝ
        (scaledRelativePath (signBPrime row N) (signH row N) γ₁
          (fun r _ => B r) q w)
        (scaledRelativePath (signBPrime row N) (signH row N) γ₂
          (fun r _ => B r) q w),
        predictionMScaled row N lval (signBPrime row N) (signH row N) x ≤ M q) ∧
    IntervalIntegrable M volume (0 : ℝ) (signH row N) ∧
    (∀ q ∈ Set.Icc (0 : ℝ) (signH row N), 0 ≤ M q) ∧
    (∫ q in (0 : ℝ)..(signH row N), M q =
      9 * ((N : ℝ) / (signH row N)) *
        predictionHAt row N lval Φ s (unscalePhase (signBPrime row N) (signH row N) w.1)
          (unscalePhase (signBPrime row N) (signH row N) w.2)) := by
  intro b h z₁ z₂ M
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hhle : h ≤ 1 := signH_le_one'' row hrow hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hN
  have href_unfold : ∀ q : ℝ,
      predictionMScaled row N lval b h
        (scaledRelativePath b h
          (fun r z => independentPath Φ s r z)
          (fun r z => independentPath Φ s r z) q w) =
      predictionMAt row N lval Φ s q z₁ z₂ := by
    intro q
    rw [← predictionMAt_eq_scaled_ind row N lval Φ s q b h hbpos.ne' hhpos.ne' w]
  constructor
  · intro q hq
    have h1 := predictionMScaled_le_of_close row hd hrow hN hl hlh
      (hclose₂ q hq) hε
    rw [href_unfold q] at h1
    dsimp [M]
    exact h1
  constructor
  · intro q hq x hx
    have h1 := predictionMScaled_le_of_close_segment row hd hrow hN hl hlh
      (hclose₁ q hq) (hclose₂ q hq) hε hx
    rw [href_unfold q] at h1
    dsimp [M]
    exact h1
  constructor
  · have hcont : ContinuousOn (fun q : ℝ => 9 * predictionMAt row N lval Φ s q z₁ z₂)
        (Set.Icc (0 : ℝ) h) :=
      (continuousOn_predictionMAt_all hΦ hs hT hhle row N lval hN hl z₁ z₂).const_mul 9
    have hcont_u : ContinuousOn (fun q : ℝ => 9 * predictionMAt row N lval Φ s q z₁ z₂)
        (Set.uIcc (0 : ℝ) (signH row N)) := by
      rw [Set.uIcc_of_le hhpos.le]
      exact hcont
    dsimp [M]
    exact hcont_u.intervalIntegrable
  constructor
  · intro q hq
    dsimp [M]
    have h1 : 0 ≤ predictionMAt row N lval Φ s q z₁ z₂ :=
      predictionM_nonneg row hN hl
        (position (independentRel Φ s q z₁ z₂)) (velocity (independentRel Φ s q z₁ z₂))
    positivity
  · dsimp [M]
    have hInt : ∫ q in (0 : ℝ)..(signH row N), predictionMAt row N lval Φ s q z₁ z₂ =
        ((N : ℝ) / (signH row N)) * predictionHAt row N lval Φ s z₁ z₂ := by
      rw [predictionHAt]
      change (∫ q in (0 : ℝ)..(signH row N), predictionMAt row N lval Φ s q z₁ z₂) =
        ((N : ℝ) / (signH row N)) * ((signH row N / (N : ℝ)) *
          ∫ q in (0 : ℝ)..(signH row N), predictionMAt row N lval Φ s q z₁ z₂)
      have hfac : ((N : ℝ) / (signH row N)) * ((signH row N / (N : ℝ)) *
          ∫ q in (0 : ℝ)..(signH row N), predictionMAt row N lval Φ s q z₁ z₂) =
          (((N : ℝ) / (signH row N)) * (signH row N / (N : ℝ))) *
            ∫ q in (0 : ℝ)..(signH row N), predictionMAt row N lval Φ s q z₁ z₂ := by ring
      rw [hfac]
      have hone : ((N : ℝ) / (signH row N)) * (signH row N / (N : ℝ)) = 1 := by
        field_simp [hhpos.ne', hNpos.ne']
        exact div_self hhpos.ne'
      rw [hone, one_mul]
    calc ∫ q in (0 : ℝ)..(signH row N),
          9 * predictionMAt row N lval Φ s q z₁ z₂
        = 9 * ∫ q in (0 : ℝ)..(signH row N), predictionMAt row N lval Φ s q z₁ z₂ := by
          rw [intervalIntegral.integral_const_mul]
      _ = 9 * (((N : ℝ) / (signH row N)) * predictionHAt row N lval Φ s z₁ z₂) := by
          rw [hInt]
      _ = 9 * ((N : ℝ) / (signH row N)) * predictionHAt row N lval Φ s z₁ z₂ := by ring


set_option maxHeartbeats 400000 in
/-- Minimal local order-two derivative-difference estimate for one scaled
summand update.

The majorant is not assumed abstractly: `local_majorant_data` produces the
segment majorant `M q = 9 * predictionMAt ...` from the two independent-path
closeness estimates and their neighbourhood inequality.  Its interval
integral is exactly `9 * (N / signH) * predictionHAt`, so substituting it in
`norm_fderivScaledSummandUpdate_diff_le_local` leaves the explicit `9`-factor
local estimate below. -/
theorem norm_fderivScaledSummandUpdate_diff_le_local_of_close
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ}
    {γ₁ γ₂ : ℝ → Phase → Phase} {B : ℝ → Phase} {z w₂ : Phase}
    {s ε D1 δp δJ u : ℝ}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hN : 1 ≤ N) (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (hQ1 : PredictionScaledForceDerivInput α χ row N lval 1)
    (hQ2 : PredictionScaledForceDerivInput α χ row N lval 2)
    (hγ₁cont : ∀ x : Phase, ContinuousOn (fun r : ℝ =>
      scaledPath (signBPrime row N) (signH row N) γ₁ r x)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hγ₂cont : ∀ x : Phase, ContinuousOn (fun r : ℝ =>
      scaledPath (signBPrime row N) (signH row N) γ₂ r x)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hJ₁cont : ∀ x : Phase, ContinuousOn (fun r : ℝ =>
      fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ₁ r) x)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hJ₂cont : ∀ x : Phase, ContinuousOn (fun r : ℝ =>
      fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ₂ r) x)
      (Set.Icc (0 : ℝ) (signH row N)))
    (hBcont : ContinuousOn B (Set.Icc (0 : ℝ) (signH row N)))
    (hclose₁ : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scaledRelativePath (signBPrime row N) (signH row N) γ₁
          (fun r _ => B r) q (z, w₂) -
        scaledRelativePath (signBPrime row N) (signH row N)
          (fun r x => independentPath Φ s r x)
          (fun r x => independentPath Φ s r x) q (z, w₂)‖ ≤ ε)
    (hclose₂ : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scaledRelativePath (signBPrime row N) (signH row N) γ₂
          (fun r _ => B r) q (z, w₂) -
        scaledRelativePath (signBPrime row N) (signH row N)
          (fun r x => independentPath Φ s r x)
          (fun r x => independentPath Φ s r x) q (z, w₂)‖ ≤ ε)
    (hε : signBPrime row N * ε * (predictionP row + 1) ≤ lval / 2)
    (hD₁ : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ₁ q) z‖ ≤ D1)
    (hδp : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scaledPath (signBPrime row N) (signH row N) γ₁ q z -
        scaledPath (signBPrime row N) (signH row N) γ₂ q z‖ ≤ δp)
    (hδJ : ∀ q ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ₁ q) z -
        fderiv ℝ (scaledPath (signBPrime row N) (signH row N) γ₂ q) z‖ ≤ δJ)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N)) :
    ‖fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
        (lval := lval) (b := signBPrime row N) (h := signH row N)
        (γ := γ₁) (B := B) (w₂ := w₂) u z -
      fderivScaledSummandUpdate (α := α) (χ := χ) (row := row) (N := N)
        (lval := lval) (b := signBPrime row N) (h := signH row N)
        (γ := γ₂) (B := B) (w₂ := w₂) u z‖ ≤
      9 * (hQ2.C 2 * (signBPrime row N / lval) * δp * D1 +
          hQ1.C 1 * δJ) *
        predictionHAt row N lval Φ s
          (unscalePhase (signBPrime row N) (signH row N) z)
          (unscalePhase (signBPrime row N) (signH row N) w₂) := by
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hbpos : 0 < b := signBPrime_pos' row hN
  have hhpos : 0 < h := signH_pos'' row hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hN
  let z₁ : Phase := unscalePhase b h z
  let z₂ : Phase := unscalePhase b h w₂
  let M : ℝ → ℝ := fun q => 9 * predictionMAt row N lval Φ s q z₁ z₂
  have hdata := local_majorant_data (α := α) (T := T) (f := f) (Φ := Φ)
    (hΦ := hΦ) (s := s) (hs := hs) (hT := hT) (row := row) (hrow := hrow)
    (hd := hd) (N := N) (hN := hN) (lval := lval) (hl := hl) (hlh := hlh)
    (γ₁ := γ₁) (γ₂ := γ₂) (B := B) (w := (z, w₂)) (ε := ε)
    hclose₁ hclose₂ hε
  dsimp only at hdata
  rcases hdata with ⟨hM₂, hMseg, hMint, hMnonneg, hMint_eq⟩
  have hD1_nonneg : 0 ≤ D1 :=
    le_trans (norm_nonneg _) (hD₁ 0 ⟨le_rfl, hhpos.le⟩)
  have hδp0 : 0 ≤ δp :=
    le_trans (norm_nonneg _) (hδp 0 ⟨le_rfl, hhpos.le⟩)
  have hδJ0 : 0 ≤ δJ :=
    le_trans (norm_nonneg _) (hδJ 0 ⟨le_rfl, hhpos.le⟩)
  have hmain := norm_fderivScaledSummandUpdate_diff_le_local
    (α := α) (χ := χ) (row := row) (N := N) (lval := lval)
    (γ₁ := γ₁) (γ₂ := γ₂) (B := B) (w₂ := w₂)
    hχ hN hl hQ1 hQ2 hγ₁cont hγ₂cont hJ₁cont hJ₂cont hBcont
    hD1_nonneg hδp0 hδJ0 hD₁ hδp hδJ hM₂ hMseg hMint hMnonneg hu
  refine hmain.trans (le_of_eq ?_)
  rw [hMint_eq]
  have hfac : (N : ℝ)⁻¹ * signH row N * ((N : ℝ) / signH row N) = 1 := by
    rw [div_eq_mul_inv]
    calc (N : ℝ)⁻¹ * signH row N * ((N : ℝ) * (signH row N)⁻¹)
        = ((N : ℝ)⁻¹ * (N : ℝ)) * (signH row N * (signH row N)⁻¹) := by ring
      _ = 1 := by
          rw [inv_mul_cancel₀ hNpos.ne', mul_inv_cancel₀ hhpos.ne']
          ring
  calc
    (N : ℝ)⁻¹ * signH row N *
        (hQ2.C 2 * (signBPrime row N / lval) * δp * D1 + hQ1.C 1 * δJ) *
        (9 * ((N : ℝ) / signH row N) *
          predictionHAt row N lval Φ s
            (unscalePhase (signBPrime row N) (signH row N) z)
            (unscalePhase (signBPrime row N) (signH row N) w₂))
      = ((N : ℝ)⁻¹ * signH row N * ((N : ℝ) / signH row N)) *
          (9 * (hQ2.C 2 * (signBPrime row N / lval) * δp * D1 + hQ1.C 1 * δJ) *
            predictionHAt row N lval Φ s
              (unscalePhase (signBPrime row N) (signH row N) z)
              (unscalePhase (signBPrime row N) (signH row N) w₂)) := by ring
    _ = 9 * (hQ2.C 2 * (signBPrime row N / lval) * δp * D1 + hQ1.C 1 * δJ) *
          predictionHAt row N lval Φ s
            (unscalePhase (signBPrime row N) (signH row N) z)
            (unscalePhase (signBPrime row N) (signH row N) w₂) := by
          rw [hfac, one_mul]

end RieszChaos

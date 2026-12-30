module

public import RieszChaos.ProofsB.S9.A4VlasovFrame
public import RieszChaos.ProofsB.Sign.SignBasic

@[expose] public section

open Set Filter MeasureTheory Topology
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos

open RieszChaos.ProofsB

/-- Two characteristic families with the same `BaseProfile` agree on the
whole profile time strip `[0,T+1]`, by forward uniqueness from time `0`,
backward uniqueness to time `0`, and two-parameter composition through `0`. -/
lemma characteristic_eq_on_profile {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f)
    {Φ Ψ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    (hΨ : IsVlasovCharacteristicFamily α T f Ψ) :
    ∀ t ∈ profileTimeInterval T, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      Φ t s z = Ψ t s z := by
  intro t ht s hs z
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hbase.hT]⟩
  have hfw := characteristic_forward_eq (α := α) (T := T) hbase hΦ hΨ t ht
  have hbw := characteristic_backward_eq (α := α) (T := T) hbase hΦ hΨ s hs
  calc
    Φ t s z = Φ t 0 (Φ 0 s z) := (hΦ.composition t ht 0 h0 s hs z).symm
    _ = Ψ t 0 (Ψ 0 s z) := by rw [hfw, hbw]
    _ = Ψ t s z := hΨ.composition t ht 0 h0 s hs z

/-- `integralUpdate` only depends on the right-hand side on the integration
interval `[0,u]` (for `u ≥ 0`). -/
lemma integralUpdate_congr_Icc {rhs₁ rhs₂ : ℝ → Pos} {z₁ z₂ : Phase} {u : ℝ}
    (hz : z₁ = z₂) (hu : 0 ≤ u)
    (hr : ∀ r ∈ Set.Icc (0 : ℝ) u, rhs₁ r = rhs₂ r) :
    integralUpdate rhs₁ z₁ u = integralUpdate rhs₂ z₂ u := by
  subst hz
  unfold integralUpdate position velocity
  have hvel : ∫ r in (0 : ℝ)..u, rhs₁ r = ∫ r in (0 : ℝ)..u, rhs₂ r := by
    refine intervalIntegral.integral_congr ?_
    intro r hrI
    rw [Set.uIcc_of_le hu] at hrI
    exact hr r hrI
  have hinner : ∀ r ∈ Set.Icc (0 : ℝ) u,
      (∫ q in (0 : ℝ)..r, rhs₁ q) = (∫ q in (0 : ℝ)..r, rhs₂ q) := by
    intro r hrI
    refine intervalIntegral.integral_congr ?_
    intro q hqI
    rw [Set.uIcc_of_le hrI.1] at hqI
    exact hr q ⟨hqI.1, le_trans hqI.2 hrI.2⟩
  have hpos : ∫ r in (0 : ℝ)..u, (z₁.2 + ∫ q in (0 : ℝ)..r, rhs₁ q) =
      ∫ r in (0 : ℝ)..u, (z₁.2 + ∫ q in (0 : ℝ)..r, rhs₂ q) := by
    refine intervalIntegral.integral_congr ?_
    intro r hrI
    rw [Set.uIcc_of_le hu] at hrI
    simp only [hinner r hrI]
  simp only [hpos, hvel]

/-- `independentPath` agrees for two families that agree on the profile strip,
for `s ∈ [0,T]` and `r ∈ [0,1]`. -/
lemma independentPath_congr_of_agree {T : ℝ} {Φ Ψ : ℝ → ℝ → Phase → Phase}
    (hΦΨ : ∀ t ∈ profileTimeInterval T, ∀ s ∈ profileTimeInterval T,
      ∀ z : Phase, Φ t s z = Ψ t s z)
    {s r : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (z : Phase) :
    independentPath Φ s r z = independentPath Ψ s r z := by
  have hst : s + r ∈ profileTimeInterval T :=
    ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr.2]⟩
  have hsp : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  simp only [independentPath]
  exact hΦΨ (s + r) hst s hsp z

/-- Congruence of `backgroundPath` in the characteristic family, for offsets
`u ∈ [0,1]`. -/
lemma backgroundPath_congr_of_agree {T : ℝ} {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ₁ Φ₂ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hΦΨ : ∀ t ∈ profileTimeInterval T, ∀ s' ∈ profileTimeInterval T,
      ∀ z : Phase, Φ₁ t s' z = Φ₂ t s' z)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∀ (t : ℕ) (k : Fin N) (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 → ∀ Z : Config N,
      backgroundPath α χ row Φ₁ n s N i j t k u Z =
        backgroundPath α χ row Φ₂ n s N i j t k u Z := by
  intro t
  induction t with
  | zero =>
      intro k u hu Z
      simp only [backgroundPath]
      exact independentPath_congr_of_agree hΦΨ hs hu (Z k)
  | succ t ih =>
      intro k u hu Z
      by_cases hk : k = i ∨ k = j
      · simp only [backgroundPath, dite_eq_left hk]
        exact independentPath_congr_of_agree hΦΨ hs hu (Z k)
      · simp only [backgroundPath, dite_eq_right hk]
        refine integralUpdate_congr_Icc rfl hu.1 ?_
        intro r hr
        have hru : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1, le_trans hr.2 hu.2⟩
        congr 1
        refine Finset.sum_congr rfl ?_
        intro p' hp'
        have hk_eq := ih k r hru Z
        have hp_eq := ih p' r hru Z
        simp only [hk_eq, hp_eq]

/-- Congruence of `testedPath` in the characteristic family, for offsets
`u ∈ [0,1]`, given the corresponding congruence of `backgroundPath`. -/
lemma testedPath_congr_of_agree {T : ℝ} {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ₁ Φ₂ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hΦΨ : ∀ t ∈ profileTimeInterval T, ∀ s' ∈ profileTimeInterval T,
      ∀ z : Phase, Φ₁ t s' z = Φ₂ t s' z)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hback : ∀ (t : ℕ) (k : Fin N) (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      ∀ Z : Config N,
      backgroundPath α χ row Φ₁ n s N i j t k u Z =
        backgroundPath α χ row Φ₂ n s N i j t k u Z) :
    ∀ (t : ℕ) (start : Fin N) (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      ∀ Z : Config N,
      testedPath α χ row Φ₁ n s N i j start t u Z =
        testedPath α χ row Φ₂ n s N i j start t u Z := by
  intro t
  induction t with
  | zero =>
      intro start u hu Z
      simp only [testedPath]
      exact independentPath_congr_of_agree hΦΨ hs hu (Z start)
  | succ t ih =>
      intro start u hu Z
      simp only [testedPath]
      refine integralUpdate_congr_Icc rfl hu.1 ?_
      intro r hr
      have hru : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1, le_trans hr.2 hu.2⟩
      congr 1
      refine Finset.sum_congr rfl ?_
      intro k hk
      have h1 := ih start r hru Z
      have h2 := hback n k r hru Z
      simp only [h1, h2]

/-- Congruence of `predictedPath` in the characteristic family, for offsets
`u ∈ [0,1]`. -/
lemma predictedPath_congr_of_agree {T : ℝ} {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ₁ Φ₂ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hΦΨ : ∀ t ∈ profileTimeInterval T, ∀ s' ∈ profileTimeInterval T,
      ∀ z : Phase, Φ₁ t s' z = Φ₂ t s' z)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hback : ∀ (t : ℕ) (k : Fin N) (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      ∀ Z : Config N,
      backgroundPath α χ row Φ₁ n s N i j t k u Z =
        backgroundPath α χ row Φ₂ n s N i j t k u Z)
    (htest : ∀ (t : ℕ) (start : Fin N) (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      ∀ Z : Config N,
      testedPath α χ row Φ₁ n s N i j start t u Z =
        testedPath α χ row Φ₂ n s N i j start t u Z) :
    ∀ (k : Fin N) (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 → ∀ Z : Config N,
      predictedPath α χ row Φ₁ n s N i j k u Z =
        predictedPath α χ row Φ₂ n s N i j k u Z := by
  intro k u hu Z
  unfold predictedPath
  by_cases hij : i ≠ j
  · simp only [dite_eq_left hij]
    by_cases hki : k = i
    · simp only [dite_eq_left hki]
      exact htest n i u hu Z
    · simp only [dite_eq_right hki]
      by_cases hkj : k = j
      · simp only [dite_eq_left hkj]
        exact htest n j u hu Z
      · simp only [dite_eq_right hkj]
        exact hback n k u hu Z
  · simp only [dite_eq_right hij]
    exact independentPath_congr_of_agree hΦΨ hs hu (Z k)

/-- `predictedPath` depends on an `IndependentVlasovFlow` only through its
characteristic family, on the profile strip and offsets `u ∈ [0,1]`. -/
lemma predictedPath_congr_flow {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) {row : ScalesRow} (χ : ℝ → ℝ)
    (flow₁ flow₂ : IndependentVlasovFlow α T f) (n : ℕ) {s : ℝ} {N : ℕ}
    {i j : Fin N} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∀ (k : Fin N) (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 → ∀ Z : Config N,
      predictedPath α χ row flow₁.Φ n s N i j k u Z =
        predictedPath α χ row flow₂.Φ n s N i j k u Z := by
  have hΦΨ := characteristic_eq_on_profile (α := α) (T := T) hbase
    flow₁.characteristic flow₂.characteristic
  have hback := backgroundPath_congr_of_agree (T := T) (α := α) (χ := χ)
    (row := row) (n := n) (s := s) (N := N) (i := i) (j := j) hΦΨ hs
  have htest := testedPath_congr_of_agree (T := T) (α := α) (χ := χ)
    (row := row) (n := n) (s := s) (N := N) (i := i) (j := j) hΦΨ hs hback
  exact predictedPath_congr_of_agree (T := T) (α := α) (χ := χ)
    (row := row) (n := n) (s := s) (N := N) (i := i) (j := j) hΦΨ hs hback htest

/-- Congruence of `predictionL` in the flow, from congruence of the predicted
paths at the two indices `i,j`. -/
lemma predictionL_congr_of_predicted_eq {α T : ℝ} {f : ℝ → Phase → ℝ}
    {row : ScalesRow} {χ : ℝ → ℝ} {flow₁ flow₂ : IndependentVlasovFlow α T f}
    {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N} {u : ℝ} {Z : Config N}
    (hpred : ∀ k : Fin N,
      predictedPath α χ row flow₁.Φ n s N i j k u Z =
        predictedPath α χ row flow₂.Φ n s N i j k u Z) :
    predictionL row χ flow₁ n s i j u Z =
      predictionL row χ flow₂ n s i j u Z := by
  dsimp only [predictionL]
  simp only [hpred i, hpred j]

/-- Congruence of `predictionL` in the flow, on the profile strip and offsets
`u ∈ [0,1]`. -/
lemma predictionL_congr_flow {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) {row : ScalesRow} (χ : ℝ → ℝ)
    (flow₁ flow₂ : IndependentVlasovFlow α T f) (n : ℕ) {s : ℝ} {N : ℕ}
    {i j : Fin N} (hs : s ∈ Set.Icc (0 : ℝ) T) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (Z : Config N) :
    predictionL row χ flow₁ n s i j u Z =
      predictionL row χ flow₂ n s i j u Z :=
  predictionL_congr_of_predicted_eq (flow₁ := flow₁) (flow₂ := flow₂)
    (fun k => predictedPath_congr_flow hbase χ flow₁ flow₂ n hs k u hu Z)

/-- Congruence of `SignBlock.value` in the flow, on the profile strip and
offsets `u ∈ [0,1]`. -/
lemma signBlock_value_congr_flow {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) {row : ScalesRow} (χ : ℝ → ℝ)
    (flow₁ flow₂ : IndependentVlasovFlow α T f) (n : ℕ) {N : ℕ}
    (b : SignBlock N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (Z : Config N) :
    SignBlock.value row χ flow₁ n b s u Z =
      SignBlock.value row χ flow₂ n b s u Z := by
  cases b with
  | pair i j hij =>
      simp only [SignBlock.value]
      exact predictionL_congr_flow hbase χ flow₁ flow₂ n hs hu Z
  | triple i j k hij hik hjk Θ =>
      simp only [SignBlock.value]
      rw [predictionL_congr_flow (α := α) (T := T) (f := f) hbase (row := row)
        (χ := χ) (flow₁ := flow₁) (flow₂ := flow₂) (n := n) (s := s) (N := N)
        (i := i) (j := j) hs hu Z]

/-- Flow-independence of `signProduct` for arbitrary `ScalesRow`, provided
every offset lies in `[0,1]`. -/
theorem signProduct_congr_flow_of_offset_le_one {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (row : ScalesRow) (χ : ℝ → ℝ)
    (flow₁ flow₂ : IndependentVlasovFlow α T f) (n : ℕ) {N r : ℕ}
    (blocks : Fin r → SignBlock N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (u : Fin r → ℝ) (hu : ∀ e, u e ∈ Set.Icc (0 : ℝ) 1) (Z : Config N) :
    signProduct row χ flow₁ n blocks s u Z =
      signProduct row χ flow₂ n blocks s u Z := by
  simp only [signProduct]
  refine Finset.prod_congr rfl ?_
  intro e he
  exact signBlock_value_congr_flow hbase χ flow₁ flow₂ n (blocks e) hs (hu e) Z

/-- Flow-independence of `signProduct` for any `ScalesRow` whose height
satisfies `signH row N ≤ 1`. -/
theorem signProduct_congr_flow_of_signH_le_one {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (row : ScalesRow) (χ : ℝ → ℝ)
    (flow₁ flow₂ : IndependentVlasovFlow α T f) (n : ℕ) {N r : ℕ}
    (blocks : Fin r → SignBlock N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (u : Fin r → ℝ) (hu : ∀ e, u e ∈ Set.Icc (0 : ℝ) (signH row N))
    (hH : signH row N ≤ 1) (Z : Config N) :
    signProduct row χ flow₁ n blocks s u Z =
      signProduct row χ flow₂ n blocks s u Z :=
  signProduct_congr_flow_of_offset_le_one hbase row χ flow₁ flow₂ n blocks hs u
    (fun e => ⟨(hu e).1, le_trans (hu e).2 hH⟩) Z

/-- Flow-independence of `signProduct` on the profile strip, for a sign scale
row, `N ≥ 1`, and offsets `u e ∈ [0, signH row N]`. -/
theorem signProduct_congr_flow {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (χ : ℝ → ℝ) (flow₁ flow₂ : IndependentVlasovFlow α T f) (n : ℕ) {N r : ℕ}
    (hN : 1 ≤ N) (blocks : Fin r → SignBlock N) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T) (u : Fin r → ℝ)
    (hu : ∀ e, u e ∈ Set.Icc (0 : ℝ) (signH row N)) (Z : Config N) :
    signProduct row χ flow₁ n blocks s u Z =
      signProduct row χ flow₂ n blocks s u Z :=
  signProduct_congr_flow_of_signH_le_one hbase row χ flow₁ flow₂ n blocks hs u hu
    (signH_le_one hrow hN) Z

/-- Function-level form of `signProduct_congr_flow`. -/
theorem signProduct_congr_flow_fun {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (row : ScalesRow) (hrow : IsSignScaleRow row)
    (χ : ℝ → ℝ) (flow₁ flow₂ : IndependentVlasovFlow α T f) (n : ℕ) {N r : ℕ}
    (hN : 1 ≤ N) (blocks : Fin r → SignBlock N) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) T) (u : Fin r → ℝ)
    (hu : ∀ e, u e ∈ Set.Icc (0 : ℝ) (signH row N)) :
    signProduct row χ flow₁ n blocks s u = signProduct row χ flow₂ n blocks s u := by
  funext Z
  exact signProduct_congr_flow hbase row hrow χ flow₁ flow₂ n hN blocks hs u hu Z

end RieszChaos

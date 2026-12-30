module

public import RieszChaos.ProofsB.S5.Base.S5RowBounds
public import RieszChaos.ProofsB.S5.S5DerivPropagate

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-- The one-step `ScaledPathDerivInput` propagation from the independent-flow
base, with all regularity/majorant/row inputs discharged:
* `hQsmooth`, `hQmeasAll`, `hVcontDiffAll`, `hVmeasAll`, `hMcontAll`,
  `hQcontAll` come from the base regularity lemmas;
* `hMcompAll` comes from uniform background closeness `ε ≤ δ`;
* `hRow` comes from the explicit global majorant bound `rowBoundUniform`.

This is an exact formal closure of the base step at order `1`; the remaining
content needed for the final small constants is the good-event smallness of
`hRow` (which cannot hold globally in the scaled initial phase). -/
theorem exists_scaledPathDerivInput_sumUpdate_base_one
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {lval : ℝ}
    {N : ℕ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hlval : lval = signB row N ∨ lval = signBPrime row N)
    (hlh : lval ≤ signH row N)
    (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hQ : PredictionScaledForceDerivInput α χ row N lval 1)
    (S : Finset (Fin N)) (B : Fin N → ℝ → Phase) (w₂ : Fin N → Phase)
    (Z : Fin N → Phase)
    (hw₂ : ∀ k ∈ S, unscalePhase (signBPrime row N) (signH row N) (w₂ k) = Z k)
    (hBcont : ∀ k ∈ S, ContinuousOn (B k) (Set.Icc (0 : ℝ) (signH row N)))
    {δ ε : ℝ} (hδ : IsMajorantCloseRadius
      (row := row) (lval := lval) (Φ := Φ) (N := N) δ)
    (hbg : ∀ k ∈ S, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scalePhase (signBPrime row N) (signH row N)
        (B k r - independentPath Φ s r (Z k))‖ ≤ ε)
    (hεδ : ε ≤ δ) :
    Nonempty (ScaledPathDerivInput (signBPrime row N) (signH row N) lval
      (fun r z0 => sumUpdatePath S α χ row N lval
        (fun r z => independentPath Φ s r z) B z0 r) 1) := by
  classical
  dsimp [IsMajorantCloseRadius] at hδ
  rcases hδ with ⟨hδpos, hδspec⟩
  have hhpos : 0 < signH row N := signH_pos'' row hN
  have hhle : signH row N ≤ 1 := signH_le_one'' row hrow hN
  have hlpos : 0 < lval := by
    rcases hlval with hv | hv <;> rw [hv]
    · exact signB_pos' row hN
    · exact signBPrime_pos' row hN
  have h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval
      (fun r z => independentPath Φ s r z) 1 :=
    scaledPathDerivInput_independent_one hf hΦ hs hhle
  let Qs : ContDiff ℝ (1 : ℕ∞) (fun q : Phase =>
      scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q) :=
    contDiff_scaledPredictionQ_of_le (α := α) (row := row) hχ hN hlpos
      (signBPrime row N) (signH row N) 1
  have hQmeasAll : ∀ k ∈ S, ∀ i, i ≤ 1 → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N)
              (scaledRelativePath (signBPrime row N) (signH row N)
                (fun r z => independentPath Φ s r z) (fun r _ => B k r) r w')) w)
        (Set.Icc (0 : ℝ) (signH row N)) := by
    intro k hk i hi w
    exact continuousOn_iteratedFDeriv_scaledPredictionQ_independent_one
      (α := α) (row := row) (b := signBPrime row N) (h := signH row N)
      hΦ hs hT hhpos hhle hχ hN hlpos (hBcont k hk) w i hi
  have hMcompAll : ∀ k ∈ S, ∀ z : Phase,
      MajorantComparable row N lval (signBPrime row N) (signH row N) 9 Φ
        (fun r z => independentPath Φ s r z) (fun r _ => B k r) s (z, w₂ k) := by
    intro k hk z
    have hclose : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
        ‖scaledRelativePath (signBPrime row N) (signH row N)
            (fun r z => independentPath Φ s r z) (fun r _ => B k r) r (z, w₂ k) -
          scaledRelativePath (signBPrime row N) (signH row N)
            (fun r z => independentPath Φ s r z)
            (fun r z => independentPath Φ s r z) r (z, w₂ k)‖ ≤ δ := by
      intro r hr
      rw [scaledRelativePath_ind_const_diff_norm
        (Φ := Φ) (row := row) (N := N)
        (s := s) (B := B k) (Zk := Z k) (w₂ k) z (hw₂ k hk) r]
      exact (hbg k hk r hr).trans hεδ
    exact hδspec (fun r z => independentPath Φ s r z) (fun r _ => B k r) s (z, w₂ k) hclose
  have hMcontAll : ∀ k ∈ S, ∀ z : Phase,
      ContinuousOn (fun r : ℝ => predictionMAt row N lval Φ s r
        (unscalePhase (signBPrime row N) (signH row N) z)
        (unscalePhase (signBPrime row N) (signH row N) (w₂ k)))
        (Set.Icc (0 : ℝ) (signH row N)) := by
    intro k _ z
    exact continuousOn_predictionMAt_all hΦ hs hT hhle row N lval hN hlpos _ _
  have hVcontDiffAll : ∀ k ∈ S, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ContDiff ℝ (1 : ℕ∞)
        (fun w : Phase × Phase =>
          scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
            (fun r z => independentPath Φ s r z) (fun r _ => B k r) r w) := by
    intro k hk r hr
    exact contDiff_scaledVelocitySummand (j := 1) (by norm_num)
      hα hχ hrow hd hN hlval hlh hQ h₁
      (scaledPathDerivInput_const (B k) (signBPrime row N) (signH row N) lval 1)
      Qs (hQmeasAll k hk) hr
  have hVmeasAll : ∀ k ∈ S, ∀ i, i ≤ 1 → ∀ w : Phase × Phase,
      ContinuousOn (fun r : ℝ =>
        iteratedFDeriv ℝ i
          (fun w' : Phase × Phase =>
            scaledVelocitySummand α χ row N lval (signBPrime row N) (signH row N)
              (fun r z => independentPath Φ s r z) (fun r _ => B k r) r w') w)
        (Set.Icc (0 : ℝ) (signH row N)) := by
    intro k hk i hi w
    exact continuousOn_iteratedFDeriv_scaledVelocitySummand (j := 1) (by norm_num)
      hα hχ hrow hd hN hlval hlh hQ h₁
      (scaledPathDerivInput_const (B k) (signBPrime row N) (signH row N) lval 1)
      Qs (hQmeasAll k hk) hi w
  have hQcontAll : ∀ z : Phase, ∀ k ∈ S,
      ContinuousOn (fun r : ℝ => predictionQ α χ row N lval
        (position ((fun r z => independentPath Φ s r z) r
          (unscalePhase (signBPrime row N) (signH row N) z) - B k r))
        (velocity ((fun r z => independentPath Φ s r z) r
          (unscalePhase (signBPrime row N) (signH row N) z) - B k r)))
        (Set.Icc (0 : ℝ) (signH row N)) := by
    intro z k hk
    exact continuousOn_predictionQ_sub_paths hχ
      (continuousOn_independentPath hΦ hs hT hhle
        (unscalePhase (signBPrime row N) (signH row N) z))
      (hBcont k hk)
  let R : ℕ → ℝ := rowBoundUniform hQ h₁ S
  have hRnonneg : ∀ m, 0 ≤ R m := rowBoundUniform_nonneg hN hlpos hQ h₁ S
  have hRow : ∀ m, (hm1 : 1 ≤ m) → (hmj : m ≤ 1) → ∀ z : Phase,
      (∑ k ∈ S,
        predictionLinkConstant (forceDerivRestrict hQ hmj) (pathDerivRestrict h₁ hmj)
          (scaledPathDerivInput_const (B k) (signBPrime row N) (signH row N) lval m) *
        predictionHAt row N lval Φ s
          (unscalePhase (signBPrime row N) (signH row N) z)
          (unscalePhase (signBPrime row N) (signH row N) (w₂ k))) ≤ R m := by
    intro m hm1 hmj z
    have h := rowBound_uniform (α := α) (T := T) (f := f) (χ := χ) (row := row) (N := N)
      (lval := lval) (Φ := Φ) (s := s) (j := 1)
      hΦ hs hT hrow hN hhle hlpos hlh hQ h₁ S w₂ m hm1 hmj z
    dsimp [R]
    simpa only [predictionLinkConstant, scaledPathDerivInput_const] using h
  exact ⟨scaledPathDerivInput_sumUpdate (S := S) (T := T) (f := f) (Φ := Φ)
    (s := s) (j := 1) (by norm_num) hα hχ hrow hd hN hlval hlh
    (fun r z => independentPath Φ s r z) B hQ h₁ (by norm_num : (0 : ℝ) ≤ 9) w₂
    hMcompAll hMcontAll Qs hQmeasAll hVcontDiffAll hVmeasAll hQcontAll
    R hRnonneg hRow⟩

/-- First tested iterate: at a good configuration with the background close
estimate of `backgroundPath_final_close`, the family `z ↦ testedFamily ... 1`
satisfies `ScaledPathDerivInput` at order `1`. -/
theorem exists_scaledPathDerivInput_testedFamily_one_of_good
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    {s C : ℝ} {N : ℕ} {Z : Config N}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hf : StrongProfile α T f)
    (hC : 0 ≤ C) (hgood : PredictionGood C α T f χ flow s N Z)
    (hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
    (hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1)
    (hEcontAll : ∀ k : Fin N, ContinuousOn
      (fun r : ℝ => rieszField α f (s + r)
        (position (independentPath flow.Φ s r (Z k))))
      (Set.Icc (0 : ℝ) (signH row N)))
    {i j : Fin N} {n : ℕ} (hn : 1 ≤ n)
    (hsmall : 36 * (hQ0.C 1) * C * predictionTarget row N 0 ≤ 1)
    (hεmaj : signBPrime row N *
      (2 * (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0))) *
        (predictionP row + 1) ≤ signB row N / 2)
    (hsmall_fine : 18 * (hQ1.C 1) *
      (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0)) ≤ 1)
    (hεmaj_fine : signBPrime row N *
      (2 * (2 * (signB row N / signBPrime row N) * (C * predictionTarget row N 0))) *
        (predictionP row + 1) ≤ signBPrime row N / 2)
    {start : Fin N} (hstart : start = i ∨ start = j)
    {δ : ℝ} (hδspec : IsMajorantCloseRadius
      (row := row) (lval := signB row N) (Φ := flow.Φ) (N := N) δ)
    (hεδ : 2 * (C * predictionTarget row N 1) ≤ δ) :
    Nonempty (ScaledPathDerivInput (signBPrime row N) (signH row N) (signB row N)
      (testedFamily α χ row flow.Φ n s N i j start Z 1) 1) := by
  have hhpos : 0 < signH row N := signH_pos'' row hN
  have hrowb := signBPrime_le_signB_le_signH row hrow hN
  have hlh : signB row N ≤ signH row N := hrowb.2
  have hlval : signB row N = signB row N ∨ signB row N = signBPrime row N := Or.inl rfl
  obtain ⟨hbgclose, hbgcont⟩ := backgroundPath_final_close (flow := flow)
    (s := s) (C := C) (N := N) (Z := Z) hχ hrow hd hN hs hT hC hgood hQ0 hQ1
    hEcontAll hn hsmall hεmaj hsmall_fine hεmaj_fine
  let b : ℝ := signBPrime row N
  let h : ℝ := signH row N
  have hbne : b ≠ 0 := (signBPrime_pos' row hN).ne'
  have hhne : h ≠ 0 := hhpos.ne'
  let w₂ : Fin N → Phase := fun k => scalePhase b h (Z k)
  have hw₂ : ∀ k ∈ predictionIndexSet i j, unscalePhase b h (w₂ k) = Z k := by
    intro k _
    exact unscalePhase_scalePhase hbne hhne (Z k)
  let B : Fin N → ℝ → Phase := fun k r =>
    backgroundPath α χ row flow.Φ n s N i j n k r Z
  have hbg : ∀ k ∈ predictionIndexSet i j, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scalePhase b h (B k r - independentPath flow.Φ s r (Z k))‖ ≤
        2 * (C * predictionTarget row N 1) := by
    intro k _ r hr
    exact hbgclose k r hr
  have hBcont : ∀ k ∈ predictionIndexSet i j,
      ContinuousOn (B k) (Set.Icc (0 : ℝ) (signH row N)) := by
    intro k _; exact hbgcont k
  obtain ⟨hD⟩ := exists_scaledPathDerivInput_sumUpdate_base_one
    (α := α) (T := T) (f := f) (χ := χ) (row := row)
    (lval := signB row N) (N := N) (Φ := flow.Φ)
    hα hχ hrow hd hN hlval hlh hf flow.characteristic hs hT hQ0
    (predictionIndexSet i j) B w₂ Z hw₂ hBcont hδspec hbg hεδ
  have hEq : testedFamily α χ row flow.Φ n s N i j start Z 1 =
      fun r z0 => sumUpdatePath (predictionIndexSet i j) α χ row N (signB row N)
        (fun r z => independentPath flow.Φ s r z) B z0 r := by
    have hfam0 : testedFamily α χ row flow.Φ n s N i j start Z 0 =
        fun r z => independentPath flow.Φ s r z := by
      funext r z
      exact testedFamily_zero α χ row flow.Φ n s N i j start Z r z
    have hsucc := testedFamily_succ α χ row flow.Φ n s N i j start Z
      (t := 0) hstart
    rw [hsucc, hfam0]
  refine ⟨?_⟩
  rw [hEq]
  exact hD


end RieszChaos

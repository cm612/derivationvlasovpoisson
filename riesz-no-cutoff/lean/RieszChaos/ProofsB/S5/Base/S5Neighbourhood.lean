module

public import RieszChaos.ProofsB.S5.Base.S5IndependentPersistence

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-! ## Joint continuity of independent paths and of the row functional -/

lemma continuousOn_independentPath_joint
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s h : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hh0 : 0 ≤ h) (hhle : h ≤ 1) :
    ContinuousOn (fun p : ℝ × Phase => independentPath Φ s p.1 p.2)
      (Set.Icc (0 : ℝ) h ×ˢ (univ : Set Phase)) := by
  have hcd := characteristic_shifted_joint_contDiff hΦ hs hT hh0 hhle
  simpa [independentPath] using hcd.continuousOn

/-- `z₁ ↦ H(z₁, z₂)` is continuous: the majorant is continuous and bounded. -/
lemma continuous_predictionHAt_left
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (hhle : signH row N ≤ 1)
    {lval : ℝ} (hl : 0 < lval) (z₂ : Phase) :
    Continuous (fun z₁ : Phase => predictionHAt row N lval Φ s z₁ z₂) := by
  have hhpos : 0 < signH row N := signH_pos'' row hN
  have hind : ContinuousOn (fun p : ℝ × Phase => independentPath Φ s p.1 p.2)
      (Set.Icc (0 : ℝ) (signH row N) ×ˢ (univ : Set Phase)) :=
    continuousOn_independentPath_joint hΦ hs hT hhpos.le hhle
  -- swap variables to `(z₁, u)`
  have hmap : Continuous (fun p : Phase × ℝ => (p.2, p.1)) :=
    continuous_snd.prodMk continuous_fst
  have hmaps : Set.MapsTo (fun p : Phase × ℝ => (p.2, p.1))
      ((univ : Set Phase) ×ˢ Set.Icc (0 : ℝ) (signH row N))
      (Set.Icc (0 : ℝ) (signH row N) ×ˢ (univ : Set Phase)) := by
    intro p hp; exact ⟨hp.2, mem_univ _⟩
  have h1 : ContinuousOn (fun p : Phase × ℝ => independentPath Φ s p.2 p.1)
      ((univ : Set Phase) ×ˢ Set.Icc (0 : ℝ) (signH row N)) :=
    hind.comp hmap.continuousOn hmaps
  have h2 : ContinuousOn (fun p : Phase × ℝ => independentPath Φ s p.2 z₂)
      ((univ : Set Phase) ×ˢ Set.Icc (0 : ℝ) (signH row N)) := by
    have hc : ContinuousOn (fun u : ℝ => independentPath Φ s u z₂)
        (Set.Icc (0 : ℝ) (signH row N)) :=
      continuousOn_independentPath hΦ hs hT hhle z₂
    have hfst : ContinuousOn (fun p : Phase × ℝ => p.2)
        ((univ : Set Phase) ×ˢ Set.Icc (0 : ℝ) (signH row N)) :=
      continuous_snd.continuousOn
    have hmaps2 : Set.MapsTo (fun p : Phase × ℝ => p.2)
        ((univ : Set Phase) ×ˢ Set.Icc (0 : ℝ) (signH row N))
        (Set.Icc (0 : ℝ) (signH row N)) := fun p hp => hp.2
    exact hc.comp hfst hmaps2
  have hrel : ContinuousOn (fun p : Phase × ℝ =>
      independentPath Φ s p.2 p.1 - independentPath Φ s p.2 z₂)
      ((univ : Set Phase) ×ˢ Set.Icc (0 : ℝ) (signH row N)) := h1.sub h2
  have hpair : ContinuousOn (fun p : Phase × ℝ =>
      (position (independentPath Φ s p.2 p.1 - independentPath Φ s p.2 z₂),
       velocity (independentPath Φ s p.2 p.1 - independentPath Φ s p.2 z₂)))
      ((univ : Set Phase) ×ˢ Set.Icc (0 : ℝ) (signH row N)) := by
    refine ContinuousOn.prodMk ?_ ?_
    · exact (continuous_fst : Continuous fun q : Phase => q.1).comp_continuousOn hrel
    · exact (continuous_snd : Continuous fun q : Phase => q.2).comp_continuousOn hrel
  have hMcont : Continuous (fun q : Pos × Pos => predictionM row N lval q.1 q.2) :=
    continuous_predictionM row hN hl
  have hF : ContinuousOn (fun p : Phase × ℝ =>
      predictionM row N lval
        (position (independentPath Φ s p.2 p.1 - independentPath Φ s p.2 z₂))
        (velocity (independentPath Φ s p.2 p.1 - independentPath Φ s p.2 z₂)))
      ((univ : Set Phase) ×ˢ Set.Icc (0 : ℝ) (signH row N)) :=
    hMcont.comp_continuousOn hpair
  have hint : Continuous (fun z₁ : Phase => ∫ u in (0 : ℝ)..(signH row N),
      predictionM row N lval
        (position (independentPath Φ s u z₁ - independentPath Φ s u z₂))
        (velocity (independentPath Φ s u z₁ - independentPath Φ s u z₂))) :=
    continuous_intervalIntegral_of_continuousOn_Icc hhpos.le hF
  have hmul : Continuous (fun z₁ : Phase => (signH row N / (N : ℝ)) *
      ∫ u in (0 : ℝ)..(signH row N),
        predictionM row N lval
          (position (independentPath Φ s u z₁ - independentPath Φ s u z₂))
          (velocity (independentPath Φ s u z₁ - independentPath Φ s u z₂))) :=
    continuous_const.mul hint
  refine hmul.congr ?_
  intro z₁
  unfold predictionHAt independentRel
  rfl

/-- The link constant of the one-step update only uses the (zero) derivative
constants of a constant path family, so it is independent of the background. -/
lemma predictionLinkConstant_const_eq
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ} {j : ℕ}
    {γ₁ : ℝ → Phase → Phase}
    (hQ : PredictionScaledForceDerivInput α χ row N lval j)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ j)
    (B B' : ℝ → Phase) :
    predictionLinkConstant hQ h₁
        (scaledPathDerivInput_const B (signBPrime row N) (signH row N) lval j) =
      predictionLinkConstant hQ h₁
        (scaledPathDerivInput_const B' (signBPrime row N) (signH row N) lval j) := by
  rfl

/-- At a good configuration, the row sum of the `H^l` terms over
`predictionIndexSet i j` is bounded by the good-event row bound. -/
lemma rowSum_at_good_config
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s C : ℝ} {N : ℕ} {Z : Config N}
    (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N)
    (hgood : PredictionGood C α T f χ flow s N Z)
    {lval : ℝ} (hlval : lval = signB row N ∨ lval = signBPrime row N)
    {j : ℕ}
    (hQ : PredictionScaledForceDerivInput α χ row N lval j)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval
      (fun r z => independentPath flow.Φ s r z) j)
    {i j₁ start other : Fin N}
    (hpair : (start = i ∧ other = j₁) ∨ (start = j₁ ∧ other = i))
    (jrad : Fin 2) (hlval_eq : lval = predictionRadii row N jrad) :
    ∑ k ∈ predictionIndexSet i j₁,
        predictionLinkConstant hQ h₁
          (scaledPathDerivInput_const (fun r => independentPath flow.Φ s r (Z k))
            (signBPrime row N) (signH row N) lval j) *
          predictionHAt row N lval flow.Φ s (Z start) (Z k) ≤
      predictionLinkConstant hQ h₁
        (scaledPathDerivInput_const (fun _ => (0 : Phase))
          (signBPrime row N) (signH row N) lval j) *
        (C * predictionTarget row N jrad) := by
  obtain ⟨rrow, hrrow⟩ := isSignScaleRow_iff_exists.mp hrow
  let L : ℝ := predictionLinkConstant hQ h₁
    (scaledPathDerivInput_const (fun _ => (0 : Phase))
      (signBPrime row N) (signH row N) lval j)
  have hL0 : 0 ≤ L := by
    dsimp [L]
    exact predictionLinkConstant_nonneg hQ h₁ _
  have hset : predictionOmitIndex start other other = predictionIndexSet i j₁ := by
    ext l
    simp only [mem_predictionOmitIndex, mem_predictionIndexSet]
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2, h2⟩
    · constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h3, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h1⟩
  have hHg : predictionHSum row N lval flow.Φ s start other other Z ≤
      C * predictionTarget row N jrad := by
    have hrowgood := hgood rrow jrad start other other
    have hlvalr : predictionRadii (signRowOf rrow) N jrad = lval := by
      rw [hrrow, ← hlval_eq]
    have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (signH (signRowOf rrow) N) := by
      refine ⟨le_rfl, ?_⟩
      rw [hrrow]
      exact (signH_pos'' row hN).le
    have hspec := hrowgood 0 hmem0
    rw [hlvalr] at hspec
    have hlpos : 0 < lval := by
      rcases hlval with hv | hv <;> rw [hv]
      · exact signB_pos' row hN
      · exact signBPrime_pos' row hN
    have hnn : 0 ≤ (signH (signRowOf rrow) N / lval) *
        ‖predictionForceProcess α T χ f (signRowOf rrow) flow s N lval
          start other other 0 Z‖ := by
      have hhpos : 0 < signH (signRowOf rrow) N := by
        rw [hrrow]; exact signH_pos'' row hN
      positivity
    have hHle : predictionHSum (signRowOf rrow) N lval flow.Φ s start other other Z ≤
        C * predictionTarget (signRowOf rrow) N jrad := by
      linarith
    simpa [← hrrow] using hHle
  have hlink_each : ∀ k ∈ predictionIndexSet i j₁,
      predictionLinkConstant hQ h₁
        (scaledPathDerivInput_const (fun r => independentPath flow.Φ s r (Z k))
          (signBPrime row N) (signH row N) lval j) = L := by
    intro k _
    exact predictionLinkConstant_const_eq hQ h₁ _ (fun _ => (0 : Phase))
  calc ∑ k ∈ predictionIndexSet i j₁,
        predictionLinkConstant hQ h₁
          (scaledPathDerivInput_const (fun r => independentPath flow.Φ s r (Z k))
            (signBPrime row N) (signH row N) lval j) *
          predictionHAt row N lval flow.Φ s (Z start) (Z k)
      = ∑ k ∈ predictionIndexSet i j₁, L *
          predictionH row N lval flow.Φ s start k Z := by
        refine Finset.sum_congr rfl ?_
        intro k hk
        rw [hlink_each k hk]
        rfl
    _ = L * predictionHSum row N lval flow.Φ s start other other Z := by
        rw [predictionHSum, hset, Finset.mul_sum]
    _ ≤ L * (C * predictionTarget row N jrad) :=
        mul_le_mul_of_nonneg_left hHg hL0

/-- Row-sum persistence on a ball around a configuration where the good row
bound holds as an inequality (with `C + 1` on the ball). -/
lemma exists_ball_rowSum_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (hhle : signH row N ≤ 1) {lval : ℝ} (hl : 0 < lval)
    (jrad : Fin 2)
    (A : Fin N → ℝ) (z₀ : Phase) (z₂ : Fin N → Phase)
    (S : Finset (Fin N)) (C : ℝ)
    (hgoodsum : ∑ k ∈ S, A k * predictionHAt row N lval Φ s z₀ (z₂ k) ≤
      C * predictionTarget row N jrad) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Phase, ‖z - z₀‖ < δ →
      ∑ k ∈ S, A k * predictionHAt row N lval Φ s z (z₂ k) ≤
        (C + 1) * predictionTarget row N jrad := by
  let target := predictionTarget row N jrad
  have htarget : 0 < target := predictionTarget_pos row hrow hN jrad
  let f : Phase → ℝ := fun z => ∑ k ∈ S, A k * predictionHAt row N lval Φ s z (z₂ k)
  have hfcont : Continuous f := by
    have hOn : ContinuousOn f (univ : Set Phase) := by
      refine continuousOn_finsetSum S ?_
      intro k _
      exact (continuous_const.mul
        (continuous_predictionHAt_left hΦ hs hT row hN hhle hl (z₂ k))).continuousOn
    exact continuousOn_univ.mp hOn
  have hcontAt : ContinuousAt f z₀ := hfcont.continuousAt
  rw [Metric.continuousAt_iff] at hcontAt
  obtain ⟨δ, hδpos, hδ⟩ := hcontAt target htarget
  refine ⟨δ, hδpos, fun z hz => ?_⟩
  have hz' : dist z z₀ < δ := by simpa [dist_eq_norm] using hz
  have hdist := hδ hz'
  rw [Real.dist_eq] at hdist
  have hle : f z - f z₀ < target := (abs_lt.mp hdist).2
  have hfz : f z ≤ C * target + target := by
    dsimp [f] at hle ⊢
    linarith [hgoodsum]
  calc ∑ k ∈ S, A k * predictionHAt row N lval Φ s z (z₂ k)
      = f z := rfl
    _ ≤ C * target + target := hfz
    _ = (C + 1) * target := by ring

/-! ## Uniform majorant comparability on the base family -/

/-- If the background differs from the independent path of `Z k` by at most
`ε ≤ δ`, with `δ` the neighbourhood radius of `majorantComparable_of_close`,
then `MajorantComparable` holds uniformly for all scaled initial phases `z`. -/
lemma majorantComparable_all_of_background_close
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow} {lval : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (hbsmall : signBPrime row N ≤ lval)
    (s : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (B : ℝ → Phase) (Zk : Phase) (ε : ℝ),
        (∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
          ‖scalePhase (signBPrime row N) (signH row N)
            (B r - independentPath Φ s r Zk)‖ ≤ ε) →
        ε ≤ δ →
        ∀ w₂ : Phase,
          unscalePhase (signBPrime row N) (signH row N) w₂ = Zk →
          ∀ z : Phase,
            MajorantComparable row N lval (signBPrime row N) (signH row N) 9 Φ
              (fun r z => independentPath Φ s r z)
              (fun r _ => B r) s (z, w₂) := by
  obtain ⟨δ, hδpos, hδ⟩ :=
    majorantComparable_of_close (α := α) (T := T) (f := f) (row := row)
      (Φ := Φ) hd hrow hN hl hlh hbsmall
  refine ⟨δ, hδpos, ?_⟩
  intro B Zk ε hclose hεδ w₂ hw₂ z
  have hbpos : 0 < signBPrime row N := signBPrime_pos' row hN
  have hhpos : 0 < signH row N := signH_pos' row hN
  refine hδ (fun r z => independentPath Φ s r z) (fun r _ => B r) s (z, w₂) ?_
  intro r hr
  have hrelA : scaledRelativePath (signBPrime row N) (signH row N)
      (fun r z => independentPath Φ s r z) (fun r _ => B r) r (z, w₂) =
      scalePhase (signBPrime row N) (signH row N)
        (independentPath Φ s r (unscalePhase (signBPrime row N) (signH row N) z)) -
      scalePhase (signBPrime row N) (signH row N) (B r) := by
    unfold scaledRelativePath scaledPath
    simp
  have hrelI : scaledRelativePath (signBPrime row N) (signH row N)
      (fun r z => independentPath Φ s r z) (fun r z => independentPath Φ s r z) r (z, w₂) =
      scalePhase (signBPrime row N) (signH row N)
        (independentPath Φ s r (unscalePhase (signBPrime row N) (signH row N) z)) -
      scalePhase (signBPrime row N) (signH row N) (independentPath Φ s r Zk) := by
    unfold scaledRelativePath scaledPath
    simp only
    rw [hw₂]
  rw [hrelA, hrelI]
  let hlin := scalePhaseCLM (signBPrime row N) (signH row N)
  have hX : scalePhase (signBPrime row N) (signH row N)
      (independentPath Φ s r (unscalePhase (signBPrime row N) (signH row N) z)) =
      hlin (independentPath Φ s r (unscalePhase (signBPrime row N) (signH row N) z)) := by
    rw [scalePhaseCLM_apply]
  have hB : scalePhase (signBPrime row N) (signH row N) (B r) = hlin (B r) := by
    rw [scalePhaseCLM_apply]
  have hI : scalePhase (signBPrime row N) (signH row N) (independentPath Φ s r Zk) =
      hlin (independentPath Φ s r Zk) := by
    rw [scalePhaseCLM_apply]
  have hBI : scalePhase (signBPrime row N) (signH row N)
      (B r - independentPath Φ s r Zk) =
      hlin (B r - independentPath Φ s r Zk) := by
    rw [scalePhaseCLM_apply]
  have hdiff : (scalePhase (signBPrime row N) (signH row N)
        (independentPath Φ s r (unscalePhase (signBPrime row N) (signH row N) z)) -
      scalePhase (signBPrime row N) (signH row N) (B r)) -
      (scalePhase (signBPrime row N) (signH row N)
        (independentPath Φ s r (unscalePhase (signBPrime row N) (signH row N) z)) -
      scalePhase (signBPrime row N) (signH row N) (independentPath Φ s r Zk)) =
      -(scalePhase (signBPrime row N) (signH row N)
        (B r - independentPath Φ s r Zk)) := by
    rw [hX, hB, hI, hBI]
    rw [map_sub]
    abel
  rw [hdiff, norm_neg]
  exact (hclose r hr).trans hεδ

/-- A radius `δ > 0` at which `majorantComparable_of_close` applies uniformly
to any two path families with the stated closeness to the independent paths. -/
def IsMajorantCloseRadius
    {row : ScalesRow} {lval : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {N : ℕ} (δ : ℝ) : Prop :=
  0 < δ ∧
    ∀ (γ₁ γ₂ : ℝ → Phase → Phase) (s : ℝ) (w₀ : Phase × Phase),
      (∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
        ‖scaledRelativePath (signBPrime row N) (signH row N) γ₁ γ₂ r w₀ -
          scaledRelativePath (signBPrime row N) (signH row N)
            (fun r z => independentPath Φ s r z)
            (fun r z => independentPath Φ s r z) r w₀‖ ≤ δ) →
      MajorantComparable row N lval (signBPrime row N) (signH row N) 9 Φ γ₁ γ₂ s w₀

lemma exists_isMajorantCloseRadius
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow} {lval : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) < 1) {N : ℕ} (hN : 1 ≤ N) (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (hbsmall : signBPrime row N ≤ lval) :
    ∃ δ : ℝ, IsMajorantCloseRadius (row := row)
      (lval := lval) (Φ := Φ) (N := N) δ := by
  obtain ⟨δ, hδpos, hδ⟩ :=
    majorantComparable_of_close (α := α) (T := T) (f := f) (row := row)
      (Φ := Φ) hd hrow hN hl hlh hbsmall
  exact ⟨δ, hδpos, hδ⟩

lemma scaledRelativePath_ind_const_diff_norm
    {Φ : ℝ → ℝ → Phase → Phase}
    {row : ScalesRow} {N : ℕ} {s : ℝ} {B : ℝ → Phase} {Zk : Phase}
    (w₂ z : Phase)
    (hw₂ : unscalePhase (signBPrime row N) (signH row N) w₂ = Zk)
    (r : ℝ) :
    ‖scaledRelativePath (signBPrime row N) (signH row N)
        (fun r z => independentPath Φ s r z) (fun r _ => B r) r (z, w₂) -
      scaledRelativePath (signBPrime row N) (signH row N)
        (fun r z => independentPath Φ s r z)
        (fun r z => independentPath Φ s r z) r (z, w₂)‖ =
    ‖scalePhase (signBPrime row N) (signH row N)
      (B r - independentPath Φ s r Zk)‖ := by
  have hrelA : scaledRelativePath (signBPrime row N) (signH row N)
      (fun r z => independentPath Φ s r z) (fun r _ => B r) r (z, w₂) =
      scalePhase (signBPrime row N) (signH row N)
        (independentPath Φ s r (unscalePhase (signBPrime row N) (signH row N) z)) -
      scalePhase (signBPrime row N) (signH row N) (B r) := by
    unfold scaledRelativePath scaledPath
    simp
  have hrelI : scaledRelativePath (signBPrime row N) (signH row N)
      (fun r z => independentPath Φ s r z) (fun r z => independentPath Φ s r z) r (z, w₂) =
      scalePhase (signBPrime row N) (signH row N)
        (independentPath Φ s r (unscalePhase (signBPrime row N) (signH row N) z)) -
      scalePhase (signBPrime row N) (signH row N) (independentPath Φ s r Zk) := by
    unfold scaledRelativePath scaledPath
    simp only
    rw [hw₂]
  rw [hrelA, hrelI]
  let hlin := scalePhaseCLM (signBPrime row N) (signH row N)
  have hX : scalePhase (signBPrime row N) (signH row N)
      (independentPath Φ s r (unscalePhase (signBPrime row N) (signH row N) z)) =
      hlin (independentPath Φ s r (unscalePhase (signBPrime row N) (signH row N) z)) := by
    rw [scalePhaseCLM_apply]
  have hB : scalePhase (signBPrime row N) (signH row N) (B r) = hlin (B r) := by
    rw [scalePhaseCLM_apply]
  have hI : scalePhase (signBPrime row N) (signH row N) (independentPath Φ s r Zk) =
      hlin (independentPath Φ s r Zk) := by
    rw [scalePhaseCLM_apply]
  have hBI : scalePhase (signBPrime row N) (signH row N)
      (B r - independentPath Φ s r Zk) =
      hlin (B r - independentPath Φ s r Zk) := by
    rw [scalePhaseCLM_apply]
  have hdiff : (scalePhase (signBPrime row N) (signH row N)
        (independentPath Φ s r (unscalePhase (signBPrime row N) (signH row N) z)) -
      scalePhase (signBPrime row N) (signH row N) (B r)) -
      (scalePhase (signBPrime row N) (signH row N)
        (independentPath Φ s r (unscalePhase (signBPrime row N) (signH row N) z)) -
      scalePhase (signBPrime row N) (signH row N) (independentPath Φ s r Zk)) =
      -(scalePhase (signBPrime row N) (signH row N)
        (B r - independentPath Φ s r Zk)) := by
    rw [hX, hB, hI, hBI]
    rw [map_sub]
    abel
  rw [hdiff, norm_neg]


end RieszChaos

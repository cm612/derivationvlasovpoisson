module

public import RieszChaos.ProofsB.S5.Base.S5RowBounds


@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

open RieszChaos.ProofsB

/-- Local (ball) version of `ScaledPathDerivInput`: smoothness of the scaled
path family and the same iterated-derivative bounds, required only on a ball
`Metric.ball z₀ ρ` of the scaled initial phase, with the same constants `D m`
and the same factor `(b / lval)^(m-1)`. -/
structure ScaledPathDerivInputBall
    (b h lval : ℝ) (γ : ℝ → Phase → Phase) (j : ℕ) (z₀ : Phase) (ρ : ℝ) where
  D : ℕ → ℝ
  D_nonneg : ∀ m, 0 ≤ D m
  contDiffOn : ∀ r ∈ Set.Icc (0 : ℝ) h,
    ContDiffOn ℝ (j : ℕ∞) (scaledPath b h γ r) (Metric.ball z₀ ρ)
  derivOn : ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ m, 1 ≤ m → m ≤ j →
    ∀ z ∈ Metric.ball z₀ ρ,
      ‖iteratedFDeriv ℝ m (scaledPath b h γ r) z‖ ≤
        D m * (b / lval) ^ (m - 1)

def ScaledPathDerivInput.toBall
    {b h lval : ℝ} {γ : ℝ → Phase → Phase} {j : ℕ}
    (hγ : ScaledPathDerivInput b h lval γ j) (z₀ : Phase) (ρ : ℝ) :
    ScaledPathDerivInputBall b h lval γ j z₀ ρ where
  D := hγ.D
  D_nonneg := hγ.D_nonneg
  contDiffOn := fun r hr => (hγ.contDiff r hr).contDiffOn
  derivOn := fun r hr m hm1 hmj z _ => hγ.deriv r hr m hm1 hmj z

/-- A finite family of positive radii admits a common positive lower bound. -/
lemma exists_common_pos_radius (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ m ∈ s, 0 < f m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m ∈ s, δ ≤ f m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | insert a s ha ih =>
      obtain ⟨δs, hδs0, hδs⟩ :=
        ih (fun m hm => hf m (Finset.mem_insert_of_mem hm))
      refine ⟨min (f a) δs, lt_min (hf a (Finset.mem_insert_self a s)) hδs0, ?_⟩
      intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hδs m hm')

/-- The local good-event row bound replacing `rowBoundUniform`: on the good
event, for `1 ≤ m ≤ j`, the restricted row sum is bounded by
`(L_m * C + 1) * predictionTarget row N jrad`, with the same link constant
`L_m` and target as in `rowSum_at_good_config`. -/
noncomputable def rowBoundLocalGood
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ} {j : ℕ}
    {γ₁ : ℝ → Phase → Phase}
    (hQ : PredictionScaledForceDerivInput α χ row N lval j)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ j)
    (C : ℝ) (jrad : Fin 2) (m : ℕ) : ℝ :=
  if hm : 1 ≤ m ∧ m ≤ j then
    (predictionLinkConstant (forceDerivRestrict hQ hm.2) (pathDerivRestrict h₁ hm.2)
        (scaledPathDerivInput_const (fun _ => (0 : Phase))
          (signBPrime row N) (signH row N) lval m) * C + 1) *
      predictionTarget row N jrad
  else 0

lemma rowBoundLocalGood_nonneg
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ} {j : ℕ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    {γ₁ : ℝ → Phase → Phase}
    (hQ : PredictionScaledForceDerivInput α χ row N lval j)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ j)
    {C : ℝ} (hC0 : 0 ≤ C) (jrad : Fin 2) (m : ℕ) :
    0 ≤ rowBoundLocalGood hQ h₁ C jrad m := by
  dsimp [rowBoundLocalGood]
  split_ifs with hm
  · have hL := predictionLinkConstant_nonneg (forceDerivRestrict hQ hm.2)
      (pathDerivRestrict h₁ hm.2)
      (scaledPathDerivInput_const (fun _ => (0 : Phase))
        (signBPrime row N) (signH row N) lval m)
    have hLC : 0 ≤ predictionLinkConstant (forceDerivRestrict hQ hm.2)
        (pathDerivRestrict h₁ hm.2)
        (scaledPathDerivInput_const (fun _ => (0 : Phase))
          (signBPrime row N) (signH row N) lval m) * C := mul_nonneg hL hC0
    have htpos : 0 ≤ predictionTarget row N jrad :=
      (predictionTarget_pos row hrow hN jrad).le
    positivity
  · exact le_rfl

/-- Exact row bound on a small scaled ball around a good configuration.
Using `rowSum_at_good_config` and `exists_ball_rowSum_le`, there is a ball
`Metric.ball (scalePhase b h (Z start)) ρ` on which the restricted row sum is
bounded by `rowBoundLocalGood`, simultaneously for all `1 ≤ m ≤ j`. -/
lemma exists_ball_rowBound_good
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s C : ℝ} {N : ℕ} {Z : Config N}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hhle : signH row N ≤ 1)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    (hgood : PredictionGood C α T f χ flow s N Z)
    {lval b h : ℝ} (hlval : lval = signB row N ∨ lval = signBPrime row N)
    (hlpos : 0 < lval) (hb : 0 < b) (hh : 0 < h)
    (jrad : Fin 2) (hlval_eq : lval = predictionRadii row N jrad)
    {j : ℕ} (hQ : PredictionScaledForceDerivInput α χ row N lval j)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval
      (fun r z => independentPath flow.Φ s r z) j)
    {i j₁ start other : Fin N}
    (hpair : (start = i ∧ other = j₁) ∨ (start = j₁ ∧ other = i))
    (B : Fin N → ℝ → Phase) (w₂ : Fin N → Phase)
    (hw₂ : ∀ k ∈ predictionIndexSet i j₁,
      unscalePhase b h (w₂ k) = Z k) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ m, (hm1 : 1 ≤ m) → (hmj : m ≤ j) →
        ∀ z ∈ Metric.ball (scalePhase b h (Z start)) ρ,
          (∑ k ∈ predictionIndexSet i j₁,
            predictionLinkConstant (forceDerivRestrict hQ hmj) (pathDerivRestrict h₁ hmj)
              (scaledPathDerivInput_const (B k) (signBPrime row N) (signH row N) lval m) *
            predictionHAt row N lval flow.Φ s
              (unscalePhase b h z) (unscalePhase b h (w₂ k))) ≤
          rowBoundLocalGood hQ h₁ C jrad m := by
  classical
  have hbne : b ≠ 0 := hb.ne'
  have hhne : h ≠ 0 := hh.ne'
  let z₀ : Phase := scalePhase b h (Z start)
  let S : Finset (Fin N) := predictionIndexSet i j₁
  have hz₀ : unscalePhase b h z₀ = Z start := unscalePhase_scalePhase hbne hhne (Z start)
  -- for every order m, a ball radius on the unscaled side
  have hper : ∀ m : ℕ, (hm1 : 1 ≤ m) → (hmj : m ≤ j) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ z_un : Phase, ‖z_un - Z start‖ < δ →
        (∑ k ∈ S,
          predictionLinkConstant (forceDerivRestrict hQ hmj) (pathDerivRestrict h₁ hmj)
            (scaledPathDerivInput_const (B k) (signBPrime row N) (signH row N) lval m) *
          predictionHAt row N lval flow.Φ s z_un (unscalePhase b h (w₂ k))) ≤
        rowBoundLocalGood hQ h₁ C jrad m := by
    intro m hm1 hmj
    let hQm := forceDerivRestrict hQ hmj
    let h₁m := pathDerivRestrict h₁ hmj
    let L0 : ℝ := predictionLinkConstant hQm h₁m
      (scaledPathDerivInput_const (fun _ => (0 : Phase))
        (signBPrime row N) (signH row N) lval m)
    have hlinkB : ∀ k : Fin N,
        predictionLinkConstant hQm h₁m
          (scaledPathDerivInput_const (B k) (signBPrime row N) (signH row N) lval m) = L0 :=
      fun k => predictionLinkConstant_const_eq hQm h₁m _ (fun _ => (0 : Phase))
    let A : Fin N → ℝ := fun k =>
      predictionLinkConstant hQm h₁m
        (scaledPathDerivInput_const (B k) (signBPrime row N) (signH row N) lval m)
    let z₂ : Fin N → Phase := fun k => unscalePhase b h (w₂ k)
    have hAconst : ∀ k, A k = L0 := hlinkB
    have hz₂ : ∀ k ∈ S, z₂ k = Z k := fun k hk => hw₂ k hk
    -- good config row bound from rowSum_at_good_config
    have hrowgood := rowSum_at_good_config (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (s := s) (C := C) (N := N) (Z := Z)
      hrow hN hgood hlval (j := m) hQm h₁m hpair jrad hlval_eq
    have hL0nn : 0 ≤ L0 := predictionLinkConstant_nonneg hQm h₁m _
    have hgoodsumA : ∑ k ∈ S, A k * predictionHAt row N lval flow.Φ s (Z start) (z₂ k) ≤
        (L0 * C) * predictionTarget row N jrad := by
      have hEq : ∑ k ∈ S, A k * predictionHAt row N lval flow.Φ s (Z start) (z₂ k) =
          L0 * ∑ k ∈ S, predictionHAt row N lval flow.Φ s (Z start) (Z k) := by
        calc ∑ k ∈ S, A k * predictionHAt row N lval flow.Φ s (Z start) (z₂ k)
            = ∑ k ∈ S, L0 * predictionHAt row N lval flow.Φ s (Z start) (Z k) := by
                refine Finset.sum_congr rfl fun k hk => ?_
                rw [hAconst k, hz₂ k hk]
          _ = L0 * ∑ k ∈ S, predictionHAt row N lval flow.Φ s (Z start) (Z k) := by
                rw [Finset.mul_sum]
      rw [hEq]
      have hL : ∀ k : Fin N,
          predictionLinkConstant hQm h₁m
            (scaledPathDerivInput_const (fun r => independentPath flow.Φ s r (Z k))
              (signBPrime row N) (signH row N) lval m) = L0 := fun k =>
        predictionLinkConstant_const_eq hQm h₁m _ (fun _ => (0 : Phase))
      have hsumEq : ∑ k ∈ S,
          predictionLinkConstant hQm h₁m
            (scaledPathDerivInput_const (fun r => independentPath flow.Φ s r (Z k))
              (signBPrime row N) (signH row N) lval m) *
            predictionHAt row N lval flow.Φ s (Z start) (Z k) =
          L0 * ∑ k ∈ S, predictionHAt row N lval flow.Φ s (Z start) (Z k) := by
        calc ∑ k ∈ S,
              predictionLinkConstant hQm h₁m
                (scaledPathDerivInput_const (fun r => independentPath flow.Φ s r (Z k))
                  (signBPrime row N) (signH row N) lval m) *
                predictionHAt row N lval flow.Φ s (Z start) (Z k)
            = ∑ k ∈ S, L0 * predictionHAt row N lval flow.Φ s (Z start) (Z k) := by
                refine Finset.sum_congr rfl fun k hk => ?_
                rw [hL k]
          _ = L0 * ∑ k ∈ S, predictionHAt row N lval flow.Φ s (Z start) (Z k) := by
                rw [Finset.mul_sum]
      rw [hsumEq] at hrowgood
      simpa [mul_assoc] using hrowgood
    obtain ⟨δ, hδpos, hδ⟩ := exists_ball_rowSum_le (α := α) (T := T) (f := f)
      (Φ := flow.Φ) flow.characteristic hs hT row hrow hN hhle hlpos jrad
      A (Z start) z₂ S (L0 * C) hgoodsumA
    refine ⟨δ, hδpos, fun z_un hz_un => ?_⟩
    have h := hδ z_un hz_un
    have hR : rowBoundLocalGood hQ h₁ C jrad m =
        (L0 * C + 1) * predictionTarget row N jrad := by
      unfold rowBoundLocalGood
      rw [dif_pos (show 1 ≤ m ∧ m ≤ j from ⟨hm1, hmj⟩)]
    rw [hR]
    exact h
  -- common scaled radius
  let f : ℕ → ℝ := fun m =>
    if h : 1 ≤ m ∧ m ≤ j then Classical.choose (hper m h.1 h.2) else 1
  have hf : ∀ m ∈ Finset.Icc 1 j, 0 < f m := by
    intro m hm
    have hm' := Finset.mem_Icc.mp hm
    dsimp [f]
    simp only [hm', and_self, ↓reduceDIte]
    exact (Classical.choose_spec (hper m hm'.1 hm'.2)).1
  obtain ⟨δ, hδpos, hδle⟩ := exists_common_pos_radius (Finset.Icc 1 j) f hf
  let ρ : ℝ := δ / (‖unscalePhaseCLM b h‖ + 1)
  have hρpos : 0 < ρ := by
    dsimp [ρ]
    positivity
  refine ⟨ρ, hρpos, fun m hm1 hmj z hz => ?_⟩
  have hmIcc : m ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨hm1, hmj⟩
  have hδm : δ ≤ f m := hδle m hmIcc
  have hfdef : f m = Classical.choose (hper m hm1 hmj) := by
    dsimp [f]; simp only [hm1, hmj, and_self, ↓reduceDIte]
  have hδm' : δ ≤ Classical.choose (hper m hm1 hmj) := by rwa [← hfdef]
  have hspec := Classical.choose_spec (hper m hm1 hmj)
  obtain ⟨hδmpos, hball⟩ := hspec
  have hzin : ‖unscalePhase b h z - Z start‖ < Classical.choose (hper m hm1 hmj) := by
    have hz' : ‖z - z₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hlin : unscalePhase b h z - Z start =
        unscalePhaseCLM b h (z - z₀) := by
      rw [map_sub, unscalePhaseCLM_apply, unscalePhaseCLM_apply, hz₀]
    rw [hlin]
    have hnorm := (unscalePhaseCLM b h).le_opNorm (z - z₀)
    have hdenpos : 0 < ‖unscalePhaseCLM b h‖ + 1 := by positivity
    have hlt : ‖unscalePhaseCLM b h‖ * ‖z - z₀‖ <
        ‖unscalePhaseCLM b h‖ * ρ + ρ := by
      have h1 : ‖unscalePhaseCLM b h‖ * ‖z - z₀‖ ≤
          ‖unscalePhaseCLM b h‖ * ρ :=
        mul_le_mul_of_nonneg_left hz'.le (norm_nonneg _)
      have h2 : ‖unscalePhaseCLM b h‖ * ρ < (‖unscalePhaseCLM b h‖ + 1) * ρ := by
        nlinarith [show 0 < ρ from hρpos]
      have h3 : (‖unscalePhaseCLM b h‖ + 1) * ρ = δ := by
        dsimp [ρ]; field_simp [hdenpos.ne']
      nlinarith
    have h4 : ‖unscalePhaseCLM b h‖ * ‖z - z₀‖ < δ := by
      have h5 : ‖unscalePhaseCLM b h‖ * ρ + ρ = (‖unscalePhaseCLM b h‖ + 1) * ρ := by ring
      rw [h5] at hlt
      rwa [show (‖unscalePhaseCLM b h‖ + 1) * ρ = δ by
        dsimp [ρ]; field_simp [hdenpos.ne']] at hlt
    exact lt_of_le_of_lt hnorm (lt_of_lt_of_le h4 hδm')
  have h := hball (unscalePhase b h z) hzin
  -- rewrite unscale (w₂ k) to Z k? hball is stated with z₂ = unscale w₂ already
  simpa [S] using h

end RieszChaos

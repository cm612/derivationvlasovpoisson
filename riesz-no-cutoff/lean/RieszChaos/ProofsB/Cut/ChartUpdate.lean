module

public import RieszChaos.ProofsB.Cut.ChartForce

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

set_option maxHeartbeats 550000 in
/-- The comparison is for two arrays of physical relative paths. The
reference weight is evaluated just once on the given good configuration. -/
theorem cut_chart_update {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) {s : ℝ} {N : ℕ} {Z : Config N}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hN : 1 ≤ N) (hs : s ∈ Icc 0 T) (hgood : PredictionGoodRow 1 α T f χ row flow s N Z)
    (j : Fin 2) (hQ : PredictionScaledForceDerivInput α χ row N (predictionRadii row N j) 1)
    (c a a' : Fin N) (z₀ : Phase) (γ γ' : Fin N → ℝ → Phase) {ε δ u : ℝ}
    (hu : u ∈ Icc 0 (signH row N)) (hδ : 0 ≤ δ)
    (hε : signBPrime row N * ε * (predictionP row + 1) ≤ predictionRadii row N j / 2) :
    let b := signBPrime row N
    let h := signH row N
    let I := Icc (0:ℝ) h
    let S := predictionOmitIndex c a a'
    let p := fun k t => scalePhase b h (independentRel flow.Φ s t (Z c) (Z k))
    let Q := fun z : Phase => predictionQ α χ row N (predictionRadii row N j) (position z) (velocity z)
    (∀ k ∈ S, ContinuousOn (γ k) I) → (∀ k ∈ S, ContinuousOn (γ' k) I) →
    (∀ k ∈ S, ∀ t ∈ I, ‖scalePhase b h (γ k t) - p k t‖ ≤ ε) →
    (∀ k ∈ S, ∀ t ∈ I, ‖scalePhase b h (γ' k t) - p k t‖ ≤ ε) →
    (∀ k ∈ S, ∀ t ∈ I, ‖scalePhase b h (γ k t) - scalePhase b h (γ' k t)‖ ≤ δ) →
    ‖scalePhase b h
      (integralUpdate (fun r => (N:ℝ)⁻¹ • ∑ k ∈ S, Q (γ k r)) z₀ u -
       integralUpdate (fun r => (N:ℝ)⁻¹ • ∑ k ∈ S, Q (γ' k r)) z₀ u)‖ ≤
      9 * (hQ.C 1) * predictionTarget row N j * δ := by
  intro b h I S p Q hc hc' hp hp' hdist
  let lval := predictionRadii row N j
  let Qact : Fin N → ℝ → Pos := fun k t => Q (γ k t)
  let Qind : Fin N → ℝ → Pos := fun k t => Q (γ' k t)
  let rhsA := fun t => (N:ℝ)⁻¹ • ∑ k ∈ S, Qact k t
  let rhsI := fun t => (N:ℝ)⁻¹ • ∑ k ∈ S, Qind k t
  let diff := fun k t => (N:ℝ)⁻¹ • Qact k t - (N:ℝ)⁻¹ • Qind k t
  let bnd := fun k => 9 * (hQ.C 1) * predictionH row N lval flow.Φ s c k Z * δ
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

  have hprim : ∀ k ∈ S, ∀ r ∈ Icc 0 u,
      ‖∫ t in (0:ℝ)..r, diff k t‖ ≤ (b / h) * bnd k := by
    intro k hk r hr
    exact cut_chart_force flow Z c k hχ hrow hd hN hs hlpos hlh hQ (γ k) (γ' k)
      ⟨hr.1,hr.2.trans hu.2⟩ hδ hε (hc k hk) (hc' k hk) (hp k hk) (hp' k hk) (hdist k hk)
  have hQcont_act (k) (hk : k ∈ S) : ContinuousOn (Qact k) I :=
    continuousOn_predictionQ_comp hχ (hc k hk)
  have hQcont_ind (k) (hk : k ∈ S) : ContinuousOn (Qind k) I :=
    continuousOn_predictionQ_comp hχ (hc' k hk)
  have hdiff_cont : ∀ p' ∈ S, ContinuousOn (fun r : ℝ => diff p' r)
      (Set.Icc (0 : ℝ) u) := by
    intro p' hp'
    have hQa : ContinuousOn (fun r : ℝ => (N : ℝ)⁻¹ • Qact p' r) (Set.Icc (0 : ℝ) u) := by
      refine continuousOn_smul_const_fun ((hQcont_act p' hp').mono ?_) _
      intro r hr
      exact ⟨hr.1, le_trans hr.2 hu_h⟩
    have hQi : ContinuousOn (fun r : ℝ => (N : ℝ)⁻¹ • Qind p' r) (Set.Icc (0 : ℝ) u) := by
      refine continuousOn_smul_const_fun ((hQcont_ind p' hp').mono ?_) _
      intro r hr
      exact ⟨hr.1, le_trans hr.2 hu_h⟩
    exact hQa.sub hQi
  -- Step 4: continuity of the two sums
  have hcontA : ContinuousOn rhsA (Set.Icc (0 : ℝ) u) := by
    have hsum : ContinuousOn (fun r : ℝ => ∑ p' ∈ S, Qact p' r) (Set.Icc (0 : ℝ) u) := by
      refine continuousOn_finsetSum S (fun p' hp' => ?_)
      exact (hQcont_act p' hp').mono (by
        intro r hr; exact ⟨hr.1, le_trans hr.2 hu_h⟩)
    exact continuousOn_smul_const_fun hsum _
  have hcontI : ContinuousOn rhsI (Set.Icc (0 : ℝ) u) := by
    have hsum : ContinuousOn (fun r : ℝ => ∑ p' ∈ S, Qind p' r) (Set.Icc (0 : ℝ) u) := by
      refine continuousOn_finsetSum S (fun p' hp' => ?_)
      exact (hQcont_ind p' hp').mono (by
        intro r hr; exact ⟨hr.1, le_trans hr.2 hu_h⟩)
    exact continuousOn_smul_const_fun hsum _
  have hsplit : ∀ r : ℝ, rhsA r - rhsI r = ∑ p' ∈ S, diff p' r := by
    intro r
    simp only [rhsA, rhsI, diff, Qact, Qind, Finset.smul_sum, Finset.sum_sub_distrib, smul_sub]
  have hbound := scalePhase_integralUpdate_sub_le_finset
    (ι := Fin N) S rhsA rhsI diff z₀ (u := u) (b := b) (h := h)
    hu.1 hu_h hbpos hhpos hcontA hcontI hdiff_cont hsplit bnd
    (fun p' _ => by
      have hC1 : 0 ≤ hQ.C 1 := hQ.C_nonneg 1
      have hH : 0 ≤ predictionH row N lval flow.Φ s c p' Z :=
        predictionH_nonneg row N lval flow.Φ s c p' Z hN hlpos hlh
      positivity) hprim
  -- Step 5: row sum bound
  have hrow_bound : predictionHSum row N lval flow.Φ s c a a' Z ≤
      1 * predictionTarget row N j := by
    have hgoodAt := hgood j c a a'
    unfold PredictionRowGoodAt at hgoodAt
    have h0 := hgoodAt 0 ⟨le_rfl, hhpos.le⟩
    have hproc : predictionForceProcess α T χ f row flow s N lval c a a' 0 Z = 0 := by
      simp [predictionForceProcess]
    change predictionHSum row N lval flow.Φ s c a a' Z +
        (h / lval) * ‖predictionForceProcess α T χ f row flow s N lval c a a' 0 Z‖ ≤
        1 * predictionTarget row N j at h0
    simpa [hproc] using h0
  have hsum_bound : (∑ p' ∈ S, bnd p') ≤ 9 * (hQ.C 1) * (1 * predictionTarget row N j) * δ := by
    have hS : (∑ p' ∈ S, bnd p') =
        9 * (hQ.C 1) * δ * ∑ p' ∈ S, predictionH row N lval flow.Φ s c p' Z := by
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
    have hprod : 0 ≤ 9 * (hQ.C 1) * δ := by positivity
    calc 9 * (hQ.C 1) * δ * predictionHSum row N lval flow.Φ s c a a' Z
        ≤ 9 * (hQ.C 1) * δ * (1 * predictionTarget row N j) := by
          gcongr
      _ = 9 * (hQ.C 1) * (1 * predictionTarget row N j) * δ := by ring
  simpa only [one_mul] using hbound.trans hsum_bound

end RieszChaos.ProofsB

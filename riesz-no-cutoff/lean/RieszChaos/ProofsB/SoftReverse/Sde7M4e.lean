module

public import RieszChaos.ProofsB.SoftReverse.Sde7M4d

/-! # M4e: the pair kernel `TQ := sdeTQ μ W s Q` (M4 of the plan, prefix `sde7_`)

With `μ = vlasovMeasure g 0`, `W = sdyW`:
symmetry, centring `∫ TQ z z' dμ(z') = 0`, the `L²` bound `‖TQ‖₂² ≤ K₁ ‖Q‖₂²` and
`(∫∫ Q W)² ≤ (K₂/d) ‖Q‖₂²`. -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszChaos.ProofsB

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- M4: symmetry, centring and `L²` bounds of `TQ := sdeTQ μ W s Q`, and the bound on `∫∫ Q W`. -/
lemma sde7_M4 (C : ℝ) : ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
    ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase),
      SdyData C d T χ g Φ → ∀ s ∈ softTimeInterval T, ∀ Q : Phase → Phase → ℝ,
        Measurable (fun p : Phase × Phase => Q p.1 p.2) → (∃ MQ : ℝ, ∀ a b, |Q a b| ≤ MQ) →
        (∀ a b, Q a b = Q b a) → (∀ a, ∫ b, Q a b ∂(vlasovMeasure g 0) = 0) →
        (∀ z, ∫ z', sdeTQ (vlasovMeasure g 0) (sdyW χ d g Φ) s Q z z' ∂(vlasovMeasure g 0) = 0) ∧
        (∀ z z', sdeTQ (vlasovMeasure g 0) (sdyW χ d g Φ) s Q z z'
          = sdeTQ (vlasovMeasure g 0) (sdyW χ d g Φ) s Q z' z) ∧
        (∫ z, ∫ z', (sdeTQ (vlasovMeasure g 0) (sdyW χ d g Φ) s Q z z') ^ 2
            ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0)
          ≤ K₁ * ∫ z, ∫ z', (Q z z') ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0)) ∧
        (∫ z, ∫ z', Q z z' * sdyW χ d g Φ s z z' ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0)) ^ 2
          ≤ (K₂ / d) * ∫ z, ∫ z', (Q z z') ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0) := by
  obtain ⟨Cw, hCw0, hWb⟩ := sdk_W_bound C
  obtain ⟨Cr, hCr0, hrc⟩ := sdk_rowcol C
  obtain ⟨C4, hC40, hrow4⟩ := sde7_row4 C
  refine ⟨4 * (Cr * Cr), 2 * Cw ^ 2 * (C4 + 1), by positivity, by positivity, ?_⟩
  intro d T χ g Φ hD s hs Q hQm hQb' hQs hQc
  obtain ⟨MQ, hQb⟩ := hQb'
  have hprob : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  have hd := hD.d_pos
  obtain ⟨hcolA, hcolB, -, -⟩ := hrc d T χ g Φ hD s hs
  have hWm : Measurable (fun p : Phase × Phase => sdyW χ d g Φ s p.1 p.2) := sde7_W_meas hD hs
  have hWbd : ∀ a b, |sdyW χ d g Φ s a b| ≤ Cw / d ^ 2 := fun a b => (hWb d T χ g Φ hD s hs a b).2
  have hWc : ∀ a, ∫ b, sdyW χ d g Φ s a b ∂(vlasovMeasure g 0) = 0 :=
    fun a => sde7_W_cent hD hs a
  have hWbs : ∀ a b, |sdyW χ d g Φ s a b| ≤ Cw / d ^ 2 := hWbd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    simp only [sdeTQ]
    exact sde7_tq_centre hWm hWbs hQm hQb hWc hQc z
  · intro z z'
    simp only [sdeTQ]
    exact sde7_tq_symm hQs z z'
  · simp only [sdeTQ]
    exact sde7_TQ_L2 hWm hWbs hQm hQb hQs hcolB hcolA
  · have hd1 : d ≤ 1 := hD.d_le
    have hW2 : ∀ z z', (sdyW χ d g Φ s z z') ^ 2
        ≤ 2 * Cw ^ 2 * (sdyE 4 d (sdyX Φ s z z') + 1) := fun z z' =>
      sde7_W_sq_le hD (CW := Cw) (fun a b => (hWb d T χ g Φ hD s hs a b).1) z z'
    have hEm : Measurable (fun p : Phase × Phase => sdyE 4 d (sdyX Φ s p.1 p.2)) :=
      sdt_sdyE_measurable_pair hD.frame hs 4 hd
    have hYm : Measurable (fun p : Phase × Phase => 2 * Cw ^ 2 * sdyE 4 d (sdyX Φ s p.1 p.2) + 2 * Cw ^ 2) :=
      (hEm.const_mul _).add measurable_const
    have hYb : ∀ z z', |2 * Cw ^ 2 * sdyE 4 d (sdyX Φ s z z') + 2 * Cw ^ 2|
        ≤ 2 * Cw ^ 2 * d ^ (-4 : ℝ) + 2 * Cw ^ 2 := fun z z' => by
      have h1 := sde7_sdyE_le hd (sdyX Φ s z z')
      have h0 := sdt_sdyE_nonneg 4 d hd (sdyX Φ s z z')
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Cw ^ 2)
      rw [abs_of_nonneg (show (0 : ℝ) ≤ 2 * Cw ^ 2 * sdyE 4 d (sdyX Φ s z z') + 2 * Cw ^ 2 by
        nlinarith [mul_nonneg (sq_nonneg Cw) h0, sq_nonneg Cw])]
      linarith
    have hWm2 : Measurable (fun p : Phase × Phase => (sdyW χ d g Φ s p.1 p.2) ^ 2) :=
      hWm.pow_const 2
    have hWb2 : ∀ z z', |(sdyW χ d g Φ s z z') ^ 2| ≤ (Cw / d ^ 2) ^ 2 :=
      fun z z' => sde7_sq_bdd (hWbd z z')
    have hY : ∀ z z', (sdyW χ d g Φ s z z') ^ 2
        ≤ 2 * Cw ^ 2 * sdyE 4 d (sdyX Φ s z z') + 2 * Cw ^ 2 := fun z z' => by
      have := hW2 z z'
      linarith
    have hW2int := sde7_dbl_mono (μ := vlasovMeasure g 0) hWm2 hYm hWb2 hYb hY
    have hXb' : ∀ z z', |2 * Cw ^ 2 * sdyE 4 d (sdyX Φ s z z')| ≤ 2 * Cw ^ 2 * d ^ (-4 : ℝ) :=
      fun z z' => by
        have h0 := sdt_sdyE_nonneg 4 d hd (sdyX Φ s z z')
        have h1 := sde7_sdyE_le hd (sdyX Φ s z z')
        rw [abs_of_nonneg (mul_nonneg (by positivity) h0)]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hsplit := sde7_dbl_add (μ := vlasovMeasure g 0)
      (X := fun z z' => 2 * Cw ^ 2 * sdyE 4 d (sdyX Φ s z z'))
      (Y := fun _ _ => 2 * Cw ^ 2) (hEm.const_mul _) measurable_const hXb'
      (fun z z' => le_of_eq (abs_of_nonneg (show (0 : ℝ) ≤ 2 * Cw ^ 2 by positivity)))
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at hsplit
    have hE : ∫ z, ∫ z', sdyE 4 d (sdyX Φ s z z') ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0)
        ≤ C4 / d := by
      calc ∫ z, ∫ z', sdyE 4 d (sdyX Φ s z z') ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0)
          ≤ ∫ z, C4 / d ∂(vlasovMeasure g 0) :=
            integral_mono_of_nonneg (ae_of_all _ fun z => integral_nonneg fun z' =>
              sdt_sdyE_nonneg 4 d hd _) (integrable_const _)
              (ae_of_all _ fun z => hrow4 d T χ g Φ hD s hs z)
        _ = C4 / d := by simp
    have hpos : (0 : ℝ) ≤ 2 * Cw ^ 2 := by positivity
    have hd1' : 1 ≤ 1 / d := by rw [le_div_iff₀ hd]; linarith
    have hWK : ∫ z, ∫ z', (sdyW χ d g Φ s z z') ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0)
        ≤ 2 * Cw ^ 2 * (C4 + 1) / d := by
      have e : 2 * Cw ^ 2 * (C4 + 1) / d = 2 * Cw ^ 2 * (C4 / d) + 2 * Cw ^ 2 * (1 / d) := by ring
      have hA : 2 * Cw ^ 2 * 1 ≤ 2 * Cw ^ 2 * (1 / d) := mul_le_mul_of_nonneg_left hd1' hpos
      have hB := mul_le_mul_of_nonneg_left hE hpos
      linarith
    have hQ2 : 0 ≤ ∫ z, ∫ z', (Q z z') ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0) :=
      integral_nonneg fun z => integral_nonneg fun z' => sq_nonneg _
    have hDS := sde7_D_sq (μ := vlasovMeasure g 0) hWm hWbd hQm hQb
    calc (∫ z, ∫ z', Q z z' * sdyW χ d g Φ s z z' ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0)) ^ 2
        ≤ (∫ z, ∫ z', (sdyW χ d g Φ s z z') ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0))
          * ∫ z, ∫ z', (Q z z') ^ 2 ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0) := hDS
      _ ≤ (2 * Cw ^ 2 * (C4 + 1) / d) * ∫ z, ∫ z', (Q z z') ^ 2 ∂(vlasovMeasure g 0)
            ∂(vlasovMeasure g 0) := mul_le_mul_of_nonneg_right hWK hQ2
      _ = 2 * Cw ^ 2 * (C4 + 1) / d * ∫ z, ∫ z', (Q z z') ^ 2 ∂(vlasovMeasure g 0)
            ∂(vlasovMeasure g 0) := rfl

end RieszChaos.ProofsB

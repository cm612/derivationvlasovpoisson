module

public import RieszChaos.ProofsB.SoftReverse.SdgRowO
public import RieszChaos.ProofsB.SoftReverse.SdgRowStep
public import RieszChaos.ProofsB.SoftReverse.SdgRowB
public import RieszChaos.ProofsB.SoftReverse.SdgPic

/-! # Item (1): the row bound `∫_{z'} (O.P s t z z')² ≤ C' (t-s)(1+ℓ)` and `≤ C' (t-s)²/d`

Picard induction on the Volterra identity (`sdg_row_induct`): with `K = 6 L²`, `M = (C₁/d)²`,
`∫ P² ≤ 3cκ h^q Θ_n(h) + M ε_n(h)` for all `n`, then `sdg_pic_limit` gives `≤ 3cκ h^q e^K`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace RieszChaos.ProofsB

set_option maxHeartbeats 800000 in
/-- Induction on the Picard iterates for fixed data. -/
theorem sdg_row_induct {C C₁ d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
    {CW L c κ : ℝ} (q : ℕ) (hCW0 : 0 ≤ CW) (hL0 : 0 ≤ L) (hκ : 0 ≤ κ) (hc0 : 0 ≤ c)
    (hCW : ∀ u ∈ softTimeInterval T, ∀ a b : Phase, |sdyW χ d g Φ u a b| ≤ CW / d ^ 2)
    (hLc : ∀ u ∈ softTimeInterval T, ∀ z' : Phase, ∫ w, |sdyW χ d g Φ u w z'| ∂(vlasovMeasure g 0) ≤ L)
    (hLr : ∀ u ∈ softTimeInterval T, ∀ w : Phase, ∫ z', |sdyW χ d g Φ u w z'| ∂(vlasovMeasure g 0) ≤ L)
    (hβ : ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, s ≤ t → ∀ z : Phase,
      ∫ z', (∫ u in s..t, sdyB χ d g Φ u z z') ^ 2 ∂(vlasovMeasure g 0) ≤ c * κ * (t - s) ^ q)
    (hd : 0 < d) (n : ℕ) :
    ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, s ≤ t → ∀ z : Phase,
      ∫ z', (O.P s t z z') ^ 2 ∂(vlasovMeasure g 0)
        ≤ 3 * c * κ * (t - s) ^ q * sdgTh (6 * L ^ 2) n (t - s)
          + (C₁ / d) ^ 2 * sdgEp (6 * L ^ 2) n (t - s) := by
  have hK : (0 : ℝ) ≤ 6 * L ^ 2 := by positivity
  have hC₀ : (0 : ℝ) ≤ 3 * c * κ := mul_nonneg (mul_nonneg (by norm_num) hc0) hκ
  have hM : (0 : ℝ) ≤ (C₁ / d) ^ 2 := by positivity
  induction n with
  | zero =>
    intro s hs t ht hst z
    have e1 : sdgTh (6 * L ^ 2) 0 (t - s) = 0 := by simp [sdgTh]
    have e2 : sdgEp (6 * L ^ 2) 0 (t - s) = 1 := by simp [sdgEp]
    have hb0 : ∫ z', (O.P s t z z') ^ 2 ∂(vlasovMeasure g 0) ≤ ∫ z', (C₁ / d) ^ 2 ∂(vlasovMeasure g 0) := by
      haveI : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z' => sq_nonneg _)
        (integrable_const _) (Filter.Eventually.of_forall fun z' => ?_)
      have hP := O.P_sup s hs t ht z z'
      have h2 : |O.P s t z z'| ^ 2 ≤ (C₁ / d) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hP 2
      exact (sq_abs (O.P s t z z')).symm.le.trans h2
    rw [e1, e2, mul_zero, zero_add, mul_one]
    haveI : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
    simpa using hb0
  | succ n ih =>
    intro s hs t ht hst z
    set A : ℝ → ℝ := fun σ => 3 * c * κ * σ ^ q * sdgTh (6 * L ^ 2) n σ
      + (C₁ / d) ^ 2 * sdgEp (6 * L ^ 2) n σ with hAdef
    have hA : Continuous A :=
      Continuous.add (Continuous.mul (Continuous.mul continuous_const (continuous_pow q))
        (sdg_th_cont _ n)) (Continuous.mul continuous_const (sdg_ep_cont _ n))
    have hA0 : ∀ σ : ℝ, 0 ≤ σ → 0 ≤ A σ := fun σ hσ =>
      add_nonneg (mul_nonneg (mul_nonneg hC₀ (pow_nonneg hσ q)) (sdg_th_nonneg _ hK n σ))
        (mul_nonneg hM (sdg_ep_nonneg _ hK n σ))
    have hIH : ∀ u ∈ softTimeInterval T, ∀ t' ∈ softTimeInterval T, u ≤ t' → ∀ w : Phase,
        ∫ z', (O.P u t' w z') ^ 2 ∂(vlasovMeasure g 0) ≤ A (t' - u) := fun u hu t' ht' huv w =>
      ih u hu t' ht' huv w
    have hv := sdg_vol_O hD O hCW0 hL0 hCW hLc hLr A hA hA0 hIH hs ht hst z
    have hb := hβ s hs t ht hst z
    have hF : ∫ z', (O.P s t z z') ^ 2 ∂(vlasovMeasure g 0)
        ≤ 3 * c * κ * (t - s) ^ q + 6 * L ^ 2 * (t - s) *
          ∫ u in s..t, (3 * c * κ * (t - u) ^ q * sdgTh (6 * L ^ 2) n (t - u)
            + (C₁ / d) ^ 2 * sdgEp (6 * L ^ 2) n (t - u)) := by
      have hAu : (∫ u in s..t, A (t - u)) = ∫ u in s..t,
          (3 * c * κ * (t - u) ^ q * sdgTh (6 * L ^ 2) n (t - u)
            + (C₁ / d) ^ 2 * sdgEp (6 * L ^ 2) n (t - u)) := by
        apply intervalIntegral.integral_congr
        intro u _
        simp only [hAdef]
      rw [← hAu]
      nlinarith [hv, hb]
    exact sdg_step_abs hK hC₀ hM (sub_nonneg.2 hst) hF

set_option maxHeartbeats 800000 in
/-- Item (1): the row bound for `O.P`, with `C'` depending only on `C`. -/
theorem sdg_row (C C₁ : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ),
    ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, s ≤ t → ∀ z : Phase,
      (∫ z', (O.P s t z z') ^ 2 ∂(vlasovMeasure g 0) ≤ C' * (t - s) * (1 + Real.log (1 / d))) ∧
      (∫ z', (O.P s t z z') ^ 2 ∂(vlasovMeasure g 0) ≤ C' * (t - s) ^ 2 / d) := by
  obtain ⟨c, hc0, hc⟩ := sdg_beta_kappa C
  obtain ⟨L, hL0, hL⟩ := sdg_Lbound C
  obtain ⟨CW, hCW0, hCW⟩ := sdk_W_bound C
  refine ⟨3 * c * Real.exp (6 * L ^ 2), mul_nonneg (mul_nonneg (by norm_num) hc0) (Real.exp_pos _).le,
    fun d T χ g Φ hD O s hs t ht hst z => ?_⟩
  have hd : 0 < d := hD.d_pos
  have hd1 : d ≤ 1 := hD.d_le
  have hT : T ≤ 1 := by nlinarith [hD.T_pos, hD.C_one, hD.T_small]
  have hℓ : 0 ≤ Real.log (1 / d) := Real.log_nonneg ((one_le_div hd).2 hd1)
  have hh1 : t - s ≤ 1 := by linarith [hs.1, ht.2]
  have hh0 : 0 ≤ t - s := by linarith [hs.1, ht.2]
  have hCWb : ∀ u ∈ softTimeInterval T, ∀ a b : Phase, |sdyW χ d g Φ u a b| ≤ CW / d ^ 2 :=
    fun u hu a b => (hCW d T χ g Φ hD u hu a b).2
  have hLc : ∀ u ∈ softTimeInterval T, ∀ z' : Phase, ∫ w, |sdyW χ d g Φ u w z'| ∂(vlasovMeasure g 0) ≤ L :=
    fun u hu z' => (hL d T χ g Φ hD u hu).1 z'
  have hLr : ∀ u ∈ softTimeInterval T, ∀ w : Phase, ∫ z', |sdyW χ d g Φ u w z'| ∂(vlasovMeasure g 0) ≤ L :=
    fun u hu w => (hL d T χ g Φ hD u hu).2 w
  have hK : (0 : ℝ) ≤ 6 * L ^ 2 := by positivity
  have hM : (0 : ℝ) ≤ (C₁ / d) ^ 2 := by positivity
  constructor
  · have hκ : (0 : ℝ) ≤ 1 + Real.log (1 / d) := by linarith
    have hC₀ : (0 : ℝ) ≤ 3 * c * (1 + Real.log (1 / d)) := mul_nonneg (mul_nonneg (by norm_num) hc0) hκ
    have hβ : ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, s ≤ t → ∀ z : Phase,
        ∫ z', (∫ u in s..t, sdyB χ d g Φ u z z') ^ 2 ∂(vlasovMeasure g 0)
          ≤ c * (1 + Real.log (1 / d)) * (t - s) ^ 1 := fun s hs t ht hst z => by
      have h := (hc d T χ g Φ hD s hs t ht hst z).1
      calc _ ≤ c * (t - s) * (1 + Real.log (1 / d)) := h
        _ = c * (1 + Real.log (1 / d)) * (t - s) ^ 1 := by ring
    have hind := sdg_row_induct hD O 1 hCW0 hL0 hκ hc0 hCWb hLc hLr hβ hd
    have hlim := sdg_pic_limit (6 * L ^ 2) (3 * c * (1 + Real.log (1 / d))) ((C₁ / d) ^ 2) 1 hK hC₀ hM
      hh0 (by linarith)
      (fun n => hind n s hs t ht hst z)
    calc _ ≤ 3 * c * (1 + Real.log (1 / d)) * (t - s) ^ 1 * Real.exp (6 * L ^ 2) := hlim
      _ = 3 * c * Real.exp (6 * L ^ 2) * (t - s) * (1 + Real.log (1 / d)) := by ring
  · have hκ : (0 : ℝ) ≤ 1 / d := one_div_nonneg.2 hd.le
    have hC₀ : (0 : ℝ) ≤ 3 * c * (1 / d) := mul_nonneg (mul_nonneg (by norm_num) hc0) hκ
    have hβ : ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, s ≤ t → ∀ z : Phase,
        ∫ z', (∫ u in s..t, sdyB χ d g Φ u z z') ^ 2 ∂(vlasovMeasure g 0)
          ≤ c * (1 / d) * (t - s) ^ 2 := fun s hs t ht hst z => by
      have h := (hc d T χ g Φ hD s hs t ht hst z).2
      calc _ ≤ c * (t - s) ^ 2 / d := h
        _ = c * (1 / d) * (t - s) ^ 2 := by ring
    have hind := sdg_row_induct hD O 2 hCW0 hL0 hκ hc0 hCWb hLc hLr hβ hd
    have hlim := sdg_pic_limit (6 * L ^ 2) (3 * c * (1 / d)) ((C₁ / d) ^ 2) 2 hK hC₀ hM
      hh0 (by linarith)
      (fun n => hind n s hs t ht hst z)
    calc _ ≤ 3 * c * (1 / d) * (t - s) ^ 2 * Real.exp (6 * L ^ 2) := hlim
      _ = 3 * c * Real.exp (6 * L ^ 2) * (t - s) ^ 2 / d := by ring

end RieszChaos.ProofsB

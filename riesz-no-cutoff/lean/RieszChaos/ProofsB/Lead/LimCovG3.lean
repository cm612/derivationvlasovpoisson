module

public import RieszChaos.ProofsB.Lead.LimCovG2
public import RieszChaos.ProofsB.Lead.LimCovB

@[expose] public section
open MeasureTheory Filter Topology Set
open scoped InnerProduct ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB RieszChaos.LimNorm RieszChaos.LimJ
open RieszChaos.LimCovG RieszChaos.LimCovG1 RieszChaos.LimCovG2

/-- Iterated integral of a squared kernel at a time `s ∈ [0,T0]` is the product integral. -/
lemma lim3_iter_sq {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) :
    ∫ p : Phase × Phase, D.ops.Pkernel N 0 s p.1 p.2 * D.ops.Pkernel N 0 s p.1 p.2
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
      = ∫ x, ∫ y, (D.ops.Pkernel N 0 s x y) ^ 2 ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) := E4Inc.e4_prob0 D
  have hint : Integrable (fun p : Phase × Phase => (D.ops.Pkernel N 0 s p.1 p.2) ^ 2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    have hmem := (krn_A D hN hs).2.2.1
    simpa [Function.uncurry] using hmem.integrable_sq
  rw [← integral_prod _ hint]
  congr 1
  funext p
  ring

/-- Elementary bound: `(1/ℓ)(a/ℓ)² D(ℓ+1) ≤ 2 a² D (1/ℓ)` for `ℓ ≥ 1`, `D ≥ 0`. -/
lemma lim3_aux {ℓ a D : ℝ} (hℓ : 1 ≤ ℓ) (hD : 0 ≤ D) :
    1 / ℓ * ((a / ℓ) ^ 2 * (D * (ℓ + 1))) ≤ 2 * a ^ 2 * D * (1 / ℓ) := by
  have hℓ0 : 0 < ℓ := by linarith
  rw [one_div] at *
  have hq1 : ℓ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hℓ
  have hq0 : 0 < ℓ⁻¹ := inv_pos.2 hℓ0
  have hℓq : ℓ * ℓ⁻¹ = 1 := mul_inv_cancel₀ hℓ0.ne'
  have e : ℓ⁻¹ * ((a / ℓ) ^ 2 * (D * (ℓ + 1))) = a ^ 2 * D * (ℓ⁻¹ ^ 2 + ℓ⁻¹ ^ 3) := by
    linear_combination (a ^ 2 * D * ℓ⁻¹ ^ 2) * hℓq
  rw [e]
  have hk : 0 ≤ a ^ 2 * D := mul_nonneg (sq_nonneg a) hD
  have h1 : ℓ⁻¹ ^ 2 + ℓ⁻¹ ^ 3 ≤ 2 * ℓ⁻¹ := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hk]

/-- Eventually `u/ℓ_N ∈ [0,T0]` once `ℓ_N ≥ u/T0`. -/
lemma lim3_layer_mem {T0 u ℓ : ℝ} (hT0 : 0 < T0) (hu : 0 ≤ u) (hℓpos : 0 < ℓ)
    (hℓ : u / T0 ≤ ℓ) : u / ℓ ∈ softTimeInterval T0 := by
  refine ⟨div_nonneg hu hℓpos.le, ?_⟩
  rw [div_le_iff₀ hℓpos]
  have := (div_le_iff₀ hT0).1 hℓ
  linarith [mul_comm ℓ T0]

/-- **Layer limit (tu).** `(P_t/√ℓ)` against `P_{u/ℓ}`, `t ∈ [0,T]`, `u ≥ 0`. -/
theorem lim_G_tu {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f)
    {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) (limT T0 B)) (hu : 0 ≤ u) :
    Tendsto (fun N : ℕ => ∫ x, ∫ y, (∫ w, (D.ops.Pkernel N 0 t x w / Real.sqrt (softLogScale σ N)) *
        D.ops.Pkernel N 0 (u / softLogScale σ N) w y ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) atTop (𝓝 0) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) := E4Inc.e4_prob0 D
  obtain ⟨CA, hCA0, hCA⟩ := lim_A_op D
  obtain ⟨CP, hCP0, hCP⟩ := lim_P_sq h D
  have hT0 : limT T0 B ≤ T0 := limT_le_T0 T0 B
  have hT0pos : 0 < T0 := D.base.hT0
  have hσ : 0 < σ := h.hσ0
  set T := limT T0 B with hTdef
  have hℓtop : Tendsto (fun N : ℕ => softLogScale σ N) atTop atTop :=
    tendsto_softLogScale_atTop hσ
  have hinv : Tendsto (fun N : ℕ => 1 / softLogScale σ N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hℓtop
  have hXlim := RieszChaos.LimCovB.lim_covB h D hu hu
  have hX : Tendsto (fun N : ℕ => ∫ x, ∫ y, (D.ops.Pkernel N 0 (u / softLogScale σ N) x y) ^ 2
      ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) atTop (𝓝 (4 * softKappa f * min u u)) := by
    refine hXlim.congr' ?_
    filter_upwards [hℓtop.eventually_ge_atTop (max 1 (u / T0)), eventually_ge_atTop 1]
      with N hN hN1
    have hℓ1 : 1 ≤ softLogScale σ N := le_trans (le_max_left _ _) hN
    have hℓpos : 0 < softLogScale σ N := by linarith
    have hs := lim3_layer_mem hT0pos hu hℓpos (le_trans (le_max_right _ _) hN)
    exact lim3_iter_sq D hN1 hs
  have hup : ∀ᶠ N : ℕ in atTop,
      ∫ x, ∫ y, (∫ w, (D.ops.Pkernel N 0 t x w / Real.sqrt (softLogScale σ N)) *
        D.ops.Pkernel N 0 (u / softLogScale σ N) w y ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)
        ≤ 1 / softLogScale σ N * ((CA * T) ^ 2 * ∫ x, ∫ y,
            (D.ops.Pkernel N 0 (u / softLogScale σ N) x y) ^ 2
              ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) := by
    filter_upwards [hℓtop.eventually_ge_atTop (max 1 (u / T0)), eventually_ge_atTop 2]
      with N hN hN2
    have hN1 : 1 ≤ N := by omega
    have hℓ1 : 1 ≤ softLogScale σ N := le_trans (le_max_left _ _) hN
    have hℓpos : 0 < softLogScale σ N := by linarith
    have hs := lim3_layer_mem hT0pos hu hℓpos (le_trans (le_max_right _ _) hN)
    have ht0 : t ∈ softTimeInterval T0 := ⟨ht.1, le_trans ht.2 hT0⟩
    have hdiv : ∀ x w : Phase, D.ops.Pkernel N 0 t x w / Real.sqrt (softLogScale σ N)
        = (Real.sqrt (softLogScale σ N))⁻¹ * D.ops.Pkernel N 0 t x w :=
      fun x w => div_eq_inv_mul _ _
    simp only [hdiv]
    have hG := lim_G_scaled D hN1 ht0 hs ((Real.sqrt (softLogScale σ N))⁻¹) 1
    simp only [one_mul, one_pow, mul_one] at hG
    have e : (Real.sqrt (softLogScale σ N))⁻¹ ^ 2 = 1 / softLogScale σ N := by
      rw [inv_pow, Real.sq_sqrt hℓpos.le, one_div]
    rw [e] at hG
    have hnA : ‖A_t_R (D.ops.Ud N) t‖ ^ 2 ≤ (CA * T) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (le_trans (hCA N hN1 t ht0) (mul_le_mul_of_nonneg_left ht.2 hCA0)) 2
    have hX0 : 0 ≤ ∫ x, ∫ y, (D.ops.Pkernel N 0 (u / softLogScale σ N) x y) ^ 2
        ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0) :=
      integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
    have hstep := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hnA hX0) (by positivity : (0:ℝ) ≤ 1 / softLogScale σ N)
    linarith [hG, hstep]
  have hlow : ∀ᶠ N : ℕ in atTop, 0 ≤ ∫ x, ∫ y, (∫ w, (D.ops.Pkernel N 0 t x w / Real.sqrt (softLogScale σ N)) *
        D.ops.Pkernel N 0 (u / softLogScale σ N) w y ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0) :=
    Eventually.of_forall fun N => integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
  have hlim : Tendsto (fun N : ℕ => 1 / softLogScale σ N *
      ((CA * T) ^ 2 * ∫ x, ∫ y, (D.ops.Pkernel N 0 (u / softLogScale σ N) x y) ^ 2
        ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0))) atTop
      (𝓝 (0 * ((CA * T) ^ 2 * (4 * softKappa f * min u u)))) :=
    hinv.mul (tendsto_const_nhds.mul hX)
  rw [zero_mul] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hlow hup

/-- **Layer limit (ut).** `P_{u/ℓ}` against `P_t/√ℓ`. -/
theorem lim_G_ut {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f)
    {u t : ℝ} (hu : 0 ≤ u) (ht : t ∈ Icc (0 : ℝ) (limT T0 B)) :
    Tendsto (fun N : ℕ => ∫ x, ∫ y, (∫ w, D.ops.Pkernel N 0 (u / softLogScale σ N) x w *
        (D.ops.Pkernel N 0 t w y / Real.sqrt (softLogScale σ N)) ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) atTop (𝓝 0) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) := E4Inc.e4_prob0 D
  obtain ⟨CA, hCA0, hCA⟩ := lim_A_op D
  obtain ⟨CP, hCP0, hCP⟩ := lim_P_sq h D
  have hT0 : limT T0 B ≤ T0 := limT_le_T0 T0 B
  have hT0pos : 0 < T0 := D.base.hT0
  have hσ : 0 < σ := h.hσ0
  have hℓtop : Tendsto (fun N : ℕ => softLogScale σ N) atTop atTop :=
    tendsto_softLogScale_atTop hσ
  have hinv : Tendsto (fun N : ℕ => 1 / softLogScale σ N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hℓtop
  have hup : ∀ᶠ N : ℕ in atTop,
      ∫ x, ∫ y, (∫ w, D.ops.Pkernel N 0 (u / softLogScale σ N) x w *
        (D.ops.Pkernel N 0 t w y / Real.sqrt (softLogScale σ N)) ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)
        ≤ 2 * (CA * u) ^ 2 * CP * (1 / softLogScale σ N) := by
    filter_upwards [hℓtop.eventually_ge_atTop (max 1 (u / T0)), eventually_ge_atTop 2]
      with N hN hN2
    have hN1 : 1 ≤ N := by omega
    have hℓ1 : 1 ≤ softLogScale σ N := le_trans (le_max_left _ _) hN
    have hℓpos : 0 < softLogScale σ N := by linarith
    have hs := lim3_layer_mem hT0pos hu hℓpos (le_trans (le_max_right _ _) hN)
    have ht0 : t ∈ softTimeInterval T0 := ⟨ht.1, le_trans ht.2 hT0⟩
    have hdiv : ∀ w y : Phase, D.ops.Pkernel N 0 t w y / Real.sqrt (softLogScale σ N)
        = (Real.sqrt (softLogScale σ N))⁻¹ * D.ops.Pkernel N 0 t w y :=
      fun w y => div_eq_inv_mul _ _
    simp only [hdiv]
    have hG := lim_G_scaled D hN1 hs ht0 1 ((Real.sqrt (softLogScale σ N))⁻¹)
    simp only [one_mul, one_pow, mul_one] at hG
    have e : (Real.sqrt (softLogScale σ N))⁻¹ ^ 2 = 1 / softLogScale σ N := by
      rw [inv_pow, Real.sq_sqrt hℓpos.le, one_div]
    rw [e] at hG
    have hnA : ‖A_t_R (D.ops.Ud N) (u / softLogScale σ N)‖ ^ 2
        ≤ (CA * (u / softLogScale σ N)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hCA N hN1 _ hs) 2
    have hY0 : 0 ≤ ∫ x, ∫ y, (D.ops.Pkernel N 0 t x y) ^ 2
        ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0) :=
      integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
    have hYle := hCP N hN2 t ht
    have hstep := mul_le_mul hnA hYle hY0 (by positivity)
    have hstep2 := mul_le_mul_of_nonneg_left hstep (by positivity : (0:ℝ) ≤ 1 / softLogScale σ N)
    have aux := lim3_aux (a := CA * u) hℓ1 hCP0
    have eqa : (CA * (u / softLogScale σ N)) ^ 2 = ((CA * u) / softLogScale σ N) ^ 2 := by ring
    rw [eqa] at hstep
    have hstep3 := mul_le_mul_of_nonneg_left hstep (by positivity : (0:ℝ) ≤ 1 / softLogScale σ N)
    linarith [hG, hstep3, aux]
  have hlow : ∀ᶠ N : ℕ in atTop, 0 ≤ ∫ x, ∫ y, (∫ w, D.ops.Pkernel N 0 (u / softLogScale σ N) x w *
        (D.ops.Pkernel N 0 t w y / Real.sqrt (softLogScale σ N)) ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0) :=
    Eventually.of_forall fun N => integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
  have hlim : Tendsto (fun N : ℕ => 2 * (CA * u) ^ 2 * CP * (1 / softLogScale σ N)) atTop
      (𝓝 (2 * (CA * u) ^ 2 * CP * 0)) := tendsto_const_nhds.mul hinv
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hlow hup

/-- **Layer limit (uu).** `P_{u/ℓ}` against `P_{u'/ℓ}`. -/
theorem lim_G_uu {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f)
    {u u' : ℝ} (hu : 0 ≤ u) (hu' : 0 ≤ u') :
    Tendsto (fun N : ℕ => ∫ x, ∫ y, (∫ w, D.ops.Pkernel N 0 (u / softLogScale σ N) x w *
        D.ops.Pkernel N 0 (u' / softLogScale σ N) w y ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) atTop (𝓝 0) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) := E4Inc.e4_prob0 D
  obtain ⟨CA, hCA0, hCA⟩ := lim_A_op D
  have hT0pos : 0 < T0 := D.base.hT0
  have hσ : 0 < σ := h.hσ0
  have hℓtop : Tendsto (fun N : ℕ => softLogScale σ N) atTop atTop :=
    tendsto_softLogScale_atTop hσ
  have hinv : Tendsto (fun N : ℕ => 1 / softLogScale σ N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hℓtop
  have hYlim := RieszChaos.LimCovB.lim_covB h D hu' hu'
  have hY : Tendsto (fun N : ℕ => ∫ x, ∫ y, (D.ops.Pkernel N 0 (u' / softLogScale σ N) x y) ^ 2
      ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) atTop (𝓝 (4 * softKappa f * min u' u')) := by
    refine hYlim.congr' ?_
    filter_upwards [hℓtop.eventually_ge_atTop (max 1 (u' / T0)), eventually_ge_atTop 1]
      with N hN hN1
    have hℓ1 : 1 ≤ softLogScale σ N := le_trans (le_max_left _ _) hN
    have hℓpos : 0 < softLogScale σ N := by linarith
    have hs := lim3_layer_mem hT0pos hu' hℓpos (le_trans (le_max_right _ _) hN)
    exact lim3_iter_sq D hN1 hs
  have hup : ∀ᶠ N : ℕ in atTop,
      ∫ x, ∫ y, (∫ w, D.ops.Pkernel N 0 (u / softLogScale σ N) x w *
        D.ops.Pkernel N 0 (u' / softLogScale σ N) w y ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)
        ≤ (CA * u) ^ 2 * ((1 / softLogScale σ N) ^ 2 * ∫ x, ∫ y,
            (D.ops.Pkernel N 0 (u' / softLogScale σ N) x y) ^ 2
              ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) := by
    filter_upwards [hℓtop.eventually_ge_atTop (max 1 (u / T0)),
      hℓtop.eventually_ge_atTop (max 1 (u' / T0)), eventually_ge_atTop 1]
      with N hN hN' hN1
    have hℓ1 : 1 ≤ softLogScale σ N := le_trans (le_max_left _ _) hN
    have hℓpos : 0 < softLogScale σ N := by linarith
    have hs := lim3_layer_mem hT0pos hu hℓpos (le_trans (le_max_right _ _) hN)
    have hs' := lim3_layer_mem hT0pos hu' hℓpos (le_trans (le_max_right _ _) hN')
    have hG := lim_G_scaled D hN1 hs hs' 1 1
    simp only [one_mul, one_pow, mul_one] at hG
    have hnA : ‖A_t_R (D.ops.Ud N) (u / softLogScale σ N)‖ ^ 2
        ≤ (CA * (u / softLogScale σ N)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hCA N hN1 _ hs) 2
    have hY0 : 0 ≤ ∫ x, ∫ y, (D.ops.Pkernel N 0 (u' / softLogScale σ N) x y) ^ 2
        ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0) :=
      integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
    have hstep := mul_le_mul_of_nonneg_right hnA hY0
    have eqa : (CA * (u / softLogScale σ N)) ^ 2 * ∫ x, ∫ y,
        (D.ops.Pkernel N 0 (u' / softLogScale σ N) x y) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)
        = (CA * u) ^ 2 * ((1 / softLogScale σ N) ^ 2 * ∫ x, ∫ y,
            (D.ops.Pkernel N 0 (u' / softLogScale σ N) x y) ^ 2
              ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) := by
      field_simp
    linarith [hG, hstep, eqa]
  have hlow : ∀ᶠ N : ℕ in atTop, 0 ≤ ∫ x, ∫ y, (∫ w, D.ops.Pkernel N 0 (u / softLogScale σ N) x w *
        D.ops.Pkernel N 0 (u' / softLogScale σ N) w y ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0) :=
    Eventually.of_forall fun N => integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
  have hlim : Tendsto (fun N : ℕ => (CA * u) ^ 2 * ((1 / softLogScale σ N) ^ 2 *
      ∫ x, ∫ y, (D.ops.Pkernel N 0 (u' / softLogScale σ N) x y) ^ 2
        ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0))) atTop
      (𝓝 ((CA * u) ^ 2 * (0 ^ 2 * (4 * softKappa f * min u' u')))) :=
    tendsto_const_nhds.mul ((hinv.pow 2).mul hY)
  have hz : (CA * u) ^ 2 * ((0:ℝ) ^ 2 * (4 * softKappa f * min u' u')) = 0 := by ring
  rw [hz] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hlow hup

end RieszChaos.ProofsB

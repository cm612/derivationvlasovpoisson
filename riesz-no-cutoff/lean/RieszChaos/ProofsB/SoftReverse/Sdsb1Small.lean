module

public import RieszChaos.ProofsB.SoftReverse.Sde3Final
public import RieszChaos.ProofsB.SoftReverse.Sdsa1Change
public import RieszChaos.ProofsB.SoftReverse.Sdsa4One
public import RieszChaos.ProofsB.SoftReverse.Sdsa5Law

/-! # Item (4): the small-probability bound `sdsb_small` (prefix `sdsb_`)

With `L = γ log N` and `exp L = N^γ`, the integral over `Z` (initial law) of the time integral over `[0,T]`
of the path-restricted error `1{Λ_s ≤ L} (sup_t |sdeErr| + |N⁻¹ ∑ ⟨ψ,E⟩|)` is at most `T N^γ` times a
constant times `(1+ℓ)^4 (N^(-1/2) d^(-3/2) + N⁻¹ d⁻³ + N^(-1/2))`.  The sup term is controlled by `hSup`
(the `sds_sup_L2` bound) through AM-GM, the score term by `sdsa_one`.  Explicit hypotheses of `sdsb_small`:
`hSup`, measurability of the sup term in `ξ`, measurability of `{Λ_s ≤ L}` and joint measurability of the
integrand, set to `0` for `s ∉ [0,T]`, in `(s, Z)` (for Tonelli). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- AM-GM in `[0, ∞]`: `k ≤ a/2 + k²/(2a)`. -/
lemma sdsb_amgm (k : ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    k ≤ ENNReal.ofReal (a / 2) + ENNReal.ofReal (1 / (2 * a)) * k ^ 2 := by
  induction k using ENNReal.recTopCoe with
  | top =>
    have h1 : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (2 * a)) :=
      ENNReal.ofReal_pos.2 (div_pos one_pos (by linarith))
    have h2 : (⊤ : ℝ≥0∞) ^ 2 = ⊤ := ENNReal.top_pow (by norm_num)
    rw [h2, ENNReal.mul_top h1.ne']
    simp
  | coe x =>
    have hx : (x : ℝ≥0∞) = ENNReal.ofReal (x : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    have hp1 : 0 ≤ 1 / (2 * a) := div_nonneg zero_le_one (by linarith)
    have ha2 : 0 ≤ a / 2 := by linarith
    have hq : 0 ≤ 1 / (2 * a) * (x : ℝ) ^ 2 := mul_nonneg hp1 (sq_nonneg _)
    rw [hx, ← ENNReal.ofReal_pow (NNReal.coe_nonneg x), ← ENNReal.ofReal_mul hp1,
      ← ENNReal.ofReal_add ha2 hq]
    apply ENNReal.ofReal_le_ofReal
    have key : (a / 2 + 1 / (2 * a) * (x : ℝ) ^ 2 - (x : ℝ)) = ((x : ℝ) - a) ^ 2 / (2 * a) := by
      field_simp
      ring
    have : 0 ≤ ((x : ℝ) - a) ^ 2 / (2 * a) := div_nonneg (sq_nonneg _) (by linarith)
    linarith

/-- Integrated AM-GM: `∫⁻ k² ≤ a²` gives `∫⁻ k ≤ a` on a probability space. -/
lemma sdsb_lintegral_amgm {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (k : α → ℝ≥0∞) {a : ℝ} (ha : 0 < a) (hB : ∫⁻ x, k x ^ 2 ∂μ ≤ ENNReal.ofReal (a ^ 2)) :
    ∫⁻ x, k x ∂μ ≤ ENNReal.ofReal a := by
  have hp1 : 0 ≤ 1 / (2 * a) := div_nonneg zero_le_one (by linarith)
  have ha2 : 0 ≤ a / 2 := by linarith
  have e1 : ENNReal.ofReal (1 / (2 * a)) * ENNReal.ofReal (a ^ 2) = ENNReal.ofReal (a / 2) := by
    rw [← ENNReal.ofReal_mul hp1]
    congr 1
    field_simp
  have e2 : ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 2) = ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_add ha2 ha2]
    congr 1
    ring
  calc ∫⁻ x, k x ∂μ ≤ ∫⁻ x, (ENNReal.ofReal (a / 2) + ENNReal.ofReal (1 / (2 * a)) * k x ^ 2) ∂μ :=
        lintegral_mono fun x => sdsb_amgm (k x) ha
    _ = ENNReal.ofReal (a / 2) + ENNReal.ofReal (1 / (2 * a)) * ∫⁻ x, k x ^ 2 ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (a / 2) + ENNReal.ofReal (1 / (2 * a)) * ENNReal.ofReal (a ^ 2) := by
        gcongr
    _ = ENNReal.ofReal a := by rw [e1, e2]

/-- The sup term of the integrand: `sup_{t ∈ [s,T]} |sdeErr s (P s t) ξ|` in `[0,∞]`. -/
noncomputable def sdsb_k {N : ℕ} (χ : ℝ → ℝ) (d : ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (P : ℝ → ℝ → Phase → Phase → ℝ) (T s : ℝ) (ξ : Config N) : ℝ≥0∞ :=
  ⨆ t : Icc s T, ENNReal.ofReal |sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (P s t) ξ|

/-- The time-`s` integrand on configurations: sup term at the Vlasov coordinates plus the score term. -/
noncomputable def sdsb_F' {N : ℕ} (χ : ℝ → ℝ) (d : ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (P : ℝ → ℝ → Phase → Phase → ℝ) (T s : ℝ) (Y : Config N) : ℝ≥0∞ :=
  sdsb_k χ d g Φ P T s (fun i => Φ 0 s (Y i)) + ENNReal.ofReal |sdsa_F χ d g s N Y|

/-- The integrand of `sdsb_small` on `ℝ × Config N`: restricted to `{Λ_s ≤ L}`, evaluated at `S_s Z`. -/
noncomputable def sdsb_G {N : ℕ} (χ : ℝ → ℝ) (d : ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (P : ℝ → ℝ → Phase → Phase → ℝ) (S : ℝ → Config N → Config N) (T L s : ℝ) (Z : Config N) : ℝ≥0∞ :=
  Set.indicator {Z : Config N | pathLogRatio S g (g 0) s Z ≤ L}
    (fun Z => sdsb_F' χ d g Φ P T s (S s Z)) Z

/-- The map `Y ↦ (Φ_{0,s}(Y i))_i` is measurable for `s ∈ [0,T]`. -/
lemma sdsb_pi_meas {C d T s : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} (hD : SdyData C d T χ g Φ) (hs : s ∈ softTimeInterval T) :
    Measurable (fun Y : Config N => fun i => Φ 0 s (Y i)) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have hL : LipschitzWith (Real.toNNReal C) (Φ 0 s) :=
    LipschitzWith.of_dist_le' (K := C) fun x y => hD.flow_lip 0 h0 s hs x y
  have hc : Continuous (Φ 0 s) := hL.continuous
  exact measurable_pi_iff.mpr fun i => hc.measurable.comp (measurable_pi_apply i)

/-- The score term `N⁻¹ ∑ X_s(Y_i)` is measurable. -/
lemma sdsb_sdsa_meas {C d T s : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} (hD : SdyData C d T χ g Φ) (hs : s ∈ softTimeInterval T) :
    Measurable (fun Y : Config N => sdsa_F χ d g s N Y) := by
  unfold sdsa_F
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    (sdsa_X_meas hD hs).comp (measurable_pi_apply i))

/-- Pointwise bound of the score term: `|sdsa_F Y| ≤ C²`. -/
lemma sdsb_F_bdd {C d T s : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (hs : s ∈ softTimeInterval T) {N : ℕ} (hN : 1 ≤ N) (Y : Config N) :
    |sdsa_F χ d g s N Y| ≤ C * C := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  unfold sdsa_F
  rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hNpos.le)]
  calc (N : ℝ)⁻¹ * |∑ i : Fin N, sdsa_X χ d g s (Y i)|
      ≤ (N : ℝ)⁻¹ * (N * (C * C)) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hNpos.le)
        calc |∑ i : Fin N, sdsa_X χ d g s (Y i)| ≤ ∑ i : Fin N, |sdsa_X χ d g s (Y i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin N, C * C := Finset.sum_le_sum fun i _ => sdsa_X_abs hD hs (Y i)
          _ = N * (C * C) := by simp [Finset.sum_const, Finset.card_univ]
    _ = C * C := by field_simp

/-- The score term has small `L¹` norm under the time-`s` product law: `∫⁻ ofReal|F| ≤ (1+C⁴) N^(-1/2)`. -/
lemma sdsb_sdsa_int {C d T s : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} (hD : SdyData C d T χ g Φ) (hs : s ∈ softTimeInterval T) (hN : 2 ≤ N)
    [IsProbabilityMeasure (productLaw g s N)] :
    ∫⁻ Y, ENNReal.ofReal |sdsa_F χ d g s N Y| ∂(productLaw g s N)
      ≤ ENNReal.ofReal ((1 + C ^ 4) * (N : ℝ) ^ (-1 / 2 : ℝ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr : 0 < (N : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hr2 : ((N : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 = (N : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    norm_num [Real.rpow_neg_one]
  have hF_meas := sdsb_sdsa_meas (N := N) hD hs
  have hint : Integrable (fun Y : Config N => (sdsa_F χ d g s N Y) ^ 2) (productLaw g s N) := by
    refine Integrable.mono' (integrable_const ((C * C) ^ 2)) (hF_meas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun Y => ?_)
    have h1 := sdsb_F_bdd hD hs (by omega : 1 ≤ N) Y
    have h2 := abs_nonneg (sdsa_F χ d g s N Y)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (sdsa_F χ d g s N Y)]
  have hF2 : ∫ Y, (sdsa_F χ d g s N Y) ^ 2 ∂(productLaw g s N) ≤ (C ^ 2) ^ 2 / N :=
    (sdsa_one hD hs (by omega : 1 ≤ N)).2
  have hsq : ∫⁻ Y, (ENNReal.ofReal |sdsa_F χ d g s N Y|) ^ 2 ∂(productLaw g s N)
      ≤ ENNReal.ofReal (((1 + C ^ 4) * (N : ℝ) ^ (-1 / 2 : ℝ)) ^ 2) := by
    have e : ∀ Y : Config N, (ENNReal.ofReal |sdsa_F χ d g s N Y|) ^ 2
        = ENNReal.ofReal ((sdsa_F χ d g s N Y) ^ 2) := fun Y => by
      rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    simp_rw [e]
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun Y => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    refine hF2.trans ?_
    rw [mul_pow, hr2, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 hNpos.le)
    nlinarith [sq_nonneg (C ^ 2), pow_nonneg (sq_nonneg C) 2]
  exact sdsb_lintegral_amgm (productLaw g s N) (fun Y => ENNReal.ofReal |sdsa_F χ d g s N Y|)
    (mul_pos (by positivity) hr) hsq

/-- The sup term has `L¹` norm at most `a` under the time-`s` product law, given the `L²` bound `hsup`. -/
lemma sdsb_sup_int {C C₁ d T s : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
    (hs : s ∈ softTimeInterval T) {N : ℕ}
    [IsProbabilityMeasure (productLaw g s N)] (hK : Measurable (sdsb_k χ d g Φ O.P T s (N := N)))
    {a : ℝ} (ha : 0 < a)
    (hsup : ∫⁻ ξ, (sdsb_k χ d g Φ O.P T s ξ) ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
      ≤ ENNReal.ofReal (a ^ 2)) :
    ∫⁻ Y, sdsb_k χ d g Φ O.P T s (fun i => Φ 0 s (Y i)) ∂(productLaw g s N) ≤ ENNReal.ofReal a := by
  have hmap := lintegral_map (μ := productLaw g s N) hK (sdsb_pi_meas (N := N) hD hs)
  rw [← hmap, sdsa_law_flow hD hs N]
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 ⟨le_rfl, hD.T_pos.le⟩
  exact sdsb_lintegral_amgm _ (sdsb_k χ d g Φ O.P T s) ha hsup

/-- Per-time bound: `∫⁻ Z, sdsb_G s Z ≤ N^γ ((C'+1)(1+ℓ)⁴(A+B) + (1+C⁴) N^(-1/2))`. -/
lemma sdsb_per_s {C C₁ d T s γ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N}
    (hD : SdyData C d T χ g Φ) (hS : IsRegularisedParticleFlow χ d S)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) (hN : 2 ≤ N) (hs : s ∈ softTimeInterval T)
    (C' : ℝ) (hC'0 : 0 ≤ C')
    (hsupP : ∫⁻ ξ, (⨆ t : Icc s T, ENNReal.ofReal |sdeErr χ d g Φ (vlasovMeasure g 0)
        (sdyW χ d g Φ) s (O.P s t) ξ|) ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
      ≤ ENNReal.ofReal ((C' * (1 + Real.log (1 / d)) ^ 4 *
          ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ))) ^ 2))
    (hA : MeasurableSet {Z : Config N | pathLogRatio S g (g 0) s Z ≤ γ * Real.log N})
    (hK : Measurable (sdsb_k χ d g Φ O.P T s (N := N))) :
    ∫⁻ Z, sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z ∂(initialProductLaw (g 0) N)
      ≤ ENNReal.ofReal ((N : ℝ) ^ γ * ((C' + 1) * (1 + Real.log (1 / d)) ^ 4 *
          ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ))
        + (1 + C ^ 4) * (N : ℝ) ^ (-1 / 2 : ℝ))) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hd0 : 0 < d := hD.d_pos
  have hd1 : d ≤ 1 := hD.d_le
  have hℓ : 0 ≤ Real.log (1 / d) := Real.log_nonneg (one_le_one_div hd0 hd1)
  have hp0 : 0 < (1 + Real.log (1 / d)) ^ 4 := pow_pos (by linarith) 4
  have hp1 : 1 ≤ (1 + Real.log (1 / d)) ^ 4 := one_le_pow₀ (by linarith)
  have hr : 0 < (N : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hAB' : 0 < (N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ) :=
    add_pos (mul_pos hr (Real.rpow_pos_of_pos hd0 _))
      (mul_pos (inv_pos.2 hNpos) (Real.rpow_pos_of_pos hd0 _))
  have hC1 : 0 < C' + 1 := by linarith
  have hC4 : 0 ≤ (1 + C ^ 4) := by positivity
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  haveI : IsProbabilityMeasure (productLaw g s N) := isProbabilityMeasure_productLaw (hD.prob s hs)
  haveI : IsProbabilityMeasure (initialProductLaw (g 0) N) :=
    isProbabilityMeasure_initialProductLaw (hD.prob 0 h0)
  -- the integrand as a measurable function of `Y`
  have hπ := sdsb_pi_meas (N := N) hD hs
  have hF : Measurable (sdsb_F' χ d g Φ O.P T s (N := N)) := by
    unfold sdsb_F'
    exact (hK.comp hπ).add (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      (sdsb_sdsa_meas hD hs)))
  have hchange := sdsa_change hD hS hs (sdsb_F' χ d g Φ O.P T s) hF (γ * Real.log N)
  have hLHS : ∫⁻ Z, sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z ∂(initialProductLaw (g 0) N)
      = ∫⁻ Z in {Z : Config N | pathLogRatio S g (g 0) s Z ≤ γ * Real.log N},
          sdsb_F' χ d g Φ O.P T s (S s Z) ∂(initialProductLaw (g 0) N) := by
    unfold sdsb_G
    exact lintegral_indicator hA _
  have hsplit : ∫⁻ Y, sdsb_F' χ d g Φ O.P T s Y ∂(productLaw g s N)
      = ∫⁻ Y, sdsb_k χ d g Φ O.P T s (fun i => Φ 0 s (Y i)) ∂(productLaw g s N)
        + ∫⁻ Y, ENNReal.ofReal |sdsa_F χ d g s N Y| ∂(productLaw g s N) :=
    lintegral_add_left (f := fun Y : Config N => sdsb_k χ d g Φ O.P T s (fun i => Φ 0 s (Y i)))
      (hK.comp hπ) (fun Y => ENNReal.ofReal |sdsa_F χ d g s N Y|)
  -- the constant `a1` bounding the sup part
  have hA1 : 0 ≤ (C' + 1) * (1 + Real.log (1 / d)) ^ 4 *
      ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)) :=
    mul_nonneg (mul_nonneg hC1.le hp0.le) hAB'.le
  have ha1pos : 0 < (C' + 1) * (1 + Real.log (1 / d)) ^ 4 *
      ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)) :=
    mul_pos (mul_pos hC1 hp0) hAB'
  have hpos : 0 ≤ C' * (1 + Real.log (1 / d)) ^ 4 *
      ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)) :=
    mul_nonneg (mul_nonneg hC'0 hp0.le) hAB'.le
  have hle : C' * (1 + Real.log (1 / d)) ^ 4 *
      ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ))
      ≤ (C' + 1) * (1 + Real.log (1 / d)) ^ 4 *
      ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)) := by
    have h3 : 0 ≤ (1 + Real.log (1 / d)) ^ 4 *
        ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)) :=
      mul_nonneg hp0.le hAB'.le
    nlinarith [h3]
  have hsupA : ∫⁻ ξ, (sdsb_k χ d g Φ O.P T s ξ) ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
      ≤ ENNReal.ofReal (((C' + 1) * (1 + Real.log (1 / d)) ^ 4 *
          ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ))) ^ 2) :=
    hsupP.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hpos (by linarith [hle]) 2))
  have hsup_part := sdsb_sup_int (C := C) (C₁ := C₁) hD O hs hK ha1pos hsupA
  have hscore_part := sdsb_sdsa_int (C := C) hD hs hN
  have hb0 : 0 ≤ (1 + C ^ 4) * (N : ℝ) ^ (-1 / 2 : ℝ) := mul_nonneg hC4 hr.le
  have hNg : 0 ≤ (N : ℝ) ^ γ := by positivity
  calc ∫⁻ Z, sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z ∂(initialProductLaw (g 0) N)
      = ∫⁻ Z in {Z : Config N | pathLogRatio S g (g 0) s Z ≤ γ * Real.log N},
          sdsb_F' χ d g Φ O.P T s (S s Z) ∂(initialProductLaw (g 0) N) := hLHS
    _ ≤ ENNReal.ofReal (Real.exp (γ * Real.log N)) * ∫⁻ Y, sdsb_F' χ d g Φ O.P T s Y ∂(productLaw g s N) :=
        hchange
    _ = ENNReal.ofReal (Real.exp (γ * Real.log N)) * (∫⁻ Y, sdsb_k χ d g Φ O.P T s (fun i => Φ 0 s (Y i))
          ∂(productLaw g s N) + ∫⁻ Y, ENNReal.ofReal |sdsa_F χ d g s N Y| ∂(productLaw g s N)) := by
        rw [hsplit]
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ γ) * (ENNReal.ofReal ((C' + 1) * (1 + Real.log (1 / d)) ^ 4 *
          ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)))
          + ENNReal.ofReal ((1 + C ^ 4) * (N : ℝ) ^ (-1 / 2 : ℝ))) := by
        rw [Real.rpow_def_of_pos hNpos γ, mul_comm (Real.log N) γ]
        refine mul_le_mul_of_nonneg_left (add_le_add hsup_part hscore_part) ?_
        positivity
    _ = ENNReal.ofReal ((N : ℝ) ^ γ * ((C' + 1) * (1 + Real.log (1 / d)) ^ 4 *
          ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ))
        + (1 + C ^ 4) * (N : ℝ) ^ (-1 / 2 : ℝ))) := by
        rw [ENNReal.ofReal_mul hNg, ENNReal.ofReal_add hA1 hb0]

/-- **Item (4).** The time-integrated path-restricted error is `≤ T N^γ C (1+ℓ)^4 (…)` on the initial law. -/
theorem sdsb_small (C C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (hSup : ∀ C C₁ : ℝ, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
      (Φ : ℝ → ℝ → Phase → Phase) (h : SdyData C d T χ g Φ)
      (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) (N : ℕ), 2 ≤ N →
      ∀ s ∈ softTimeInterval T,
        ∫⁻ ξ, (⨆ t : Icc s T, ENNReal.ofReal |sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s
            (O.P s t) ξ|) ^ 2 ∂(Measure.pi fun _ : Fin N => vlasovMeasure g 0)
          ≤ ENNReal.ofReal ((C' * (1 + Real.log (1 / d)) ^ 4 *
              ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ))) ^ 2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
      (h : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
      (N : ℕ) (S : ℝ → Config N → Config N) (γ : ℝ), IsRegularisedParticleFlow χ d S → 2 ≤ N →
      (∀ s ∈ softTimeInterval T,
        MeasurableSet {Z : Config N | pathLogRatio S g (g 0) s Z ≤ γ * Real.log N}) →
      (∀ s ∈ softTimeInterval T, Measurable (sdsb_k χ d g Φ O.P T s (N := N))) →
      Measurable (fun p : ℝ × Config N => (softTimeInterval T).indicator
        (fun s => sdsb_G χ d g Φ O.P S T (γ * Real.log N) s p.2) p.1) →
      ∫⁻ Z, (∫⁻ s in Icc 0 T, sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z) ∂(initialProductLaw (g 0) N)
        ≤ ENNReal.ofReal (T * ((N : ℝ) ^ γ * (K * (1 + Real.log (1 / d)) ^ 4 *
            ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)
              + (N : ℝ) ^ (-1 / 2 : ℝ))))) := by
  obtain ⟨C', hC'0, hsup⟩ := hSup C C₁
  have hK0 : 0 ≤ C' + 1 + C ^ 4 := add_nonneg (by linarith) (by positivity)
  refine ⟨C' + 1 + C ^ 4, hK0, ?_⟩
  intro d T χ g Φ h O N S γ hS hN2 hA hK hJ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hd0 : 0 < d := h.d_pos
  have hd1 : d ≤ 1 := h.d_le
  have hℓ : 0 ≤ Real.log (1 / d) := Real.log_nonneg (one_le_one_div hd0 hd1)
  have hp0 : 0 ≤ (1 + Real.log (1 / d)) ^ 4 := pow_nonneg (by linarith) 4
  have hp1 : 1 ≤ (1 + Real.log (1 / d)) ^ 4 := one_le_pow₀ (by linarith)
  have hr : 0 ≤ (N : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hNpos.le _
  have hAB : 0 ≤ (N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ) :=
    add_nonneg (mul_nonneg hr (Real.rpow_nonneg hd0.le _))
      (mul_nonneg (inv_nonneg.2 hNpos.le) (Real.rpow_nonneg hd0.le _))
  have hN0 : 0 ≤ (N : ℝ) ^ γ := Real.rpow_nonneg hNpos.le _
  have hT0 : 0 ≤ T := h.T_pos.le
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := h.prob 0 ⟨le_rfl, hT0⟩
  haveI : IsProbabilityMeasure (initialProductLaw (g 0) N) :=
    isProbabilityMeasure_initialProductLaw (h.prob 0 ⟨le_rfl, hT0⟩)
  have hH : ∀ Z : Config N, ∫⁻ s in Icc 0 T, sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z
      = ∫⁻ s in Icc 0 T, (softTimeInterval T).indicator
          (fun s => sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z) s := fun Z =>
    setLIntegral_congr_fun measurableSet_Icc fun s hs =>
      (Set.indicator_of_mem (show s ∈ softTimeInterval T from hs)
        (fun s => sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z)).symm
  -- Tonelli in `(s, Z)`
  have hswap : ∫⁻ Z, (∫⁻ s in Icc 0 T, sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z) ∂(initialProductLaw (g 0) N)
      = ∫⁻ s in Icc 0 T, (∫⁻ Z, sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z ∂(initialProductLaw (g 0) N)) := by
    rw [lintegral_congr hH]
    refine ((lintegral_lintegral_swap (μ := volume.restrict (Icc (0 : ℝ) T))
      (ν := initialProductLaw (g 0) N)
      (f := fun (s : ℝ) (Z : Config N) => (softTimeInterval T).indicator
        (fun s => sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z) s) hJ.aemeasurable).symm).trans ?_
    refine setLIntegral_congr_fun measurableSet_Icc fun s hs => lintegral_congr fun Z => ?_
    exact Set.indicator_of_mem (show s ∈ softTimeInterval T from hs)
      (fun s => sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z)
  rw [hswap]
  set M : ℝ := (N : ℝ) ^ γ * ((C' + 1 + C ^ 4) * (1 + Real.log (1 / d)) ^ 4 *
      ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)
        + (N : ℝ) ^ (-1 / 2 : ℝ))) with hM
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg hN0 (mul_nonneg (mul_nonneg hK0 hp0) (add_nonneg hAB hr))
  -- the bound at each time
  have hper : ∀ s ∈ Icc (0 : ℝ) T,
      ∫⁻ Z, sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z ∂(initialProductLaw (g 0) N) ≤ ENNReal.ofReal M := by
    intro s hs
    refine (sdsb_per_s h hS O hN2 hs C' hC'0 (hsup d T χ g Φ h O N hN2 s hs) (hA s hs) (hK s hs)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [hM]
    apply mul_le_mul_of_nonneg_left _ hN0
    have hC4 : 0 ≤ C ^ 4 := by positivity
    have e1 : (C' + 1) * (1 + Real.log (1 / d)) ^ 4 * ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ)
        + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)) ≤ (C' + 1 + C ^ 4) * (1 + Real.log (1 / d)) ^ 4 *
        ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ hAB
      apply mul_le_mul_of_nonneg_right _ hp0
      linarith
    have e2 : (1 + C ^ 4) * (N : ℝ) ^ (-1 / 2 : ℝ) ≤ (C' + 1 + C ^ 4) * (1 + Real.log (1 / d)) ^ 4 *
        (N : ℝ) ^ (-1 / 2 : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hr
      have h5 : (1 + C ^ 4) ≤ (C' + 1 + C ^ 4) * 1 := by linarith
      calc (1 + C ^ 4) ≤ (C' + 1 + C ^ 4) * 1 := h5
        _ ≤ (C' + 1 + C ^ 4) * (1 + Real.log (1 / d)) ^ 4 :=
            mul_le_mul_of_nonneg_left hp1 hK0
    have e3 : (C' + 1 + C ^ 4) * (1 + Real.log (1 / d)) ^ 4 * ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ)
        + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)) + (C' + 1 + C ^ 4) * (1 + Real.log (1 / d)) ^ 4 * (N : ℝ) ^ (-1 / 2 : ℝ)
        = (C' + 1 + C ^ 4) * (1 + Real.log (1 / d)) ^ 4 *
          ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)
            + (N : ℝ) ^ (-1 / 2 : ℝ)) := by ring
    linarith [e1, e2, e3]
  calc ∫⁻ s in Icc 0 T, (∫⁻ Z, sdsb_G χ d g Φ O.P S T (γ * Real.log N) s Z ∂(initialProductLaw (g 0) N))
      ≤ ∫⁻ _s in Icc (0 : ℝ) T, ENNReal.ofReal M := setLIntegral_mono' measurableSet_Icc hper
    _ = ENNReal.ofReal (T * M) := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_mul hT0]
        exact mul_comm _ _
    _ = ENNReal.ofReal (T * ((N : ℝ) ^ γ * ((C' + 1 + C ^ 4) * (1 + Real.log (1 / d)) ^ 4 *
            ((N : ℝ) ^ (-1 / 2 : ℝ) * d ^ (-3 / 2 : ℝ) + (N : ℝ)⁻¹ * d ^ (-3 : ℝ)
              + (N : ℝ) ^ (-1 / 2 : ℝ))))) := rfl

end RieszChaos.ProofsB

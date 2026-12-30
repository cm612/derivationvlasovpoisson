module

public import ChaosF.Final.Proofs.FinTail
public import ChaosF.Section2.Proofs.LikSpeedCap
public import ChaosF.Section2.Proofs.VirialSoftened
public import ChaosF.Setting.Law

/-! # Part F, main_result: the general main bound (F6), the core force bound (F7), and `main_result` (F8). -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter Topology
open scoped ENNReal

/-- **F6**: the three claims of `MainConclusion` for a general force `K`, from the tail of the likelihood
at the level `C₀ p` (for `N ≥ N₀`), with constants independent of `f`, `N`, `K`. -/
theorem fin_main_general (T pad Cd cd C₁ C₀ c₀ : ℝ) (N₀ : ℕ) (hT : 0 < T) (hpad : 0 < pad)
    (hCd : 0 < Cd) (hC₁ : 0 < C₁) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cd cd f →
      ∀ N : ℕ, 2 ≤ N → ∀ K : Pos → Pos, General.FlowKernel K → (∀ x, ‖K x‖ ≤ C₁ * (N : ℝ) ^ 2) →
      (N₀ ≤ N → productLaw f 0 N {Z : Config N | ∃ t ∈ Icc 0 T,
          C₀ * likelihoodScale N < |General.likelihood K f t Z|} ≤
          ENNReal.ofReal (C₀ * Real.exp (-c₀ * likelihoodScale N))) →
      General.MainConclusion K T C c f N := by
  obtain ⟨N₁, hN₁⟩ := fin_poly_tail hc₀
  have hCd0 : 0 ≤ Cd := hCd.le
  have hC₁0 : 0 ≤ C₁ := hC₁.le
  obtain ⟨Nb, hNb₀, hNb₁⟩ : ∃ Nb : ℕ, N₀ ≤ Nb ∧ N₁ ≤ Nb := ⟨max N₀ N₁, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨KA, hKA⟩ : ∃ KA : ℝ, KA = T * Cd * (C₁ + Cd) := ⟨_, rfl⟩
  have hKA0 : 0 ≤ KA := by rw [hKA]; positivity
  obtain ⟨CL, hCL⟩ : ∃ CL : ℝ, CL = C₀ + KA * ((Nb : ℝ) ^ 3 + C₀) := ⟨_, rfl⟩
  have hCL0 : 0 ≤ CL := by rw [hCL]; have := pow_nonneg (Nat.cast_nonneg Nb : (0 : ℝ) ≤ Nb) 3; positivity
  obtain ⟨Pb, hPb⟩ : ∃ Pb : ℝ, Pb = (Nb : ℝ) ^ (100315 * eta) := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = max (max CL 2) (max C₀ (Real.exp (c₀ * Pb))) := ⟨_, rfl⟩
  have hCc2 : 2 ≤ Cc := by rw [hCc]; exact le_max_of_le_left (le_max_right _ _)
  have hCcCL : CL ≤ Cc := by rw [hCc]; exact le_max_of_le_left (le_max_left _ _)
  have hCcC0 : C₀ ≤ Cc := by rw [hCc]; exact le_max_of_le_right (le_max_left _ _)
  have hCcE : Real.exp (c₀ * Pb) ≤ Cc := by rw [hCc]; exact le_max_of_le_right (le_max_right _ _)
  refine ⟨Cc, c₀, by linarith, hc₀, ?_⟩
  intro f hf N hN K hK hKb htail
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := by linarith
  have hexp0 : (0 : ℝ) ≤ 100315 * eta := by unfold eta; norm_num
  have hp1 : 1 ≤ likelihoodScale N := by unfold likelihoodScale; exact Real.one_le_rpow hNr hexp0
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hpPb : N ≤ Nb → likelihoodScale N ≤ Pb := by
    intro hNb
    rw [hPb]
    unfold likelihoodScale
    exact Real.rpow_le_rpow (Nat.cast_nonneg N) (by exact_mod_cast hNb) hexp0
  have hfin0 : fin_Dens f 0 := fin_dens_chaos hf.toBaseData ⟨by linarith, by linarith⟩
  have hdens : ∀ t ∈ Icc 0 T, fin_Dens f t := fun t ht => fin_dens_chaos hf.toBaseData ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hLbd : ∀ t ∈ Icc 0 T, ∀ Z : Config N, |General.likelihood K f t Z| ≤ KA * (N : ℝ) ^ 3 := by
    intro t ht Z
    by_cases hZ : Z ∈ General.goodInitial K
    · refine (fin_lik_bound hK hf hT hpad hN1 hC₁0 hKb hZ ht).trans ?_
      rw [hKA]
      have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hNr
      have hN3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by
        rw [show (N : ℝ) ^ 3 = (N : ℝ) * (N : ℝ) ^ 2 by ring]
        nlinarith
      have h2 : (N : ℝ) * (Cd * (C₁ * (N : ℝ) ^ 2 + Cd)) ≤ Cd * (C₁ + Cd) * (N : ℝ) ^ 3 := by
        nlinarith [mul_le_mul_of_nonneg_left hN3 (mul_nonneg hCd0 hCd0)]
      have h3 := mul_le_mul_of_nonneg_left h2 hT.le
      linarith [h3]
    · have h0z : General.likelihood K f t Z = 0 := by
        unfold General.likelihood
        rw [if_neg hZ]
      rw [h0z, abs_zero]
      exact mul_nonneg hKA0 (by positivity)
  have hmeas : ∀ t ∈ Icc 0 T, Measurable (General.likelihood (N := N) K f t) :=
    fun t ht => fin_lik_meas hK hfin0 (hdens t ht) hN1
  have hIntBd : ∀ t ∈ Icc 0 T, Integrable (General.likelihood K f t) (productLaw f 0 N) ∧
      ∫ Z, General.likelihood K f t Z ∂(productLaw f 0 N) ≤ CL * likelihoodScale N := by
    intro t ht
    haveI : IsProbabilityMeasure (productLaw f 0 N) := fin_prod_prob hfin0 N
    obtain ⟨hi, hle⟩ := fin_integral_le (productLaw f 0 N) (General.likelihood K f t) (hmeas t ht)
      (a := C₀ * likelihoodScale N) (M := KA * (N : ℝ) ^ 3) (mul_nonneg hC₀.le hp0) (hLbd t ht)
    refine ⟨hi, ?_⟩
    have hA3 : 0 ≤ KA * (N : ℝ) ^ 3 := mul_nonneg hKA0 (by positivity)
    by_cases hlt : N < Nb
    · have hμ1 : ((productLaw f 0 N) {Z | C₀ * likelihoodScale N < |General.likelihood K f t Z|}).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
      have h3 : (N : ℝ) ^ 3 ≤ (Nb : ℝ) ^ 3 := pow_le_pow_left₀ hNpos.le (by exact_mod_cast hlt.le) 3
      have hB : KA * (N : ℝ) ^ 3 * ((productLaw f 0 N) {Z | C₀ * likelihoodScale N < |General.likelihood K f t Z|}).toReal
          ≤ KA * (Nb : ℝ) ^ 3 := by
        have e1 : KA * (N : ℝ) ^ 3 * ((productLaw f 0 N) {Z | C₀ * likelihoodScale N < |General.likelihood K f t Z|}).toReal
            ≤ KA * (N : ℝ) ^ 3 := by
          have := mul_le_mul_of_nonneg_left hμ1 hA3
          linarith
        exact e1.trans (mul_le_mul_of_nonneg_left h3 hKA0)
      have hK3 : 0 ≤ KA * (Nb : ℝ) ^ 3 := mul_nonneg hKA0 (by positivity)
      have hpos : KA * (Nb : ℝ) ^ 3 ≤ KA * (Nb : ℝ) ^ 3 * likelihoodScale N := le_mul_of_one_le_right hK3 hp1
      have hcl : CL * likelihoodScale N = C₀ * likelihoodScale N + KA * (Nb : ℝ) ^ 3 * likelihoodScale N
          + KA * C₀ * likelihoodScale N := by rw [hCL]; ring
      have hKC : 0 ≤ KA * C₀ * likelihoodScale N := by positivity
      linarith [hle, hB, hpos, hcl, hKC]
    · have hNN₀ : N₀ ≤ N := hNb₀.trans (not_lt.1 hlt)
      have hNN₁ : N₁ ≤ N := hNb₁.trans (not_lt.1 hlt)
      have hsub : {Z : Config N | ∃ s ∈ Icc 0 T, C₀ * likelihoodScale N < |General.likelihood K f s Z|} ⊇
          {Z : Config N | C₀ * likelihoodScale N < |General.likelihood K f t Z|} :=
        fun Z hZ => ⟨t, ht, hZ⟩
      have hμ2 : ((productLaw f 0 N) {Z | C₀ * likelihoodScale N < |General.likelihood K f t Z|}).toReal ≤
          C₀ * Real.exp (-c₀ * likelihoodScale N) :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans (htail hNN₀))
      have hpoly := hN₁ N hNN₁
      have hKC0 : 0 ≤ KA * C₀ := mul_nonneg hKA0 hC₀.le
      have h4 : KA * (N : ℝ) ^ 3 * ((productLaw f 0 N) {Z | C₀ * likelihoodScale N < |General.likelihood K f t Z|}).toReal
          ≤ KA * C₀ := by
        have e2 := mul_le_mul_of_nonneg_left hμ2 hA3
        have e3 : KA * (N : ℝ) ^ 3 * (C₀ * Real.exp (-c₀ * likelihoodScale N))
            = KA * C₀ * ((N : ℝ) ^ 3 * Real.exp (-c₀ * likelihoodScale N)) := by ring
        have e4 := mul_le_mul_of_nonneg_left hpoly hKC0
        nlinarith [e2, e3, e4]
      have hcl : CL * likelihoodScale N = C₀ * likelihoodScale N + KA * (Nb : ℝ) ^ 3 * likelihoodScale N
          + KA * C₀ * likelihoodScale N := by rw [hCL]; ring
      have hKC : KA * C₀ ≤ KA * C₀ * likelihoodScale N := le_mul_of_one_le_right hKC0 hp1
      have hK3 : 0 ≤ KA * (Nb : ℝ) ^ 3 * likelihoodScale N := by positivity
      linarith [hle, h4, hcl, hKC, hK3]
  have hclause2 : productLaw f 0 N {Z : Config N | ∃ t ∈ Icc 0 T,
      Cc * likelihoodScale N < |General.likelihood K f t Z|} ≤
      ENNReal.ofReal (Cc * Real.exp (-c₀ * likelihoodScale N)) := by
    haveI : IsProbabilityMeasure (productLaw f 0 N) := fin_prod_prob hfin0 N
    by_cases hlt : N < Nb
    · have hE : Real.exp (c₀ * likelihoodScale N) ≤ Cc :=
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hpPb hlt.le) hc₀.le)).trans hCcE
      have h1 : 1 ≤ Cc * Real.exp (-c₀ * likelihoodScale N) := by
        rw [show -c₀ * likelihoodScale N = -(c₀ * likelihoodScale N) by ring, Real.exp_neg,
          ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
        linarith
      exact prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1)
    · have hNN₀ : N₀ ≤ N := hNb₀.trans (not_lt.1 hlt)
      have hsub : {Z : Config N | ∃ t ∈ Icc 0 T, Cc * likelihoodScale N < |General.likelihood K f t Z|} ⊆
          {Z : Config N | ∃ t ∈ Icc 0 T, C₀ * likelihoodScale N < |General.likelihood K f t Z|} :=
        fun Z ⟨t, ht, h⟩ => ⟨t, ht, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hCcC0 hp0) h⟩
      exact (measure_mono hsub).trans ((htail hNN₀).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCcC0 (Real.exp_pos _).le)))
  have hclause3 : ∀ t ∈ Icc 0 T, klDiv (General.particleLaw (N := N) K f t) (productLaw f t N) ≤
      ENNReal.ofReal (Cc * likelihoodScale N) := by
    intro t ht
    obtain ⟨hi, hle⟩ := hIntBd t ht
    rw [fin_kl hK hfin0 (hdens t ht) hN1 hi]
    exact ENNReal.ofReal_le_ofReal (hle.trans (mul_le_mul_of_nonneg_right hCcCL hp0))
  have hclause4 : ∀ (m : ℕ) (hm₁ : 1 ≤ m) (hm : m ≤ N), ∀ t ∈ Icc 0 T,
      tvDist (marginal (General.particleLaw (N := N) K f t) m hm) (productLaw f t m) / 2 ≤
        Cc * Real.sqrt ((m : ℝ) * likelihoodScale N / N) := by
    intro m hm₁ hm t ht
    obtain ⟨hi, hle⟩ := hIntBd t ht
    have hB : 0 ≤ CL * likelihoodScale N := mul_nonneg hCL0 hp0
    have htv := fin_marg hK hfin0 (hdens t ht) hN1 hi hB hle m hm₁ hm
    refine htv.trans ?_
    have e : (m : ℝ) * (CL * likelihoodScale N) / N = CL * ((m : ℝ) * likelihoodScale N / N) := by ring
    rw [e, Real.sqrt_mul hCL0]
    have hX : 0 ≤ Real.sqrt ((m : ℝ) * likelihoodScale N / N) := Real.sqrt_nonneg _
    have hh : Real.sqrt 2 * Real.sqrt CL ≤ Cc := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      calc Real.sqrt (2 * CL) ≤ Real.sqrt (Cc ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = Cc := Real.sqrt_sq (by linarith)
    calc Real.sqrt 2 * (Real.sqrt CL * Real.sqrt ((m : ℝ) * likelihoodScale N / N))
        = (Real.sqrt 2 * Real.sqrt CL) * Real.sqrt ((m : ℝ) * likelihoodScale N / N) := by ring
      _ ≤ Cc * Real.sqrt ((m : ℝ) * likelihoodScale N / N) := mul_le_mul_of_nonneg_right hh hX
  exact ⟨fin_density hK hfin0 hN1, hclause2, hclause3, hclause4⟩

/-- **F7**: the core force is bounded by `8 N^2` uniformly in the radius `ε = N^{-β}`, `β ≤ 1`. -/
theorem fin_core_bound (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {β : ℝ} (hβ : BetaRange β) {N : ℕ} (hN : 2 ≤ N) (x : Pos) :
    ‖coreForce ζ (coreRadius β N) x‖ ≤ 8 * (N : ℝ) ^ 2 := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hβ1 : β ≤ 1 := by linarith [hβ.2]
  have hε : 0 < coreRadius β N := by
    unfold coreRadius
    exact Real.rpow_pos_of_pos (by linarith) _
  have h1 : 1 ≤ (N : ℝ) * coreRadius β N := by
    have e : (N : ℝ) ^ (1 + -β) = (N : ℝ) * coreRadius β N := by
      unfold coreRadius
      rw [Real.rpow_add (by linarith), Real.rpow_one]
    rw [← e]
    exact Real.one_le_rpow (by linarith) (by linarith)
  have hb := ChaosF.Proofs.coreForce_le_softened_proof ζ hζ hε x
  refine hb.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have h2 : (coreRadius β N) ^ 2 ≤ (coreRadius β N + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
  have h3 : 1 ≤ ((N : ℝ) * coreRadius β N) ^ 2 := by nlinarith
  have h4 : ((N : ℝ) * coreRadius β N) ^ 2 ≤ (N : ℝ) ^ 2 * (coreRadius β N + ‖x‖) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  nlinarith

/-- The proposition of `Frame.stop_removed` (the one open input, taken as a hypothesis here). -/
def fin_stop_prop : Prop :=
  ∀ (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad Cf cf : ℝ) (hT : 0 < T) (hpad : 0 < pad),
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        productLaw f 0 N (likelihoodBad ζ β T C f) ≤ ENNReal.ofReal (Real.exp (-c * likelihoodScale N))

/-- **F8**: the statement of `ChaosF.main_result`, from `fin_stop_prop` (the `stop_removed` proposition). -/
theorem fin_main_result_of (hstop : fin_stop_prop) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β)
    (T pad C₀ c₀ : ℝ) (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ N : ℕ, 2 ≤ N → MainConclusion ζ β T C c f N := by
  obtain ⟨C₁', c', hC₁', hc', N₀, hN₀⟩ := hstop ζ hζ β hβ T pad C₀ c₀ hT hpad
  obtain ⟨C, c, hCpos, hcpos, hMC⟩ :=
    fin_main_general T pad C₀ c₀ 8 (max C₁' 1) c' N₀ hT hpad hC (by norm_num) (lt_of_lt_of_le one_pos (le_max_right _ _)) hc'
  refine ⟨C, c, hCpos, hcpos, fun f hf N hN => ?_⟩
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hε : 0 < coreRadius β N := by
    unfold coreRadius
    exact Real.rpow_pos_of_pos (by linarith) _
  have hK := ChaosF.Proofs.sc_core_flowKernel ζ hζ hε
  have hKb : ∀ x : Pos, ‖coreForce ζ (coreRadius β N) x‖ ≤ 8 * (N : ℝ) ^ 2 := fun x => fin_core_bound ζ hζ hβ hN x
  have htail : N₀ ≤ N → productLaw f 0 N {Z : Config N | ∃ t ∈ Icc 0 T,
      max C₁' 1 * likelihoodScale N < |General.likelihood (coreForce ζ (coreRadius β N)) f t Z|} ≤
      ENNReal.ofReal (max C₁' 1 * Real.exp (-c' * likelihoodScale N)) := by
    intro hNN
    have hb := hN₀ f hf N hNN hN
    have hp0 : 0 ≤ likelihoodScale N := by
      unfold likelihoodScale
      exact Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hsub : {Z : Config N | ∃ t ∈ Icc 0 T,
        max C₁' 1 * likelihoodScale N < |General.likelihood (coreForce ζ (coreRadius β N)) f t Z|} ⊆
        likelihoodBad ζ β T C₁' f := by
      rintro Z ⟨t, ht, h⟩
      refine ⟨t, ht, ?_⟩
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hp0) h
    exact (measure_mono hsub).trans (hb.trans (ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_right _ _))))
  exact hMC f hf N hN (coreForce ζ (coreRadius β N)) hK hKb htail

end ChaosF

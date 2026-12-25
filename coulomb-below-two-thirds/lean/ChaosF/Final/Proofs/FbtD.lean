module

public import ChaosF.Final.Proofs.FbtC
public import ChaosF.Final.Proofs.FinMain

/-! # Thermal main bound, part D: the main theorem for thermal data (`fbt_` prefix).

`fbt_main_general`: the analogue of `fin_main_general` (F6) for `ThermalData`, with the likelihood bounded by the
polynomial `M N⁵ (1 + S)` (`fbt_lik_poly`) and `∫(1+S)² dP_N ≤ C N²` (`fbt_sq_speed_bound`).
`fbt_main_result_of`: the analogue of `fin_main_result_of` (F8). -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter Topology
open scoped ENNReal
open ChaosF.Proofs

/-- A thermal datum has one-particle densities at each time of the padded window. -/
theorem fbt_dens {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) : fin_Dens f t := by
  have hc : Continuous (f t) := by
    have hh := hf.smooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => (show (t, z) ∈ paddedWindow T pad ×ˢ (univ : Set Phase) from ⟨ht, mem_univ _⟩))
    exact hh
  exact ⟨hc.measurable, hf.positive t ht, (hf.probability t ht).1, (hf.probability t ht).2⟩

set_option maxHeartbeats 800000 in
/-- **F6 for thermal data**: the three claims of `MainConclusion` for a general force `K`, from the tail of the
likelihood at the level `C₀ p` (for `N ≥ N₀`), with constants independent of `f`, `N`, `K`. -/
theorem fbt_main_general (γ T pad Cd cd C₁ C₀ c₀ : ℝ) (N₀ : ℕ) (hT : 0 < T) (hpad : 0 < pad)
    (hCd : 0 < Cd) (hcd : 0 < cd) (hC₁ : 0 < C₁) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad Cd cd f →
      ∀ N : ℕ, 2 ≤ N → ∀ K : Pos → Pos, General.FlowKernel K → (∀ x, ‖K x‖ ≤ C₁ * (N : ℝ) ^ 2) →
      (N₀ ≤ N → productLaw f 0 N {Z : Config N | ∃ t ∈ Icc 0 T,
          C₀ * likelihoodScale N < |General.likelihood K f t Z|} ≤
          ENNReal.ofReal (C₀ * Real.exp (-c₀ * likelihoodScale N))) →
      General.MainConclusion K T C c f N := by
  obtain ⟨N₁, hN₁⟩ := fbt_poly_tail 7 (half_pos hc₀)
  obtain ⟨Nb, hNb₀, hNb₁⟩ : ∃ Nb : ℕ, N₀ ≤ Nb ∧ N₁ ≤ Nb := ⟨max N₀ N₁, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨M2, hM2⟩ : ∃ M2 : ℝ, M2 = (8 / cd ^ 2) * thc_K0 Cd cd := ⟨_, rfl⟩
  have hM20 : 0 ≤ M2 := by
    rw [hM2]
    have : 0 ≤ thc_K0 Cd cd := by unfold thc_K0; positivity
    positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = T * ((Cd + |γ|) * (C₁ + Cd)) * (2 + T * C₁) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = M * (1 + M2 + C₀) := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = M * (2 + M2) * (Nb : ℝ) ^ 7 := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  obtain ⟨CL, hCL⟩ : ∃ CL : ℝ, CL = C₀ + Kc + K₂ := ⟨_, rfl⟩
  have hCL0 : 0 ≤ CL := by rw [hCL]; linarith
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
  have hfin0 : fin_Dens f 0 := fbt_dens hf ⟨by linarith, by linarith⟩
  have hdens : ∀ t ∈ Icc (0 : ℝ) T, fin_Dens f t := fun t ht =>
    fbt_dens hf ⟨by linarith [ht.1], by linarith [ht.2]⟩
  haveI : IsProbabilityMeasure (productLaw f 0 N) := fin_prod_prob hfin0 N
  have hsqI : Integrable (fun Z : Config N => (1 + fbtS Z) ^ 2) (productLaw f 0 N) :=
    fbt_sq_speed_integrable hf hcd
  have hsq : ∫ Z, (1 + fbtS Z) ^ 2 ∂(productLaw f 0 N) ≤ (2 + 2 * M2) * (N : ℝ) ^ 2 := by
    rw [hM2]
    exact fbt_sq_speed_bound hf hN1 hcd
  have hmeasW : Measurable (fun Z : Config N => 1 + fbtS Z) := measurable_const.add (fbtS_measurable N)
  have hlik_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ Z : Config N,
      |General.likelihood K f t Z| ≤ (M * (N : ℝ) ^ 5) * (1 + fbtS Z) := by
    intro t ht Z
    rw [hM]
    exact fbt_lik_poly hf hK hT hN1 hC₁.le hKb ht Z
  -- the tail integral with a general threshold `a`, rate `l`, tail level `b`
  have hmain_tail : ∀ t ∈ Icc (0 : ℝ) T, ∀ a l b : ℝ, 0 ≤ a → 0 < l →
      (productLaw f 0 N {Z | a < |General.likelihood K f t Z|}).toReal ≤ b →
      Integrable (General.likelihood K f t) (productLaw f 0 N) ∧
        ∫ Z, General.likelihood K f t Z ∂(productLaw f 0 N) ≤
          a + (M * (N : ℝ) ^ 5) * ((l / 2) * ((2 + 2 * M2) * (N : ℝ) ^ 2) + (l⁻¹ / 2) * b) := by
    intro t ht a l b ha hl hb
    exact fbt_tail_integral (productLaw f 0 N) (General.likelihood K f t) (fun Z => 1 + fbtS Z)
      (fin_lik_meas hK hfin0 (hdens t ht) hN1) hmeasW (fun Z => by linarith [fbtS_nonneg Z]) hsqI
      (by positivity) (hlik_bd t ht) ha hsq hl hb
  have hent : ∀ t ∈ Icc (0 : ℝ) T, Integrable (General.likelihood K f t) (productLaw f 0 N) ∧
      ∫ Z, General.likelihood K f t Z ∂(productLaw f 0 N) ≤ CL * likelihoodScale N := by
    intro t ht
    by_cases hlt : N < Nb
    · -- crude bound: `∫Λ ≤ M N⁵ ((1+M₂)N² + 1/2) ≤ M (2+M₂) N⁷ ≤ K₂`
      obtain ⟨hi, hle⟩ := hmain_tail t ht 0 1 1 le_rfl one_pos
        (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one))
      refine ⟨hi, ?_⟩
      have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hNr
      have hN5 : (0 : ℝ) ≤ (N : ℝ) ^ 5 := by positivity
      have hA : (M * (N : ℝ) ^ 5) * ((1 / 2) * ((2 + 2 * M2) * (N : ℝ) ^ 2) + ((1 : ℝ)⁻¹ / 2) * 1) ≤
          M * (2 + M2) * (N : ℝ) ^ 7 := by
        have h1 : (1 / 2) * ((2 + 2 * M2) * (N : ℝ) ^ 2) + ((1 : ℝ)⁻¹ / 2) * 1 ≤ (2 + M2) * (N : ℝ) ^ 2 := by
          have e : ((1 : ℝ)⁻¹ / 2) * 1 = 1 / 2 := by norm_num
          rw [e]
          linarith [hN2]
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hM0 hN5)
        calc (M * (N : ℝ) ^ 5) * ((1 / 2) * ((2 + 2 * M2) * (N : ℝ) ^ 2) + ((1 : ℝ)⁻¹ / 2) * 1)
            ≤ (M * (N : ℝ) ^ 5) * ((2 + M2) * (N : ℝ) ^ 2) := h2
          _ = M * (2 + M2) * (N : ℝ) ^ 7 := by ring
      have hN7 : (N : ℝ) ^ 7 ≤ (Nb : ℝ) ^ 7 := pow_le_pow_left₀ hNpos.le (by exact_mod_cast hlt.le) 7
      have hB : M * (2 + M2) * (N : ℝ) ^ 7 ≤ K₂ := by
        rw [hK₂]
        exact mul_le_mul_of_nonneg_left hN7 (by positivity)
      have hK2p : K₂ ≤ CL := by rw [hCL]; linarith [hKc0, hC₀]
      have hfin : (0 : ℝ) + (M * (N : ℝ) ^ 5) * ((1 / 2) * ((2 + 2 * M2) * (N : ℝ) ^ 2) + ((1 : ℝ)⁻¹ / 2) * 1)
          ≤ CL * likelihoodScale N := by
        have h := mul_le_mul_of_nonneg_left hp1 hCL0
        linarith [hA, hB, hK2p, h]
      linarith [hle, hfin]
    · -- tail bound at level `C₀ p`, rate `l = exp(-(c₀/2) p)`
      push_neg at hlt
      have hNN₀ : N₀ ≤ N := hNb₀.trans hlt
      have hNN₁ : N₁ ≤ N := hNb₁.trans hlt
      have hset : {Z : Config N | C₀ * likelihoodScale N < |General.likelihood K f t Z|} ⊆
          {Z : Config N | ∃ s ∈ Icc 0 T, C₀ * likelihoodScale N < |General.likelihood K f s Z|} :=
        fun Z hZ => ⟨t, ht, hZ⟩
      have hprob := (measure_mono hset).trans (htail hNN₀)
      have hb := ENNReal.toReal_le_of_le_ofReal (by positivity) hprob
      obtain ⟨hi, hle⟩ := hmain_tail t ht (C₀ * likelihoodScale N) (Real.exp (-(c₀ / 2) * likelihoodScale N))
        (C₀ * Real.exp (-c₀ * likelihoodScale N)) (by positivity) (Real.exp_pos _) hb
      refine ⟨hi, ?_⟩
      have hE1 := hN₁ N hNN₁
      have hsqE : Real.exp (-c₀ * likelihoodScale N) =
          Real.exp (-(c₀ / 2) * likelihoodScale N) * Real.exp (-(c₀ / 2) * likelihoodScale N) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hEpos : 0 < Real.exp (-(c₀ / 2) * likelihoodScale N) := Real.exp_pos _
      have hid : (Real.exp (-(c₀ / 2) * likelihoodScale N) / 2) * ((2 + 2 * M2) * (N : ℝ) ^ 2) +
          ((Real.exp (-(c₀ / 2) * likelihoodScale N))⁻¹ / 2) * (C₀ * Real.exp (-c₀ * likelihoodScale N)) =
          Real.exp (-(c₀ / 2) * likelihoodScale N) * ((1 + M2) * (N : ℝ) ^ 2 + C₀ / 2) := by
        rw [hsqE]
        field_simp
      rw [hid] at hle
      set E := Real.exp (-(c₀ / 2) * likelihoodScale N) with hEdef
      have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hNr
      have ha1 : (1 + M2) * (N : ℝ) ^ 2 + C₀ / 2 ≤ (1 + M2 + C₀) * (N : ℝ) ^ 2 := by
        linarith [mul_nonneg hC₀.le (sub_nonneg.2 hN2)]
      have hpos : 0 ≤ M * (N : ℝ) ^ 5 * E := by positivity
      have hb1 : M * (N : ℝ) ^ 5 * (E * ((1 + M2) * (N : ℝ) ^ 2 + C₀ / 2)) ≤
          M * (N : ℝ) ^ 5 * E * ((1 + M2 + C₀) * (N : ℝ) ^ 2) := by
        have := mul_le_mul_of_nonneg_left ha1 hpos
        linarith [this]
      have hb2 : M * (N : ℝ) ^ 5 * E * ((1 + M2 + C₀) * (N : ℝ) ^ 2) =
          (M * (1 + M2 + C₀)) * ((N : ℝ) ^ 7 * E) := by ring
      have hb3 : (M * (1 + M2 + C₀)) * ((N : ℝ) ^ 7 * E) ≤ M * (1 + M2 + C₀) := by
        have hM' : 0 ≤ M * (1 + M2 + C₀) := by positivity
        have := mul_le_mul_of_nonneg_left hE1 hM'
        linarith
      have hKc' : M * (N : ℝ) ^ 5 * (E * ((1 + M2) * (N : ℝ) ^ 2 + C₀ / 2)) ≤ Kc := by
        rw [hKc]
        linarith [hb1, hb2, hb3]
      have hfinal : C₀ * likelihoodScale N + Kc ≤ CL * likelihoodScale N := by
        have h1 := mul_le_mul_of_nonneg_left hp1 hKc0
        have h2 := mul_nonneg hK₂0 hp0
        have e : (C₀ + Kc + K₂) * likelihoodScale N = C₀ * likelihoodScale N + Kc * likelihoodScale N +
            K₂ * likelihoodScale N := by ring
        rw [hCL, e]
        linarith
      linarith [hle, hKc', hfinal]
  have hclause3 : ∀ t ∈ Icc (0 : ℝ) T, klDiv (General.particleLaw (N := N) K f t) (productLaw f t N) ≤
      ENNReal.ofReal (Cc * likelihoodScale N) := by
    intro t ht
    obtain ⟨hi, hle⟩ := hent t ht
    rw [fin_kl hK hfin0 (hdens t ht) hN1 hi]
    exact ENNReal.ofReal_le_ofReal (hle.trans (mul_le_mul_of_nonneg_right hCcCL hp0))
  have hclause2 : productLaw f 0 N {Z : Config N | ∃ t ∈ Icc 0 T,
      Cc * likelihoodScale N < |General.likelihood K f t Z|} ≤
      ENNReal.ofReal (Cc * Real.exp (-c₀ * likelihoodScale N)) := by
    by_cases hlt : N < Nb
    · have hE : Real.exp (c₀ * likelihoodScale N) ≤ Cc :=
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hpPb hlt.le) hc₀.le)).trans hCcE
      have h1 : 1 ≤ Cc * Real.exp (-c₀ * likelihoodScale N) := by
        rw [show -c₀ * likelihoodScale N = -(c₀ * likelihoodScale N) by ring, Real.exp_neg,
          ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
        linarith
      exact prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1)
    · push_neg at hlt
      have hNN₀ : N₀ ≤ N := hNb₀.trans hlt
      have hsub : {Z : Config N | ∃ t ∈ Icc 0 T, Cc * likelihoodScale N < |General.likelihood K f t Z|} ⊆
          {Z : Config N | ∃ t ∈ Icc 0 T, C₀ * likelihoodScale N < |General.likelihood K f t Z|} :=
        fun Z ⟨t, ht, h⟩ => ⟨t, ht, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hCcC0 hp0) h⟩
      exact (measure_mono hsub).trans ((htail hNN₀).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCcC0 (Real.exp_pos _).le)))
  have hclause4 : ∀ (m : ℕ) (hm₁ : 1 ≤ m) (hm : m ≤ N), ∀ t ∈ Icc (0 : ℝ) T,
      tvDist (marginal (General.particleLaw (N := N) K f t) m hm) (productLaw f t m) / 2 ≤
        Cc * Real.sqrt ((m : ℝ) * likelihoodScale N / N) := by
    intro m hm₁ hm t ht
    obtain ⟨hi, hle⟩ := hent t ht
    have hB : 0 ≤ CL * likelihoodScale N := mul_nonneg hCL0 hp0
    have htv := fin_marg hK hfin0 (hdens t ht) hN1 hi hB hle m hm₁ hm
    refine htv.trans ?_
    have e : (m : ℝ) * (CL * likelihoodScale N) / N = CL * ((m : ℝ) * likelihoodScale N / N) := by ring
    rw [e, Real.sqrt_mul hCL0]
    have hX : 0 ≤ Real.sqrt ((m : ℝ) * likelihoodScale N / N) := Real.sqrt_nonneg _
    have hh : Real.sqrt 2 * Real.sqrt CL ≤ Cc := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      calc Real.sqrt (2 * CL) ≤ Real.sqrt (Cc ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [mul_nonneg (le_trans zero_le_two hCc2) (sub_nonneg.2 hCc2)])
        _ = Cc := Real.sqrt_sq (by linarith)
    calc Real.sqrt 2 * (Real.sqrt CL * Real.sqrt ((m : ℝ) * likelihoodScale N / N))
        = (Real.sqrt 2 * Real.sqrt CL) * Real.sqrt ((m : ℝ) * likelihoodScale N / N) := by ring
      _ ≤ Cc * Real.sqrt ((m : ℝ) * likelihoodScale N / N) := mul_le_mul_of_nonneg_right hh hX
  exact ⟨fin_density hK hfin0 hN1, hclause2, hclause3, hclause4⟩

/-- **F8 for thermal data**: the statement of `ChaosF.main_result` for `ThermalData`, from the stopped-likelihood tail
(the hypothesis `hstop`, proved by another writer as `thc_stop_removed`). -/
theorem fbt_main_result_of (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad Cd cd : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hCd : 0 < Cd) (hcd : 0 < cd)
    (hstop : ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧ ∃ N₁ : ℕ, ∀ β' : ℝ, BetaRange β' → ∀ f : ℝ → Phase → ℝ,
      ThermalData γ T pad Cd cd f → ∀ N : ℕ, N₁ ≤ N → 2 ≤ N →
        productLaw f 0 N (likelihoodBad ζ β' T C' f) ≤ ENNReal.ofReal (Real.exp (-c' * likelihoodScale N))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad Cd cd f →
      ∀ N : ℕ, 2 ≤ N → MainConclusion ζ β T C c f N := by
  obtain ⟨C₁', c', hC₁', hc', N₁, hN₁⟩ := hstop
  obtain ⟨C, c, hCpos, hcpos, hMC⟩ := fbt_main_general γ T pad Cd cd 8 (max C₁' 1) c' N₁ hT hpad hCd hcd
    (by norm_num) (lt_of_lt_of_le one_pos (le_max_right _ _)) hc'
  refine ⟨C, c, hCpos, hcpos, fun f hf N hN => ?_⟩
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hε : 0 < coreRadius β N := by
    unfold coreRadius
    exact Real.rpow_pos_of_pos (by linarith) _
  have hK := ChaosF.Proofs.sc_core_flowKernel ζ hζ hε
  have hKb : ∀ x : Pos, ‖coreForce ζ (coreRadius β N) x‖ ≤ 8 * (N : ℝ) ^ 2 :=
    fun x => fin_core_bound ζ hζ hβ hN x
  have htail : N₁ ≤ N → productLaw f 0 N {Z : Config N | ∃ t ∈ Icc 0 T,
      max C₁' 1 * likelihoodScale N < |General.likelihood (coreForce ζ (coreRadius β N)) f t Z|} ≤
      ENNReal.ofReal (max C₁' 1 * Real.exp (-c' * likelihoodScale N)) := by
    intro hNN
    have hb := hN₁ β hβ f hf N hNN hN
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

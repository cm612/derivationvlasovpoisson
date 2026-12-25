module

public import ChaosF.Section3.Proofs.LnE1b

/-! # Part F, Section 3: integrated budget bounds of `LineAction` (prefix `e_`, file LnE1c)

`e_poly`: polynomial losses are absorbed by `exp(-4L²)`; `e_tail_conv`: the tail with `ε, V ≥ N^{-m}`;
`e_D`, `e_F`: `∫𝒟 ≤ 4V(budgetD + e₄)` and `∫Σ η‖f‖ ≤ V(budgetE + e₄)`, the interval integrability of the integrands being
hypotheses. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse Real MeasureTheory Set Filter Topology

variable {N : ℕ}

lemma e_poly (K : ℕ) {C : ℝ} (hC : 0 < C) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    C * (N : ℝ) ^ K * Real.exp (-50 * logScale N ^ 2) ≤ Real.exp (-4 * logScale N ^ 2) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (Real.exp (max (max (K : ℝ) (Real.log C)) 1))
  refine ⟨N₀, fun N hN hN2 => ?_⟩
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hexpN : Real.exp (max (max (K : ℝ) (Real.log C)) 1) ≤ N := le_trans hN₀ (by exact_mod_cast hN)
  have hML : max (max (K : ℝ) (Real.log C)) 1 ≤ Real.log N := (Real.le_log_iff_exp_le hNpos).2 hexpN
  have hLN : Real.log N ≤ logScale N := by
    have hlogdef : logScale N = Real.log (2 * (N : ℝ)) := rfl
    rw [hlogdef]
    exact Real.log_le_log hNpos (by linarith)
  have hM1 : (1 : ℝ) ≤ logScale N := by
    have := le_max_right (max (K : ℝ) (Real.log C)) 1
    linarith [le_max_right (max (K : ℝ) (Real.log C)) 1, hML, hLN]
  have hMK : (K : ℝ) ≤ logScale N := by
    linarith [le_max_left (K : ℝ) (Real.log C), le_max_left (max (K : ℝ) (Real.log C)) 1]
  have hMC : Real.log C ≤ logScale N := by
    linarith [le_max_right (K : ℝ) (Real.log C), le_max_left (max (K : ℝ) (Real.log C)) 1]
  have hCL : C ≤ Real.exp (logScale N) := (Real.log_le_iff_le_exp hC).1 hMC
  have hlogdef : logScale N = Real.log (2 * (N : ℝ)) := rfl
  have hNe : (N : ℝ) ≤ Real.exp (logScale N) := by
    rw [hlogdef, Real.exp_log (by positivity)]
    linarith
  have hNK : (N : ℝ) ^ K ≤ Real.exp (K * logScale N) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hNpos.le hNe K
  set L := logScale N with hL
  have hE0 : 0 ≤ Real.exp (-50 * L ^ 2) := (Real.exp_pos _).le
  calc C * (N : ℝ) ^ K * Real.exp (-50 * L ^ 2)
      ≤ Real.exp L * Real.exp (K * L) * Real.exp (-50 * L ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hE0
        exact mul_le_mul hCL hNK (by positivity) (Real.exp_pos _).le
    _ = Real.exp (L + K * L + -50 * L ^ 2) := by
        rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (-4 * L ^ 2) := by
        apply Real.exp_le_exp.2
        nlinarith [mul_le_mul_of_nonneg_right hMK (by linarith : (0 : ℝ) ≤ L)]

lemma e_tail_conv {ε V : ℝ} (m : ℕ) (hε : 0 < ε) (hV : 0 < V) (hεm : (N : ℝ) ^ (-(m : ℝ)) ≤ ε)
    (hVm : (N : ℝ) ^ (-(m : ℝ)) ≤ V) (hN : 1 ≤ (N : ℝ)) (E : ℝ) (hE : 0 ≤ E)
    (hcol : 24 * (N : ℝ) ^ (2 + 3 * m) * E ≤ Real.exp (-4 * logScale N ^ 2)) :
    32 * (N : ℝ) ^ 2 * (charge N / ε ^ 2) * E * 3 ≤ 4 * V * Real.exp (-4 * logScale N ^ 2) := by
  have hN0 : (0 : ℝ) < N := by linarith
  set P := (N : ℝ) ^ m with hP
  have hPpos : 0 < P := by positivity
  have hrp : (N : ℝ) ^ (-(m : ℝ)) = P⁻¹ := by
    rw [Real.rpow_neg hN0.le, Real.rpow_natCast]
  rw [hrp] at hεm hVm
  have hch0 : 0 ≤ charge N := by unfold RepulsiveChaos.charge; positivity
  have hch : charge N ≤ 1 := by
    unfold RepulsiveChaos.charge
    exact inv_le_one_of_one_le₀ hN
  have h1 : 1 ≤ ε * P := by
    have := mul_le_mul_of_nonneg_right hεm hPpos.le
    rwa [inv_mul_cancel₀ hPpos.ne'] at this
  have hchε : charge N / ε ^ 2 ≤ P ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul h1 h1 zero_le_one (by linarith)]
  have hcol' : 24 * (N : ℝ) ^ 2 * P ^ 3 * E ≤ Real.exp (-4 * logScale N ^ 2) := by
    have : (N : ℝ) ^ (2 + 3 * m) = (N : ℝ) ^ 2 * P ^ 3 := by rw [hP]; ring
    rw [this] at hcol
    linarith [hcol]
  have hNE : 0 ≤ (N : ℝ) ^ 2 * E := mul_nonneg (by positivity) hE
  have hstep1 : 32 * (N : ℝ) ^ 2 * (charge N / ε ^ 2) * E * 3 ≤ 96 * (N : ℝ) ^ 2 * P ^ 2 * E := by
    have := mul_le_mul_of_nonneg_left hchε hNE
    nlinarith [this]
  have hstep2 : 96 * (N : ℝ) ^ 2 * P ^ 2 * E ≤ 4 * P⁻¹ * Real.exp (-4 * logScale N ^ 2) := by
    have heq : 4 * P⁻¹ * (24 * (N : ℝ) ^ 2 * P ^ 3 * E) = 96 * (N : ℝ) ^ 2 * P ^ 2 * E := by
      field_simp
      ring
    have := mul_le_mul_of_nonneg_left hcol' (by positivity : (0 : ℝ) ≤ 4 * P⁻¹)
    linarith [this, heq]
  have hstep3 : 4 * P⁻¹ * Real.exp (-4 * logScale N ^ 2) ≤ 4 * V * Real.exp (-4 * logScale N ^ 2) := by
    have := (Real.exp_pos (-4 * logScale N ^ 2)).le
    nlinarith [mul_le_mul_of_nonneg_right hVm this]
  linarith

lemma e_D {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε H V a : ℝ} (hε : 0 < ε) (hH : 0 < H) (hV : 0 < V)
    (c : Phase) (A : Finset (Fin N)) {t₁ t₂ : ℝ} (hab : t₁ ≤ t₂) (hlen : t₂ - t₁ ≤ 3) (γ : ℝ → Config N)
    (hI1 : IntervalIntegrable (fun t => ∑ i ∈ A, ∑ j ∈ A.erase i,
      (min (relSize H (γ t i) (γ t j)) V / V) * (la_chi (1 / 2) H V a c t (γ t i) + la_chi (1 / 2) H V a c t (γ t j))
        * pairF ζ ε (γ t) i j) volume t₁ t₂)
    (hI2 : IntervalIntegrable (fun t => ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧
      (i ∈ near A H a t (bigRadius N V) c (γ t) ∨ j ∈ near A H a t (bigRadius N V) c (γ t))),
        pairF ζ ε (γ t) i j * min (relSize H (γ t i) (γ t j)) V / V ^ 2) volume t₁ t₂)
    (htail : 32 * (N : ℝ) ^ 2 * (charge N / ε ^ 2) * Real.exp (-50 * logScale N ^ 2) * 3
      ≤ 4 * V * Real.exp (-4 * logScale N ^ 2)) :
    ∫ t in t₁..t₂, (∑ i ∈ A, ∑ j ∈ A.erase i,
      (min (relSize H (γ t i) (γ t j)) V / V) * (la_chi (1 / 2) H V a c t (γ t i) + la_chi (1 / 2) H V a c t (γ t j))
        * pairF ζ ε (γ t) i j)
      ≤ 4 * V * (budgetD ζ ε A H a V c γ t₁ t₂ + Real.exp (-4 * logScale N ^ 2)) := by
  have hc : 0 ≤ charge N := by unfold RepulsiveChaos.charge; positivity
  have hcoef : 0 ≤ 32 * (N : ℝ) ^ 2 * (charge N / ε ^ 2) * Real.exp (-50 * logScale N ^ 2) :=
    mul_nonneg (mul_nonneg (by positivity) (div_nonneg hc (sq_nonneg ε))) (Real.exp_pos _).le
  have hint : IntervalIntegrable (fun _ : ℝ => 32 * (N : ℝ) ^ 2 * (charge N / ε ^ 2)
      * Real.exp (-50 * logScale N ^ 2)) volume t₁ t₂ := intervalIntegrable_const
  calc ∫ t in t₁..t₂, (∑ i ∈ A, ∑ j ∈ A.erase i,
      (min (relSize H (γ t i) (γ t j)) V / V) * (la_chi (1 / 2) H V a c t (γ t i) + la_chi (1 / 2) H V a c t (γ t j))
        * pairF ζ ε (γ t) i j)
      ≤ ∫ t in t₁..t₂, (4 * V * (∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧
          (i ∈ near A H a t (bigRadius N V) c (γ t) ∨ j ∈ near A H a t (bigRadius N V) c (γ t))),
            pairF ζ ε (γ t) i j * min (relSize H (γ t i) (γ t j)) V / V ^ 2)
          + 32 * (N : ℝ) ^ 2 * (charge N / ε ^ 2) * Real.exp (-50 * logScale N ^ 2)) :=
        intervalIntegral.integral_mono_on hab hI1 ((hI2.const_mul _).add hint)
          (fun t _ => e_Dpt hζ hε hH hV c A t γ)
    _ = 4 * V * (∫ t in t₁..t₂, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧
          (i ∈ near A H a t (bigRadius N V) c (γ t) ∨ j ∈ near A H a t (bigRadius N V) c (γ t))),
            pairF ζ ε (γ t) i j * min (relSize H (γ t i) (γ t j)) V / V ^ 2)
          + (t₂ - t₁) * (32 * (N : ℝ) ^ 2 * (charge N / ε ^ 2) * Real.exp (-50 * logScale N ^ 2)) := by
        rw [intervalIntegral.integral_add (hI2.const_mul _) hint, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ 4 * V * (budgetD ζ ε A H a V c γ t₁ t₂ + Real.exp (-4 * logScale N ^ 2)) := by
        unfold budgetD
        have h3 : (t₂ - t₁) * (32 * (N : ℝ) ^ 2 * (charge N / ε ^ 2) * Real.exp (-50 * logScale N ^ 2))
            ≤ 4 * V * Real.exp (-4 * logScale N ^ 2) := by
          nlinarith [mul_le_mul_of_nonneg_right hlen hcoef]
        nlinarith [h3]

lemma e_F {H V a : ℝ} (hV : 0 < V) (c : Phase) (A : Finset (Fin N)) {t₁ t₂ : ℝ} (hab : t₁ ≤ t₂)
    (γ : ℝ → Config N) (f : ℝ → Fin N → Pos) (M : ℝ)
    (hL : IntervalIntegrable (fun t => ∑ i ∈ A, la_chi (1 / 2) H V a c t (γ t i) * ‖f t i‖) volume t₁ t₂)
    (hE : IntervalIntegrable (fun t => ∑ i ∈ near A H a t (bigRadius N V) c (γ t), ‖f t i‖ / V) volume t₁ t₂)
    (hS : IntervalIntegrable (fun t => ∑ i ∈ A, ‖f t i‖) volume t₁ t₂)
    (hM : ∫ t in t₁..t₂, ∑ i ∈ A, ‖f t i‖ ≤ M)
    (htail : Real.exp (-50 * logScale N ^ 2) * M ≤ V * Real.exp (-4 * logScale N ^ 2)) :
    ∫ t in t₁..t₂, ∑ i ∈ A, la_chi (1 / 2) H V a c t (γ t i) * ‖f t i‖
      ≤ V * (budgetE A H a V c γ f t₁ t₂ + Real.exp (-4 * logScale N ^ 2)) := by
  have he0 : 0 ≤ Real.exp (-50 * logScale N ^ 2) := (Real.exp_pos _).le
  calc ∫ t in t₁..t₂, ∑ i ∈ A, la_chi (1 / 2) H V a c t (γ t i) * ‖f t i‖
      ≤ ∫ t in t₁..t₂, (V * (∑ i ∈ near A H a t (bigRadius N V) c (γ t), ‖f t i‖ / V)
          + Real.exp (-50 * logScale N ^ 2) * ∑ i ∈ A, ‖f t i‖) :=
        intervalIntegral.integral_mono_on hab hL ((hE.const_mul V).add (hS.const_mul _))
          (fun t _ => e_Fpt hV c A t γ f)
    _ = V * (∫ t in t₁..t₂, ∑ i ∈ near A H a t (bigRadius N V) c (γ t), ‖f t i‖ / V)
          + Real.exp (-50 * logScale N ^ 2) * ∫ t in t₁..t₂, ∑ i ∈ A, ‖f t i‖ := by
        rw [intervalIntegral.integral_add (hE.const_mul V) (hS.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ V * (budgetE A H a V c γ f t₁ t₂ + Real.exp (-4 * logScale N ^ 2)) := by
        unfold budgetE
        have h1 := mul_le_mul_of_nonneg_left hM he0
        nlinarith [h1, htail]

end ChaosF.Proofs

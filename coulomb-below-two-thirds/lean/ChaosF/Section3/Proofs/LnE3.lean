module

public import ChaosF.Section3.Proofs.LnE3a

/-! # Part F, Section 3: the time integral of the line action (prefix `e3_`, file LnE3)

`e3_decay`, `e3_tail_const`: the numerical constants of the bound; `la_line_total` (steps i6, i7 of the plan):
the pointwise bound `e3_point` is integrated over `[t₁,t₂]`, with the budgets `D`, `E` and the tails. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse Real MeasureTheory Set Filter Topology

variable {N : ℕ}

theorem e3_decay {ν : ℝ} (hν : 0 < ν) (j : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → K * logScale N ^ j * (N : ℝ) ^ (-ν) ≤ 1 / 4 := by
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ν / (2 * ((j : ℝ) + 1)) := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = K * (2 : ℝ) ^ (ν / 2) / δ ^ j := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδne : δ ≠ 0 := hδ.ne'
  have hC : 0 ≤ C := by rw [hCdef]; positivity
  have hδj : δ * (j : ℝ) ≤ ν / 2 := by
    rw [hδdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine ⟨⌈(4 * C + 1) ^ (2 / ν)⌉₊, fun N hN hN2 => ?_⟩
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hy0 : 0 < (N : ℝ) ^ (ν / 2) := Real.rpow_pos_of_pos hNpos _
  have hyne : (N : ℝ) ^ (ν / 2) ≠ 0 := hy0.ne'
  have hyge : 4 * C + 1 ≤ (N : ℝ) ^ (ν / 2) := by
    have h1 : (4 * C + 1) ^ (2 / ν) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1 (by positivity : (0 : ℝ) ≤ ν / 2)
    rw [← Real.rpow_mul (by linarith)] at h2
    have e : 2 / ν * (ν / 2) = 1 := by field_simp
    rw [e, Real.rpow_one] at h2
    exact h2
  have hL0 : 0 ≤ logScale N := by linarith [e3_one_le_L hN2]
  have hlogle : logScale N ≤ (2 * (N : ℝ)) ^ δ / δ := Real.log_le_rpow_div (by positivity) hδ
  have hpow1 : logScale N ^ j ≤ ((2 * (N : ℝ)) ^ δ / δ) ^ j := pow_le_pow_left₀ hL0 hlogle j
  have hstep : (2 * (N : ℝ)) ^ (δ * (j : ℝ)) ≤ (2 * (N : ℝ)) ^ (ν / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hδj
  have e2 : (2 * (N : ℝ)) ^ (ν / 2) = (2 : ℝ) ^ (ν / 2) * (N : ℝ) ^ (ν / 2) :=
    Real.mul_rpow (by norm_num) hNpos.le
  have e3 : ((2 * (N : ℝ)) ^ δ / δ) ^ j = (2 * (N : ℝ)) ^ (δ * (j : ℝ)) / δ ^ j := by
    rw [div_pow, ← Real.rpow_natCast ((2 * (N : ℝ)) ^ δ) j, ← Real.rpow_mul (by positivity)]
  have hpow2 : ((2 * (N : ℝ)) ^ δ / δ) ^ j ≤ (2 : ℝ) ^ (ν / 2) * (N : ℝ) ^ (ν / 2) / δ ^ j := by
    rw [e3, ← e2]
    exact div_le_div_of_nonneg_right hstep (by positivity)
  have hNν : (N : ℝ) ^ (-ν) = ((N : ℝ) ^ (ν / 2))⁻¹ * ((N : ℝ) ^ (ν / 2))⁻¹ := by
    rw [← mul_inv, ← Real.rpow_add hNpos, ← Real.rpow_neg hNpos.le]
    congr 1
    ring
  have hkey : K * ((2 : ℝ) ^ (ν / 2) * (N : ℝ) ^ (ν / 2) / δ ^ j)
      * (((N : ℝ) ^ (ν / 2))⁻¹ * ((N : ℝ) ^ (ν / 2))⁻¹) = C * ((N : ℝ) ^ (ν / 2))⁻¹ := by
    rw [hCdef]
    field_simp
  have hfin : C * ((N : ℝ) ^ (ν / 2))⁻¹ ≤ 1 / 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hy0]
    linarith
  calc K * logScale N ^ j * (N : ℝ) ^ (-ν)
      ≤ K * (((2 * (N : ℝ)) ^ δ / δ) ^ j) * (N : ℝ) ^ (-ν) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 hK) (Real.rpow_nonneg hNpos.le _)
    _ ≤ K * ((2 : ℝ) ^ (ν / 2) * (N : ℝ) ^ (ν / 2) / δ ^ j) * (N : ℝ) ^ (-ν) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 hK) (Real.rpow_nonneg hNpos.le _)
    _ = K * ((2 : ℝ) ^ (ν / 2) * (N : ℝ) ^ (ν / 2) / δ ^ j)
          * (((N : ℝ) ^ (ν / 2))⁻¹ * ((N : ℝ) ^ (ν / 2))⁻¹) := by rw [hNν]
    _ = C * ((N : ℝ) ^ (ν / 2))⁻¹ := hkey
    _ ≤ 1 / 4 := hfin

theorem e3_tail_const {ε V : ℝ} {m : ℕ} (hN2 : 2 ≤ N) (hε0 : 0 < ε) (hV0 : 0 < V)
    (hε : (N : ℝ) ^ (-(m : ℝ)) ≤ ε) (hV : (N : ℝ) ^ (-(m : ℝ)) ≤ V)
    (hpoly : 16 * 10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2 * (N : ℝ) ^ (5 + 7 * m) * Real.exp (-50 * logScale N ^ 2)
      ≤ Real.exp (-4 * logScale N ^ 2)) :
    10 ^ 9 * ((2 * m + 2) * logScale N) ^ 2 * (charge N / ε) / V ^ 2 * (N : ℝ)
        * ((N : ℝ) ^ 2 * (Real.exp (-50 * logScale N ^ 2) * (4 * ((N : ℝ) ^ (m : ℝ)) ^ 2 / ε)))
      ≤ V * Real.exp (-4 * logScale N ^ 2) := by
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hL := e3_one_le_L hN2
  have hLpos : 0 ≤ logScale N := by linarith
  have hεr : (N : ℝ) ^ (-(m : ℝ)) = ((N : ℝ) ^ m)⁻¹ := by
    rw [Real.rpow_neg hNpos.le, Real.rpow_natCast]
  have hMP : (N : ℝ) ^ (m : ℝ) = (N : ℝ) ^ m := Real.rpow_natCast _ _
  rw [hεr] at hε hV
  rw [hMP]
  have hP1 : 1 ≤ (N : ℝ) ^ m := one_le_pow₀ (by linarith)
  have hP0 : 0 < (N : ℝ) ^ m := by linarith
  have hu : 1 / ε ≤ (N : ℝ) ^ m := by
    rw [div_le_iff₀ hε0]
    have := mul_le_mul_of_nonneg_left hε hP0.le
    rw [mul_inv_cancel₀ hP0.ne'] at this
    linarith
  have hw : 1 / V ≤ (N : ℝ) ^ m := by
    rw [div_le_iff₀ hV0]
    have := mul_le_mul_of_nonneg_left hV hP0.le
    rw [mul_inv_cancel₀ hP0.ne'] at this
    linarith
  have hVP : 1 ≤ V * (N : ℝ) ^ m := by
    have := mul_le_mul_of_nonneg_left hV hP0.le
    rw [mul_inv_cancel₀ hP0.ne'] at this
    linarith [mul_comm ((N : ℝ) ^ m) V]
  have hq1 : charge N ≤ 1 := by
    unfold RepulsiveChaos.charge
    exact inv_le_one_of_one_le₀ (by linarith)
  have hq0 : 0 ≤ charge N := by unfold RepulsiveChaos.charge; positivity
  have hL2 : logScale N ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by
    have h1 : logScale N ≤ 2 * N - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : logScale N ≤ 2 * (N : ℝ) := by linarith
    calc logScale N ^ 2 ≤ (2 * (N : ℝ)) ^ 2 := pow_le_pow_left₀ hLpos h2 2
      _ = 4 * (N : ℝ) ^ 2 := by ring
  have he0 : 0 ≤ Real.exp (-50 * logScale N ^ 2) := (Real.exp_pos _).le
  have hE : 10 ^ 9 * ((2 * (m : ℝ) + 2) * logScale N) ^ 2 * (charge N / ε) / V ^ 2 * (N : ℝ)
        * ((N : ℝ) ^ 2 * (Real.exp (-50 * logScale N ^ 2) * (4 * ((N : ℝ) ^ m) ^ 2 / ε)))
      = 4 * (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2) * logScale N ^ 2 * charge N * (1 / ε) ^ 2 * (1 / V) ^ 2
          * (N : ℝ) ^ 3 * Real.exp (-50 * logScale N ^ 2) * ((N : ℝ) ^ m) ^ 2 := by
    ring
  rw [hE]
  have hu2 : (1 / ε) ^ 2 ≤ ((N : ℝ) ^ m) ^ 2 := pow_le_pow_left₀ (by positivity) hu 2
  have hw2 : (1 / V) ^ 2 ≤ ((N : ℝ) ^ m) ^ 2 := pow_le_pow_left₀ (by positivity) hw 2
  have hC0 : (0 : ℝ) ≤ 4 * (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2) := by positivity
  have s1 : 4 * (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2) * logScale N ^ 2
      ≤ 4 * (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2) * (4 * (N : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left hL2 hC0
  have s2 : 4 * (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2) * logScale N ^ 2 * charge N
      ≤ 4 * (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2) * (4 * (N : ℝ) ^ 2) * 1 :=
    mul_le_mul s1 hq1 hq0 (by positivity)
  have s3 : 4 * (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2) * logScale N ^ 2 * charge N * (1 / ε) ^ 2
      ≤ 4 * (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2) * (4 * (N : ℝ) ^ 2) * 1 * ((N : ℝ) ^ m) ^ 2 :=
    mul_le_mul s2 hu2 (by positivity) (by positivity)
  have s4 : 4 * (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2) * logScale N ^ 2 * charge N * (1 / ε) ^ 2 * (1 / V) ^ 2
      ≤ 4 * (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2) * (4 * (N : ℝ) ^ 2) * 1 * ((N : ℝ) ^ m) ^ 2
        * ((N : ℝ) ^ m) ^ 2 :=
    mul_le_mul s3 hw2 (by positivity) (by positivity)
  have s5 : 4 * (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2) * logScale N ^ 2 * charge N * (1 / ε) ^ 2 * (1 / V) ^ 2
      * (N : ℝ) ^ 3 ≤ 4 * (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2) * (4 * (N : ℝ) ^ 2) * 1 * ((N : ℝ) ^ m) ^ 2
        * ((N : ℝ) ^ m) ^ 2 * (N : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right s4 (by positivity)
  have s6 : 4 * (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2) * logScale N ^ 2 * charge N * (1 / ε) ^ 2 * (1 / V) ^ 2
      * (N : ℝ) ^ 3 * Real.exp (-50 * logScale N ^ 2) ≤ 4 * (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2) * (4 * (N : ℝ) ^ 2) * 1 * ((N : ℝ) ^ m) ^ 2
        * ((N : ℝ) ^ m) ^ 2 * (N : ℝ) ^ 3 * Real.exp (-50 * logScale N ^ 2) :=
    mul_le_mul_of_nonneg_right s5 he0
  have s7 : 4 * (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2) * logScale N ^ 2 * charge N * (1 / ε) ^ 2 * (1 / V) ^ 2
      * (N : ℝ) ^ 3 * Real.exp (-50 * logScale N ^ 2) * ((N : ℝ) ^ m) ^ 2
      ≤ 4 * (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2) * (4 * (N : ℝ) ^ 2) * 1 * ((N : ℝ) ^ m) ^ 2
        * ((N : ℝ) ^ m) ^ 2 * (N : ℝ) ^ 3 * Real.exp (-50 * logScale N ^ 2) * ((N : ℝ) ^ m) ^ 2 :=
    mul_le_mul_of_nonneg_right s6 (by positivity)
  have hG0 : 0 ≤ 4 * (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2) * (4 * (N : ℝ) ^ 2) * 1 * ((N : ℝ) ^ m) ^ 2
        * ((N : ℝ) ^ m) ^ 2 * (N : ℝ) ^ 3 * Real.exp (-50 * logScale N ^ 2) * ((N : ℝ) ^ m) ^ 2 := by
    positivity
  have hG : 4 * (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2) * (4 * (N : ℝ) ^ 2) * 1 * ((N : ℝ) ^ m) ^ 2
        * ((N : ℝ) ^ m) ^ 2 * (N : ℝ) ^ 3 * Real.exp (-50 * logScale N ^ 2) * ((N : ℝ) ^ m) ^ 2
      ≤ V * Real.exp (-4 * logScale N ^ 2) := by
    have h1 := le_mul_of_one_le_right hG0 hVP
    have h2 : 4 * (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2) * (4 * (N : ℝ) ^ 2) * 1 * ((N : ℝ) ^ m) ^ 2
        * ((N : ℝ) ^ m) ^ 2 * (N : ℝ) ^ 3 * Real.exp (-50 * logScale N ^ 2) * ((N : ℝ) ^ m) ^ 2
        * (V * (N : ℝ) ^ m)
        = V * (16 * 10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2 * (N : ℝ) ^ (5 + 7 * m) * Real.exp (-50 * logScale N ^ 2)) := by
      ring
    rw [h2] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left hpoly hV0.le)
  exact le_trans s7 hG

theorem la_line_total {ζ : ℝ → ℝ} {ν C₀ : ℝ} (hζ : Cutoff ζ) (hν : 0 < ν) (hC₀ : 0 < C₀) (m : ℕ) :
    LineTotal ζ ν C₀ m := by
  obtain ⟨Ns, hNs_⟩ := e_setup_tail m
  obtain ⟨Nm, hNm_⟩ := e_m1 hζ m
  obtain ⟨Nd, hNd_⟩ := e3_decay hν (m + 2) (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2 * C₀) (by positivity)
  obtain ⟨Np, hNp_⟩ := e_poly (5 + 7 * m) (C := 16 * 10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2) (by positivity)
  refine ⟨6000000 * (2 * (m : ℝ) + 2), by positivity, 1, max (max Ns Nm) (max Nd Np), ?_⟩
  intro N hN hN2 ε H V a t₁ t₂ n hbd hH1 ha ht12 ht23 hn A γ f hsys hγ hM c hcard
  have hNa : Ns ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb : Nm ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNc : Nd ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNe : Np ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hbd' : ∀ x ∈ ({ε, H, V} : Set ℝ), (N : ℝ) ^ (-(m : ℝ)) ≤ x ∧ x ≤ (N : ℝ) ^ (m : ℝ) :=
    fun x hx => hbd x (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
  have hε1 : (N : ℝ) ^ (-(m : ℝ)) ≤ ε := (hbd ε (by simp)).1
  have hV1 : (N : ℝ) ^ (-(m : ℝ)) ≤ V := (hbd V (by simp)).1
  have hpos : ∀ x ∈ ({ε, H, V, n} : Set ℝ), 0 < x := fun x hx =>
    lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) (hbd x hx).1
  have hε0 : 0 < ε := hpos ε (by simp)
  have hH0 : 0 < H := hpos H (by simp)
  have hV0 : 0 < V := hpos V (by simp)
  have hn0 : 0 < n := hpos n (by simp)
  have hlen : t₂ - t₁ ≤ 3 := by linarith
  have hab : t₁ ≤ t₂ := ht12.le
  have hL0 : 0 ≤ logScale N := by linarith [e3_one_le_L hN2]
  have hΛ1 : 1 ≤ (2 * (m : ℝ) + 2) * logScale N := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [e3_one_le_L hN2]
  have hq0 : 0 ≤ charge N := by unfold RepulsiveChaos.charge; positivity
  obtain ⟨hA1, hA2, -⟩ := hNs_ N hNa hN2 ε V hε1 hV1
  have hMn : (N : ℝ) ^ (m : ℝ) = (N : ℝ) ^ m := Real.rpow_natCast _ _
  have hM' : ∫ t in t₁..t₂, ∑ i ∈ A, ‖f t i‖ ≤ (N : ℝ) ^ m := by rw [← hMn]; exact hM
  have hm1all := hNm_ N hNb hN2 ε H V a t₁ t₂ hbd' hH1 ha ht12 ht23 A γ f hsys hγ hM
  have hm1 : ∀ t ∈ Icc t₁ t₂, ∑ i ∈ A, la_chi (1 / 2) H V a c t (γ t i)
      ≤ 400 * budget 1 ζ ε A H a V c γ f t₁ t₂ := fun t ht => hm1all c t ht
  have hDint : IntervalIntegrable (e_Dsum ζ ε H V a c A γ) volume t₁ t₂ :=
    (e_Dsum_contOn hζ hε0 hH0 hV0 c A hsys).intervalIntegrable_of_Icc hab
  have hDint2 : IntervalIntegrable (fun t => ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧
      (i ∈ near A H a t (bigRadius N V) c (γ t) ∨ j ∈ near A H a t (bigRadius N V) c (γ t))),
        pairF ζ ε (γ t) i j * min (relSize H (γ t i) (γ t j)) V / V ^ 2) volume t₁ t₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      (sci_D_int hζ.smooth.continuousOn hε0 hsys H a V (bigRadius N V) c)
  have hEint : IntervalIntegrable (e_Esum H V a c A γ f) volume t₁ t₂ :=
    (e_Esum_contOn hH0 hV0 c A hsys).intervalIntegrable_of_Icc hab
  have hLint : IntervalIntegrable (fun t => ∑ i ∈ near A H a t (bigRadius N V) c (γ t), ‖f t i‖ / V)
      volume t₁ t₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (sci_E_int hsys H a V (bigRadius N V) c)
  have hSint : IntervalIntegrable (fun t => ∑ i ∈ A, ‖f t i‖) volume t₁ t₂ :=
    (continuousOn_finsetSum A (fun i hi => (hsys.exterior i hi).norm)).intervalIntegrable_of_Icc hab
  have hD := e_D hζ hε0 hH0 hV0 c A hab hlen γ hDint hDint2 hA1
  have hF := e_F hV0 c A hab γ f ((N : ℝ) ^ m) hEint hLint hSint hM' hA2
  have hGint : IntervalIntegrable (g_Gp ζ ε H V a c A γ f) volume t₁ t₂ :=
    (g_Gp_contOn hζ.smooth.continuousOn hε0 hH0.ne' hV0.ne' c A hsys).intervalIntegrable_of_Icc hab
  have hGeq := g_integral (a := a) hζ.smooth.continuousOn hε0 hH0.ne' hV0.ne' c A hab hsys
  have hΛ0 : 0 ≤ (2 * (m : ℝ) + 2) * logScale N := by linarith
  have hGb : ∀ s ∈ Icc t₁ t₂, |g_G ε H V a c A s (γ s)| ≤
      2 * ((2 * (m : ℝ) + 2) * logScale N) * V * (400 * budget 1 ζ ε A H a V c γ f t₁ t₂) ^ 2 := by
    intro s hs
    have hΛs : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → la_g ε ‖(γ s i).1 - (γ s j).1‖ ≤ (2 * (m : ℝ) + 2) * logScale N :=
      fun i hi j hj _ => e3_la_g_le hN2 hε1 (norm_nonneg _) (e3_fst_diff_le (hγ i hi s hs) (hγ j hj s hs))
    have hb := g_bound (a := a) hε0 hV0 hH0 c A s (γ s) ((2 * (m : ℝ) + 2) * logScale N) hΛ0 hΛs
    have hsum0 : 0 ≤ ∑ i ∈ A, la_chi (1 / 2) H V a c s (γ s i) :=
      Finset.sum_nonneg fun i _ => la_chi_nonneg _ H V a c s (γ s i)
    have hsq := pow_le_pow_left₀ hsum0 (hm1 s hs) 2
    have hK : 0 ≤ 2 * ((2 * (m : ℝ) + 2) * logScale N) * V :=
      mul_nonneg (mul_nonneg (by norm_num) hΛ0) hV0.le
    calc |g_G ε H V a c A s (γ s)|
        ≤ 2 * ((2 * (m : ℝ) + 2) * logScale N) * V * (∑ i ∈ A, la_chi (1 / 2) H V a c s (γ s i)) ^ 2 := hb
      _ ≤ 2 * ((2 * (m : ℝ) + 2) * logScale N) * V * (400 * budget 1 ζ ε A H a V c γ f t₁ t₂) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hK
  obtain ⟨hbE, hbD, hbB⟩ := sci_budgets_nn (ζ := ζ) (A := A) (γ := γ) (f := f) hε0 H a V c hH0 hV0.le hab
  have hcard0 : (0 : ℝ) ≤ ((near A H a t₁ (bigRadius N V) c (γ t₁)).card : ℝ) := Nat.cast_nonneg _
  have hexp0 : 0 ≤ Real.exp (-1 * logScale N ^ 2) := (Real.exp_pos _).le
  have hbud_eq : budget 1 ζ ε A H a V c γ f t₁ t₂
      = ((near A H a t₁ (bigRadius N V) c (γ t₁)).card : ℝ) + budgetE A H a V c γ f t₁ t₂
        + budgetD ζ ε A H a V c γ t₁ t₂ + budgetB ζ ε A H a V c γ f t₁ t₂
        + Real.exp (-1 * logScale N ^ 2) := rfl
  have hb0 : 0 ≤ budget 1 ζ ε A H a V c γ f t₁ t₂ := by rw [hbud_eq]; linarith
  have hexpb : Real.exp (-1 * logScale N ^ 2) ≤ budget 1 ζ ε A H a V c γ f t₁ t₂ := by
    rw [hbud_eq]; linarith
  have hDb : budgetD ζ ε A H a V c γ t₁ t₂ ≤ budget 1 ζ ε A H a V c γ f t₁ t₂ := by
    rw [hbud_eq]; linarith
  have hEb : budgetE A H a V c γ f t₁ t₂ ≤ budget 1 ζ ε A H a V c γ f t₁ t₂ := by
    rw [hbud_eq]; linarith
  have he4 : Real.exp (-4 * logScale N ^ 2) ≤ budget 1 ζ ε A H a V c γ f t₁ t₂ :=
    le_trans (Real.exp_le_exp.2 (by nlinarith [sq_nonneg (logScale N)])) hexpb
  have he4sq : Real.exp (-4 * logScale N ^ 2) ≤ (budget 1 ζ ε A H a V c γ f t₁ t₂) ^ 2 := by
    calc Real.exp (-4 * logScale N ^ 2) ≤ Real.exp (-1 * logScale N ^ 2) * Real.exp (-1 * logScale N ^ 2) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (logScale N)])
      _ ≤ budget 1 ζ ε A H a V c γ f t₁ t₂ * budget 1 ζ ε A H a V c γ f t₁ t₂ :=
          mul_le_mul hexpb hexpb hexp0 hb0
      _ = (budget 1 ζ ε A H a V c γ f t₁ t₂) ^ 2 := by ring
  have hfl : ((⌊C₀ * logScale N ^ m * n⌋₊ : ℕ) : ℝ) ≤ C₀ * logScale N ^ m * n :=
    Nat.floor_le (mul_nonneg (mul_nonneg hC₀.le (pow_nonneg hL0 m)) hn0.le)
  have hK1 : 0 ≤ 10 ^ 9 * ((2 * (m : ℝ) + 2) * logScale N) ^ 2 * (charge N / ε) / V ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (div_nonneg hq0 hε0.le)) (sq_nonneg _)
  have hKL : 0 ≤ 10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2 * C₀ * logScale N ^ (m + 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hC₀.le) (pow_nonneg hL0 _)
  have hn1 : 10 ^ 9 * ((2 * (m : ℝ) + 2) * logScale N) ^ 2 * (charge N / ε) / V ^ 2
      * ((⌊C₀ * logScale N ^ m * n⌋₊ : ℕ) : ℝ) ≤ 1 / 4 := by
    calc 10 ^ 9 * ((2 * (m : ℝ) + 2) * logScale N) ^ 2 * (charge N / ε) / V ^ 2
          * ((⌊C₀ * logScale N ^ m * n⌋₊ : ℕ) : ℝ)
        ≤ 10 ^ 9 * ((2 * (m : ℝ) + 2) * logScale N) ^ 2 * (charge N / ε) / V ^ 2
          * (C₀ * logScale N ^ m * n) := mul_le_mul_of_nonneg_left hfl hK1
      _ = (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2 * C₀ * logScale N ^ (m + 2)) * (charge N / ε * n / V ^ 2) := by
          ring
      _ ≤ (10 ^ 9 * (2 * (m : ℝ) + 2) ^ 2 * C₀ * logScale N ^ (m + 2)) * (N : ℝ) ^ (-ν) :=
          mul_le_mul_of_nonneg_left hn hKL
      _ ≤ 1 / 4 := hNd_ N hNc hN2
  have hT := e3_tail_const (m := m) hN2 hε0 hV0 hε1 hV1 (hNp_ N hNe hN2)
  have hpt : ∀ t ∈ Ico t₁ t₂, 1 / 2 * (la_KS H V a c t ε (γ t) A + la_PdS ζ (charge N) ε H V a c t (γ t) A
      + la_PrS ζ (charge N) ε H V a c t (γ t) A)
      ≤ g_Gp ζ ε H V a c A γ f t + 500 * ((2 * (m : ℝ) + 2) * logScale N) * (400 * budget 1 ζ ε A H a V c γ f t₁ t₂)
        * (e_Dsum ζ ε H V a c A γ t + e_Esum H V a c A γ f t) + V * Real.exp (-4 * logScale N ^ 2) := by
    intro t ht
    have ht' : t ∈ Icc t₁ t₂ := Ico_subset_Icc_self ht
    exact e3_point hζ hN2 hε1 hH0 hV1 (ha.trans ht'.1) (ht'.2.trans ht23) hsys ht'
      (fun i hi => hγ i hi t ht') c (Nat.le_floor (hcard t ht)) hn1 hT (hm1 t ht')
  by_cases hX : IntervalIntegrable (fun t => la_KS H V a c t ε (γ t) A + la_PdS ζ (charge N) ε H V a c t (γ t) A
      + la_PrS ζ (charge N) ε H V a c t (γ t) A) volume t₁ t₂
  · have hQ0 : 0 ≤ (2 * (m : ℝ) + 2) * logScale N * V * (budget 1 ζ ε A H a V c γ f t₁ t₂) ^ 2 :=
      mul_nonneg (mul_nonneg hΛ0 hV0.le) (sq_nonneg _)
    have hae : (fun t => 1 / 2 * (la_KS H V a c t ε (γ t) A + la_PdS ζ (charge N) ε H V a c t (γ t) A
        + la_PrS ζ (charge N) ε H V a c t (γ t) A)) ≤ᵐ[volume.restrict (Set.Icc t₁ t₂)]
        (fun t => g_Gp ζ ε H V a c A γ f t + 500 * ((2 * (m : ℝ) + 2) * logScale N) * (400 * budget 1 ζ ε A H a V c γ f t₁ t₂)
          * (e_Dsum ζ ε H V a c A γ t + e_Esum H V a c A γ f t) + V * Real.exp (-4 * logScale N ^ 2)) := by
      refine (ae_restrict_iff' measurableSet_Icc).2 ?_
      have h1 : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({t₂} : Set ℝ) :=
        (Set.countable_singleton t₂).ae_notMem volume
      filter_upwards [h1] with x hx hxI
      exact hpt x ⟨hxI.1, lt_of_le_of_ne hxI.2 hx⟩
    have hRint : IntervalIntegrable (fun t => g_Gp ζ ε H V a c A γ f t
        + 500 * ((2 * (m : ℝ) + 2) * logScale N) * (400 * budget 1 ζ ε A H a V c γ f t₁ t₂)
          * (e_Dsum ζ ε H V a c A γ t + e_Esum H V a c A γ f t) + V * Real.exp (-4 * logScale N ^ 2))
        volume t₁ t₂ :=
      (hGint.add ((hDint.add hEint).const_mul _)).add intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_ae_restrict hab (hX.const_mul (1 / 2)) hRint hae
    have hRsplit : ∫ t in t₁..t₂, (g_Gp ζ ε H V a c A γ f t
        + 500 * ((2 * (m : ℝ) + 2) * logScale N) * (400 * budget 1 ζ ε A H a V c γ f t₁ t₂)
          * (e_Dsum ζ ε H V a c A γ t + e_Esum H V a c A γ f t) + V * Real.exp (-4 * logScale N ^ 2))
        = (∫ t in t₁..t₂, g_Gp ζ ε H V a c A γ f t)
          + 500 * ((2 * (m : ℝ) + 2) * logScale N) * (400 * budget 1 ζ ε A H a V c γ f t₁ t₂)
            * ((∫ t in t₁..t₂, e_Dsum ζ ε H V a c A γ t) + ∫ t in t₁..t₂, e_Esum H V a c A γ f t)
          + V * Real.exp (-4 * logScale N ^ 2) * (t₂ - t₁) := by
      rw [intervalIntegral.integral_add (hGint.add ((hDint.add hEint).const_mul _)) intervalIntegrable_const,
        intervalIntegral.integral_add hGint ((hDint.add hEint).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_add hDint hEint,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [intervalIntegral.integral_const_mul, hRsplit] at hmono
    have hGabs2 := abs_le.1 (hGb t₂ ⟨hab, le_rfl⟩)
    have hGabs1 := abs_le.1 (hGb t₁ ⟨le_rfl, hab⟩)
    have F1 : ∫ t in t₁..t₂, g_Gp ζ ε H V a c A γ f t
        ≤ 640000 * ((2 * (m : ℝ) + 2) * logScale N * V * (budget 1 ζ ε A H a V c γ f t₁ t₂) ^ 2) := by
      rw [hGeq]
      linarith [hGabs2.1, hGabs2.2, hGabs1.1, hGabs1.2]
    have h10 : 4 * budgetD ζ ε A H a V c γ t₁ t₂ + budgetE A H a V c γ f t₁ t₂ + 5 * Real.exp (-4 * logScale N ^ 2)
        ≤ 10 * budget 1 ζ ε A H a V c γ f t₁ t₂ := by linarith
    have hD' : (∫ t in t₁..t₂, e_Dsum ζ ε H V a c A γ t)
        ≤ 4 * V * (budgetD ζ ε A H a V c γ t₁ t₂ + Real.exp (-4 * logScale N ^ 2)) := hD
    have hF' : (∫ t in t₁..t₂, e_Esum H V a c A γ f t)
        ≤ V * (budgetE A H a V c γ f t₁ t₂ + Real.exp (-4 * logScale N ^ 2)) := hF
    have hDE : (∫ t in t₁..t₂, e_Dsum ζ ε H V a c A γ t) + ∫ t in t₁..t₂, e_Esum H V a c A γ f t
        ≤ V * (10 * budget 1 ζ ε A H a V c γ f t₁ t₂) := by
      have := mul_le_mul_of_nonneg_left h10 hV0.le
      linarith [hD', hF']
    have hc1 : (0 : ℝ) ≤ 500 * ((2 * (m : ℝ) + 2) * logScale N) * (400 * budget 1 ζ ε A H a V c γ f t₁ t₂) :=
      mul_nonneg (mul_nonneg (by norm_num) hΛ0) (mul_nonneg (by norm_num) hb0)
    have F2 : 500 * ((2 * (m : ℝ) + 2) * logScale N) * (400 * budget 1 ζ ε A H a V c γ f t₁ t₂)
        * ((∫ t in t₁..t₂, e_Dsum ζ ε H V a c A γ t) + ∫ t in t₁..t₂, e_Esum H V a c A γ f t)
        ≤ 2000000 * ((2 * (m : ℝ) + 2) * logScale N * V * (budget 1 ζ ε A H a V c γ f t₁ t₂) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hDE hc1
      linarith [this]
    have hc2 : (0 : ℝ) ≤ V * Real.exp (-4 * logScale N ^ 2) := mul_nonneg hV0.le (Real.exp_pos _).le
    have hVb : V * (budget 1 ζ ε A H a V c γ f t₁ t₂) ^ 2 ≤ (2 * (m : ℝ) + 2) * logScale N * V * (budget 1 ζ ε A H a V c γ f t₁ t₂) ^ 2 := by
      have h0 := le_mul_of_one_le_left (mul_nonneg hV0.le (sq_nonneg (budget 1 ζ ε A H a V c γ f t₁ t₂))) hΛ1
      calc V * (budget 1 ζ ε A H a V c γ f t₁ t₂) ^ 2
          ≤ (2 * (m : ℝ) + 2) * logScale N * (V * (budget 1 ζ ε A H a V c γ f t₁ t₂) ^ 2) := h0
        _ = (2 * (m : ℝ) + 2) * logScale N * V * (budget 1 ζ ε A H a V c γ f t₁ t₂) ^ 2 := by ring
    have F3 : V * Real.exp (-4 * logScale N ^ 2) * (t₂ - t₁)
        ≤ 3 * ((2 * (m : ℝ) + 2) * logScale N * V * (budget 1 ζ ε A H a V c γ f t₁ t₂) ^ 2) := by
      have h3 := mul_le_mul_of_nonneg_left hlen hc2
      have h4 := mul_le_mul_of_nonneg_left he4sq hV0.le
      linarith [h3, h4, hVb]
    rw [pow_one]
    linarith [hmono, F1, F2, F3, hQ0]
  · rw [intervalIntegral.integral_undef hX]
    have hQ0' : 0 ≤ 6000000 * (2 * (m : ℝ) + 2) * logScale N ^ 1 * V * (budget 1 ζ ε A H a V c γ f t₁ t₂) ^ 2 := by
      rw [pow_one]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hL0) hV0.le) (sq_nonneg _)
    exact hQ0'

end ChaosF.Proofs

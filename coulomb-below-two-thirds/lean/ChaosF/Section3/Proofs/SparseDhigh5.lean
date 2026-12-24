module

public import ChaosF.Section3.Proofs.SparseDhigh4
public import ChaosF.Section3.Proofs.SparseCells
public import ChaosF.Section3.Proofs.SparseSum3
public import ChaosF.Section3.Proofs.SparseSum5
public import ChaosF.Section3.Proofs.SparseNum
public import ChaosF.Section3.Proofs.SparseNum2
public import ChaosF.Section3.Proofs.SparseDlow4

/-! # Part F, Section 3: the high part, fifth part (part (c), first family: `L⁵ V ≤ R₁`)

For one size `V` with `L⁵ V ≤ R₁`, the integral over `[0, t_f]` of the first-family cell sums
`2/(V W_r) ∑_q 1(0 ≤ t ≤ T₁(V,q)) ∑_{i<j} F|Δv|` (the pairs with `V/2 ≤ |Δv|`) is bounded by
`C L^{m'} N^{-ν} (k + calZ(L¹² R))`. Two cases: `V < R_flat` (then `V ≤ R`, `ss_loc` and `calZ_mono`) and
`V ≥ R_flat` (`ss_glob1`, with `sn_5`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The indicator `1(0 ≤ t ≤ T)` of an integrable function is integrable on `[0, t_f]`. -/
lemma sh_ite_ii2 {g : ℝ → ℝ} {tf a T : ℝ} (h0 : 0 ≤ tf) (hg : IntervalIntegrable g volume 0 tf) :
    IntervalIntegrable (fun t => if a ≤ t ∧ t ≤ T then g t else 0) volume 0 tf := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h0] at hg ⊢
  have := hg.indicator (measurableSet_Icc (a := a) (b := T))
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioc
  by_cases h : a ≤ t ∧ t ≤ T
  · rw [if_pos h, Set.indicator_of_mem (Set.mem_Icc.2 h)]
  · rw [if_neg h, Set.indicator_of_notMem (fun hm => h (Set.mem_Icc.1 hm))]

/-- **`sh_V1`**: the first-family cell sums of one size `V` with `L⁵ V ≤ R₁` (and `R ≥ R_flat`). -/
theorem sh_V1 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ν c C₀ C₁ : ℝ) (m : ℕ) (hν : 0 < ν) (hc : 0 < c)
    (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁)
    (hLA : ∀ ν' C₀' : ℝ, 0 < ν' → 0 < C₀' → ∀ m' : ℕ, LineAction ζ ν' C₀' m') (M₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m' N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 4 ≤ N → ∀ P : Params, P.ν = ν →
      P.Admissible N c C₁ m → ∀ tf ∈ Icc (0 : ℝ) (2 * P.H), ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ)
      (γ : ℝ → Config N) (f : ℝ → Fin N → Pos), Given ζ P A entry γ f tf C₀ m →
      ∀ R : ℝ, P.Rflat N ≤ R → logScale N ^ 15 * R ≤ P.R1 N →
      ∀ V : ℝ, P.IsSize N V → logScale N ^ 5 * V ≤ P.R1 N →
        ∫ t in (0 : ℝ)..tf, ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀),
          (if 0 ≤ t ∧ t ≤ st_T1 P A entry γ tf V q then
            2 / (V * P.Wr) * shPhi ζ P.ε A γ P.H 0 V q t else 0) ≤
        C * logScale N ^ m' * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
  obtain ⟨c₀, C₃, hc₀, hC₃, m₃, N₃, h3⟩ := st_line1 ζ hζ ν c C₀ C₁ m hν hc hC₀ hLA
  obtain ⟨Cl, hCl, Nl, hl⟩ := ss_loc ζ hζ C₀ C₁ c c₀ m M₀ hc hc₀ hC₀
  obtain ⟨Cg, hCg, Ng, hg⟩ := ss_glob1 ζ hζ C₀ C₁ c c₀ m M₀ hc hc₀ hC₀ hC₁
  refine ⟨2 * C₃ * (C₁ ^ 4 + 1) * (Cl + Cg), mul_pos (mul_pos (mul_pos two_pos hC₃) (by positivity))
    (add_pos hCl hCg), m₃ + m + 16, N₃ + Nl + Ng,
    fun N hN hN4 P hP hA tf htf A entry γ f hG R hRf hL V hV hLV => ?_⟩
  have hNN3 : N₃ ≤ N := by omega
  have hNNl : Nl ≤ N := by omega
  have hNNg : Ng ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  obtain ⟨hp, hk', hε, hH, hWr, hW⟩ := hA.pos
  have hk0 : 0 ≤ P.k := by linarith
  have hL1 : 1 ≤ logScale N := st_logScale_one hN2
  have hL2 : 3 ≤ logScale N ^ 2 := ss_L2 hN4
  have hL0 : 0 ≤ logScale N := by linarith
  have hν0 : 0 ≤ P.ν := by rw [hP]; exact hν.le
  have hcnu : (N : ℝ) ^ (-P.ν) = (N : ℝ) ^ (-ν) := by rw [hP]
  have hR1pos : 0 < P.R1 N := R1_pos (N := N) P hN2 hW
  have hRfl : 0 ≤ P.Rflat N := by
    unfold Params.Rflat
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) hR1pos.le
  have hR0 : 0 ≤ R := le_trans hRfl hRf
  have h0 : 0 ≤ tf := htf.1
  have hV0 : 0 < V := by
    obtain ⟨l, hl', -⟩ := hV
    rw [hl']
    exact mul_pos (by positivity) hWr
  have hVR1 : V ≤ P.R1 N := by
    have h1 : V ≤ logScale N ^ 5 * V := le_mul_of_one_le_left hV0.le (one_le_pow₀ hL1)
    linarith
  have hsys := hG.system
  have hcellint : ∀ q : Phase, IntervalIntegrable (fun t => if 0 ≤ t ∧ t ≤ st_T1 P A entry γ tf V q then
      2 / (V * P.Wr) * shPhi ζ P.ε A γ P.H 0 V q t else 0) volume 0 tf := fun q =>
    sh_ite_ii2 h0 ((shPhi_int ζ hζ.smooth.continuousOn hε hsys P.H 0 V q h0).const_mul _)
  have hcellbd : ∀ q ∈ st_ctr V ((N : ℝ) ^ M₀), ∫ t in (0 : ℝ)..tf,
      (if 0 ≤ t ∧ t ≤ st_T1 P A entry γ tf V q then 2 / (V * P.Wr) * shPhi ζ P.ε A γ P.H 0 V q t else 0) ≤
      2 / (V * P.Wr) * (C₃ * logScale N ^ m₃ * Real.sqrt (charge N / P.ε) ^ 2 *
        (P.crowd N V * ssPhi1 c₀ ζ P A entry γ f tf V q)) := by
    intro q _
    have hT0 := st_T1_nonneg P A entry γ tf V q h0
    have hTf := st_T1_le P A entry γ tf V q h0
    rw [sh_ii_int h0 le_rfl hT0 hTf, intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (div_pos two_pos (mul_pos hV0 hWr)).le
    have h2 := (h3 N hNN3 hN2 P hP hA tf htf A entry γ f hG V q hV hLV).2.1
    exact h2
  have hsplit : ∫ t in (0 : ℝ)..tf, ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀),
      (if 0 ≤ t ∧ t ≤ st_T1 P A entry γ tf V q then 2 / (V * P.Wr) * shPhi ζ P.ε A γ P.H 0 V q t else 0) =
      ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), ∫ t in (0 : ℝ)..tf,
      (if 0 ≤ t ∧ t ≤ st_T1 P A entry γ tf V q then 2 / (V * P.Wr) * shPhi ζ P.ε A γ P.H 0 V q t else 0) := by
    exact intervalIntegral.integral_finsetSum (fun q _ => hcellint q)
  rw [hsplit]
  refine le_trans (Finset.sum_le_sum hcellbd) ?_
  have hsum : ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), 2 / (V * P.Wr) * (C₃ * logScale N ^ m₃ *
      Real.sqrt (charge N / P.ε) ^ 2 * (P.crowd N V * ssPhi1 c₀ ζ P A entry γ f tf V q)) =
      (2 * C₃ * logScale N ^ m₃ * (Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V))) *
        ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), ssPhi1 c₀ ζ P A entry γ f tf V q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    field_simp
  rw [hsum]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hkpos : 0 < P.k := by linarith
  have hsup : 0 < P.sup N := sup_pos P hN0 hW hp
  have hR0pos : 0 < P.R0 N := sn_R0_pos P N hN2 hp hkpos hW hWr
  have hcr : 0 ≤ P.crowd N V := crowd_nonneg P hN0 hsup hR0pos hW hV0.le
  have hX0 : 0 ≤ Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) :=
    div_nonneg (mul_nonneg (sq_nonneg _) hcr) (mul_pos hWr hV0).le
  have hX1 : Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) ≤ C₁ ^ 4 * (N : ℝ) ^ (-ν) := by
    rw [← hcnu]; exact sn_3 P N hN2 hc.le hν0 hA hV0 hVR1
  have hS0 : 0 ≤ ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), ssPhi1 c₀ ζ P A entry γ f tf V q :=
    Finset.sum_nonneg fun q _ => sd_budget_nonneg c₀ ζ q γ f hε hH.le hV0 (st_T1_nonneg P A entry γ tf V q h0)
  have hLn0 : 0 ≤ (N : ℝ) ^ (-ν) := Real.rpow_nonneg hN0.le _
  have hcal0 := calZ_nonneg ζ P A entry γ f tf M₀ (logScale N ^ 12 * R) hWr hH hR1pos hε h0
  have hY0 : 0 ≤ P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R) := add_nonneg hk0 hcal0
  have hC₁0 : 0 ≤ C₁ := by linarith
  have hT : 0 ≤ 2 * C₃ * logScale N ^ m₃ := mul_nonneg (mul_nonneg two_pos.le hC₃.le) (pow_nonneg hL0 _)
  have hLm16 : logScale N ^ m₃ * logScale N ^ 16 ≤ logScale N ^ (m₃ + m + 16) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
  have hLm2 : logScale N ^ m₃ * logScale N ^ (m + 16) ≤ logScale N ^ (m₃ + m + 16) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
  have hLp0 : 0 ≤ logScale N ^ (m₃ + m + 16) := pow_nonneg hL0 _
  have hC4 : 0 ≤ C₁ ^ 4 := pow_nonneg hC₁0 4
  have hKC : 2 * C₃ * C₁ ^ 4 * Cl ≤ 2 * C₃ * (C₁ ^ 4 + 1) * (Cl + Cg) := by
    have h1 : C₁ ^ 4 * Cl ≤ (C₁ ^ 4 + 1) * (Cl + Cg) := by nlinarith [mul_nonneg hC4 hCg.le]
    have h2 : 2 * C₃ * (C₁ ^ 4 * Cl) ≤ 2 * C₃ * ((C₁ ^ 4 + 1) * (Cl + Cg)) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg two_pos.le hC₃.le)
    calc 2 * C₃ * C₁ ^ 4 * Cl = 2 * C₃ * (C₁ ^ 4 * Cl) := by ring
      _ ≤ 2 * C₃ * ((C₁ ^ 4 + 1) * (Cl + Cg)) := h2
      _ = 2 * C₃ * (C₁ ^ 4 + 1) * (Cl + Cg) := by ring
  rcases lt_or_ge V (P.Rflat N) with hVl | hVl
  · -- case `V < R_flat`: `V ≤ R`, `ss_loc` and `calZ_mono`
    have hVR : V ≤ R := le_trans hVl.le hRf
    have hL4 : logScale N ^ 4 * V ≤ logScale N ^ 12 * R := by
      have hpow : logScale N ^ 4 ≤ logScale N ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)
      calc logScale N ^ 4 * V ≤ logScale N ^ 4 * R := mul_le_mul_of_nonneg_left hVR (pow_nonneg hL0 4)
        _ ≤ logScale N ^ 12 * R := mul_le_mul_of_nonneg_right hpow hR0
    have hcm := calZ_mono hζ P A entry γ f tf M₀ c C₁ m hA hN2 hL2 h0 htf.2 hsys hL4
    have hB := hl N hNNl hN4 P hA tf htf A entry γ f hG V hV
    have hB2 : ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), ssPhi1 c₀ ζ P A entry γ f tf V q ≤
        Cl * logScale N ^ 16 * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) :=
      le_trans hB (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCl.le (pow_nonneg hL0 _)))
    calc 2 * C₃ * logScale N ^ m₃ * (Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V)) *
          ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), ssPhi1 c₀ ζ P A entry γ f tf V q
        ≤ 2 * C₃ * logScale N ^ m₃ * (C₁ ^ 4 * (N : ℝ) ^ (-ν)) *
          ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), ssPhi1 c₀ ζ P A entry γ f tf V q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hX1 hT) hS0
      _ ≤ 2 * C₃ * logScale N ^ m₃ * (C₁ ^ 4 * (N : ℝ) ^ (-ν)) *
          (Cl * logScale N ^ 16 * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R))) :=
          mul_le_mul_of_nonneg_left hB2 (mul_nonneg hT (mul_nonneg hC4 hLn0))
      _ = (2 * C₃ * C₁ ^ 4 * Cl) * (logScale N ^ m₃ * logScale N ^ 16) * (N : ℝ) ^ (-ν) *
          (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by ring
      _ ≤ (2 * C₃ * (C₁ ^ 4 + 1) * (Cl + Cg)) * logScale N ^ (m₃ + m + 16) * (N : ℝ) ^ (-ν) *
          (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
          apply mul_le_mul_of_nonneg_right _ hY0
          apply mul_le_mul_of_nonneg_right _ hLn0
          exact le_trans (mul_le_mul_of_nonneg_left hLm16
            (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hC₃.le) hC4) hCl.le))
            (mul_le_mul_of_nonneg_right hKC hLp0)
  · -- case `V ≥ R_flat`: `ss_glob1` and `sn_5`
    have hB := hg N hNNg hN4 P hν0 hA tf htf A entry γ f hG V hV hVl hLV
    have hX5 : Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) *
        (P.k * P.W * Real.sqrt (charge N / P.ε) / V ^ 2) ≤ (N : ℝ) ^ (-ν) := by
      have := sn_5 P N hN2 hc.le hν0 hA hV0 hVl
      rw [hcnu] at this
      exact this
    have hX5' : Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) *
        (P.k ^ 2 * P.W * Real.sqrt (charge N / P.ε) / V ^ 2) ≤ P.k * (N : ℝ) ^ (-ν) := by
      have e : Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) *
          (P.k ^ 2 * P.W * Real.sqrt (charge N / P.ε) / V ^ 2) =
          P.k * (Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) *
          (P.k * P.W * Real.sqrt (charge N / P.ε) / V ^ 2)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hX5 hk0
    have hXk : Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) * P.k ≤
        C₁ ^ 4 * (N : ℝ) ^ (-ν) * P.k := mul_le_mul_of_nonneg_right hX1 hk0
    have hXB : Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) *
        (P.k + P.k ^ 2 * P.W * Real.sqrt (charge N / P.ε) / V ^ 2) ≤
        (C₁ ^ 4 + 1) * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
      have e : Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) *
          (P.k + P.k ^ 2 * P.W * Real.sqrt (charge N / P.ε) / V ^ 2) =
          Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) * P.k +
          Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) *
          (P.k ^ 2 * P.W * Real.sqrt (charge N / P.ε) / V ^ 2) := by ring
      rw [e]
      nlinarith [mul_nonneg (mul_nonneg hC4 hLn0) hcal0, mul_nonneg hLn0 hcal0]
    have hXnn : 0 ≤ Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) *
        (P.k + P.k ^ 2 * P.W * Real.sqrt (charge N / P.ε) / V ^ 2) :=
      mul_nonneg hX0 (add_nonneg hk0 (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hW.le)
        (Real.sqrt_nonneg _)) (sq_nonneg _)))
    calc 2 * C₃ * logScale N ^ m₃ * (Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V)) *
          ∑ q ∈ st_ctr V ((N : ℝ) ^ M₀), ssPhi1 c₀ ζ P A entry γ f tf V q
        ≤ 2 * C₃ * logScale N ^ m₃ * (Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V)) *
          (Cg * logScale N ^ (m + 16) * (P.k + P.k ^ 2 * P.W * Real.sqrt (charge N / P.ε) / V ^ 2)) :=
          mul_le_mul_of_nonneg_left hB (mul_nonneg hT hX0)
      _ = (2 * C₃ * Cg) * (logScale N ^ m₃ * logScale N ^ (m + 16)) *
          (Real.sqrt (charge N / P.ε) ^ 2 * P.crowd N V / (P.Wr * V) *
          (P.k + P.k ^ 2 * P.W * Real.sqrt (charge N / P.ε) / V ^ 2)) := by ring
      _ ≤ (2 * C₃ * Cg) * logScale N ^ (m₃ + m + 16) *
          ((C₁ ^ 4 + 1) * (N : ℝ) ^ (-ν) * (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R))) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hLm2 (mul_nonneg (mul_nonneg two_pos.le hC₃.le) hCg.le))
            hXB hXnn
          exact mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hC₃.le) hCg.le) hLp0
      _ ≤ (2 * C₃ * (C₁ ^ 4 + 1) * (Cl + Cg)) * logScale N ^ (m₃ + m + 16) * (N : ℝ) ^ (-ν) *
          (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by
          have h2 : 2 * C₃ * Cg * (C₁ ^ 4 + 1) ≤ 2 * C₃ * (C₁ ^ 4 + 1) * (Cl + Cg) := by
            nlinarith [mul_nonneg (mul_nonneg two_pos.le hC₃.le) (by positivity : (0:ℝ) ≤ C₁ ^ 4 + 1)
              |>.trans_eq rfl |> fun h => mul_nonneg h hCl.le]
          have h3 : (2 * C₃ * Cg) * logScale N ^ (m₃ + m + 16) * ((C₁ ^ 4 + 1) * (N : ℝ) ^ (-ν) *
              (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R))) =
              (2 * C₃ * Cg * (C₁ ^ 4 + 1)) * logScale N ^ (m₃ + m + 16) * (N : ℝ) ^ (-ν) *
              (P.k + calZ ζ P A entry γ f tf M₀ (logScale N ^ 12 * R)) := by ring
          rw [h3]
          apply mul_le_mul_of_nonneg_right _ hY0
          apply mul_le_mul_of_nonneg_right _ hLn0
          exact mul_le_mul_of_nonneg_right h2 hLp0

end ChaosF.Proofs

module

public import VPFPChaos.Tracking.H4.Close.FExp
public import VPFPChaos.Tracking.H4.Close.FMass
public import VPFPChaos.Tracking.H4.H4ExpReduction
public import VPFPChaos.Tracking.H4.H4ComparisonBridge

/-!
# The `eq:exp` clause at order zero (item B, part 3)

With `α = ε a²` (`|ε| ≤ 1`), the comparison `trkH4f_comparison_barrier` at `k = 0`, the
identity of the `k = 0` marginal with its mass (`trkH4f_zero_mass_eq`), and
`trkH4_expLHS_eq_hk_zero_univ` give `E[χ_t exp(ε N a² R_t(y))] ≤ exp(j(t))`, and
`j(t) ≤ (C + 2 C₂ C_b) N a³ L`.
Hypotheses taken (see the report): the Yineq in compIntegrand form for all `k ≤ n` (equivalent to
`trkH4_Yineq` by `trkH4_Yineq_integrand_eq`), the initial bound, integrability of the source,
the smallness `C₂ |α| (B+a) ∫U ≤ 1`, the time bounds of `trkH4f_time_bounds`, and finiteness of the mass.
Main declaration: `trkH4f_exp_clause`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal

/-- **`eq:exp` at order zero.** -/
theorem trkH4f_exp_clause
    (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ) (E : ℝ → Pos → Pos)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase)
    {n : ℕ} (Z : Config n × Noise n → ℝ → Config n)
    (hN2 : 2 ≤ N) (hN1 : 1 ≤ N) (ν C C1 C2 Cb : ℝ) (hν : 0 < ν) (hC : 1 ≤ C) (hCb : 0 ≤ Cb)
    (q : ℕ) (hqdef : q = trkH4_q N) (hq4 : 4 ≤ q)
    (h3C : 3 * C < C1)
    (hC1cond : C * (1 + (q : ℝ) * (trkH4_B b N) ^ 2 / ν) < C1)
    (hC2cond : 3 * C * Real.exp (2 * (Real.log C + C1 * T + 1)) < C2)
    (hsmallB : (q : ℝ) * (trkH4_B b N) ^ 2 / ν ≤ 1)
    (hsmallA : (q : ℝ) * (trkH4_a N) ^ 2 * Real.exp (2 * (Real.log C + C1 * T + 1)) / ν ≤ 1)
    (ε α : ℝ) (hε : |ε| ≤ 1) (hα : α = ε * trkH4_a N ^ 2)
    (lam : ℝ → ℝ) (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (y : Pos) (jc : Fin 3)
    (hu : ∀ z : Phase, u t z = trkH4_Ja φ (trkH4_a N) y z.1 jc)
    (hUint : IntervalIntegrable (trkH4_U Gfun) volume 0 t)
    (hg1int : IntervalIntegrable (fun s => trkH4_gj m q 1 (lam T) Gfun s) volume 0 t)
    (hg2int : IntervalIntegrable (fun s => trkH4_gj m q 2 (lam T) Gfun s) volume 0 t)
    (hUbd : C2 * |α| * (trkH4_B b N + trkH4_a N) *
      (∫ v in (0 : ℝ)..t, trkH4_U Gfun v) ≤ 1)
    (hg1b : ∫ s in (0 : ℝ)..t, trkH4_gj m q 1 (lam T) Gfun s ≤ Cb * trkH4_L N)
    (hg2b : ν * ∫ s in (0 : ℝ)..t, trkH4_gj m q 2 (lam T) Gfun s ≤ Cb * (trkH4_a N)⁻¹)
    (hInitAll : ∀ k : ℕ, k ≤ n →
      trkH4_Yc φ m N b M0 T E k q α u Gfun mfun fIn W Z lam t 0 ≤
        C ^ k * Real.exp (C * (N : ℝ) * α ^ 2 / trkH4_a N))
    (hYineqAll : ∀ (k : ℕ) (hk : k ≤ n) (s r : ℝ), 0 ≤ s → s ≤ r → r ≤ t →
      trkH4_Yc φ m N b M0 T E k q α u Gfun mfun fIn W Z lam t r ^ q -
          trkH4_Yc φ m N b M0 T E k q α u Gfun mfun fIn W Z lam t s ^ q ≤
        ∫ v in s..r, trkH4_compIntegrand C (N : ℝ) ν α (trkH4_a N) (trkH4_B b N) q
          (trkH4_U Gfun) (fun s' => trkH4_gj m q 1 (lam T) Gfun s')
          (fun s' => trkH4_gj m q 2 (lam T) Gfun s')
          (fun k' r' => trkH4_Yc φ m N b M0 T E k' q α u Gfun mfun fIn W Z lam t r') k v)
    (hFint : ∀ k : ℕ, k ≤ n →
      IntervalIntegrable (fun v : ℝ => trkH4_compIntegrand C (N : ℝ) ν α (trkH4_a N)
        (trkH4_B b N) q (trkH4_U Gfun) (fun s' => trkH4_gj m q 1 (lam T) Gfun s')
        (fun s' => trkH4_gj m q 2 (lam T) Gfun s')
        (fun k' r' => trkH4_Yc φ m N b M0 T E k' q α u Gfun mfun fIn W Z lam t r') k v)
        volume 0 t)
    (hfin : trkH4_hk φ m N b M0 T E 0 (Nat.zero_le n) α u Gfun mfun fIn W Z t t
      Set.univ ≠ ⊤)
    (hInt : ∀ᵐ ω ∂(sampleLaw n fIn W), ∀ j : Fin n,
      IntervalIntegrable (fun s : ℝ =>
        inner ℝ (trkH4_c φ (trkH4_a N) N E (Z ω) s j) (Gfun s (Z ω s j))) volume 0 t) :
    trkH4_expLHS φ m N b M0 T E fIn W γ Z Gfun mfun t y jc ε ≤
      ENNReal.ofReal (Real.exp ((C + 2 * C2 * Cb) * N * (trkH4_a N) ^ 3 * trkH4_L N)) := by
  classical
  have hL1 : 1 ≤ trkH4_L N := by
    unfold trkH4_L
    have h1 : Real.exp 1 ≤ Real.exp 1 + (N : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg N)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 + N) := Real.log_le_log (Real.exp_pos 1) h1
  have ha_pos : 0 < trkH4_a N := by
    unfold trkH4_a
    apply Real.rpow_pos_of_pos
    apply div_pos (pow_pos (by linarith) 2)
    exact_mod_cast (by omega : 0 < N)
  have hB_nn : 0 ≤ trkH4_B b N := by
    unfold trkH4_B; exact mul_nonneg ha_pos.le (Real.exp_pos _).le
  have hC2pos : 0 < C2 := by
    have : 0 < 3 * C * Real.exp (2 * (Real.log C + C1 * T + 1)) := by
      have hC0 : 0 < C := by linarith
      positivity
    linarith
  have hC1pos : 0 < C1 := by linarith
  have hCpos : 0 < C := by linarith
  have hU_nn : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ trkH4_U Gfun r := by
    intro r _
    unfold trkH4_U
    refine Real.sSup_nonneg ?_
    intro x hx
    rcases hx with ⟨z, rfl⟩
    exact norm_nonneg _
  have hg1_nn : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ trkH4_gj m q 1 (lam T) Gfun r := by
    intro r _
    unfold trkH4_gj
    refine Real.rpow_nonneg (integral_nonneg fun z => ?_) _
    refine mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ?_
    unfold trkH4_w
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have hg2_nn : ∀ r ∈ Icc (0 : ℝ) t, 0 ≤ trkH4_gj m q 2 (lam T) Gfun r := by
    intro r _
    unfold trkH4_gj
    refine Real.rpow_nonneg (integral_nonneg fun z => ?_) _
    refine mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ?_
    unfold trkH4_w
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  -- the functions `l` and `j` as integrals
  obtain ⟨lfun, hlf⟩ : ∃ f : ℝ → ℝ, f = fun r => Real.log C +
      ∫ v in (0 : ℝ)..r, (C1 + C2 * |α| * (trkH4_B b N + trkH4_a N) * trkH4_U Gfun v) :=
    ⟨_, rfl⟩
  obtain ⟨jfun, hjf⟩ : ∃ f : ℝ → ℝ, f = fun r => C * (N : ℝ) * α ^ 2 / trkH4_a N +
      ∫ v in (0 : ℝ)..r, C2 * (N : ℝ) * (|α| * trkH4_a N *
        trkH4_gj m q 1 (lam T) Gfun v + ν * α ^ 2 * trkH4_gj m q 2 (lam T) Gfun v) :=
    ⟨_, rfl⟩
  have hl0 : lfun 0 = Real.log C := by rw [hlf]; simp
  have hj0 : jfun 0 = C * (N : ℝ) * α ^ 2 / trkH4_a N := by rw [hjf]; simp
  have hlint : ∀ r ∈ Icc (0 : ℝ) t, lfun r = lfun 0 +
      ∫ v in (0 : ℝ)..r, (C1 + C2 * |α| * (trkH4_B b N + trkH4_a N) * trkH4_U Gfun v) := by
    intro r _; rw [hlf]; simp
  have hjint : ∀ r ∈ Icc (0 : ℝ) t, jfun r = jfun 0 +
      ∫ v in (0 : ℝ)..r, C2 * (N : ℝ) * (|α| * trkH4_a N *
        trkH4_gj m q 1 (lam T) Gfun v + ν * α ^ 2 * trkH4_gj m q 2 (lam T) Gfun v) := by
    intro r _; rw [hjf]; simp
  have hc_nn : 0 ≤ C2 * |α| * (trkH4_B b N + trkH4_a N) := by
    have : 0 ≤ trkH4_B b N + trkH4_a N := by linarith
    positivity
  have hl_le : ∀ r ∈ Icc (0 : ℝ) t, lfun r ≤ Real.log C + C1 * T + 1 := by
    intro r hr
    have hrt : r ≤ t := hr.2
    have hrT : r ≤ T := hrt.trans ht.2
    have hUi : IntervalIntegrable (trkH4_U Gfun) volume 0 r :=
      hUint.mono_set (by rw [uIcc_of_le hr.1, uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl hrt)
    have hUr : IntervalIntegrable (trkH4_U Gfun) volume r t :=
      hUint.mono_set (by rw [uIcc_of_le hrt, uIcc_of_le ht.1]; exact Icc_subset_Icc hr.1 le_rfl)
    have hsplit : (∫ v in (0 : ℝ)..r, trkH4_U Gfun v) ≤ ∫ v in (0 : ℝ)..t, trkH4_U Gfun v := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals hUi hUr
      have hnn : 0 ≤ ∫ v in r..t, trkH4_U Gfun v :=
        intervalIntegral.integral_nonneg hrt (fun v hv => hU_nn v ⟨hr.1.trans hv.1, hv.2⟩)
      linarith
    have hI1 : ∫ v in (0 : ℝ)..r, C1 = C1 * r := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    have hI2 : ∫ v in (0 : ℝ)..r, C2 * |α| * (trkH4_B b N + trkH4_a N) * trkH4_U Gfun v =
        C2 * |α| * (trkH4_B b N + trkH4_a N) * ∫ v in (0 : ℝ)..r, trkH4_U Gfun v :=
      intervalIntegral.integral_const_mul _ _
    have hIr : ∫ v in (0 : ℝ)..r, (C1 + C2 * |α| * (trkH4_B b N + trkH4_a N) * trkH4_U Gfun v) =
        C1 * r + C2 * |α| * (trkH4_B b N + trkH4_a N) * ∫ v in (0 : ℝ)..r, trkH4_U Gfun v := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hUi.const_mul _), hI1, hI2]
    rw [hlint r hr, hl0, hIr]
    linarith [mul_le_mul_of_nonneg_left hrT hC1pos.le,
      mul_le_mul_of_nonneg_left hsplit hc_nn, hUbd]
  have hY_nn : ∀ (k : ℕ) (r : ℝ), 0 ≤ trkH4_Yc φ m N b M0 T E k q α u Gfun mfun fIn W Z lam t r :=
    fun k r => trkH4_Yc_nonneg φ m N b M0 T E k q α u Gfun mfun fIn W Z lam t r
  have hY_zero : ∀ (k : ℕ), n < k → ∀ r : ℝ,
      trkH4_Yc φ m N b M0 T E k q α u Gfun mfun fIn W Z lam t r = 0 := by
    intro k hk r
    unfold trkH4_Yc
    rw [dif_neg (not_le.mpr hk)]
  have hcmp := trkH4f_comparison_barrier (n := n) (q := q) hq4 hN2 hν hC ha_pos.le hB_nn ht
    (fun k r => trkH4_Yc φ m N b M0 T E k q α u Gfun mfun fIn W Z lam t r) hY_nn hY_zero
    (trkH4_U Gfun) (fun s => trkH4_gj m q 1 (lam T) Gfun s)
    (fun s => trkH4_gj m q 2 (lam T) Gfun s) hU_nn hg1_nn hg2_nn C1 C2 h3C hC1cond hC2cond
    hsmallB hsmallA lfun jfun hl0 hj0 hUint hg1int hg2int hlint hjint hl_le hInitAll
    hYineqAll hFint
  have h0 := hcmp 0 (Nat.zero_le n) t ⟨ht.1, le_rfl⟩
  simp only [Nat.cast_zero, zero_mul, zero_add] at h0
  -- the mass identity at order zero
  have hqpos : 1 ≤ q := by omega
  haveI : IsFiniteMeasure (trkH4_hk φ m N b M0 T E 0 (Nat.zero_le n) α u Gfun mfun fIn W Z t t) :=
    ⟨lt_top_iff_ne_top.2 hfin⟩
  have hmass : trkH4_Yc φ m N b M0 T E 0 q α u Gfun mfun fIn W Z lam t t =
      (trkH4_hk φ m N b M0 T E 0 (Nat.zero_le n) α u Gfun mfun fIn W Z t t Set.univ).toReal := by
    rw [trkH4_Yc, dif_pos (Nat.zero_le n)]
    unfold trkH4_Y trkH4_hdens
    exact trkH4f_zero_mass_eq φ N m q hqpos _ (lam t)
  have hexp := trkH4_expLHS_eq_hk_zero_univ φ m N b M0 T E fIn W γ Z u Gfun mfun t y jc ε hN1 hu
    hInt
  rw [← hα] at hexp
  -- the bound on `j(t)`
  have hI1 : 0 ≤ ∫ v in (0 : ℝ)..t, trkH4_gj m q 1 (lam T) Gfun v :=
    intervalIntegral.integral_nonneg ht.1 (fun v hv => hg1_nn v hv)
  have hI2 : 0 ≤ ∫ v in (0 : ℝ)..t, trkH4_gj m q 2 (lam T) Gfun v :=
    intervalIntegral.integral_nonneg ht.1 (fun v hv => hg2_nn v hv)
  have haa : 0 ≤ trkH4_a N := ha_pos.le
  have hαabs : |α| ≤ trkH4_a N ^ 2 := by
    rw [hα, abs_mul, abs_of_nonneg (sq_nonneg (trkH4_a N))]
    have := mul_le_mul_of_nonneg_right hε (sq_nonneg (trkH4_a N))
    linarith
  have hα2 : α ^ 2 ≤ trkH4_a N ^ 4 := by
    rw [hα, mul_pow]
    have hε2 : ε ^ 2 ≤ 1 := by
      have := sq_abs ε
      nlinarith [abs_nonneg ε]
    have : (trkH4_a N) ^ 4 = (trkH4_a N) ^ 2 * (trkH4_a N) ^ 2 := by ring
    nlinarith [sq_nonneg (trkH4_a N), pow_nonneg haa 4]
  have hjt : jfun t = C * (N : ℝ) * α ^ 2 / trkH4_a N +
      C2 * (N : ℝ) * (|α| * trkH4_a N * (∫ v in (0 : ℝ)..t, trkH4_gj m q 1 (lam T) Gfun v) +
        ν * α ^ 2 * (∫ v in (0 : ℝ)..t, trkH4_gj m q 2 (lam T) Gfun v)) := by
    rw [hjint t ⟨ht.1, le_rfl⟩, hj0]
    congr 1
    have hfun : ∀ v : ℝ, C2 * (N : ℝ) * (|α| * trkH4_a N * trkH4_gj m q 1 (lam T) Gfun v +
        ν * α ^ 2 * trkH4_gj m q 2 (lam T) Gfun v) =
        (C2 * (N : ℝ) * (|α| * trkH4_a N)) * trkH4_gj m q 1 (lam T) Gfun v +
        (C2 * (N : ℝ) * (ν * α ^ 2)) * trkH4_gj m q 2 (lam T) Gfun v := fun v => by ring
    simp_rw [hfun]
    rw [intervalIntegral.integral_add (hg1int.const_mul _) (hg2int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  have hL0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hP : 0 ≤ (N : ℝ) * trkH4_a N ^ 3 := by positivity
  have hjbound : jfun t ≤ (C + 2 * C2 * Cb) * N * (trkH4_a N) ^ 3 * trkH4_L N := by
    rw [hjt]
    have hT1 : C * (N : ℝ) * α ^ 2 / trkH4_a N ≤ C * N * trkH4_a N ^ 3 := by
      rw [div_le_iff₀ ha_pos]
      have := mul_le_mul_of_nonneg_left hα2 (by positivity : (0 : ℝ) ≤ C * N)
      nlinarith
    have hA1 : |α| * trkH4_a N * (∫ v in (0 : ℝ)..t, trkH4_gj m q 1 (lam T) Gfun v) ≤
        trkH4_a N ^ 3 * (Cb * trkH4_L N) := by
      have h1 : |α| * trkH4_a N ≤ trkH4_a N ^ 2 * trkH4_a N :=
        mul_le_mul_of_nonneg_right hαabs haa
      calc |α| * trkH4_a N * (∫ v in (0 : ℝ)..t, trkH4_gj m q 1 (lam T) Gfun v)
          ≤ (trkH4_a N ^ 2 * trkH4_a N) * (∫ v in (0 : ℝ)..t, trkH4_gj m q 1 (lam T) Gfun v) :=
            mul_le_mul_of_nonneg_right h1 hI1
        _ ≤ (trkH4_a N ^ 2 * trkH4_a N) * (Cb * trkH4_L N) :=
            mul_le_mul_of_nonneg_left hg1b (by positivity)
        _ = trkH4_a N ^ 3 * (Cb * trkH4_L N) := by ring
    have hA2 : α ^ 2 * (ν * ∫ v in (0 : ℝ)..t, trkH4_gj m q 2 (lam T) Gfun v) ≤
        trkH4_a N ^ 3 * Cb := by
      have hnn : 0 ≤ ν * ∫ v in (0 : ℝ)..t, trkH4_gj m q 2 (lam T) Gfun v :=
        mul_nonneg hν.le hI2
      calc α ^ 2 * (ν * ∫ v in (0 : ℝ)..t, trkH4_gj m q 2 (lam T) Gfun v)
          ≤ trkH4_a N ^ 4 * (ν * ∫ v in (0 : ℝ)..t, trkH4_gj m q 2 (lam T) Gfun v) :=
            mul_le_mul_of_nonneg_right hα2 hnn
        _ ≤ trkH4_a N ^ 4 * (Cb * (trkH4_a N)⁻¹) :=
            mul_le_mul_of_nonneg_left hg2b (by positivity)
        _ = trkH4_a N ^ 3 * Cb := by field_simp
    have hC2N : 0 ≤ C2 * (N : ℝ) := by positivity
    have hB1 : C2 * N * (|α| * trkH4_a N * (∫ v in (0 : ℝ)..t, trkH4_gj m q 1 (lam T) Gfun v)) ≤
        C2 * N * (trkH4_a N ^ 3 * (Cb * trkH4_L N)) := mul_le_mul_of_nonneg_left hA1 hC2N
    have hB2 : C2 * N * (ν * α ^ 2 * (∫ v in (0 : ℝ)..t, trkH4_gj m q 2 (lam T) Gfun v)) ≤
        C2 * N * (trkH4_a N ^ 3 * Cb) := by
      apply mul_le_mul_of_nonneg_left _ hC2N
      calc ν * α ^ 2 * (∫ v in (0 : ℝ)..t, trkH4_gj m q 2 (lam T) Gfun v)
          = α ^ 2 * (ν * ∫ v in (0 : ℝ)..t, trkH4_gj m q 2 (lam T) Gfun v) := by ring
        _ ≤ trkH4_a N ^ 3 * Cb := hA2
    have hLone : 1 ≤ trkH4_L N := hL1
    have hK1 : C * N * trkH4_a N ^ 3 ≤ C * N * trkH4_a N ^ 3 * trkH4_L N :=
      le_mul_of_one_le_right (by positivity) hLone
    have hK2 : C2 * N * (trkH4_a N ^ 3 * Cb) ≤ C2 * N * (trkH4_a N ^ 3 * Cb) * trkH4_L N :=
      le_mul_of_one_le_right (by positivity) hLone
    have hK3 : C2 * N * (trkH4_a N ^ 3 * (Cb * trkH4_L N)) =
        C2 * N * (trkH4_a N ^ 3 * Cb) * trkH4_L N := by ring
    nlinarith [hT1, hB1, hB2, hK1, hK2, hK3]
  rw [hexp]
  calc _ = ENNReal.ofReal ((trkH4_hk φ m N b M0 T E 0 (Nat.zero_le n) α u Gfun mfun fIn W Z t t
        Set.univ).toReal) := (ENNReal.ofReal_toReal hfin).symm
    _ = ENNReal.ofReal (trkH4_Yc φ m N b M0 T E 0 q α u Gfun mfun fIn W Z lam t t) := by
        rw [hmass]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (h0.trans (Real.exp_le_exp.2 hjbound))

end VPFPChaos.Tracking.H4.Close

module

public import RieszChaos.ProofsB.E4TruncSup.L4Core

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval ENNReal NNReal BigOperators

namespace RieszChaos.ProofsB.M2L4

section Chain

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The `L⁴` increment hypothesis gives, at every dyadic level, an `L²` bound
on the fourth-root of the sum of fourth powers of the level increments. -/
theorem dyadic_terminal_sup_lintegral_sq_le
    (E : X → ℝ → ℝ) {s T A : ℝ} (hsT : s ≤ T) (hA : 0 ≤ A)
    (hzero : ∀ x, E x s = 0)
    (hcont : ∀ x, ContinuousOn (fun t => E x t) (Set.Icc s T))
    (hmeas : ∀ t ∈ Set.Icc s T, Measurable (fun x => E x t))
    (hinc : ∀ t t', s ≤ t → t ≤ t' → t' ≤ T →
      ∫⁻ x, ENNReal.ofReal ((E x t' - E x t) ^ 4) ∂μ ≤
        ENNReal.ofReal (A ^ 4 * (t' - t) ^ 2)) :
    ∫⁻ x, (sSup (Set.range fun t : Set.Icc s T =>
        ENNReal.ofReal |E x t.1|)) ^ 2 ∂μ ≤
      ENNReal.ofReal (256 * A ^ 2 * (T - s)) := by
  rcases lt_or_eq_of_le hsT with hlt | heq
  · -- nontrivial window
    set L : ℝ := T - s with hLdef
    have hL : 0 < L := by linarith
    have hT_eq : s + L = T := by rw [hLdef]; ring
    let h : ℕ → ℝ := fun k => dyadLen L (k + 1)
    have hhpos : ∀ k, 0 < h k := fun k => dyadLen_pos hL (k + 1)
    have h24 : ∀ k : ℕ, h k = L / (2 : ℝ) ^ (k + 1) := fun k => rfl
    have h2h : ∀ k : ℕ, (2 : ℝ) ^ (k + 1) * h k = L := by
      intro k
      rw [h24 k]
      field_simp
    let inc : (k : ℕ) → Fin (2 ^ (k + 1)) → X → ℝ := fun k j x =>
      E x (s + ((j : ℝ) + 1) * h k) - E x (s + (j : ℝ) * h k)
    let Q : ℕ → X → ℝ := fun k x => ∑ j : Fin (2 ^ (k + 1)), (inc k j x) ^ 4
    let R : ℕ → X → ℝ := fun k x => (Q k x) ^ (1 / 4 : ℝ)
    let B : ℕ → ℝ := fun k => A * Real.sqrt L * (6 / 7 : ℝ) ^ (k + 1)
    have hB_nonneg : ∀ k, 0 ≤ B k := by
      intro k
      apply mul_nonneg
      · exact mul_nonneg hA (Real.sqrt_nonneg L)
      · exact pow_nonneg (by norm_num) _
    have hQ_nonneg : ∀ k x, 0 ≤ Q k x := by
      intro k x
      exact Finset.sum_nonneg fun j _ => by positivity
    have hR_nonneg : ∀ k x, 0 ≤ R k x := fun k x => fourthRoot_nonneg (hQ_nonneg k x)
    -- grid membership
    have hgrid : ∀ (k : ℕ) (j : Fin (2 ^ (k + 1))),
        s ≤ s + (j : ℝ) * h k ∧ s + (j : ℝ) * h k ≤ s + ((j : ℝ) + 1) * h k ∧
          s + ((j : ℝ) + 1) * h k ≤ T := by
      intro k j
      have hjle : ((j : ℕ) + 1 : ℕ) ≤ 2 ^ (k + 1) := by
        have := j.isLt; omega
      have hjle' : ((j : ℝ) + 1) ≤ (2 : ℝ) ^ (k + 1) := by
        have hcast : ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by push_cast; ring
        have h1 : ((j : ℝ) + 1) = (((j : ℕ) + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [h1, ← hcast]
        exact_mod_cast hjle
      refine ⟨?_, ?_, ?_⟩
      · have : 0 ≤ (j : ℝ) * h k := mul_nonneg (Nat.cast_nonneg _) (hhpos k).le
        linarith
      · have : 0 ≤ h k := (hhpos k).le
        nlinarith
      · have hmul : ((j : ℝ) + 1) * h k ≤ (2 : ℝ) ^ (k + 1) * h k :=
          mul_le_mul_of_nonneg_right hjle' (hhpos k).le
        rw [h2h k] at hmul
        linarith
    have hinc_meas : ∀ (k : ℕ) (j : Fin (2 ^ (k + 1))),
        Measurable (fun x => inc k j x) := by
      intro k j
      have h1 := hgrid k j
      have hm2 : Measurable (fun x => E x (s + ((j : ℝ) + 1) * h k)) :=
        hmeas _ ⟨le_trans h1.1 h1.2.1, h1.2.2⟩
      have hm1 : Measurable (fun x => E x (s + (j : ℝ) * h k)) :=
        hmeas _ ⟨h1.1, le_trans h1.2.1 h1.2.2⟩
      exact hm2.sub hm1
    -- pointwise bound of each increment by `R`
    have hinc_le_R : ∀ (k : ℕ) (j : Fin (2 ^ (k + 1))) (x : X),
        |inc k j x| ≤ R k x := by
      intro k j x
      have hle : (inc k j x) ^ 4 ≤ Q k x := by
        refine Finset.single_le_sum (f := fun j' : Fin (2 ^ (k + 1)) => (inc k j' x) ^ 4)
          (fun j' _ => by positivity) (Finset.mem_univ j)
      have habs : |inc k j x| ^ (4 : ℕ) = (inc k j x) ^ 4 := by
        calc |inc k j x| ^ 4 = (|inc k j x| ^ 2) ^ 2 := by ring
          _ = ((inc k j x) ^ 2) ^ 2 := by rw [sq_abs]
          _ = (inc k j x) ^ 4 := by ring
      exact fourthRoot_le_of_pow_four_le (abs_nonneg _) (hQ_nonneg k x) (habs ▸ hle)
    -- lintegral bound for `Q`
    have hQ_bound : ∀ k : ℕ,
        ∫⁻ x, ENNReal.ofReal (Q k x) ∂μ ≤
          ENNReal.ofReal (A ^ 4 * L ^ 2 / (2 : ℝ) ^ (k + 1)) := by
      intro k
      have hQsum : ∀ x, ENNReal.ofReal (Q k x) =
          ∑ j : Fin (2 ^ (k + 1)), ENNReal.ofReal ((inc k j x) ^ 4) := by
        intro x
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
      have hmeas_terms : ∀ j ∈ (Finset.univ : Finset (Fin (2 ^ (k + 1)))),
          Measurable (fun x => ENNReal.ofReal ((inc k j x) ^ 4)) := by
        intro j _
        exact ENNReal.measurable_ofReal.comp ((hinc_meas k j).pow_const 4)
      calc ∫⁻ x, ENNReal.ofReal (Q k x) ∂μ
          = ∫⁻ x, ∑ j : Fin (2 ^ (k + 1)), ENNReal.ofReal ((inc k j x) ^ 4) ∂μ := by
            simp_rw [hQsum]
        _ = ∑ j : Fin (2 ^ (k + 1)), ∫⁻ x, ENNReal.ofReal ((inc k j x) ^ 4) ∂μ :=
            lintegral_finsetSum _ hmeas_terms
        _ ≤ ∑ j : Fin (2 ^ (k + 1)),
              ENNReal.ofReal (A ^ 4 * (h k) ^ 2) := by
            apply Finset.sum_le_sum
            intro j _
            have hg := hgrid k j
            have hstep := hinc (s + (j : ℝ) * h k) (s + ((j : ℝ) + 1) * h k)
              hg.1 (by linarith) hg.2.2
            have hdiff : s + ((j : ℝ) + 1) * h k - (s + (j : ℝ) * h k) = h k := by ring
            rw [hdiff] at hstep
            simpa [inc] using hstep
        _ = ENNReal.ofReal (A ^ 4 * L ^ 2 / (2 : ℝ) ^ (k + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hcast : ((2 ^ (k + 1) : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) := by
              rw [← ENNReal.ofReal_natCast (2 ^ (k + 1)), Nat.cast_pow,
                ENNReal.ofReal_pow (by norm_num)]
              norm_num
            rw [hcast, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [h24 k, div_pow]
            have h2ne : ((2 : ℝ) ^ (k + 1)) ≠ 0 := by positivity
            field_simp
    -- lintegral bound for `R²`
    have hR2_bound : ∀ k : ℕ,
        ∫⁻ x, ENNReal.ofReal ((R k x) ^ 2) ∂μ ≤ ENNReal.ofReal ((B k) ^ 2) := by
      intro k
      have hR2_eq : (fun x => ENNReal.ofReal ((R k x) ^ 2)) =
          fun x => ENNReal.ofReal (Real.sqrt (Q k x)) := by
        funext x
        rw [show (R k x) ^ 2 = Real.sqrt (Q k x) from
          fourthRoot_sq_eq_sqrt (hQ_nonneg k x)]
      rw [hR2_eq]
      have hQm : AEMeasurable (fun x => Real.sqrt (Q k x)) μ := by
        have hsum : AEMeasurable (fun x => Q k x) μ := by
          refine Finset.aemeasurable_fun_sum _ (fun j _ => ?_)
          exact (hinc_meas k j).pow_const 4 |>.aemeasurable
        exact hsum.sqrt
      have hCS := lintegral_mul_le_sqrt (μ := μ)
        (f := fun x => Real.sqrt (Q k x)) (g := fun _ => (1 : ℝ))
        (fun x => Real.sqrt_nonneg _) (fun _ => by norm_num) hQm aemeasurable_const
      have h1 : (fun x => ENNReal.ofReal (Real.sqrt (Q k x) * 1)) =
          fun x => ENNReal.ofReal (Real.sqrt (Q k x)) := by
        funext x; rw [mul_one]
      have h2 : (fun x => ENNReal.ofReal (Real.sqrt (Q k x) ^ 2)) =
          fun x => ENNReal.ofReal (Q k x) := by
        funext x; rw [Real.sq_sqrt (hQ_nonneg k x)]
      have h3 : (∫⁻ x, ENNReal.ofReal ((1 : ℝ) ^ 2) ∂μ) = 1 := by
        simp
      rw [h1, h2, h3] at hCS
      have hCS' : ∫⁻ x, ENNReal.ofReal (Real.sqrt (Q k x)) ∂μ ≤
          (∫⁻ x, ENNReal.ofReal (Q k x) ∂μ) ^ (1 / 2 : ℝ) := by
        simpa using hCS
      have hsqrtQ : (∫⁻ x, ENNReal.ofReal (Q k x) ∂μ) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (A ^ 2 * L / Real.sqrt ((2 : ℝ) ^ (k + 1))) := by
        refine le_trans (ENNReal.rpow_le_rpow (hQ_bound k) (by norm_num)) ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        congr 1
        rw [← Real.sqrt_eq_rpow]
        have harg : A ^ 4 * L ^ 2 / (2 : ℝ) ^ (k + 1) =
            (A ^ 2 * L) ^ 2 / (2 : ℝ) ^ (k + 1) := by ring
        rw [harg, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hleB : A ^ 2 * L / Real.sqrt ((2 : ℝ) ^ (k + 1)) ≤ (B k) ^ 2 := by
        have hA2L : 0 ≤ A ^ 2 * L := by positivity
        have hBsq : (B k) ^ 2 = A ^ 2 * L * (36 / 49 : ℝ) ^ (k + 1) := by
          dsimp [B]
          rw [mul_pow, mul_pow, Real.sq_sqrt hL.le]
          have hc : ((6 / 7 : ℝ) ^ (k + 1)) ^ 2 = (36 / 49 : ℝ) ^ (k + 1) := by
            rw [← pow_mul, show (k + 1) * 2 = 2 * (k + 1) by ring, pow_mul]
            norm_num
          rw [hc]
        rw [hBsq]
        have hsq2 : Real.sqrt ((2 : ℝ) ^ (k + 1)) = (Real.sqrt 2) ^ (k + 1) :=
          (sqrt_pow_eq (by norm_num : (0 : ℝ) ≤ 2) (k + 1)).symm
        have hsqrt2 : (49 / 36 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]
          norm_num
        have hpow : (49 / 36 : ℝ) ^ (k + 1) ≤ (Real.sqrt 2) ^ (k + 1) :=
          pow_le_pow_left₀ (by norm_num) hsqrt2 _
        have hpos49 : (0 : ℝ) < (49 / 36 : ℝ) ^ (k + 1) := by positivity
        rw [hsq2]
        calc A ^ 2 * L / (Real.sqrt 2) ^ (k + 1)
            ≤ A ^ 2 * L / (49 / 36 : ℝ) ^ (k + 1) := by
              apply div_le_div_of_nonneg_left hA2L hpos49 hpow
          _ = A ^ 2 * L * (36 / 49 : ℝ) ^ (k + 1) := by
              have hrecip : (36 / 49 : ℝ) ^ (k + 1) * (49 / 36 : ℝ) ^ (k + 1) = 1 := by
                rw [← mul_pow]; norm_num
              have hval : (36 / 49 : ℝ) ^ (k + 1) = 1 / (49 / 36 : ℝ) ^ (k + 1) := by
                rw [eq_div_iff (by positivity)]; exact hrecip
              rw [hval, mul_one_div]
      calc ∫⁻ x, ENNReal.ofReal (Real.sqrt (Q k x)) ∂μ
          ≤ (∫⁻ x, ENNReal.ofReal (Q k x) ∂μ) ^ (1 / 2 : ℝ) := hCS'
        _ ≤ ENNReal.ofReal (A ^ 2 * L / Real.sqrt ((2 : ℝ) ^ (k + 1))) := hsqrtQ
        _ ≤ ENNReal.ofReal ((B k) ^ 2) := ENNReal.ofReal_le_ofReal hleB
    -- dyadic step bound
    have hstep : ∀ (k : ℕ) (x : X) (t : ℝ), t ∈ Set.Icc s T →
        |E x (dyadApprox L s (k + 1) t) - E x (dyadApprox L s k t)| ≤ 2 * R k x := by
      intro k x t ht
      have hst : s ≤ t := ht.1
      have htT : t ≤ s + L := by rw [hT_eq]; exact ht.2
      set j : ℕ := dyadIdx L s t k
      set j' : ℕ := dyadIdx L s t (k + 1)
      have hle2 : j' ≤ 2 * j + 2 := dyadIdx_succ_le_two_mul_add_two hL hst k
      have hge2 : 2 * j ≤ j' := dyadIdx_double_le hL hst k
      have hj'le : j' ≤ 2 ^ (k + 1) := dyadIdx_le_pow L s t (k + 1)
      set m : ℕ := j' - 2 * j
      have hm_le : m ≤ 2 := by omega
      have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      have hstep_eq := dyadApprox_succ_step hL hst k
      have hstep' : dyadApprox L s (k + 1) t = dyadApprox L s k t + (m : ℝ) * h k := by
        rw [hstep_eq]
      have hak : dyadApprox L s k t = s + ((2 * j : ℕ) : ℝ) * h k := by
        show s + (j : ℝ) * dyadLen L k = s + ((2 * j : ℕ) : ℝ) * h k
        congr 1
        have hk2 : dyadLen L k = 2 * h k := by
          unfold h dyadLen
          rw [show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by rw [pow_succ]; ring]
          field_simp
        rw [hk2]
        push_cast
        ring
      rcases hm_cases with hm0 | hm1 | hm2
      · rw [hstep', hm0, Nat.cast_zero, zero_mul, add_zero, sub_self, abs_zero]
        have : 0 ≤ R k x := hR_nonneg k x
        linarith
      · have hjlt : 2 * j < 2 ^ (k + 1) := by omega
        have hval : dyadApprox L s (k + 1) t = s + (((2 * j : ℕ) : ℝ) + 1) * h k := by
          rw [hstep', hm1, hak, Nat.cast_one, one_mul]
          push_cast
          ring
        rw [hval, hak]
        have hb := hinc_le_R k ⟨2 * j, hjlt⟩ x
        have heq : E x (s + (((2 * j : ℕ) : ℝ) + 1) * h k) - E x (s + ((2 * j : ℕ) : ℝ) * h k) =
            inc k ⟨2 * j, hjlt⟩ x := by
          simp [inc]
        rw [heq]
        have := hR_nonneg k x
        linarith
      · have hjlt : 2 * j < 2 ^ (k + 1) := by omega
        have hjlt1 : 2 * j + 1 < 2 ^ (k + 1) := by omega
        have hval : dyadApprox L s (k + 1) t = s + (((2 * j : ℕ) : ℝ) + 2) * h k := by
          rw [hstep', hm2, hak]
          push_cast
          ring
        have hsplit : E x (s + (((2 * j : ℕ) : ℝ) + 2) * h k) -
              E x (s + ((2 * j : ℕ) : ℝ) * h k) =
            (E x (s + (((2 * j : ℕ) : ℝ) + 1) * h k) -
              E x (s + ((2 * j : ℕ) : ℝ) * h k)) +
            (E x (s + (((2 * j : ℕ) : ℝ) + 2) * h k) -
              E x (s + (((2 * j : ℕ) : ℝ) + 1) * h k)) := by ring
        rw [hval, hak, hsplit]
        have hb1 := hinc_le_R k ⟨2 * j, hjlt⟩ x
        have hb2 := hinc_le_R k ⟨2 * j + 1, hjlt1⟩ x
        have heq1 : E x (s + (((2 * j : ℕ) : ℝ) + 1) * h k) -
              E x (s + ((2 * j : ℕ) : ℝ) * h k) = inc k ⟨2 * j, hjlt⟩ x := by
          simp [inc]
        have heq2 : E x (s + (((2 * j : ℕ) : ℝ) + 2) * h k) -
              E x (s + (((2 * j : ℕ) : ℝ) + 1) * h k) = inc k ⟨2 * j + 1, hjlt1⟩ x := by
          simp [inc]
          push_cast
          ring_nf
        rw [heq1, heq2]
        calc |inc k ⟨2 * j, hjlt⟩ x + inc k ⟨2 * j + 1, hjlt1⟩ x|
            ≤ |inc k ⟨2 * j, hjlt⟩ x| + |inc k ⟨2 * j + 1, hjlt1⟩ x| := abs_add_le _ _
          _ ≤ R k x + R k x := add_le_add hb1 hb2
          _ = 2 * R k x := by ring
    -- measurability
    have hQ_meas : ∀ k : ℕ, Measurable (fun x => Q k x) := by
      intro k
      exact Finset.measurable_sum _ (fun j _ => (hinc_meas k j).pow_const 4)
    have hR_meas : ∀ k : ℕ, Measurable (fun x => R k x) := by
      intro k
      exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ))).measurable.comp
        (hQ_meas k)
    let S : ℕ → X → ℝ := fun K x => ∑ k ∈ Finset.range K, 2 * R k x
    have hS_meas : ∀ K, Measurable (fun x => S K x) := by
      intro K
      exact Finset.measurable_sum _ (fun k _ => (hR_meas k).const_mul 2)
    have hS_nonneg : ∀ K x, 0 ≤ S K x := by
      intro K x
      exact Finset.sum_nonneg (fun k _ => mul_nonneg (by norm_num) (hR_nonneg k x))
    -- dyadic telescoping pointwise bound
    have htel : ∀ (K : ℕ) (x : X) (t : ℝ), t ∈ Set.Icc s T →
        |E x (dyadApprox L s K t)| ≤ S K x := by
      intro K
      induction K with
      | zero =>
        intro x t ht
        have h0 : dyadApprox L s 0 t = s := dyadApprox_zero L s t
        rw [h0, hzero x, abs_zero]
        simp [S]
      | succ K ih =>
        intro x t ht
        have h1 := ih x t ht
        have h2 := hstep K x t ht
        calc |E x (dyadApprox L s (K + 1) t)|
            ≤ |E x (dyadApprox L s K t)| +
                |E x (dyadApprox L s (K + 1) t) - E x (dyadApprox L s K t)| := by
              have := abs_add_le (E x (dyadApprox L s K t))
                (E x (dyadApprox L s (K + 1) t) - E x (dyadApprox L s K t))
              have heq : E x (dyadApprox L s K t) +
                  (E x (dyadApprox L s (K + 1) t) - E x (dyadApprox L s K t)) =
                  E x (dyadApprox L s (K + 1) t) := by ring
              rwa [heq] at this
          _ ≤ S K x + 2 * R K x := add_le_add h1 h2
          _ = S (K + 1) x := by
              simp only [S, Finset.sum_range_succ]
    -- pointwise bound at each fixed time
    have hbound_t : ∀ (x : X) (t : ℝ), t ∈ Set.Icc s T →
        ENNReal.ofReal |E x t| ≤ ⨆ K : ℕ, ENNReal.ofReal (S K x) := by
      intro x t ht
      have ht' : t ∈ Set.Icc s (s + L) := ⟨ht.1, by rw [hT_eq]; exact ht.2⟩
      have hst : s ≤ t := ht.1
      have htend : Tendsto (fun K : ℕ => E x (dyadApprox L s K t)) atTop (𝓝 (E x t)) := by
        have hat : Tendsto (fun k : ℕ => dyadApprox L s k t) atTop (𝓝 t) :=
          dyadApprox_tendsto hL hst ht'.2
        have hamem : ∀ᶠ k : ℕ in atTop, dyadApprox L s k t ∈ Set.Icc s (s + L) :=
          Filter.Eventually.of_forall (fun k =>
            ⟨dyadApprox_ge hL.le s t k, dyadApprox_le_top hL hst ht'.2 k⟩)
        have hatw : Tendsto (fun k : ℕ => dyadApprox L s k t) atTop
            (𝓝[Set.Icc s (s + L)] t) :=
          tendsto_nhdsWithin_iff.mpr ⟨hat, hamem⟩
        have hcont_at : ContinuousWithinAt (fun u => E x u) (Set.Icc s (s + L)) t :=
          (hcont x).mono (by rw [hT_eq]) |>.continuousWithinAt ht'
        exact hcont_at.tendsto.comp hatw
      have hlim : Tendsto (fun K : ℕ => ENNReal.ofReal |E x (dyadApprox L s K t)|) atTop
          (𝓝 (ENNReal.ofReal |E x t|)) := ENNReal.tendsto_ofReal htend.abs
      refine le_of_tendsto hlim ?_
      exact Filter.Eventually.of_forall fun K =>
        le_trans (ENNReal.ofReal_le_ofReal (htel K x t ht))
          (le_iSup (fun K : ℕ => ENNReal.ofReal (S K x)) K)
    have hTsup_le : ∀ x : X, sSup (Set.range fun t : Set.Icc s T =>
        ENNReal.ofReal |E x t.1|) ≤ ⨆ K : ℕ, ENNReal.ofReal (S K x) := by
      intro x
      apply sSup_le
      rintro _ ⟨t, rfl⟩
      exact hbound_t x t.1 t.2
    have hmono : Monotone (fun K : ℕ => fun x : X => (ENNReal.ofReal (S K x)) ^ 2) := by
      intro K L hKL x
      apply pow_le_pow_left₀ bot_le
      apply ENNReal.ofReal_le_ofReal
      dsimp [S]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKL) ?_
      intro k _ _
      exact mul_nonneg (by norm_num) (hR_nonneg k x)
    have hsup_meas : ∀ K : ℕ, Measurable (fun x : X => (ENNReal.ofReal (S K x)) ^ 2) := by
      intro K
      exact (ENNReal.measurable_ofReal.comp (hS_meas K)).pow_const 2
    -- uniform `L²` bound at each level
    have hKbound : ∀ K : ℕ,
        ∫⁻ x, (ENNReal.ofReal (S K x)) ^ 2 ∂μ ≤
          ENNReal.ofReal (256 * A ^ 2 * L) := by
      intro K
      have hfin : ∀ x, S K x = ∑ i : Fin K, 2 * R i.1 x := by
        intro x
        simp only [S]
        exact (Fin.sum_univ_eq_sum_range (fun k => 2 * R k x) K).symm
      have hf0 : ∀ (i : Fin K) (x : X), 0 ≤ 2 * R i.1 x :=
        fun i x => mul_nonneg (by norm_num) (hR_nonneg i.1 x)
      have hfm : ∀ i : Fin K, AEMeasurable (fun x => 2 * R i.1 x) μ :=
        fun i => ((hR_meas i.1).const_mul 2).aemeasurable
      have hB0 : ∀ i : Fin K, 0 ≤ 2 * B i.1 := fun i => by
        exact mul_nonneg (by norm_num) (hB_nonneg i.1)
      have hF : ∀ i : Fin K,
          ∫⁻ x, ENNReal.ofReal ((2 * R i.1 x) ^ 2) ∂μ ≤
            ENNReal.ofReal ((2 * B i.1) ^ 2) := by
        intro i
        have hpt : ∀ x, ENNReal.ofReal ((2 * R i.1 x) ^ 2) =
            ENNReal.ofReal (4 : ℝ) * ENNReal.ofReal ((R i.1 x) ^ 2) := by
          intro x
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
          congr 1
          ring
        calc ∫⁻ x, ENNReal.ofReal ((2 * R i.1 x) ^ 2) ∂μ
            = ∫⁻ x, ENNReal.ofReal (4 : ℝ) * ENNReal.ofReal ((R i.1 x) ^ 2) ∂μ := by
              simp_rw [hpt]
          _ = ENNReal.ofReal (4 : ℝ) * ∫⁻ x, ENNReal.ofReal ((R i.1 x) ^ 2) ∂μ := by
              rw [lintegral_const_mul' _ _ (by simp)]
          _ ≤ ENNReal.ofReal (4 : ℝ) * ENNReal.ofReal ((B i.1) ^ 2) := by
              gcongr
              exact hR2_bound i.1
          _ = ENNReal.ofReal ((2 * B i.1) ^ 2) := by
              rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
              congr 1
              ring
      have hsum := lintegral_sum_sq_le (μ := μ)
        (fun (i : Fin K) (x : X) => 2 * R i.1 x) hf0 hfm
        (fun i : Fin K => 2 * B i.1) hB0 hF
      have hsumB : ∑ i : Fin K, 2 * B i.1 ≤ 12 * A * Real.sqrt L := by
        rw [Fin.sum_univ_eq_sum_range (fun k => 2 * B k) K]
        have hg := geom_partial_sum_le (x := (6 / 7 : ℝ)) (by norm_num) (by norm_num) K
        have hg6 : ∑ k ∈ Finset.range K, (6 / 7 : ℝ) ^ (k + 1) ≤ 6 := by
          refine le_trans hg ?_
          norm_num
        calc ∑ k ∈ Finset.range K, 2 * B k
            = 2 * A * Real.sqrt L * ∑ k ∈ Finset.range K, (6 / 7 : ℝ) ^ (k + 1) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              simp only [B]
              ring
          _ ≤ 2 * A * Real.sqrt L * 6 := by
              apply mul_le_mul_of_nonneg_left hg6
              exact mul_nonneg (mul_nonneg (by norm_num) hA) (Real.sqrt_nonneg L)
          _ = 12 * A * Real.sqrt L := by ring
      have hKbound' : ∫⁻ x, ENNReal.ofReal ((S K x) ^ 2) ∂μ ≤
          ENNReal.ofReal ((12 * A * Real.sqrt L) ^ 2) := by
        have hfun : (fun x => ENNReal.ofReal ((S K x) ^ 2)) =
            fun x => ENNReal.ofReal ((∑ i : Fin K, 2 * R i.1 x) ^ 2) := by
          funext x
          rw [hfin x]
        rw [hfun]
        refine le_trans hsum ?_
        apply ENNReal.ofReal_le_ofReal
        have hnn : 0 ≤ ∑ i : Fin K, 2 * B i.1 := Finset.sum_nonneg (fun i _ => hB0 i)
        have := pow_le_pow_left₀ hnn hsumB 2
        linarith [this]
      have hsqeq : (fun x => (ENNReal.ofReal (S K x)) ^ 2) =
          fun x => ENNReal.ofReal ((S K x) ^ 2) := by
        funext x
        rw [← ENNReal.ofReal_pow (hS_nonneg K x)]
      rw [hsqeq]
      refine le_trans hKbound' ?_
      apply ENNReal.ofReal_le_ofReal
      have hA2L : 0 ≤ A ^ 2 * L := by positivity
      have h144 : (12 * A * Real.sqrt L) ^ 2 = 144 * A ^ 2 * L := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hL.le]; ring
      rw [h144]
      nlinarith
    -- assemble
    calc ∫⁻ x, (sSup (Set.range fun t : Set.Icc s T => ENNReal.ofReal |E x t.1|)) ^ 2 ∂μ
        ≤ ∫⁻ x, (⨆ K : ℕ, ENNReal.ofReal (S K x)) ^ 2 ∂μ := by
          apply lintegral_mono
          intro x
          exact pow_le_pow_left₀ bot_le (hTsup_le x) 2
      _ = ∫⁻ x, ⨆ K : ℕ, (ENNReal.ofReal (S K x)) ^ 2 ∂μ := by
          simp_rw [ENNReal.iSup_pow]
      _ = ⨆ K : ℕ, ∫⁻ x, (ENNReal.ofReal (S K x)) ^ 2 ∂μ :=
          lintegral_iSup hsup_meas hmono
      _ ≤ ENNReal.ofReal (256 * A ^ 2 * L) := iSup_le hKbound
      _ = ENNReal.ofReal (256 * A ^ 2 * (T - s)) := by rw [hLdef]
  · -- degenerate window
    subst heq
    have hsup0 : ∀ x, sSup (Set.range fun t : Set.Icc s s =>
        ENNReal.ofReal |E x t.1|) = 0 := by
      intro x
      have hrange : (Set.range fun t : Set.Icc s s => ENNReal.ofReal |E x t.1|) =
          {ENNReal.ofReal |E x s|} := by
        ext y
        constructor
        · rintro ⟨t, rfl⟩
          have ht : t.1 = s := by
            have := t.2; exact le_antisymm this.2 this.1
          simp [ht]
        · intro hy
          rw [Set.mem_singleton_iff] at hy
          exact ⟨⟨s, le_rfl, le_rfl⟩, by simp [hy]⟩
      rw [hrange, hzero x]
      simp
    have : (fun x => (sSup (Set.range fun t : Set.Icc s s =>
        ENNReal.ofReal |E x t.1|)) ^ 2) = fun _ => (0 : ℝ≥0∞) := by
      funext x; rw [hsup0 x]; simp
    rw [this, lintegral_zero]
    simp

end Chain

end RieszChaos.ProofsB.M2L4

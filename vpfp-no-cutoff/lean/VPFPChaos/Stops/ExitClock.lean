module

public import VPFPChaos.Stops.ExitTools
public import VPFPChaos.Stops.Reductions
public import VPFPChaos.Stops.Potential

/-! # The clock exit estimate (Section 5, `exit_clock`)

The clock mass is bounded by the sum over pairs `i < j` of the pair estimates
`E[Cs U_ij 1_{r_ij ≤ R}]` (`clock_pair_reduction`). Each pair is bounded by the dual free estimate
with the potential factor `exp(l0 B/256)` (`pair_bound`), and the pair integral gives the power
`N^{-1} R^{509/256}` with `R = N^{-13/20}`. With `N^{2/256}` from the potential and `N^2` pairs the
total exponent is `2 - 1 - (13/20)(509/256) + 2/256 ≈ -0.2846 ≤ -1/4`.

The potential bound on `𝒜_2` is taken as a hypothesis `hpot` (the input `potential_on_Aset`). -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Stops

variable {I : Interaction}

/-- The exponent of `N` in the bound of one pair, before summing over pairs:
`-1` from `(N^{-p})^{255/256}`, `2/256` from the potential, `-(13/20)(509/256)` from `R^{509/256}`. -/
noncomputable def pairExp : ℝ := -1 + 2 / 256 - 6617 / 5120

/-- The constant of one pair (independent of `N`). -/
noncomputable def pairPrefactor (C0 l0 Cg Cs0 : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (C0 ^ 2) ^ (1 / 256 : ℝ) * ENNReal.ofReal (Real.exp (4 * l0 * Cg / 256)) *
    ENNReal.ofReal Cs0 * ((pairConst l0) ^ (255 / 256 : ℝ) *
      (∫⁻ z : Pos, radPow (256 / 255) 1 z) ^ (255 / 256 : ℝ))

/-- The potential factor: `exp(l0 B/256) ≤ e^{4 l0 Cg/256} N^{2/256}` for `2c l0 ≤ 1`. -/
theorem exp_potential_bound (l0 c Cg ε : ℝ) (N : ℕ) (hl0 : 0 < l0) (h2c : 2 * c * l0 ≤ 1)
    (hCg : 0 ≤ Cg) (hN : 1 ≤ N) :
    Real.exp (l0 * max (4 * ((if ε = 1 then 0 else c * Lg N) + Cg / N)) 0 / 256) ≤
      Real.exp (4 * l0 * Cg / 256) * (N : ℝ) ^ (2 / 256 : ℝ) := by
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hLg : 0 ≤ Lg N := Real.log_nonneg hN0
  have hdiv : Cg / (N : ℝ) ≤ Cg := div_le_self hCg hN0
  have hkey : l0 * max (4 * ((if ε = 1 then 0 else c * Lg N) + Cg / N)) 0 ≤
      2 * Lg N + 4 * l0 * Cg := by
    rcases le_total (4 * ((if ε = 1 then 0 else c * Lg N) + Cg / N)) 0 with h | h
    · rw [max_eq_right h, mul_zero]
      nlinarith [mul_nonneg hl0.le hCg]
    · rw [max_eq_left h]
      have hd2 : l0 * (Cg / N) ≤ l0 * Cg := mul_le_mul_of_nonneg_left hdiv hl0.le
      split_ifs at h ⊢ with hε
      · nlinarith
      · have h4 : 4 * c * l0 ≤ 2 := by linarith
        have hcL : 4 * c * l0 * Lg N ≤ 2 * Lg N := mul_le_mul_of_nonneg_right h4 hLg
        have e1 : l0 * (4 * (c * Lg N + Cg / N)) = 4 * c * l0 * Lg N + 4 * (l0 * (Cg / N)) := by
          ring
        rw [e1]
        linarith
  have hexp : Real.exp (l0 * max (4 * ((if ε = 1 then 0 else c * Lg N) + Cg / N)) 0 / 256) ≤
      Real.exp ((2 * Lg N + 4 * l0 * Cg) / 256) :=
    Real.exp_le_exp.2 (by linarith [hkey])
  have hsplit : Real.exp ((2 * Lg N + 4 * l0 * Cg) / 256) =
      Real.exp (4 * l0 * Cg / 256) * Real.exp (Lg N * (2 / 256)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpow : (N : ℝ) ^ (2 / 256 : ℝ) = Real.exp (Lg N * (2 / 256)) := by
    rw [Real.rpow_def_of_pos hNpos]
    rfl
  rw [hpow]
  exact hexp.trans (le_of_eq hsplit)

/-- The power of the constants: `(S (K (R Y)))^q` splits, and the real powers combine. -/
theorem pair_power_split (S K R Y : ℝ≥0∞) (q : ℝ) (hq : 0 ≤ q) :
    (S * (K * (R * Y))) ^ q = S ^ q * K ^ q * R ^ q * Y ^ q := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.mul_rpow_of_nonneg _ _ hq,
    ENNReal.mul_rpow_of_nonneg _ _ hq]
  ring

/-- **One pair.** The pair estimate `E[Cs U_ij 1_{r_ij ≤ R}]` for an injective pair of labels is
bounded by `pairPrefactor · N^{pairExp}` (`N ≥ 2`, `R = N^{-13/20}`). -/
theorem pair_exp_bound (D : ExitData I) (Cg : ℝ) (hCg : 0 ≤ Cg) (Cs0 : ℝ) (hCs0 : D.Cs ≤ Cs0)
    (hpot : ∀ (N : ℕ) [NeZero N], 2 ≤ N → ∀ (A : ℝ) (k : ℕ) (z : Fin k → Phase),
      z ∈ Aset I.ε I.geom N A k →
        -(2 / (N : ℝ)) * ∑ i, ∑ j, (if i < j then I.g ((z i).1 - (z j).1) else 0) ≤
          (k : ℝ) ^ 2 * ((if I.ε = 1 then 0 else I.c * Lg N) + Cg / N))
    (ι : Fin 2 → Fin D.N) (hι : Function.Injective ι) {t : ℝ≥0} (ht : t ≤ D.T) (hN : 2 ≤ D.N) :
    D.E t (fun z => pairKern I.geom D.N D.Cs (fun l => z (ι l))) ≤
      pairPrefactor D.C0 D.l0 Cg Cs0 * ENNReal.ofReal ((D.N : ℝ) ^ pairExp) := by
  haveI : NeZero D.N := ⟨by omega⟩
  have hN0 : (0 : ℝ) < D.N := by exact_mod_cast (by omega : 0 < D.N)
  have hB0 : 0 ≤ max (4 * ((if I.ε = 1 then 0 else I.c * Lg D.N) + Cg / D.N)) 0 := le_max_right _ _
  have hB : ∀ z ∈ Aset I.ε I.geom D.N D.A 2,
      -(2 / (D.N : ℝ)) * ∑ i, ∑ j, (if i < j then I.g ((z i).1 - (z j).1) else 0) ≤
        max (4 * ((if I.ε = 1 then 0 else I.c * Lg D.N) + Cg / D.N)) 0 := by
    intro z hz
    have h := hpot D.N hN D.A 2 z hz
    have h4 : ((2 : ℕ) : ℝ) ^ 2 = 4 := by norm_num
    rw [h4] at h
    exact h.trans (le_max_left _ _)
  refine (pair_bound D ι hι ht hN _ hB0 hB).trans ?_
  have hexp := exp_potential_bound D.l0 I.c Cg I.ε D.N D.hl0 D.h2c hCg (by omega)
  have hRpos : 0 < Rr D.N := by
    unfold Rr
    exact Real.rpow_pos_of_pos hN0 _
  have hint : ∫⁻ z : Pos, radCut (Rr D.N) ‖z‖ =
      ENNReal.ofReal ((Rr D.N) ^ (3 - 256 / 255 : ℝ)) * ∫⁻ z : Pos, radPow (256 / 255) 1 z :=
    radPow_lintegral_scale hRpos
  rw [hint, pair_power_split _ _ _ _ (255 / 256) (by norm_num)]
  have hexpE : ENNReal.ofReal (Real.exp (D.l0 * max (4 * ((if I.ε = 1 then 0 else I.c * Lg D.N) + Cg / D.N)) 0 / 256))
      ≤ ENNReal.ofReal (Real.exp (4 * D.l0 * Cg / 256)) * ENNReal.ofReal ((D.N : ℝ) ^ (2 / 256 : ℝ)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal hexp
  have hCsE : ENNReal.ofReal D.Cs ≤ ENNReal.ofReal Cs0 := ENNReal.ofReal_le_ofReal hCs0
  have hS : (ENNReal.ofReal (D.Cs ^ (256 / 255 : ℝ) * (D.N : ℝ) ^ (-(256 / 255 : ℝ)))) ^ (255 / 256 : ℝ) =
      ENNReal.ofReal D.Cs * ENNReal.ofReal ((D.N : ℝ) ^ (-1 : ℝ)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg D.hCs _) (Real.rpow_nonneg hN0.le _))
      (by norm_num), ← ENNReal.ofReal_mul D.hCs]
    congr 1
    rw [Real.mul_rpow (Real.rpow_nonneg D.hCs _) (Real.rpow_nonneg hN0.le _),
      ← Real.rpow_mul D.hCs, ← Real.rpow_mul hN0.le]
    norm_num
  have hR : (ENNReal.ofReal ((Rr D.N) ^ (3 - 256 / 255 : ℝ))) ^ (255 / 256 : ℝ) =
      ENNReal.ofReal ((D.N : ℝ) ^ (-(6617 / 5120 : ℝ))) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hRpos.le _) (by norm_num)]
    congr 1
    unfold Rr
    rw [← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le]
    norm_num
  have hfin : ENNReal.ofReal ((D.N : ℝ) ^ (-1 : ℝ)) * ENNReal.ofReal ((D.N : ℝ) ^ (2 / 256 : ℝ)) *
      ENNReal.ofReal ((D.N : ℝ) ^ (-(6617 / 5120 : ℝ))) = ENNReal.ofReal ((D.N : ℝ) ^ pairExp) := by
    have h1 : (0 : ℝ) ≤ (D.N : ℝ) ^ (-1 : ℝ) := Real.rpow_nonneg hN0.le _
    have h2 : (0 : ℝ) ≤ (D.N : ℝ) ^ (2 / 256 : ℝ) := Real.rpow_nonneg hN0.le _
    have h3 : (0 : ℝ) ≤ (D.N : ℝ) ^ (-(6617 / 5120 : ℝ)) := Real.rpow_nonneg hN0.le _
    rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul (mul_nonneg h1 h2),
      ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    congr 2
  rw [hS, hR]
  calc ENNReal.ofReal (D.C0 ^ 2) ^ (1 / 256 : ℝ) *
        ENNReal.ofReal (Real.exp (D.l0 * max (4 * ((if I.ε = 1 then 0 else I.c * Lg D.N) + Cg / D.N)) 0 / 256)) *
        (ENNReal.ofReal D.Cs * ENNReal.ofReal ((D.N : ℝ) ^ (-1 : ℝ)) * pairConst D.l0 ^ (255 / 256 : ℝ) *
          ENNReal.ofReal ((D.N : ℝ) ^ (-(6617 / 5120 : ℝ))) *
          (∫⁻ z : Pos, radPow (256 / 255) 1 z) ^ (255 / 256 : ℝ))
      ≤ ENNReal.ofReal (D.C0 ^ 2) ^ (1 / 256 : ℝ) *
        (ENNReal.ofReal (Real.exp (4 * D.l0 * Cg / 256)) * ENNReal.ofReal ((D.N : ℝ) ^ (2 / 256 : ℝ))) *
        (ENNReal.ofReal D.Cs * ENNReal.ofReal ((D.N : ℝ) ^ (-1 : ℝ)) * pairConst D.l0 ^ (255 / 256 : ℝ) *
          ENNReal.ofReal ((D.N : ℝ) ^ (-(6617 / 5120 : ℝ))) *
          (∫⁻ z : Pos, radPow (256 / 255) 1 z) ^ (255 / 256 : ℝ)) := by
        gcongr
    _ ≤ ENNReal.ofReal (D.C0 ^ 2) ^ (1 / 256 : ℝ) *
        (ENNReal.ofReal (Real.exp (4 * D.l0 * Cg / 256)) * ENNReal.ofReal ((D.N : ℝ) ^ (2 / 256 : ℝ))) *
        (ENNReal.ofReal Cs0 * ENNReal.ofReal ((D.N : ℝ) ^ (-1 : ℝ)) * pairConst D.l0 ^ (255 / 256 : ℝ) *
          ENNReal.ofReal ((D.N : ℝ) ^ (-(6617 / 5120 : ℝ))) *
          (∫⁻ z : Pos, radPow (256 / 255) 1 z) ^ (255 / 256 : ℝ)) := by
        gcongr
    _ = pairPrefactor D.C0 D.l0 Cg Cs0 * (ENNReal.ofReal ((D.N : ℝ) ^ (-1 : ℝ)) *
          ENNReal.ofReal ((D.N : ℝ) ^ (2 / 256 : ℝ)) * ENNReal.ofReal ((D.N : ℝ) ^ (-(6617 / 5120 : ℝ)))) := by
        unfold pairPrefactor
        ring
    _ = pairPrefactor D.C0 D.l0 Cg Cs0 * ENNReal.ofReal ((D.N : ℝ) ^ pairExp) := by rw [hfin]

/-- The pair constant is finite for `l0 > 0`. -/
theorem pairConst_ne_top {l0 : ℝ} (hl0 : 0 < l0) : pairConst l0 ≠ ⊤ := by
  unfold pairConst
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top omegaWt_lintegral_lt_top.ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top lattice_exp_tsum_lt_top.ne))
    (ENNReal.mul_ne_top (qv_lintegral_lt_top hl0).ne (qv_lintegral_lt_top hl0).ne)

/-- The prefactor of one pair is finite for `l0 > 0`. -/
theorem pairPrefactor_ne_top (C0 l0 Cg Cs0 : ℝ) (hl0 : 0 < l0) :
    pairPrefactor C0 l0 Cg Cs0 ≠ ⊤ := by
  unfold pairPrefactor
  have hR : (∫⁻ z : Pos, radPow (256 / 255) 1 z) ≠ ⊤ := (radPow_lintegral_lt_top (by norm_num)).ne
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (pairConst_ne_top hl0))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hR))

/-- The power `N^2 · N^{pairExp} ≤ N^{-1/4}`. -/
theorem pow_exp_le (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) ^ 2 * (N : ℝ) ^ pairExp ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  rw [← Real.rpow_natCast, ← Real.rpow_add hN0]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by unfold pairExp; norm_num)

/-- **Clock estimate.** The clock mass is at most `C N^{-1/4}` for `N ≥ 2`. -/
theorem exit_clock (l0 C0 : ℝ) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∀ T0 : ℝ≥0, ∀ Cs0 : ℝ, ∃ C : ℝ, ∃ N0 : ℕ, ∀ D : ExitData I, D.α = α → D.Mα = Mα →
      D.Λ = Λ → D.l0 = l0 → D.C0 = C0 → D.T ≤ T0 → D.Cs ≤ Cs0 → N0 ≤ D.N →
      D.clockMass ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(1 / 4 : ℝ))) := by
  intro T0 Cs0
  obtain ⟨Cg, hCg, hpot⟩ := potential_on_Aset (I := I)
  by_cases hl0 : 0 < l0
  · obtain ⟨K, hK⟩ : ∃ K, K = pairPrefactor C0 l0 Cg Cs0 := ⟨_, rfl⟩
    have hKtop : K ≠ ⊤ := by rw [hK]; exact pairPrefactor_ne_top C0 l0 Cg Cs0 hl0
    have hKr : 0 ≤ K.toReal := ENNReal.toReal_nonneg
    refine ⟨K.toReal * (T0 : ℝ), 2, ?_⟩
    intro D _ _ _ hl hC0 hT hCs hN
    have hN1 : 1 ≤ D.N := by omega
    have hN0 : (0 : ℝ) < D.N := by exact_mod_cast (by omega : 0 < D.N)
    -- one pair: the summand is bounded by `ofReal (K.toReal N^{pairExp})`
    have hbound_pair : ∀ t : ℝ≥0, (t : ℝ) ≤ D.T → ∀ i j : Fin D.N,
        (if i < j then D.E t (fun z => ENNReal.ofReal (D.Cs *
          (if rd I.geom (z i).1 (z j).1 ≤ Rr D.N then Uij I.geom D.N (z i).1 (z j).1 else 0)))
          else 0) ≤ ENNReal.ofReal (K.toReal * (D.N : ℝ) ^ pairExp) := by
      intro t ht i j
      split_ifs with hij
      · have hι : Function.Injective (![i, j] : Fin 2 → Fin D.N) := by
          intro a b h
          fin_cases a <;> fin_cases b <;> simp_all
        have h := pair_exp_bound D Cg hCg Cs0 hCs hpot ![i, j] hι ht hN
        rw [hC0, hl, ← hK] at h
        have h' : D.E t (fun z => ENNReal.ofReal (D.Cs *
            (if rd I.geom (z i).1 (z j).1 ≤ Rr D.N then Uij I.geom D.N (z i).1 (z j).1 else 0)))
            ≤ K * ENNReal.ofReal ((D.N : ℝ) ^ pairExp) := h
        exact h'.trans (le_of_eq (by rw [ENNReal.ofReal_mul hKr, ENNReal.ofReal_toReal hKtop]))
      · exact zero_le
    -- the sum over pairs
    have hsum : ∀ t : ℝ≥0, (t : ℝ) ≤ D.T → ∑ i : Fin D.N, ∑ j : Fin D.N,
        (if i < j then D.E t (fun z => ENNReal.ofReal (D.Cs *
          (if rd I.geom (z i).1 (z j).1 ≤ Rr D.N then Uij I.geom D.N (z i).1 (z j).1 else 0)))
          else 0) ≤ ENNReal.ofReal ((D.N : ℝ) ^ 2) * ENNReal.ofReal (K.toReal * (D.N : ℝ) ^ pairExp) := by
      intro t ht
      calc _ ≤ ∑ i : Fin D.N, ∑ j : Fin D.N, ENNReal.ofReal (K.toReal * (D.N : ℝ) ^ pairExp) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hbound_pair t ht i j
        _ = ENNReal.ofReal ((D.N : ℝ) ^ 2) * ENNReal.ofReal (K.toReal * (D.N : ℝ) ^ pairExp) := by
            rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    -- the time integral over `[0, T]`
    have hTime : D.clockMass ≤ ENNReal.ofReal ((D.N : ℝ) ^ 2) *
        ENNReal.ofReal (K.toReal * (D.N : ℝ) ^ pairExp) * ENNReal.ofReal (T0 : ℝ) := by
      refine (clock_pair_reduction D hN).trans
        ((setLIntegral_mono' measurableSet_Icc fun u hu =>
          hsum u.toNNReal (by rw [Real.coe_toNNReal _ hu.1]; exact hu.2)).trans ?_)
      rw [setLIntegral_const, Real.volume_Icc]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (by rw [sub_zero]; exact hT)) zero_le
    refine hTime.trans ?_
    have hM : 0 ≤ K.toReal * (D.N : ℝ) ^ pairExp := mul_nonneg hKr (Real.rpow_nonneg hN0.le _)
    have hNM : 0 ≤ (D.N : ℝ) ^ 2 := by positivity
    rw [← ENNReal.ofReal_mul hNM, ← ENNReal.ofReal_mul (mul_nonneg hNM hM)]
    apply ENNReal.ofReal_le_ofReal
    have hpos : 0 ≤ K.toReal * (T0 : ℝ) := mul_nonneg hKr (NNReal.coe_nonneg T0)
    have key := mul_le_mul_of_nonneg_left (pow_exp_le D.N hN1) hpos
    have e : (D.N : ℝ) ^ 2 * (K.toReal * (D.N : ℝ) ^ pairExp) * (T0 : ℝ) =
        K.toReal * (T0 : ℝ) * ((D.N : ℝ) ^ 2 * (D.N : ℝ) ^ pairExp) := by ring
    rw [e]
    exact key
  · refine ⟨0, 2, ?_⟩
    intro D _ _ _ hl _ _ _ _
    exact absurd (by rw [← hl]; exact D.hl0) hl0

end VPFPChaos.Stops

end

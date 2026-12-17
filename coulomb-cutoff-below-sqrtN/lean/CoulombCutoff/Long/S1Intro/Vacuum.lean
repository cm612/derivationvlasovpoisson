module

public import CoulombCutoff.Long.Statement
public import CoulombCutoff.Long.S2Law.Conventions
public import CoulombCutoff.Long.S2Law.Deduction
public import CoulombCutoff.Long.S1Intro.VacuumAux
public import CoulombCutoff.Long.S1Intro.VacuumEst

/-!
# Theorem 1: the return from the reference density `g` to `f` near vacuum (rev3 §2.3, step 6)

Realises the paragraph "It remains to return to `f_t`, in particular near its zeros" of the proof of
Theorem 1 (rev3 L737-751; node B.1.8, Q9): write `z_i = Z_i(0)`, `y_i(t) = φ_{0,t}(Z_i(t))`. With the
same probability `max_i sup_t |y_i(t) - z_i| ≲_D η` and `min_i a_in(z_i) ≥ N^{-D-2}`
(`a_in = f_in/W`, `∫_{a_in < b} f_in ≤ b`); with `s(D+2) < (1-β)/2`, Lipschitz continuity of `a_in^s` gives
`a_in(y_i(t)) ≳_s a_in(z_i)`, hence
`-C ≤ ∑_i log (g_0/f_in)(y_i(t)) ≤ ∑_i log(1 + C_D/(N a_in(z_i)))`; the exponential of the right-hand
side has expectation `≤ (1 + C_D/N)^N` by independence, so the additional logarithm costs
`O_D(log N)` with the required probability: this proves the likelihood estimate in the presence of
vacuum.

Lean form (`return_from_g_to_f`): given the conclusion of the comparison with `g`
(`eq:max` and `|log(F_N/G_t)| ≤ C_s p` with probability `≥ 1 - C_s N^{-D}`, the first part of
`long_deduction`, B.2.12), the event of Theorem 1 (`eq:max`, positivity of `F_N(t, Z(t))` and
`f_t^{⊗N}(Z(t))`, and `|log(F_N/f_t^{⊗N})| ≤ C N^{α_β + ν}`) has probability `≥ 1 - C N^{-D}`. Here
`g = referenceDensity ϕ Cg W fin φ N`, `p = pLong β κ N`, with `κ < ν` (so `p ≤ N^{α_β + ν}`, L610).

Reading: the hypothesis is the printed "same probability" event for `g` (the `initialLaw`-measure
of its complement is `≤ C_s N^{-D}`), for a given `N`; the conclusion constant `C` depends on `C_s`,
`D, ν` and the data, chosen before the solution, `N`, `K_ε`, `Φ`; the positivity clause is the
D15 reading of "`|log| = +∞` when the denominator vanishes" (Q3).

The marginals (rev3 L746-754, last paragraph of the proof, "condition `F_N(t)` on the set where
its log density relative to `f_t^{⊗N}` is at most `C_T p`"; G39): `tv_of_likelihood` is the
conditioning argument as a lemma. If, at a time `t`, the event `0 < F_N(t, Z(t))`,
`0 < f_t^{⊗N}(Z(t))`, `log(F_N/f_t^{⊗N})(Z(t)) ≤ M` fails with `initialLaw`-(outer) probability
`≤ δ`, then `‖F_N^{(k)}(t) - f_t^{⊗k}‖_TV ≤ C₁ (δ + √(k (M + 2δ)/N))` with an absolute `C₁`
(the conditioned law is exchangeable with relative entropy `≤ M - log(1 - δ)`; entropy
superadditivity on `⌊N/k⌋` blocks and Pinsker; for `δ > 1/2` the bound `‖·‖_TV ≤ 2` is used).
Here `M` is the threshold of the event of Theorem 1, `C N^{α_β + ν}` (the paper's `C_T p`, to
which the vacuum correction `O_D(log N)` of the previous paragraph is added).

Assembly (`long_main_of_pieces`): Theorem 1 (`LongMainStatement`) from Propositions 5 and 6
(`LogCorrectionStatement`, `PathsStatement`), with `κ := min(10^{-5}, ν)/2`, a mollifier `ϕ`
(`exists_isMollifier`) and `C_g` (`exists_mollifierConstant`) chosen inside: the joint density is
Liouville (`law_eq_withDensity_jointDensity`, A.I2.5), the event is `long_deduction` (clause 1)
followed by `return_from_g_to_f`, and `eq:tv` is `tv_of_likelihood` applied to the same event with
`D = 1` (`M = C N^{α_β + ν}`, `δ = C N^{-1}`, so `δ + √(k(M + 2δ)/N) ≲ √k N^{-b_β + ν/2}`,
`long_main_tv_arith`). The assembly is proved from these (sorry'd) pieces.
Auxiliary facts used there and stated here: `IsLongDatum.continuous_fin` (`f_in` is continuous,
from `(f_in/W)^s ∈ C¹` and `W > 0` continuous) and `IsCutoffKernel.nonneg_const` (`C₀ ≥ 0` for
`ε > 0`).

Main declarations: `return_from_g_to_f`, `tv_of_likelihood`, `IsLongDatum.continuous_fin`,
`IsCutoffKernel.nonneg_const`, `long_main_tv_arith`, `long_main_of_pieces`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `p = L^a ≤ N^{α_β + ν}` for `κ < ν` (rev3 L610; B.1.8): `a_0 = 42 α_β`, `a = a_0 + 10 κ`. -/
theorem pLong_le_rpow {β κ ν : ℝ} (hκ : 0 ≤ κ) (hκν : κ < ν) {N : ℕ} (hN : 1 ≤ N) :
    pLong β κ N ≤ (N : ℝ) ^ (alphaBeta β + ν) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : aZero β = 42 * alphaBeta β := by
    unfold aZero aStar yExp alphaBeta
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 42)]
    congr 1 <;> ring
  unfold pLong lScale
  rw [← Real.rpow_mul (by linarith)]
  refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
  unfold aExp
  rw [h0]
  nlinarith

/-- **Vacuum estimate** (rev3 L737-751, the probabilistic core of step 6; B.1.8, Q9; risk H;
new piece). Informal proof: with `z_i = Z_i(0)`, `y_i(t) = φ_{0,t}(Z_i(t))`, on the event that
`max_i sup_t |y_i(t) - z_i| ≤ C_s η` (so `≲ η`) and `min_i a_in(z_i) ≥ N^{-D-2}` (outside mass
`≤ N · N^{-D-2}` since `∫_{a_in < b} f_in ≤ b`), with `s (D + 2) < (1 - β)/2` Lipschitz continuity
of `a_in^s` gives `a_in(y_i(t)) ≳_s a_in(z_i) > 0`, so `F_N(t, Z(t)) > 0`, `f_t(Z_i(t)) = f_in(y_i)
> 0`, and, as `g_t(Z_i(t)) = g_0(y_i)`, `-C ≤ ∑_i log(g_0/f_in)(y_i) ≤ ∑_i log(1 + C_D/(N a_in(z_i)))`
(lower: `g_0 ≥ f_in/(1 + C h)`; upper: `|g_0 - f_in| ≤ C h W`). The exponential of the right-hand
side has expectation `≤ (1 + C_D/N)^N` by independence of the `z_i`, so by Markov the sum is
`≤ C log N ≤ C N^ν` outside mass `≤ N^{-D}`. -/
theorem vacuum_estimate :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ D ν : ℝ, 0 < D → 0 < ν → ∀ Cs : ℝ, ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      initialLaw fin N {Z₀ | (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
            phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) ∧
          ¬ (∀ t ∈ Set.Icc (0 : ℝ) T, 0 < jointDensity Φ fin t (Φ t Z₀) ∧
            0 < ∏ i, f t (Φ t Z₀ i) ∧
            |Real.log (∏ i, referenceDensity ϕ Cg W fin φ N t (Φ t Z₀ i)) -
                Real.log (∏ i, f t (Φ t Z₀ i))| ≤ C * (N : ℝ) ^ (alphaBeta β + ν))} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := by
  intro ω T β c κ W n fin ϕ Cg hdata C₀ D ν hD hν Cs
  have hfin := hdata.datum
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hdata.sign
  have hCg := hdata.mollifierConstant
  have hCg0 : 0 < Cg := hCg.1
  have hβ := hdata.beta_mem
  have hT := hdata.time_pos
  obtain ⟨Cφ, α, hVP⟩ := vp_bounds_long ω hdata.sign T hT W n fin hfin
  set s : ℝ := (1 - β) / (2 * (D + 1)) with hsdef
  have hs0 : 0 < s := by
    rw [hsdef]; apply div_pos <;> linarith [hβ.2]
  have hs1 : s < 1 := by
    rw [hsdef, div_lt_one (by linarith)]; linarith [hβ.1]
  have hss : s * (2 * (D + 1)) = 1 - β := by
    rw [hsdef]; field_simp
  obtain ⟨L, hL0, hL⟩ := vacuum_rpow_ratio_lipschitz hfin hs0 hs1
  set Cφ' : ℝ := max Cφ 0 with hCφ'
  set Cs' : ℝ := max Cs 0 with hCs'
  have hCφ'0 : 0 ≤ Cφ' := le_max_right _ _
  have hCs'0 : 0 ≤ Cs' := le_max_right _ _
  set K0 : ℝ := 2 * (L * (Cφ' * Cs')) + 1 with hK0
  have hK00 : 0 < K0 := by positivity
  set cc : ℝ := (1 / 2 : ℝ) ^ (1 / s) with hcc
  have hcc0 : 0 < cc := by positivity
  set K : ℝ := 2 * Cg / cc with hKdef
  have hK0' : 0 ≤ K := by positivity
  refine ⟨D / ν + K + Cg + K0 ^ (1 / s) + 1, ?_⟩
  intro f φ hsol N hN Kε hK Φ hΦ
  have hf := hsol.solution
  have hf0 := hsol.initial
  have hφ := hsol.characteristic
  have hB := hVP f hf hf0 φ hφ
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hfm : Measurable fin := hfin.contDiff_fin.continuous.measurable
  have hWm : Measurable W := hfin.W_contDiff.continuous.measurable
  set η : ℝ := etaScale β N with hη
  have hη0 : 0 < η := by rw [hη]; unfold etaScale cutoffScale; positivity
  set b : ℝ := (K0 * η) ^ (1 / s) with hb
  have hb0 : 0 < b := by positivity
  have hbs : b ^ s = K0 * η := by
    rw [hb, one_div]; exact Real.rpow_inv_rpow (by positivity) hs0.ne'
  set lam : ℝ := D * Real.log N + K with hlam
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1r
  have hlam0 : 0 ≤ lam := by positivity
  set B1 : Set (Config N) := {Z | ∃ i, fin (Z i) / W (Z i) < b} with hB1
  set B2 : Set (Config N) :=
    {Z | Real.exp lam ≤ ∏ i, (1 + K / N * (W (Z i) / fin (Z i)))} with hB2
  -- the event of the statement lies in `B1 ∪ B2`
  have hsub : {Z₀ : Config N | (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
            phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) ∧
          ¬ (∀ t ∈ Set.Icc (0 : ℝ) T, 0 < jointDensity Φ fin t (Φ t Z₀) ∧
            0 < ∏ i, f t (Φ t Z₀ i) ∧
            |Real.log (∏ i, referenceDensity ϕ Cg W fin φ N t (Φ t Z₀ i)) -
                Real.log (∏ i, f t (Φ t Z₀ i))| ≤
              (D / ν + K + Cg + K0 ^ (1 / s) + 1) * (N : ℝ) ^ (alphaBeta β + ν))} ⊆ B1 ∪ B2 := by
    rintro Z₀ ⟨hd, hneg⟩
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    obtain ⟨hn1, hn2⟩ := hcon
    have hza : ∀ i, b ≤ fin (Z₀ i) / W (Z₀ i) := fun i => by
      by_contra h; exact hn1 ⟨i, lt_of_not_ge h⟩
    have hprod : ∏ i, (1 + K / N * (W (Z₀ i) / fin (Z₀ i))) < Real.exp lam := by
      by_contra h; exact hn2 (le_of_not_gt h)
    apply hneg
    intro t ht
    have ht' : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h0' : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
    set y : Fin N → Phase := fun i => φ 0 t (Φ t Z₀ i) with hy
    -- `y_i` is close to `z_i`
    have hyz : ∀ i, ‖y i - Z₀ i‖ ≤ Cφ' * (Cs' * η) := fun i => by
      have e : φ 0 t (φ t 0 (Z₀ i)) = Z₀ i := by
        rw [IsVlasovCharacteristic.comp hω' hf hφ 0 t 0, hφ.self]
      have h1 := vacuum_flow_lipschitz hB h0' ht' (Φ t Z₀ i) (φ t 0 (Z₀ i))
      rw [e] at h1
      have h2 := (vacuum_norm_sub_le_phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i))).trans (hd i t ht)
      have h3 : Cs * η ≤ Cs' * η := mul_le_mul_of_nonneg_right (le_max_left _ _) hη0.le
      calc ‖y i - Z₀ i‖ ≤ Cφ * ‖Φ t Z₀ i - φ t 0 (Z₀ i)‖ := h1
        _ ≤ Cφ' * ‖Φ t Z₀ i - φ t 0 (Z₀ i)‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ ≤ Cφ' * (Cs' * η) := mul_le_mul_of_nonneg_left (h2.trans h3) hCφ'0
    -- comparison of `a_in(y_i)` with `a_in(z_i)`
    have hcmp : ∀ i, cc * (fin (Z₀ i) / W (Z₀ i)) ≤ fin (y i) / W (y i) := fun i => by
      refine vacuum_ratio_ge_of_rpow_lipschitz (a := fun z => fin z / W z)
        (fun z => div_nonneg (hfin.nonneg z) (hfin.W_pos z).le) hs0 hL hb0 (hza i) ?_
      rw [hbs]
      calc 2 * (L * ‖y i - Z₀ i‖) ≤ 2 * (L * (Cφ' * (Cs' * η))) := by
            gcongr; exact hyz i
        _ ≤ K0 * η := by
            rw [hK0]; nlinarith [mul_nonneg hL0 (mul_nonneg hCφ'0 hCs'0)]
    have hzpos : ∀ i, 0 < fin (Z₀ i) := fun i => by
      have := hb0.trans_le (hza i)
      exact (div_pos_iff_of_pos_right (hfin.W_pos _)).1 this
    have hypos : ∀ i, 0 < fin (y i) := fun i => by
      have h1 : 0 < cc * (fin (Z₀ i) / W (Z₀ i)) :=
        mul_pos hcc0 (div_pos (hzpos i) (hfin.W_pos _))
      exact (div_pos_iff_of_pos_right (hfin.W_pos _)).1 (h1.trans_le (hcmp i))
    have hft : ∀ i, f t (Φ t Z₀ i) = fin (y i) := fun i => by
      rw [← vpSolution_comp_characteristic hω' hf hφ 0 t (Φ t Z₀ i), hf0]
    have hgt : ∀ i, referenceDensity ϕ Cg W fin φ N t (Φ t Z₀ i) =
        initialReference ϕ Cg W fin N (y i) := fun i => rfl
    refine ⟨?_, ?_, ?_⟩
    · have e : jointDensity Φ fin t (Φ t Z₀) = ∏ i, fin (Z₀ i) := by
        unfold jointDensity
        rw [flow_neg_comp (hK.particleField_lipschitz N) ((isParticleFlow_iff_isFlow _ Φ).1 hΦ)]
      rw [e]; exact Finset.prod_pos fun i _ => hzpos i
    · simp_rw [hft]; exact Finset.prod_pos fun i _ => hypos i
    · simp_rw [hgt, hft]
      rw [Real.log_prod (fun i _ =>
          (vacuum_initialReference_pos hCg hfin.W_pos hfin.nonneg hN1 (y i)).ne'),
        Real.log_prod (fun i _ => (hypos i).ne'), ← Finset.sum_sub_distrib]
      set S : ℝ := ∑ i, (Real.log (initialReference ϕ Cg W fin N (y i)) - Real.log (fin (y i)))
        with hS
      have hlow : -Cg ≤ S := by
        have h1 : ∑ _i : Fin N, -(Cg / N) ≤ S := Finset.sum_le_sum fun i _ =>
          (vacuum_log_initialReference_bounds hCg hfin.W_pos hN1 (hypos i)).1
        have e : ∑ _i : Fin N, -(Cg / N) = -Cg := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
        linarith
      have hup : S ≤ lam := by
        have hu : ∀ i, 0 < 1 + K / N * (W (Z₀ i) / fin (Z₀ i)) := fun i => by
          have : 0 ≤ K / N * (W (Z₀ i) / fin (Z₀ i)) :=
            mul_nonneg (by positivity) (div_nonneg (hfin.W_pos _).le (hzpos i).le)
          linarith
        have h1 : S ≤ ∑ i, Real.log (1 + K / N * (W (Z₀ i) / fin (Z₀ i))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (vacuum_log_initialReference_bounds hCg hfin.W_pos hN1 (hypos i)).2.trans ?_
          have hWy := hfin.W_pos (y i)
          have hWz := hfin.W_pos (Z₀ i)
          have hr : W (y i) / fin (y i) ≤ cc⁻¹ * (W (Z₀ i) / fin (Z₀ i)) := by
            rw [← inv_div (fin (y i)) (W (y i)), ← inv_div (fin (Z₀ i)) (W (Z₀ i)), ← mul_inv]
            exact inv_anti₀ (mul_pos hcc0 (div_pos (hzpos i) hWz)) (hcmp i)
          refine Real.log_le_log ?_ ?_
          · have : 0 ≤ 2 * Cg / N * (W (y i) / fin (y i)) :=
              mul_nonneg (by positivity) (div_nonneg hWy.le (hypos i).le)
            linarith
          · have e : K / N * (W (Z₀ i) / fin (Z₀ i)) =
                2 * Cg / N * (cc⁻¹ * (W (Z₀ i) / fin (Z₀ i))) := by
              rw [hKdef]; field_simp
            rw [e]
            gcongr
        rw [← Real.log_prod (fun i _ => (hu i).ne')] at h1
        have h2 := (Real.log_lt_iff_lt_exp (Finset.prod_pos fun i _ => hu i)).2 hprod
        linarith
      have hX1 : (1 : ℝ) ≤ (N : ℝ) ^ (alphaBeta β + ν) := by
        have : 0 ≤ alphaBeta β := le_trans (by linarith [hβ.1]) (le_max_left _ _)
        exact Real.one_le_rpow hN1r (by linarith)
      have hlogle : Real.log N ≤ (N : ℝ) ^ (alphaBeta β + ν) / ν := by
        refine (Real.log_le_rpow_div hN0.le hν).trans ?_
        have : 0 ≤ alphaBeta β := le_trans (by linarith [hβ.1]) (le_max_left _ _)
        gcongr
        linarith
      have hfinal : Cg + lam ≤ (D / ν + K + Cg + K0 ^ (1 / s) + 1) * (N : ℝ) ^ (alphaBeta β + ν) := by
        have hX0 : 0 ≤ (N : ℝ) ^ (alphaBeta β + ν) := by positivity
        have e1 : D * Real.log N ≤ D / ν * (N : ℝ) ^ (alphaBeta β + ν) := by
          calc D * Real.log N ≤ D * ((N : ℝ) ^ (alphaBeta β + ν) / ν) :=
                mul_le_mul_of_nonneg_left hlogle hD.le
            _ = D / ν * (N : ℝ) ^ (alphaBeta β + ν) := by ring
        have e2 : K + Cg ≤ (K + Cg) * (N : ℝ) ^ (alphaBeta β + ν) := by
          nlinarith
        have e3 : 0 ≤ (K0 ^ (1 / s) + 1) * (N : ℝ) ^ (alphaBeta β + ν) := by positivity
        rw [hlam]
        nlinarith
      rw [abs_le]
      constructor <;> linarith
  have hm1 : initialLaw fin N B1 ≤ ENNReal.ofReal (K0 ^ (1 / s) * (N : ℝ) ^ (-D)) := by
    have h := vacuum_initialLaw_exists_ratio_lt_le hWm hfin.W_pos hfin.W_integrable
      hfin.W_integral hfm hfin.nonneg hfin.integrable hfin.integral_eq_one N hb0.le
    refine h.trans (le_of_eq ?_)
    congr 1
    rw [hb, Real.mul_rpow hK00.le hη0.le, ← vacuum_mul_etaScale_rpow hss hs0 hN1]
    ring
  have hm2 : initialLaw fin N B2 ≤ ENNReal.ofReal ((N : ℝ) ^ (-D)) := by
    have h := vacuum_initialLaw_prod_ge_le hWm (fun z => (hfin.W_pos z).le) hfin.W_integrable
      hfin.W_integral hfm hfin.nonneg hfin.integrable hfin.integral_eq_one N hK0' lam
    refine h.trans (le_of_eq ?_)
    congr 1
    rw [Real.rpow_def_of_pos hN0, hlam]
    congr 1; ring
  have hC1 : 0 ≤ K0 ^ (1 / s) := by positivity
  calc _ ≤ initialLaw fin N (B1 ∪ B2) := measure_mono hsub
    _ ≤ initialLaw fin N B1 + initialLaw fin N B2 := measure_union_le _ _
    _ ≤ ENNReal.ofReal (K0 ^ (1 / s) * (N : ℝ) ^ (-D)) + ENNReal.ofReal ((N : ℝ) ^ (-D)) :=
        add_le_add hm1 hm2
    _ = ENNReal.ofReal ((K0 ^ (1 / s) + 1) * (N : ℝ) ^ (-D)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal ((D / ν + K + Cg + K0 ^ (1 / s) + 1) * (N : ℝ) ^ (-D)) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
        have : 0 ≤ D / ν := by positivity
        linarith

/-- **Return from `g` to `f`** (rev3 L737-751, Theorem 1 step 6; B.1.8, Q3, Q9). -/
theorem return_from_g_to_f :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ D ν : ℝ, 0 < D → 0 < ν → κ < ν → ∀ Cs : ℝ, ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      initialLaw fin N {Z₀ | ¬ ((∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
            phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            |logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀| ≤ Cs * pLong β κ N)} ≤
        ENNReal.ofReal (Cs * (N : ℝ) ^ (-D)) →
      initialLaw fin N {Z₀ | ¬ ((∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
            phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ C * etaScale β N) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < jointDensity Φ fin t (Φ t Z₀) ∧
            0 < ∏ i, f t (Φ t Z₀ i) ∧
            |logRatio Φ f fin t Z₀| ≤ C * (N : ℝ) ^ (alphaBeta β + ν))} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := by
  intro ω T β c κ W n fin ϕ Cg hdata C₀ D ν hD hν hκν Cs
  obtain ⟨C₂, hC₂⟩ := vacuum_estimate ω T β c κ W n fin ϕ Cg hdata C₀ D ν hD hν Cs
  set Cs' : ℝ := max Cs 0 with hCs'
  set C₂' : ℝ := max C₂ 0 with hC₂'
  refine ⟨Cs' + C₂', ?_⟩
  intro f φ hsol N hN Kε hK Φ hΦ hg
  set g := referenceDensity ϕ Cg W fin φ N with hgdef
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpν := pLong_le_rpow (β := β) hdata.kappa_mem.1.le hκν hN1
  have hη : 0 ≤ etaScale β N := by unfold etaScale cutoffScale; positivity
  have hX0 : 0 ≤ (N : ℝ) ^ (alphaBeta β + ν) := by positivity
  have hCs'C : Cs ≤ Cs' + C₂' := by
    have := le_max_left Cs 0; have := le_max_right C₂ 0; linarith
  have hC₂C : C₂ ≤ Cs' + C₂' := by
    have := le_max_left C₂ 0; have := le_max_right Cs 0; linarith
  have hV := hC₂ f φ hsol N hN Kε hK Φ hΦ
  set B1 : Set (Config N) := {Z₀ | ¬ ((∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
            phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            |logRatio Φ g fin t Z₀| ≤ Cs * pLong β κ N)} with hB1
  set B2 : Set (Config N) := {Z₀ | (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
            phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) ∧
          ¬ (∀ t ∈ Set.Icc (0 : ℝ) T, 0 < jointDensity Φ fin t (Φ t Z₀) ∧
            0 < ∏ i, f t (Φ t Z₀ i) ∧
            |Real.log (∏ i, g t (Φ t Z₀ i)) - Real.log (∏ i, f t (Φ t Z₀ i))| ≤
              C₂ * (N : ℝ) ^ (alphaBeta β + ν))} with hB2
  have hsub : {Z₀ | ¬ ((∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
            phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ (Cs' + C₂') * etaScale β N) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < jointDensity Φ fin t (Φ t Z₀) ∧
            0 < ∏ i, f t (Φ t Z₀ i) ∧
            |logRatio Φ f fin t Z₀| ≤ (Cs' + C₂') * (N : ℝ) ^ (alphaBeta β + ν))} ⊆ B1 ∪ B2 := by
    intro Z₀ hZ
    by_contra hcon
    rw [Set.mem_union, not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have h1' : (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
            phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) T, |logRatio Φ g fin t Z₀| ≤ Cs * pLong β κ N := by
      by_contra h; exact h1 h
    have h2' : ¬ ¬ (∀ t ∈ Set.Icc (0 : ℝ) T, 0 < jointDensity Φ fin t (Φ t Z₀) ∧
            0 < ∏ i, f t (Φ t Z₀ i) ∧
            |Real.log (∏ i, g t (Φ t Z₀ i)) - Real.log (∏ i, f t (Φ t Z₀ i))| ≤
              C₂ * (N : ℝ) ^ (alphaBeta β + ν)) := fun h => h2 ⟨h1'.1, h⟩
    have hX := not_not.1 h2'
    apply hZ
    refine ⟨fun i t ht => (h1'.1 i t ht).trans (mul_le_mul_of_nonneg_right hCs'C hη),
      fun t ht => ?_⟩
    obtain ⟨hp1, hp2, hp3⟩ := hX t ht
    refine ⟨hp1, hp2, ?_⟩
    have hlg := h1'.2 t ht
    have hdec : logRatio Φ f fin t Z₀ = logRatio Φ g fin t Z₀ +
        (Real.log (∏ i, g t (Φ t Z₀ i)) - Real.log (∏ i, f t (Φ t Z₀ i))) := by
      simp only [logRatio]; ring
    have hpp : 0 ≤ pLong β κ N := by unfold pLong lScale; positivity
    have e1 : Cs * pLong β κ N ≤ Cs' * (N : ℝ) ^ (alphaBeta β + ν) :=
      calc Cs * pLong β κ N ≤ Cs' * pLong β κ N := mul_le_mul_of_nonneg_right (le_max_left _ _) hpp
        _ ≤ Cs' * (N : ℝ) ^ (alphaBeta β + ν) :=
            mul_le_mul_of_nonneg_left hpν (le_max_right _ _)
    have e2 : C₂ * (N : ℝ) ^ (alphaBeta β + ν) ≤ C₂' * (N : ℝ) ^ (alphaBeta β + ν) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hX0
    rw [hdec]
    calc _ ≤ |logRatio Φ g fin t Z₀| +
          |Real.log (∏ i, g t (Φ t Z₀ i)) - Real.log (∏ i, f t (Φ t Z₀ i))| := abs_add_le _ _
      _ ≤ _ := by rw [add_mul]; linarith
  calc _ ≤ initialLaw fin N (B1 ∪ B2) := measure_mono hsub
    _ ≤ initialLaw fin N B1 + initialLaw fin N B2 := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Cs * (N : ℝ) ^ (-D)) + ENNReal.ofReal (C₂ * (N : ℝ) ^ (-D)) :=
        add_le_add hg hV
    _ ≤ ENNReal.ofReal (Cs' * (N : ℝ) ^ (-D)) + ENNReal.ofReal (C₂' * (N : ℝ) ^ (-D)) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_left _ _
    _ = ENNReal.ofReal ((Cs' + C₂') * (N : ℝ) ^ (-D)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]


/-- A datum of `eq:data` is continuous (B.1.8, used for Liouville in `long_main_of_pieces`):
`f_in = W ((f_in/W)^s)^{1/s}` with `(f_in/W)^s ∈ C¹` and `W > 0` continuous. -/
theorem IsLongDatum.continuous_fin {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (h : IsLongDatum W n fin) : Continuous fin := by
  obtain ⟨h1, -, -⟩ := h.holder (1 / 2) (by norm_num) (by norm_num) (1 / 2) (by norm_num)
    (by norm_num)
  have hc : Continuous (fun z => W z * ((fin z / W z) ^ (1 / 2 : ℝ)) ^ 2) :=
    h.W_contDiff.continuous.mul (h1.continuous.pow 2)
  refine hc.congr fun z => ?_
  have hW := h.W_pos z
  have hq : 0 ≤ fin z / W z := div_nonneg (h.nonneg z) hW.le
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq]
  norm_num
  field_simp

/-- The constant of a cutoff kernel is nonnegative (B.1.8): the Lipschitz bound
`‖K_ε x - K_ε y‖ ≤ C₀ ε^{-3} ‖x - y‖` at two distinct points forces `C₀ ≥ 0`. -/
theorem IsCutoffKernel.nonneg_const {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε)
    (h : IsCutoffKernel ω ε C₀ Kε) : 0 ≤ C₀ := by
  by_contra hneg
  have hneg := not_le.1 hneg
  obtain ⟨y, hy⟩ : ∃ y : Pos, y ≠ 0 := exists_ne 0
  have h1 := h.lipschitz 0 y
  have hy' : 0 < ‖(0 : Pos) - y‖ := by simpa using hy
  have h2 : C₀ * (ε ^ 3)⁻¹ < 0 := mul_neg_of_neg_of_pos hneg (by positivity)
  nlinarith [norm_nonneg (Kε 0 - Kε y), mul_neg_of_neg_of_pos h2 hy']

/-- **`eq:tv` from the likelihood event** (rev3 L746-754, last paragraph of the proof of Theorem 1;
B.1.8, G39): conditioning `F_N(t)` on the event where its log density relative to `f_t^{⊗N}` is at
most `M` (discarded mass `≤ δ`), entropy superadditivity on `⌊N/k⌋` disjoint blocks and Pinsker
give `‖F_N^{(k)}(t) - f_t^{⊗k}‖_TV ≤ C₁ (δ + √(k (M + 2δ)/N))`, `C₁` absolute. The event is the
one of Theorem 1 at the single time `t` (positivity of both densities, the D15 reading). -/
theorem tv_of_likelihood :
    ∃ C₁ : ℝ, ∀ ω ∈ ({1, -1} : Set ℝ), ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
    IsLongDatum W n fin → ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
    ∀ ε C₀ : ℝ, 0 < ε → ∀ N : ℕ, ∀ Kε : Pos → Pos, IsCutoffKernel ω ε C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ → ∀ t M δ : ℝ, 0 ≤ M → 0 ≤ δ →
      initialLaw fin N {Z₀ | ¬ (0 < jointDensity Φ fin t (Φ t Z₀) ∧ 0 < ∏ i, f t (Φ t Z₀ i) ∧
          logRatio Φ f fin t Z₀ ≤ M)} ≤ ENNReal.ofReal δ →
      ∀ k : ℕ, ∀ hk : k ≤ N, 1 ≤ k →
        tvDist (marginalLaw Φ fin t k hk) (productLaw f t k) ≤
          C₁ * (δ + Real.sqrt (k * (M + 2 * δ) / N)) := by
  obtain ⟨C₁, hC₁⟩ := tv_of_conditioned
  refine ⟨C₁, ?_⟩
  intro ω hω W n fin hfin f hf hf0 ε C₀ hε N Kε hK Φ hΦ t M δ hM hδ hbad k hk hk1
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  have hC₀ : 0 ≤ C₀ := hK.nonneg_const hε
  have hfinm : Measurable fin := hfin.continuous_fin.measurable
  have hfm : Measurable (f t) :=
    (hf.contDiff.continuous.comp (Continuous.prodMk_right t)).measurable
  have hflowm : ∀ u, Measurable (Φ u) := fun u =>
    ((continuous_flow (hK.particleField_lipschitz N) ((isParticleFlow_iff_isFlow _ Φ).1 hΦ)).comp
      (Continuous.prodMk_right u)).measurable
  have hmass := vp_mass_eq_one_of_isLongDatum hω' hfin hf hf0 t
  have hν : IsProbabilityMeasure (vlasovMeasure f t) :=
    isProbabilityMeasure_vlasovMeasure_of_nonneg (hf.nonneg t) (hf.integrable t) hmass
  have hprob := initialLaw_isProb_of_isLongDatum hfin N
  have hP : IsProbabilityMeasure ((initialLaw fin N).map (Φ t)) :=
    (Measure.isProbabilityMeasure_map_iff (hflowm t).aemeasurable).2 hprob
  have hsym : ∀ σ : Equiv.Perm (Fin N),
      ((initialLaw fin N).map (Φ t)).map (fun Z i => Z (σ i)) = (initialLaw fin N).map (Φ t) :=
    fun σ => law_exchangeable hK hΦ fin hfinm hfin.nonneg σ t
  set F : Config N → ℝ := jointDensity Φ fin t with hF
  set r : Config N → ℝ := fun Z => ∏ i, f t (Z i) with hr
  have hFm : Measurable F :=
    Finset.measurable_prod _ (fun i _ => hfinm.comp ((measurable_pi_apply i).comp (hflowm (-t))))
  have hrm : Measurable r :=
    Finset.measurable_prod _ (fun i _ => hfm.comp (measurable_pi_apply i))
  set A : Set (Config N) := {Z | 0 < F Z ∧ 0 < r Z ∧ Real.log (F Z) - Real.log (r Z) ≤ M} with hA
  have hAm : MeasurableSet A := by
    refine (measurableSet_lt measurable_const hFm).inter
      ((measurableSet_lt measurable_const hrm).inter
        (measurableSet_le (Real.measurable_log.comp hFm |>.sub (Real.measurable_log.comp hrm))
          measurable_const))
  have hAsymm : ∀ σ : Equiv.Perm (Fin N), (fun (Z : Config N) i => Z (σ i)) ⁻¹' A = A := by
    intro σ
    have h1 : ∀ Z : Config N, F (fun i => Z (σ i)) = F Z :=
      fun Z => jointDensity_exchangeable hK hΦ fin σ t Z
    have h2 : ∀ Z : Config N, r (fun i => Z (σ i)) = r Z :=
      fun Z => Equiv.prod_comp σ (fun i => f t (Z i))
    ext Z
    simp only [Set.mem_preimage, hA, Set.mem_ofPred_eq, h1, h2]
  have hlaw := law_eq_withDensity_jointDensity hε hC₀ hK hΦ hfinm hfin.nonneg t
  have hrρ : productLaw f t N =
      volume.withDensity (fun Z : Config N => ∏ i, ENNReal.ofReal (f t (Z i))) :=
    initialLaw_eq_withDensity hfm
  have hπ : productLaw f t N = Measure.pi (fun _ : Fin N => vlasovMeasure f t) := rfl
  have hdom : ((initialLaw fin N).map (Φ t)).restrict A ≤
      ENNReal.ofReal (Real.exp M) • Measure.pi (fun _ : Fin N => vlasovMeasure f t) := by
    rw [← hπ, hrρ, hlaw]
    rw [Measure.le_iff]
    intro S hS
    have hρm : Measurable (fun Z : Config N => ∏ i, ENNReal.ofReal (f t (Z i))) :=
      Finset.measurable_prod _ (fun i _ =>
        (ENNReal.measurable_ofReal.comp hfm).comp (measurable_pi_apply i))
    have hFm' : Measurable (fun Z => ENNReal.ofReal (F Z)) := ENNReal.measurable_ofReal.comp hFm
    rw [Measure.restrict_apply hS, smul_apply, smul_eq_mul, withDensity_apply _ (hS.inter hAm),
      withDensity_apply _ hS]
    calc ∫⁻ Z in S ∩ A, ENNReal.ofReal (F Z)
        ≤ ∫⁻ Z in S ∩ A, ENNReal.ofReal (Real.exp M) * ∏ i, ENNReal.ofReal (f t (Z i)) := by
          refine setLIntegral_mono (hρm.const_mul _) fun Z hZ => ?_
          obtain ⟨h1, h2, h3⟩ := hZ.2
          rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hf.nonneg t _),
            ← ENNReal.ofReal_mul (Real.exp_pos M).le]
          refine ENNReal.ofReal_le_ofReal ?_
          have : F Z ≤ Real.exp M * r Z := by
            have := Real.exp_le_exp.2 h3
            rw [Real.exp_sub, Real.exp_log h1, Real.exp_log h2, div_le_iff₀ h2] at this
            linarith
          exact this
      _ = ENNReal.ofReal (Real.exp M) * ∫⁻ Z in S ∩ A, ∏ i, ENNReal.ofReal (f t (Z i)) :=
          lintegral_const_mul _ hρm
      _ ≤ ENNReal.ofReal (Real.exp M) * ∫⁻ Z in S, ∏ i, ENNReal.ofReal (f t (Z i)) := by
          gcongr
          exact Set.inter_subset_left
  have hbad' : ((initialLaw fin N).map (Φ t)) Aᶜ ≤ ENNReal.ofReal δ := by
    rw [Measure.map_apply (hflowm t) hAm.compl]
    refine le_trans (le_of_eq ?_) hbad
    congr 1
  exact hC₁ (vlasovMeasure f t) N _ hsym A hAm hAsymm M δ hM hδ hdom hbad' k hk hk1


/-- The exponent arithmetic of `eq:tv` (rev3 L752-754, `D = 1`; B.1.8): with `δ = A N^{-1}` and
`M = A N^{α_β + ν}`, `δ + √(k (M + 2δ)/N) ≤ (A + √(3A)) √k N^{-b_β + ν}` (`b_β = (1 - α_β)/2`). -/
theorem long_main_tv_arith {N : ℕ} (hN : 2 ≤ N) {β ν A k : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hν : 0 < ν) (hA : 0 ≤ A) (hk : 1 ≤ k) :
    A * (N : ℝ) ^ (-1 : ℝ) + Real.sqrt (k * (A * (N : ℝ) ^ (alphaBeta β + ν) +
        2 * (A * (N : ℝ) ^ (-1 : ℝ))) / N) ≤
      (A + Real.sqrt (3 * A)) * Real.sqrt k * (N : ℝ) ^ (-bBeta β + ν) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hx : 1 / 11 ≤ alphaBeta β := by
    unfold alphaBeta
    exact le_trans (by linarith [hβ.1]) (le_max_left _ _)
  have hb : bBeta β = (1 - alphaBeta β) / 2 := rfl
  set x := alphaBeta β
  set b := bBeta β
  have hsk : 1 ≤ Real.sqrt k := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hk
  have hk0 : 0 ≤ k := by linarith
  have F1 : (N : ℝ) ^ (-1 : ℝ) ≤ (N : ℝ) ^ (-b + ν) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hb]; linarith)
  have F2 : (N : ℝ) ^ (-1 : ℝ) ≤ (N : ℝ) ^ (x + ν) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have F3 : (N : ℝ) ^ (x + ν) / N = (N : ℝ) ^ (x + ν - 1) := (Real.rpow_sub_one hN0.ne' _).symm
  have F4 : (N : ℝ) ^ (x + ν - 1) ≤ ((N : ℝ) ^ (-b + ν)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hb]; push_cast; linarith)
  have hP : 0 ≤ (N : ℝ) ^ (-b + ν) := by positivity
  have h1 : A * (N : ℝ) ^ (-1 : ℝ) ≤ A * Real.sqrt k * (N : ℝ) ^ (-b + ν) := by
    calc A * (N : ℝ) ^ (-1 : ℝ) ≤ A * (N : ℝ) ^ (-b + ν) := mul_le_mul_of_nonneg_left F1 hA
      _ = A * 1 * (N : ℝ) ^ (-b + ν) := by ring
      _ ≤ A * Real.sqrt k * (N : ℝ) ^ (-b + ν) := by gcongr
  have h2 : Real.sqrt (k * (A * (N : ℝ) ^ (x + ν) + 2 * (A * (N : ℝ) ^ (-1 : ℝ))) / N) ≤
      Real.sqrt (3 * A) * Real.sqrt k * (N : ℝ) ^ (-b + ν) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hk0]
    have e1 : A * (N : ℝ) ^ (x + ν) + 2 * (A * (N : ℝ) ^ (-1 : ℝ)) ≤ 3 * A * (N : ℝ) ^ (x + ν) := by
      nlinarith [mul_le_mul_of_nonneg_left F2 hA]
    calc k * (A * (N : ℝ) ^ (x + ν) + 2 * (A * (N : ℝ) ^ (-1 : ℝ))) / N
        ≤ k * (3 * A * (N : ℝ) ^ (x + ν)) / N := by gcongr
      _ = 3 * A * k * ((N : ℝ) ^ (x + ν) / N) := by ring
      _ = 3 * A * k * (N : ℝ) ^ (x + ν - 1) := by rw [F3]
      _ ≤ 3 * A * k * ((N : ℝ) ^ (-b + ν)) ^ 2 := by gcongr
  linarith

/-- **Theorem 1 from Propositions 5 and 6** (rev3 §2.3, L698-754; B.2.12, B.1.8, G39): the
assembly of `long_deduction`, `return_from_g_to_f`, `tv_of_likelihood` and Liouville, with `κ`,
`ϕ`, `C_g` chosen inside (see the module docstring). -/
theorem long_main_of_pieces (hlog : LogCorrectionStatement) (hpaths : PathsStatement) :
    LongMainStatement := by
  intro ω hω T hT β hβ c hc C₀ D ν hD hν W n fin hfin
  set κ : ℝ := min (1 / 200000) (ν / 2) with hκ
  have hκpos : 0 < κ := lt_min (by norm_num) (by linarith)
  have hκlt : κ < 1 / 100000 := (min_le_left _ _).trans_lt (by norm_num)
  have hκν : κ < ν := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨ϕ, hϕ⟩ := exists_isMollifier
  obtain ⟨Cg, hCg⟩ := exists_mollifierConstant hfin hϕ
  have hdata : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hω, hT, hβ, hc, ⟨hκpos, hκlt⟩, hfin, hϕ, hCg⟩
  obtain ⟨Cs, hCs⟩ := long_deduction hlog hpaths ω T β c κ W n fin ϕ Cg hdata C₀ D hD
  obtain ⟨Ce, hCe⟩ := return_from_g_to_f ω T β c κ W n fin ϕ Cg hdata C₀ D ν hD hν hκν Cs
  obtain ⟨Cs1, hCs1⟩ := long_deduction hlog hpaths ω T β c κ W n fin ϕ Cg hdata C₀ 1 one_pos
  obtain ⟨Ce1, hCe1⟩ :=
    return_from_g_to_f ω T β c κ W n fin ϕ Cg hdata C₀ 1 ν one_pos hν hκν Cs1
  obtain ⟨C₁, hC₁⟩ := tv_of_likelihood
  set A : ℝ := max Ce1 0 with hA
  have hA0 : 0 ≤ A := le_max_right _ _
  set C : ℝ := max (max Ce A) (max C₁ 0 * (A + Real.sqrt (3 * A))) with hCdef
  refine ⟨C, ?_⟩
  intro f hf hf0 hdisp φ hφ N hN Kε hK Φ hΦ
  have hsol : LongSolution ω T β c fin f φ := ⟨hf, hf0, hdisp, hφ⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hC₀ : 0 ≤ C₀ := hK.nonneg_const hε
  have hmeas : Measurable fin := hfin.continuous_fin.measurable
  have hev := hCe f φ hsol N hN Kε hK Φ hΦ (hCs f φ hsol N hN Kε hK Φ hΦ).1
  have hev1 := hCe1 f φ hsol N hN Kε hK Φ hΦ (hCs1 f φ hsol N hN Kε hK Φ hΦ).1
  have hCeC : Ce ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hAC : A ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hTVC : max C₁ 0 * (A + Real.sqrt (3 * A)) ≤ C := le_max_right _ _
  refine ⟨fun t => law_eq_withDensity_jointDensity hε hC₀ hK hΦ hmeas hfin.nonneg t, ?_, ?_⟩
  · calc _ ≤ initialLaw fin N {Z₀ | ¬ ((∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
            phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Ce * etaScale β N) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < jointDensity Φ fin t (Φ t Z₀) ∧
            0 < ∏ i, f t (Φ t Z₀ i) ∧
            |logRatio Φ f fin t Z₀| ≤ Ce * (N : ℝ) ^ (alphaBeta β + ν))} := by
          refine measure_mono fun Z₀ hZ hgood => hZ ⟨fun i t ht => ?_, fun t ht => ?_⟩
          · exact (hgood.1 i t ht).trans (mul_le_mul_of_nonneg_right hCeC
              (by unfold etaScale; positivity))
          · obtain ⟨h1, h2, h3⟩ := hgood.2 t ht
            exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_right hCeC (by positivity))⟩
      _ ≤ ENNReal.ofReal (Ce * (N : ℝ) ^ (-D)) := hev
      _ ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-D)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCeC (by positivity))
  · intro k hk hk1 t ht
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hbad : initialLaw fin N {Z₀ | ¬ (0 < jointDensity Φ fin t (Φ t Z₀) ∧
        0 < ∏ i, f t (Φ t Z₀ i) ∧
        logRatio Φ f fin t Z₀ ≤ A * (N : ℝ) ^ (alphaBeta β + ν))} ≤
        ENNReal.ofReal (A * (N : ℝ) ^ (-1 : ℝ)) := by
      calc _ ≤ initialLaw fin N {Z₀ | ¬ ((∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
            phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Ce1 * etaScale β N) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < jointDensity Φ fin t (Φ t Z₀) ∧
            0 < ∏ i, f t (Φ t Z₀ i) ∧
            |logRatio Φ f fin t Z₀| ≤ Ce1 * (N : ℝ) ^ (alphaBeta β + ν))} := by
            refine measure_mono fun Z₀ hZ hgood => hZ ?_
            obtain ⟨h1, h2, h3⟩ := hgood.2 t ht
            exact ⟨h1, h2, (le_abs_self _).trans (h3.trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))⟩
        _ ≤ ENNReal.ofReal (Ce1 * (N : ℝ) ^ (-(1 : ℝ))) := hev1
        _ ≤ ENNReal.ofReal (A * (N : ℝ) ^ (-1 : ℝ)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hTV := hC₁ ω hω W n fin hfin f hf hf0 (cutoffScale β N) C₀ hε N Kε hK Φ hΦ t
      (A * (N : ℝ) ^ (alphaBeta β + ν)) (A * (N : ℝ) ^ (-1 : ℝ)) (by positivity) (by positivity)
      hbad k hk hk1
    have har := long_main_tv_arith hN hβ hν hA0 hk1r
    have hS0 : 0 ≤ A * (N : ℝ) ^ (-1 : ℝ) + Real.sqrt (k * (A * (N : ℝ) ^ (alphaBeta β + ν) +
        2 * (A * (N : ℝ) ^ (-1 : ℝ))) / N) := by positivity
    calc tvDist (marginalLaw Φ fin t k hk) (productLaw f t k)
        ≤ C₁ * (A * (N : ℝ) ^ (-1 : ℝ) + Real.sqrt (k * (A * (N : ℝ) ^ (alphaBeta β + ν) +
            2 * (A * (N : ℝ) ^ (-1 : ℝ))) / N)) := hTV
      _ ≤ max C₁ 0 * (A * (N : ℝ) ^ (-1 : ℝ) + Real.sqrt (k * (A * (N : ℝ) ^ (alphaBeta β + ν) +
            2 * (A * (N : ℝ) ^ (-1 : ℝ))) / N)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
      _ ≤ max C₁ 0 * ((A + Real.sqrt (3 * A)) * Real.sqrt k * (N : ℝ) ^ (-bBeta β + ν)) :=
          mul_le_mul_of_nonneg_left har (le_max_right _ _)
      _ = (max C₁ 0 * (A + Real.sqrt (3 * A))) * Real.sqrt k * (N : ℝ) ^ (-bBeta β + ν) := by ring
      _ ≤ C * Real.sqrt k * (N : ℝ) ^ (-bBeta β + ν) := by gcongr

end CoulombCutoff

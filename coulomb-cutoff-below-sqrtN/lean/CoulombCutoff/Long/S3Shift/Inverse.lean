module

public import CoulombCutoff.Long.S3Shift.RowsB
public import CoulombCutoff.Long.S3Shift.Defs
public import CoulombCutoff.Long.S3Shift.InverseAux

/-!
# The change of velocities is well posed: `eq:inverse` (rev3 §3.2)

Realises `eq:inverse` of rev3 (L1000-1016, R3.3.7; node B.3.7): `Z̃ = (x_i, ṽ_i)` with
`ṽ_i = v_i + d_i(Z̃)`; "to define it also off the good set, multiply `d_i` by
`χ(m max_j B_j^+(Z)/(c ε))` where `B^+` is a smooth majorant of `B` with enlarged support";
for `c` small relative to `c_1` the map is a contraction into the ball
`max_i |ṽ_i - v_i| ≤ c_1 ε/m` (Lipschitz constant `O(c)` whenever the cutoff is non-zero); on
`eq:rowsB` with enlarged majorants the cutoff is one, `max_i |ṽ_i - v_i| ≾ m M_1 ≪ η`, and
`eq:occ` persists.

Reading (Q16, `B^+` is not explicit): `bPlusPair` of B.3.3; the cutoff factor
`shiftCutoff c ... Z` is evaluated at the original point `Z` (so that it is a constant factor in the
fixed point problem; "the enlarged majorants at `Z` control those at `Z̃`"), and
`IsVelocityChange ... Z Z̃` is the fixed point relation
`x̃_i = x_i`, `ṽ_i = v_i + shiftCutoff(Z) · d_i(Z̃)`.
`velocityChange_exists` states, with the quantifier order of the paper ("choose `c` sufficiently
small", "if `c_1` is small", "taking `c` small compared with `c_1`"): there are thresholds `c₁⁰, θ > 0`
such that for every `c_1 ∈ (0, c₁⁰]` and every `c ∈ (0, θ c_1]`, (i) for `N ≥ N₀` and every `Z` the
relation has a unique solution in the ball `max_i |ṽ_i - v_i| ≤ c_1 ε/m`; (ii) there are `σ₀ > 0`
and `K_d` (chosen before `c_1, c`) such that for `σ ∈ (0, σ₀]`, every constant `C_σ` and `N ≥ N₀`,
on the good set (`eq:occ` and `B^+_i(Z) ≤ C_σ L^σ m M_1` for all `i`) the cutoff is one, the
shift is `≤ K_d C_σ L^σ m M_1` (`≾ m M_1`) and `≤ η` (`≪ η`), and
`OccupationCondition β C₁ (K C₂)` persists, `K` an absolute constant (the enlargement of "`eq:occ`
persists", L1016). The restriction `σ ≤ σ₀` is what makes `L^σ m M_1 ≪ η` (G14); the constant
`C_σ` of the good set is universally quantified, so the hypothesis is not at the prover's choice.
Differs from the paper: the measurability and (local) Lipschitz properties of `Z ↦ Z̃` that the
paper asserts (L1509-1511) are stated in §4 (`ADiffStatement`, B.4.15), for the map `Z ↦ Z̃`
determined by (i).

Proof (route of the paper): the enlargement constant is `K = 729` (`occupation_persist`),
`c₁⁰ = 1/32`, `θ = min(1/(2K₁+1), 4/(K₂+1))`, `σ₀ = c/2` (`c` of `largecost_inequalities`),
`K_d = K₁`, with `K₁, K₂` of `dPair_ball_bound`, `dPair_ball_lipschitz` (`InverseAux.lean`).
Where the cutoff is non-zero, `m max_j B^+_j(Z) < 2 c ε`; the map
`V ↦ v + χ(…) d(x, V)` then sends the ball `|V - v| ≤ c_1 ε/m` into itself (`2 K₁ c ≤ c_1`) and is
`4 K₂ c`-Lipschitz (`< 1/2`), so `exists_unique_fixed_ball` applies. For (ii), `m² M_1/ε ≤ L^{-c}`
and `m M_1 ≤ L^{-c} η` (`largecost_inequalities`) with `σ ≤ c/2`, and `η ≤ L^{-5}`.

Main declarations: `shiftCutoff`, `IsVelocityChange`, `velocityChange_exists`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The cutoff factor `χ(m max_j B_j^+(Z)/(c ε))` multiplying `d` (rev3 L1005-1006; B.3.7). -/
noncomputable def shiftCutoff (c : AvgCtx) (Cb ε cc : ℝ) {N : ℕ} (m t : ℝ) (Z : Config N) : ℝ :=
  c.χ (m * (⨆ j, c.bPlusRow Cb ε m t Z j) / (cc * ε))

/-- `Z̃` is a solution of `ṽ_i = v_i + shiftCutoff(Z) d_i(Z̃)`, `x̃_i = x_i` (rev3 `eq:inverse`,
L1001-1006; B.3.7). -/
def IsVelocityChange (c : AvgCtx) (Kε : Pos → Pos) (Cb ε cc : ℝ) {N : ℕ} (m t : ℝ)
    (Z Zt : Config N) : Prop :=
  ∀ i, (Zt i).1 = (Z i).1 ∧
    (Zt i).2 = (Z i).2 + shiftCutoff c Cb ε cc m t Z • velocityShift c Kε m t Zt i

/-- **Well-posedness of the change of velocities** (rev3 L1000-1016, R3.3.7; B.3.7); see the module
docstring for the quantifier order. -/
theorem velocityChange_exists :
    ∃ K : ℝ, 0 < K ∧
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ C₀ Cb : ℝ, 0 < Cb →
    ∃ c₁₀ θ σ₀ Kd : ℝ, 0 < c₁₀ ∧ 0 < θ ∧ 0 < σ₀ ∧
    ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₁₀ → ∀ cc : ℝ, 0 < cc → cc ≤ θ * c₁ →
      (∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase,
        LongSolution ω T β c fin f φ → ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos,
        IsCutoffKernel ω (cutoffScale β N) C₀ Kε → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
          ∃! Zt : Config N, (∀ i, ‖(Zt i).2 - (Z i).2‖ ≤ c₁ * cutoffScale β N / mLong β κ N) ∧
            IsVelocityChange (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε Cb
              (cutoffScale β N) cc (mLong β κ N) t Z Zt) ∧
      ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ → ∀ Cσ : ℝ, ∃ N₀ : ℕ,
        ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase,
        LongSolution ω T β c fin f φ → ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos,
        IsCutoffKernel ω (cutoffScale β N) C₀ Kε → ∀ t ∈ Set.Icc (0 : ℝ) T,
        ∀ C₁ C₂ : ℝ, ∀ Z Zt : Config N, OccupationCondition β C₁ C₂ Z →
          (∀ i, (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).bPlusRow Cb
            (cutoffScale β N) (mLong β κ N) t Z i ≤ Cσ * lScale N ^ σ * (mLong β κ N * M1Long β N)) →
          (∀ i, ‖(Zt i).2 - (Z i).2‖ ≤ c₁ * cutoffScale β N / mLong β κ N) →
          IsVelocityChange (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Kε Cb
            (cutoffScale β N) cc (mLong β κ N) t Z Zt →
            shiftCutoff (shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ) Cb
                (cutoffScale β N) cc (mLong β κ N) t Z = 1 ∧
            (∀ i, ‖(Zt i).2 - (Z i).2‖ ≤
              Kd * Cσ * lScale N ^ σ * (mLong β κ N * M1Long β N)) ∧
            (∀ i, ‖(Zt i).2 - (Z i).2‖ ≤ etaScale β N) ∧
            OccupationCondition β C₁ (K * C₂) Zt := by
  refine ⟨729, by norm_num, ?_⟩
  intro ω T β c κ W n fin ϕ Cg hD χ hχ C₀ Cb hCb
  obtain ⟨K₁, hK₁, N₁, H₁⟩ := dPair_ball_bound ω T β c κ W n fin ϕ Cg hD χ hχ C₀ Cb hCb
  obtain ⟨K₂, hK₂, N₂, H₂⟩ := dPair_ball_lipschitz ω T β c κ W n fin ϕ Cg hD χ hχ C₀ Cb hCb
  obtain ⟨cL, hcL, HL⟩ := largecost_inequalities hD.beta_mem hD.kappa_mem
  refine ⟨1 / 32, min (1 / (2 * K₁ + 1)) (4 / (K₂ + 1)), cL / 2, K₁, by norm_num,
    lt_min (by positivity) (by positivity), by positivity, ?_⟩
  intro c₁ hc₁ hc₁le cc hcc hccle
  have hθ1 : cc * (2 * K₁ + 1) ≤ c₁ := by
    have h := hccle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hc₁.le)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h
    exact h
  have hθ2 : cc * (K₂ + 1) ≤ 1 / 8 := by
    have h := hccle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hc₁.le)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
    nlinarith
  -- the cutoff controls the rows of `B^+` at `Z`
  have hcut : ∀ (cx : AvgCtx), cx.χ = χ → ∀ (N : ℕ) (ε m t : ℝ), 0 < ε → 0 < m →
      ∀ Z : Config N, ∀ i, |shiftCutoff cx Cb ε cc m t Z| * cx.bPlusRow Cb ε m t Z i ≤
        2 * cc * ε / m := by
    intro cx hcx N ε m t hε hm Z i
    have hχ' : IsCutoffProfile cx.χ := hcx ▸ hχ
    have hB0 := cx.bPlusRow_nonneg hχ' hCb.le ε hm.le t Z i
    by_cases h0 : shiftCutoff cx Cb ε cc m t Z = 0
    · rw [h0, abs_zero, zero_mul]; positivity
    · have harg : m * (⨆ j, cx.bPlusRow Cb ε m t Z j) / (cc * ε) < 2 := by
        by_contra hcon
        exact h0 (hχ'.eq_zero _ (not_lt.1 hcon))
      have hsup : cx.bPlusRow Cb ε m t Z i ≤ ⨆ j, cx.bPlusRow Cb ε m t Z j :=
        le_ciSup (Set.finite_range _).bddAbove i
      have hχ1 : |shiftCutoff cx Cb ε cc m t Z| ≤ 1 := by
        unfold shiftCutoff
        rw [abs_of_nonneg (hχ'.zero_le _)]; exact hχ'.le_one _
      rw [div_lt_iff₀ (by positivity)] at harg
      have hs2 : (⨆ j, cx.bPlusRow Cb ε m t Z j) ≤ 2 * cc * ε / m := by
        rw [le_div_iff₀ hm]; nlinarith
      calc |shiftCutoff cx Cb ε cc m t Z| * cx.bPlusRow Cb ε m t Z i
          ≤ 1 * cx.bPlusRow Cb ε m t Z i := mul_le_mul_of_nonneg_right hχ1 hB0
        _ ≤ _ := by rw [one_mul]; exact hsup.trans hs2
  refine ⟨?_, ?_⟩
  · -- (i): existence and uniqueness by the contraction principle
    refine ⟨max (max N₁ N₂) 1, ?_⟩
    intro f φ hsol N hN Kε hK t ht Z
    have hN1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
    have hN2 : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
    have hNp : (0 : ℝ) < N := by
      have : 1 ≤ N := (le_max_right _ _).trans hN
      exact_mod_cast this
    set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
    set ε := cutoffScale β N with hεd
    set m := mLong β κ N with hmd
    have hε : 0 < ε := Real.rpow_pos_of_pos hNp _
    have hm : 0 < m := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _
    set χv := shiftCutoff cx Cb ε cc m t Z with hχv
    have hχB := hcut cx rfl N ε m t hε hm Z
    set r := c₁ * ε / m with hr
    have hr0 : 0 ≤ r := by positivity
    have hrad : r ≤ ε / (32 * m) := by
      rw [hr, div_le_div_iff₀ hm (by positivity)]
      nlinarith [mul_pos hε hm]
    set F : (Fin N → Pos) → (Fin N → Pos) := fun V i =>
      (Z i).2 + χv • velocityShift cx Kε m t (fun j => ((Z j).1, V j)) i with hF
    have hmaps : ∀ V : Fin N → Pos, (∀ i, ‖V i - (Z i).2‖ ≤ r) →
        ∀ i, ‖F V i - (Z i).2‖ ≤ r := by
      intro V hV i
      have hd : ‖velocityShift cx Kε m t (fun j => ((Z j).1, V j)) i‖ ≤
          K₁ * cx.bPlusRow Cb ε m t Z i := by
        unfold velocityShift AvgCtx.bPlusRow
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        exact H₁ f φ hsol N hN1 Kε hK t ht (Z i) (Z k) (V i) (V k) ((hV i).trans hrad)
          ((hV k).trans hrad)
      have e : F V i - (Z i).2 = χv • velocityShift cx Kε m t (fun j => ((Z j).1, V j)) i := by
        simp only [hF]; abel
      rw [e, norm_smul, Real.norm_eq_abs]
      calc |χv| * ‖velocityShift cx Kε m t (fun j => ((Z j).1, V j)) i‖
          ≤ |χv| * (K₁ * cx.bPlusRow Cb ε m t Z i) :=
            mul_le_mul_of_nonneg_left hd (abs_nonneg _)
        _ = K₁ * (|χv| * cx.bPlusRow Cb ε m t Z i) := by ring
        _ ≤ K₁ * (2 * cc * ε / m) := mul_le_mul_of_nonneg_left (hχB i) hK₁
        _ = (2 * K₁ * cc) * (ε / m) := by ring
        _ ≤ c₁ * (ε / m) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith
        _ = r := by rw [hr]; ring
    set q : ℝ := 4 * K₂ * cc with hq
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := by rw [hq]; nlinarith
    have hlip : ∀ V V' : Fin N → Pos, (∀ i, ‖V i - (Z i).2‖ ≤ r) → (∀ i, ‖V' i - (Z i).2‖ ≤ r) →
        ∀ i, ‖F V i - F V' i‖ ≤ q * dist V V' := by
      intro V V' hV hV' i
      have hdist : ∀ j, ‖V j - V' j‖ ≤ dist V V' := fun j => by
        rw [← dist_eq_norm]; exact dist_le_pi_dist V V' j
      have hd : ‖velocityShift cx Kε m t (fun j => ((Z j).1, V j)) i -
          velocityShift cx Kε m t (fun j => ((Z j).1, V' j)) i‖ ≤
          K₂ * (m / ε) * (2 * dist V V') * cx.bPlusRow Cb ε m t Z i := by
        unfold velocityShift AvgCtx.bPlusRow
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        have h := H₂ f φ hsol N hN2 Kε hK t ht (Z i) (Z k) (V i) (V k) (V' i) (V' k)
          ((hV i).trans hrad) ((hV k).trans hrad) ((hV' i).trans hrad) ((hV' k).trans hrad)
        refine h.trans ?_
        have hB0 := cx.bPlusPair_nonneg hχ hCb.le ε N hm.le t (Z i) (Z k)
        have h2 : ‖V i - V' i‖ + ‖V k - V' k‖ ≤ 2 * dist V V' := by
          linarith [hdist i, hdist k]
        have h3 : 0 ≤ K₂ * (m / ε) * cx.bPlusPair Cb ε N m t (Z i) (Z k) := by positivity
        calc K₂ * (m / ε) * cx.bPlusPair Cb ε N m t (Z i) (Z k) * (‖V i - V' i‖ + ‖V k - V' k‖)
            ≤ K₂ * (m / ε) * cx.bPlusPair Cb ε N m t (Z i) (Z k) * (2 * dist V V') :=
              mul_le_mul_of_nonneg_left h2 h3
          _ = _ := by ring
      have e : F V i - F V' i = χv • (velocityShift cx Kε m t (fun j => ((Z j).1, V j)) i -
          velocityShift cx Kε m t (fun j => ((Z j).1, V' j)) i) := by
        simp only [hF, smul_sub]; abel
      rw [e, norm_smul, Real.norm_eq_abs]
      have hD0 : 0 ≤ dist V V' := dist_nonneg
      calc |χv| * ‖velocityShift cx Kε m t (fun j => ((Z j).1, V j)) i -
            velocityShift cx Kε m t (fun j => ((Z j).1, V' j)) i‖
          ≤ |χv| * (K₂ * (m / ε) * (2 * dist V V') * cx.bPlusRow Cb ε m t Z i) :=
            mul_le_mul_of_nonneg_left hd (abs_nonneg _)
        _ = (K₂ * (m / ε) * (2 * dist V V')) * (|χv| * cx.bPlusRow Cb ε m t Z i) := by ring
        _ ≤ (K₂ * (m / ε) * (2 * dist V V')) * (2 * cc * ε / m) :=
            mul_le_mul_of_nonneg_left (hχB i) (by positivity)
        _ = q * dist V V' := by rw [hq]; field_simp; ring
    obtain ⟨V, ⟨hV, hFV⟩, huniq⟩ :=
      exists_unique_fixed_ball (fun i => (Z i).2) hr0 hq0 hq1 F hmaps hlip
    refine ⟨fun i => ((Z i).1, V i), ⟨fun i => hV i, fun i => ⟨rfl, (congrFun hFV i).symm⟩⟩, ?_⟩
    rintro Zt ⟨hball, hvc⟩
    have hZt : Zt = fun i => ((Z i).1, (Zt i).2) :=
      funext fun i => Prod.ext_iff.2 ⟨(hvc i).1, rfl⟩
    have hfix : F (fun i => (Zt i).2) = fun i => (Zt i).2 := by
      funext i
      simp only [hF]
      rw [← hZt]
      exact ((hvc i).2).symm
    have := huniq (fun i => (Zt i).2) ⟨hball, hfix⟩
    rw [hZt]
    funext i
    exact Prod.ext_iff.2 ⟨rfl, congrFun this i⟩
  · -- (ii): on the good set
    intro σ hσ hσle Cσ
    set Cp := max Cσ 0 with hCp
    have hCp0 : 0 ≤ Cp := le_max_right _ _
    obtain ⟨Na, hNa⟩ := eventually_le_lScale_rpow (Cp / cc) (half_pos hcL)
    obtain ⟨Nb, hNb⟩ := eventually_le_lScale_rpow (K₁ * Cp) (half_pos hcL)
    refine ⟨max (max N₁ 1) (max Na Nb), ?_⟩
    intro f φ hsol N hN Kε hK t ht C₁ C₂ Z Zt hocc hBp hball hvc
    have hN1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
    have hN1' : 1 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
    have hNa' : Na ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hNb' : Nb ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN1'
    set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
    set ε := cutoffScale β N with hεd
    set m := mLong β κ N with hmd
    set M₁ := M1Long β N with hM₁d
    set L := lScale N with hLd
    have hε : 0 < ε := Real.rpow_pos_of_pos hNp _
    have hm : 0 < m := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hNp _) _
    have hL1 : 1 ≤ L := Real.one_le_rpow (by exact_mod_cast hN1') (by norm_num)
    have hL0 : 0 < L := by linarith
    have hM₁ : 0 < M₁ := Real.rpow_pos_of_pos hL0 _
    have hη : 0 < etaScale β N := Real.rpow_pos_of_pos (mul_pos hNp hε) _
    obtain ⟨-, -, h3, -, -, h6, -, -, -, -⟩ := HL N hN1'
    set a := L ^ (cL / 2) with ha
    have ha0 : 0 < a := Real.rpow_pos_of_pos hL0 _
    have hLc : L ^ (-cL) = (a * a)⁻¹ := by
      rw [Real.rpow_neg hL0.le, ha, ← Real.rpow_add hL0]; congr 2; ring
    have hLσ : L ^ σ ≤ a := Real.rpow_le_rpow_of_exponent_le hL1 hσle
    have hLσ0 : 0 ≤ L ^ σ := (Real.rpow_pos_of_pos hL0 _).le
    have hCa : Cp ≤ cc * a := by
      have := hNa N hNa'; rw [div_le_iff₀ hcc] at this; linarith
    have hKa : K₁ * Cp ≤ a := hNb N hNb'
    -- the bound `B^+_i ≤ C_σ L^σ m M_1 ≤ Cp a m M_1`
    have hBp' : ∀ i, cx.bPlusRow Cb ε m t Z i ≤ Cp * a * (m * M₁) := fun i => by
      refine (hBp i).trans ?_
      have : Cσ * L ^ σ ≤ Cp * a :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hLσ0).trans
          (mul_le_mul_of_nonneg_left hLσ hCp0)
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hne : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have hone : shiftCutoff cx Cb ε cc m t Z = 1 := by
      refine hχ.eq_one _ ?_
      have hsup : (⨆ j, cx.bPlusRow Cb ε m t Z j) ≤ Cp * a * (m * M₁) := ciSup_le hBp'
      rw [div_le_one (by positivity)]
      have h3' : m ^ 2 * M₁ ≤ ε * (a * a)⁻¹ := by
        rw [← hLc]; rw [div_le_iff₀ hε] at h3; linarith
      calc m * (⨆ j, cx.bPlusRow Cb ε m t Z j) ≤ m * (Cp * a * (m * M₁)) :=
            mul_le_mul_of_nonneg_left hsup hm.le
        _ = Cp * a * (m ^ 2 * M₁) := by ring
        _ ≤ Cp * a * (ε * (a * a)⁻¹) := mul_le_mul_of_nonneg_left h3' (by positivity)
        _ = Cp / a * ε := by field_simp
        _ ≤ cc * ε := by
            refine mul_le_mul_of_nonneg_right ?_ hε.le
            rw [div_le_iff₀ ha0]; exact hCa
    have hZt : ∀ i, Zt i = ((Z i).1, (Zt i).2) := fun i => Prod.ext_iff.2 ⟨(hvc i).1, rfl⟩
    have hshift : ∀ i, ‖(Zt i).2 - (Z i).2‖ ≤ K₁ * cx.bPlusRow Cb ε m t Z i := by
      intro i
      have e : (Zt i).2 - (Z i).2 = velocityShift cx Kε m t Zt i := by
        rw [(hvc i).2, hone, one_smul]; abel
      rw [e]
      unfold velocityShift AvgCtx.bPlusRow
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      have hrad : c₁ * ε / m ≤ ε / (32 * m) := by
        rw [div_le_div_iff₀ hm (by positivity)]
        nlinarith [mul_pos hε hm]
      rw [hZt i, hZt k]
      exact H₁ f φ hsol N hN1 Kε hK t ht (Z i) (Z k) (Zt i).2 (Zt k).2 ((hball i).trans hrad)
        ((hball k).trans hrad)
    have hηb : ∀ i, ‖(Zt i).2 - (Z i).2‖ ≤ etaScale β N := by
      intro i
      have h6' : m * M₁ ≤ etaScale β N * (a * a)⁻¹ := by rw [← hLc]; linarith
      calc ‖(Zt i).2 - (Z i).2‖ ≤ K₁ * cx.bPlusRow Cb ε m t Z i := hshift i
        _ ≤ K₁ * (Cp * a * (m * M₁)) := mul_le_mul_of_nonneg_left (hBp' i) hK₁
        _ ≤ K₁ * (Cp * a * (etaScale β N * (a * a)⁻¹)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h6' (by positivity)) hK₁
        _ = (K₁ * Cp) / a * etaScale β N := by field_simp
        _ ≤ 1 * etaScale β N := by
            refine mul_le_mul_of_nonneg_right ?_ hη.le
            rw [div_le_one ha0]; exact hKa
        _ = etaScale β N := one_mul _
    refine ⟨hone, fun i => ?_, hηb, ?_⟩
    · calc ‖(Zt i).2 - (Z i).2‖ ≤ K₁ * cx.bPlusRow Cb ε m t Z i := hshift i
        _ ≤ K₁ * (Cσ * L ^ σ * (m * M₁)) := mul_le_mul_of_nonneg_left (hBp i) hK₁
        _ = K₁ * Cσ * L ^ σ * (m * M₁) := by ring
    · exact occupation_persist (fun i => (hvc i).1)
        (fun i => (hηb i).trans (etaScale_le_lScale hD.beta_mem hN1')) hocc

end CoulombCutoff

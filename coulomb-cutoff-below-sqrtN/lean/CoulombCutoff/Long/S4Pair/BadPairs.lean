module

public import CoulombCutoff.Long.S4Pair.Visit
public import CoulombCutoff.Long.S4Pair.RAux
public import CoulombCutoff.Long.S4Pair.PairTotalAux
public import CoulombCutoff.Long.S2Law.Forest
public import CoulombCutoff.Long.S3Shift.ShiftImageAux
public import CoulombCutoff.Long.S4Pair.BadPairsAux

/-!
# rev3 §4.3: pairs with `Z^* ≥ 1` (node B.4.7)

Realises the count of L1195-1207: a pair with `Z^* ≥ 1` visits a dyadic radius
`ε ≤ r ≼ (N A_*)^{-1/2}` with `|u| ≼ U_r := (N m r A_*)^{-1}`; a mesh of step `r/U_r` and the
phase density bound give conditional probability `≼ U_r³ r² (r + m U_r)` given either particle;
`N²` times the sum over `r` is `≼ (N² m³ ε² A_*⁴)⁻¹ = L^{a_0 + 8κ} ≪ p`; Lemma `forest`
(B.2.5) bounds the number of such labels by `O(p)`.

Lean form: four claims.  `bad_pair_visits`: deterministic, `Z^*(z,z') ≥ 1` implies the dyadic
visit (`r = 2^k ε`, visit within `2r`, in `|s| ≤ m log²N`); `bad_pair_prob`: for each `z`, the
`μ_t`-measure of such `z'` is `≤ C L^σ U³ r² (r + m U)`, `U = U_r`; `bad_pair_exponent`:
`(N² m³ ε² A_*⁴)⁻¹ = L^{a_0 + 8κ}` and it is `< p`'s exponent; `bad_pairs_count`: with parameter
`A` on `eq:occ`, `#{i : ∃ k ≠ i, Z^*_{ik} ≥ 1} ≤ C_A L^σ p`.
Differs from the paper: "visit to radius `r`" is `|R_s| ≤ 2r` (support of a dyadic shell), "`≼`"
is `≤ C L^σ`; the probability bound is stated for the visit event (not the conditional law).

Main declarations: `bad_pair_visits`, `bad_pair_prob`, `bad_pair_exponent`, `bad_pairs_count`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `U_r = (N m r A_*)⁻¹` (L1198). -/
noncomputable def UrLong (β κ : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  ((N : ℝ) * mLong β κ N * r * AStarLong β κ N)⁻¹

/-- A pair with `Z^* ≥ 1` visits a dyadic radius with `|u| ≼ U_r` (rev3 L1195-1199; B.4.7). -/
def BadPairVisitsStatement : Prop :=
  PairDet fun N σ C e t =>
    ∀ z z' : Phase, 1 ≤ e.Zstar N t z z' →
      ∃ k : ℕ, shellScaleLong e.β N k ≤
          C * lScale N ^ σ * ((N : ℝ) * AStarLong e.β e.κ N) ^ (-(1 / 2 : ℝ)) ∧
        (∃ s ∈ Set.Icc (-(mLong e.β e.κ N * Real.log N ^ 2)) (mLong e.β e.κ N * Real.log N ^ 2),
          ‖e.ctx.relPos t s z z'‖ ≤ 2 * shellScaleLong e.β N k) ∧
        ‖z.2 - z'.2‖ ≤ C * lScale N ^ σ * UrLong e.β e.κ N (shellScaleLong e.β N k)

/-- rev3 L1195-1199 (B.4.7). Route: `eq:projection`.  Proof: let `d = min_{|s| ≤ l} |R_s|`
(`l = m log²N`), `a = √(ε² + d²)` and `r = 2^k ε ∈ (a/2, a]`.  Height: `Z^* ≤ 2l/(N m A_* a²)`,
so `N A_* a² ≤ 2 log²N`.  Duration: if `|u| ≤ 4 C l a` then `|u| ≼ U_a`; otherwise
`eq:projection` keeps `Ṙ_s` within `|u|/2` of `u`, and `badaux_integral_path_le` gives
`Z^* ≤ 4π/(N m A_* a |u|)`, i.e. `|u| ≤ 4π U_a ≤ 4π U_r`. -/
theorem bad_pair_visits : BadPairVisitsStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  have hβ := hD.β_mem
  have hκ := hD.κ_mem
  obtain ⟨C₃, N₁, hproj⟩ := visit_projection_long ω T β c κ W n fin ϕ Cg hLD χ hD.profile 1 le_rfl
  obtain ⟨Ch, hCh0, hCh⟩ := log_sq_le_lScale (σ := σ / 2) (by positivity)
  set C₄ : ℝ := |C₃| + 1 with hC₄
  have hC₄1 : 1 ≤ C₄ := by have := abs_nonneg C₃; linarith
  obtain ⟨N₂, hN₂⟩ := two_tau_log_sq_le hβ.1 hκ.1 (δ := 1 / (4 * C₄)) (by positivity)
  set C : ℝ := 2 * Ch + 8 * C₄ * Ch ^ 2 + 4 * Real.pi + 1 with hC
  have hC1 : 1 ≤ C := by
    have := Real.pi_pos
    have : 0 ≤ 8 * C₄ * Ch ^ 2 := by positivity
    linarith
  refine ⟨C, max (max N₁ N₂) 3, ?_⟩
  intro f φ N Kε ob hS hN t ht z z' hZ
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN₁', hN₂'⟩, hN3⟩ := hN
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set L := lScale N with hLdef
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hL0 : 0 < L := by linarith
  set m := mLong β κ N with hmdef
  set ε := cutoffScale β N with hεdef
  set A := AStarLong β κ N with hAdef
  have hm0 : 0 < m := Real.rpow_pos_of_pos hL0 _
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hNpos _
  have hA0 : 0 < A := Real.rpow_pos_of_pos hL0 _
  set lg := Real.log N with hlg
  have hlg1 : 1 ≤ lg ^ 2 := one_le_log_sq hN3
  set l := m * lg ^ 2 with hldef
  have hl0 : 0 < l := by positivity
  have hmτ : m ≤ tauLong β κ N := mLong_le_tauLong hβ hκ.1 hN1
  have hτ := hN₂ N hN₂'
  have hτ0 : 0 < tauLong β κ N := Real.rpow_pos_of_pos hL0 _
  have hlτ : l ≤ 2 * tauLong β κ N * lg ^ 2 := by
    have : 0 ≤ tauLong β κ N * lg ^ 2 := by positivity
    have : l ≤ tauLong β κ N * lg ^ 2 := mul_le_mul_of_nonneg_right hmτ (by positivity)
    linarith
  have hC₄l : C₄ * l ≤ 1 / 8 := by
    have h1 : l ≤ 1 / (8 * C₄) := by
      have : l ≤ tauLong β κ N * lg ^ 2 := mul_le_mul_of_nonneg_right hmτ (by positivity)
      have h2 : 1 / (4 * C₄) = 2 * (1 / (8 * C₄)) := by field_simp; ring
      linarith
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hl1 : l ≤ 1 / 8 := by
    have : l ≤ C₄ * l := le_mul_of_one_le_left hl0.le hC₄1
    linarith
  have hm1 : m ≤ 1 := by
    have : m ≤ l := le_mul_of_one_le_right hm0.le hlg1
    linarith
  -- the relative path
  have hchar : IsVlasovCharacteristic e.sctx.ω e.sctx.f e.sctx.φ := hS.char
  set R : ℝ → Pos := fun s => e.ctx.relPos t s z z' with hRdef
  set Wv : ℝ → Pos := fun s => e.sctx.relVel t s z z' with hWdef
  have hRd : ∀ s, HasDerivAt R (Wv s) s := fun s =>
    (AvgCtx.pathAt_hasDerivAt_char hchar t z s).1.sub (AvgCtx.pathAt_hasDerivAt_char hchar t z' s).1
  have hWc : Continuous Wv := continuous_iff_continuousAt.2 fun s =>
    ((AvgCtx.pathAt_hasDerivAt_char hchar t z s).2.sub
      (AvgCtx.pathAt_hasDerivAt_char hchar t z' s).2).continuousAt
  have hRc : Continuous R := continuous_iff_continuousAt.2 fun s => (hRd s).continuousAt
  -- the closest approach
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 (by linarith : -l ≤ l))
    (hRc.norm.continuousOn)
  have hmin' : ∀ s ∈ Set.Icc (-l) l, ‖R s₀‖ ≤ ‖R s‖ := fun s hs => isMinOn_iff.1 hmin s hs
  set d := ‖R s₀‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  set a := Real.sqrt (ε ^ 2 + d ^ 2) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = ε ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  have hεa : ε ≤ a := Real.le_sqrt_of_sq_le (by have := sq_nonneg d; linarith)
  have hda : d ≤ a := Real.le_sqrt_of_sq_le (by have := sq_nonneg ε; linarith)
  -- `Z^*` as an integral
  have hZe : e.Zstar N t z z' = ((N : ℝ) * m * A)⁻¹ *
      ∫ s in (-l)..l, Real.exp (-|s| / m) * (ε ^ 2 + ‖R s‖ ^ 2)⁻¹ := rfl
  have hc1 : Continuous fun s => (ε ^ 2 + ‖R s‖ ^ 2)⁻¹ :=
    (continuous_const.add (hRc.norm.pow 2)).inv₀ fun s =>
      (show 0 < ε ^ 2 + ‖R s‖ ^ 2 by positivity).ne'
  have hc0 : Continuous fun s => Real.exp (-|s| / m) * (ε ^ 2 + ‖R s‖ ^ 2)⁻¹ :=
    (Real.continuous_exp.comp (continuous_abs.neg.div_const m)).mul hc1
  have hint1 : ∫ s in (-l)..l, Real.exp (-|s| / m) * (ε ^ 2 + ‖R s‖ ^ 2)⁻¹ ≤
      ∫ s in (-l)..l, (ε ^ 2 + ‖R s‖ ^ 2)⁻¹ := by
    refine intervalIntegral.integral_mono_on (by linarith) (hc0.intervalIntegrable _ _)
      (hc1.intervalIntegrable _ _) fun s _ => ?_
    have h1 : Real.exp (-|s| / m) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := abs_nonneg s
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hm0.le)
    have h2 : 0 ≤ (ε ^ 2 + ‖R s‖ ^ 2)⁻¹ := by positivity
    exact mul_le_of_le_one_left h2 h1
  have hint2 : ∫ s in (-l)..l, (ε ^ 2 + ‖R s‖ ^ 2)⁻¹ ≤ 2 * l * (a ^ 2)⁻¹ := by
    have := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -l ≤ l)
      (hc1.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (fun s hs => ?_ : ∀ s ∈ Set.Icc (-l) l, (ε ^ 2 + ‖R s‖ ^ 2)⁻¹ ≤ (a ^ 2)⁻¹)
    · refine this.trans (le_of_eq ?_)
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    · rw [ha2]
      have h1 := hmin' s hs
      exact inv_anti₀ (by positivity) (by have := pow_le_pow_left₀ hd0 h1 2; linarith)
  have hNmA : 0 < (N : ℝ) * m * A := by positivity
  have hheight : (N : ℝ) * A * a ^ 2 ≤ 2 * lg ^ 2 := by
    have h1 : 1 ≤ ((N : ℝ) * m * A)⁻¹ * (2 * l * (a ^ 2)⁻¹) := by
      refine hZ.trans ?_
      rw [hZe]
      exact mul_le_mul_of_nonneg_left (hint1.trans hint2) (by positivity)
    rw [hldef] at h1
    have e1 : ((N : ℝ) * m * A)⁻¹ * (2 * (m * lg ^ 2) * (a ^ 2)⁻¹) =
        2 * lg ^ 2 / ((N : ℝ) * A * a ^ 2) := by field_simp
    rw [e1, le_div_iff₀ (by positivity)] at h1
    linarith
  -- the dyadic radius
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := a / ε) (y := (2 : ℝ))
    ((one_le_div hε0).2 hεa) (by norm_num)
  have hr : shellScaleLong β N k = 2 ^ k * ε := rfl
  set r := shellScaleLong β N k with hrdef
  have hr0 : 0 < r := by rw [hr]; positivity
  have hra : r ≤ a := by rw [hr, ← le_div_iff₀ hε0]; exact hk1
  have har : a < 2 * r := by
    rw [hr]
    have := (div_lt_iff₀ hε0).1 hk2
    rw [pow_succ] at this; linarith
  have hLσ : 1 ≤ L ^ σ := Real.one_le_rpow hL1 hσ.le
  have hLσ2 : L ^ (σ / 2) ≤ L ^ σ := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hLσ2' : (L ^ (σ / 2)) ^ 2 = L ^ σ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hlgCh : lg ^ 2 ≤ Ch * L ^ (σ / 2) := hCh N hN1
  refine ⟨k, ?_, ⟨s₀, hs₀, by linarith⟩, ?_⟩
  · -- `r ≼ (N A_*)^{-1/2}`
    set X : ℝ := C * L ^ σ * ((N : ℝ) * A) ^ (-(1 / 2 : ℝ)) with hX
    have hX0 : 0 ≤ X := by positivity
    have hNA : 0 < (N : ℝ) * A := by positivity
    have hq : (((N : ℝ) * A) ^ (-(1 / 2 : ℝ))) ^ 2 = ((N : ℝ) * A)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNA.le,
        show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    have hX2 : X ^ 2 = C ^ 2 * (L ^ σ) ^ 2 * ((N : ℝ) * A)⁻¹ := by
      rw [hX, mul_pow, mul_pow, hq]
    have hsq : r ^ 2 ≤ X ^ 2 := by
      rw [hX2]
      have h1 : r ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hr0.le hra 2
      have h2 : a ^ 2 ≤ 2 * lg ^ 2 * ((N : ℝ) * A)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
      have h3 : 2 * lg ^ 2 ≤ C ^ 2 * (L ^ σ) ^ 2 := by
        have h4 : 2 * Ch ≤ C := by
          rw [hC]
          have : 0 ≤ 8 * C₄ * Ch ^ 2 := by positivity
          linarith [Real.pi_pos]
        have h5 : C ≤ C ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hC1
        have h6 : L ^ σ ≤ (L ^ σ) ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_right (by linarith) hLσ
        have h7 : 0 ≤ Ch := hCh0.le
        calc 2 * lg ^ 2 ≤ 2 * (Ch * L ^ σ) :=
              mul_le_mul_of_nonneg_left (hlgCh.trans (mul_le_mul_of_nonneg_left hLσ2 h7))
                (by norm_num)
          _ = (2 * Ch) * L ^ σ := by ring
          _ ≤ C ^ 2 * (L ^ σ) ^ 2 := by
              apply mul_le_mul (h4.trans h5) h6 (by positivity) (by positivity)
      have h8 : 0 ≤ ((N : ℝ) * A)⁻¹ := by positivity
      calc r ^ 2 ≤ 2 * lg ^ 2 * ((N : ℝ) * A)⁻¹ := h1.trans h2
        _ ≤ C ^ 2 * (L ^ σ) ^ 2 * ((N : ℝ) * A)⁻¹ := mul_le_mul_of_nonneg_right h3 h8
    exact (pow_le_pow_iff_left₀ hr0.le hX0 two_ne_zero).1 hsq
  · -- `|u| ≼ U_r`
    have hvis : ∃ s ∈ Set.Icc (-l) l,
        ‖(shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ).relPos t s z z'‖ ≤ 1 * a :=
      ⟨s₀, hs₀, by rw [one_mul]; exact hda⟩
    obtain ⟨-, hWv, -⟩ := hproj f φ hLS N hN₁' t ht l hl0 hlτ a ha0 z z' hvis
    set u := z.2 - z'.2 with hu
    have hUr : ((N : ℝ) * m * a * A)⁻¹ ≤ UrLong β κ N r := by
      unfold UrLong
      exact inv_anti₀ (by positivity) (by gcongr)
    have hU0 : 0 ≤ ((N : ℝ) * m * a * A)⁻¹ := by positivity
    by_cases hcase : ‖u‖ ≤ 4 * C₄ * l * a
    · have h1 : 4 * C₄ * l * a ≤ C * L ^ σ * ((N : ℝ) * m * a * A)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        have h2 : 4 * C₄ * l * a * ((N : ℝ) * m * a * A) =
            4 * C₄ * m ^ 2 * lg ^ 2 * ((N : ℝ) * A * a ^ 2) := by rw [hldef]; ring
        rw [h2]
        have h3 : m ^ 2 ≤ 1 := pow_le_one₀ hm0.le hm1
        have h4 : lg ^ 4 ≤ Ch ^ 2 * L ^ σ := by
          rw [← hLσ2']
          have : lg ^ 4 = (lg ^ 2) ^ 2 := by ring
          rw [this]
          have := pow_le_pow_left₀ (by positivity) hlgCh 2
          rw [mul_pow] at this; exact this
        have h5 : 8 * C₄ * Ch ^ 2 ≤ C := by rw [hC]; linarith [Real.pi_pos, hCh0]
        calc 4 * C₄ * m ^ 2 * lg ^ 2 * ((N : ℝ) * A * a ^ 2) ≤
            4 * C₄ * m ^ 2 * lg ^ 2 * (2 * lg ^ 2) :=
              mul_le_mul_of_nonneg_left hheight (by positivity)
          _ = 8 * C₄ * m ^ 2 * lg ^ 4 := by ring
          _ ≤ 8 * C₄ * 1 * (Ch ^ 2 * L ^ σ) := by gcongr
          _ = (8 * C₄ * Ch ^ 2) * L ^ σ := by ring
          _ ≤ C * L ^ σ := mul_le_mul_of_nonneg_right h5 (by positivity)
      calc ‖u‖ ≤ 4 * C₄ * l * a := hcase
        _ ≤ C * L ^ σ * ((N : ℝ) * m * a * A)⁻¹ := h1
        _ ≤ C * L ^ σ * UrLong β κ N r := mul_le_mul_of_nonneg_left hUr (by positivity)
    · rw [not_le] at hcase
      have hu0 : 0 < ‖u‖ := lt_of_le_of_lt (by positivity) hcase
      have hW2 : ∀ s ∈ Set.Icc (-l) l, ‖Wv s - u‖ ≤ ‖u‖ / 2 := by
        intro s hs
        have h1 := hWv s hs
        have h2 : C₃ ≤ C₄ := by have := le_abs_self C₃; linarith
        have h3 : 0 ≤ l * (a + l * ‖u‖) := by positivity
        have h4 : C₃ * l * (a + l * ‖u‖) ≤ C₄ * l * (a + l * ‖u‖) := by
          have := mul_le_mul_of_nonneg_right h2 h3
          linarith
        have h5 : C₄ * l * (l * ‖u‖) ≤ ‖u‖ / 8 := by
          have h7 : C₄ * l * l ≤ C₄ * l * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have h8 := mul_le_mul_of_nonneg_right h7 (norm_nonneg u)
          have h9 : C₄ * l * 1 * ‖u‖ ≤ 1 / 8 * ‖u‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u)
          linarith
        have h6 : C₄ * l * a ≤ ‖u‖ / 4 := by linarith
        calc ‖Wv s - u‖ ≤ C₃ * l * (a + l * ‖u‖) := h1
          _ ≤ C₄ * l * (a + l * ‖u‖) := h4
          _ = C₄ * l * a + C₄ * l * (l * ‖u‖) := by ring
          _ ≤ ‖u‖ / 2 := by linarith
      have hI := badaux_integral_path_le hl0.le hε0 hu0 hRd hWc hW2 hmin' hd0
      have h1 : 1 ≤ ((N : ℝ) * m * A)⁻¹ * (4 * Real.pi / (a * ‖u‖)) := by
        refine hZ.trans ?_
        rw [hZe]
        exact mul_le_mul_of_nonneg_left (hint1.trans hI) (by positivity)
      have e1 : ((N : ℝ) * m * A)⁻¹ * (4 * Real.pi / (a * ‖u‖)) =
          4 * Real.pi * ((N : ℝ) * m * a * A)⁻¹ / ‖u‖ := by field_simp
      rw [e1, le_div_iff₀ hu0, one_mul] at h1
      have h2 : 4 * Real.pi ≤ C * L ^ σ := by
        have h3 : 4 * Real.pi ≤ C := by
          rw [hC]
          have : 0 ≤ 8 * C₄ * Ch ^ 2 := by positivity
          linarith [hCh0]
        exact h3.trans (le_mul_of_one_le_right (by linarith) hLσ)
      calc ‖u‖ ≤ 4 * Real.pi * ((N : ℝ) * m * a * A)⁻¹ := h1
        _ ≤ C * L ^ σ * ((N : ℝ) * m * a * A)⁻¹ := mul_le_mul_of_nonneg_right h2 hU0
        _ ≤ C * L ^ σ * UrLong β κ N r := mul_le_mul_of_nonneg_left hUr (by positivity)

/-- Conditional probability of such a visit, given one particle (rev3 L1199-1203; B.4.7).  The
velocity constant `Cv` of the event is quantified before the constant `C` of the bound
(orchestrator restatement, DEVLOG 2026-12-18: with one shared constant, `C = 0` made the event
null and the statement void).  The bound carries `L^{5σ}`: the velocity window `C_v L^σ U_r` enters
cubed and the time window `m log²N` once more (second orchestrator restatement, DEVLOG
2026-12-18; with `L^σ` the statement was false). -/
def BadPairProbStatement : Prop :=
  ∀ Cv : ℝ, PairDet fun N σ C e t =>
    ∀ z : Phase, ∀ k : ℕ,
      e.mu t {z' | (∃ s ∈ Set.Icc (-(mLong e.β e.κ N * Real.log N ^ 2))
            (mLong e.β e.κ N * Real.log N ^ 2),
          ‖e.ctx.relPos t s z z'‖ ≤ 2 * shellScaleLong e.β N k) ∧
        ‖z.2 - z'.2‖ ≤ Cv * lScale N ^ σ * UrLong e.β e.κ N (shellScaleLong e.β N k)} ≤
      ENNReal.ofReal (C * lScale N ^ (5 * σ) *
        (UrLong e.β e.κ N (shellScaleLong e.β N k) ^ 3 * shellScaleLong e.β N k ^ 2 *
          (shellScaleLong e.β N k +
            mLong e.β e.κ N * UrLong e.β e.κ N (shellScaleLong e.β N k))))

/-- rev3 L1199-1203 (B.4.7). Route: mesh of step `r/U_r`, phase density bound
(`bad_pair_prob_sub`, `BadPairsAux.lean`).  With the earlier bound `C L^σ` the statement was false:
the event contains `{|x - x'| ≤ 2r, |v - v'| ≤ C_v L^σ U}` (visit at `s = 0`), of measure
`≳ r³ C_v³ L^{3σ} U³` where `g_t` is bounded below, while for shells with `N A_* r² ≥ 1`
(`r ≥ m U`) that bound is `≤ 2 C L^σ U³ r³`. -/
theorem bad_pair_prob : BadPairProbStatement :=
  bad_pair_prob_sub

/-- `(N² m³ ε² A_*⁴)⁻¹ = L^{a_0 + 8κ} ≪ p` (rev3 L1203-1205; B.4.7), for `β ∈ [1/2, 14/25]`. -/
theorem bad_pair_exponent {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 2 ≤ N) :
    ((N : ℝ) ^ 2 * mLong β κ N ^ 3 * cutoffScale β N ^ 2 * AStarLong β κ N ^ 4)⁻¹ =
        lScale N ^ (aZero β + 8 * κ) ∧ aZero β + 8 * κ < aExp β κ := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨-, -, hNL, hεL⟩ := pairtotal_scales β κ hN1
  have hL : 0 < lScale N := lt_of_lt_of_le one_pos (lScale_one_le hN1)
  refine ⟨?_, by unfold aExp; linarith [hκ.1]⟩
  rw [hNL, hεL]
  unfold mLong AStarLong
  rw [← Real.rpow_natCast (lScale N ^ (42 : ℝ)), ← Real.rpow_natCast (lScale N ^ (-eExp β κ)),
    ← Real.rpow_natCast (lScale N ^ (-(42 * β))),
    ← Real.rpow_natCast (lScale N ^ (max 0 (9 * yExp β / 10 - 21 / 10) + 7 * κ)),
    ← Real.rpow_mul hL.le, ← Real.rpow_mul hL.le, ← Real.rpow_mul hL.le, ← Real.rpow_mul hL.le,
    ← Real.rpow_add hL, ← Real.rpow_add hL, ← Real.rpow_add hL, ← Real.rpow_neg hL.le]
  congr 1
  have h := badaux_exponent_identity β
  have hy : yExp β = 42 * β - 21 := rfl
  unfold eExp
  push_cast
  linarith

/-- **Number of labels with `Z^* ≥ 1`** (rev3 L1205-1207; B.4.7): with parameter `A` on `eq:occ`,
`#{i : ∃ k ≠ i, Z^*_{ik} ≥ 1} ≤ C_A L^σ p`. -/
def BadPairsCountStatement : Prop :=
  PairFixedTime fun N σ _ _ _ CA e t Z =>
    (((Finset.univ : Finset (Fin N)).filter
      (fun i => ∃ k, k ≠ i ∧ 1 ≤ e.Zstar N t (Z i) (Z k))).card : ℝ) ≤
        CA * lScale N ^ σ * pLong e.β e.κ N

/-- `Z^*` is symmetric in the pair (`|R_s|` is symmetric); local copy of `PairEnv.Zstar_comm`
(`RowGoodAux.lean`, downstream). -/
theorem bad_Zstar_comm (e : PairEnv) (N : ℕ) (t : ℝ) (z z' : Phase) :
    e.Zstar N t z z' = e.Zstar N t z' z := by
  unfold PairEnv.Zstar
  have : ∀ s, ‖e.ctx.relPos t s z z'‖ = ‖e.ctx.relPos t s z' z‖ := fun s => by
    unfold AvgCtx.relPos
    exact norm_sub_rev _ _
  simp_rw [this]

/-- **The relation `Z^* ≥ 1` is measurable** (leaf, risk L; node B.4.7).  Informal proof:
`relPos` is jointly continuous (`IsVlasovCharacteristic.continuous_aux`), so the parametric
integral `Z^*` is measurable in `(z, z')` (`rowg_measurable_param_integral`,
`rowg_measurable_Zstar` in `RAux.lean`, transported to pairs by `Z ↦ (z, z', …)`). -/
theorem bad_pair_rel_measurable : PairDet fun N _σ _C e t =>
    MeasurableSet {q : Phase × Phase | 1 ≤ e.Zstar N t q.1 q.2} := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  refine ⟨0, 0, fun f φ N Kε ob hS _ t _ => ?_⟩
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hN2 : 2 ≤ N := hS.two_le
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hZ := rowg_measurable_Zstar e N hN2 hS.sol hS.char i0 i1
  have hc : Measurable fun q : Phase × Phase =>
      ((t, fun j : Fin N => if j.val = 0 then q.1 else q.2) : ℝ × Config N) := by
    refine measurable_const.prodMk (measurable_pi_iff.2 fun j => ?_)
    by_cases hj : j.val = 0
    · simp only [hj, if_true]; exact measurable_fst
    · simp only [hj, if_false]; exact measurable_snd
  have h := hZ.comp hc
  have h1 : (fun q : Phase × Phase => e.Zstar N t q.1 q.2) =
      (fun q : ℝ × Config N => e.Zstar N q.1 (q.2 i0) (q.2 i1)) ∘ fun q : Phase × Phase =>
        ((t, fun j : Fin N => if j.val = 0 then q.1 else q.2) : ℝ × Config N) := by
    funext q
    simp [i0, i1]
  have h2 : Measurable fun q : Phase × Phase => e.Zstar N t q.1 q.2 := by rw [h1]; exact h
  exact measurableSet_le measurable_const h2

/-- **Row probability of `Z^* ≥ 1`** (leaf, risk M; rev3 L1203-1205, B.4.7): for each `z`,
`μ_t {z' : Z^*(z, z') ≥ 1} ≼ L^{a_0 + 8κ} / N²`.  Informal proof: by `bad_pair_visits` the event
implies a dyadic visit at some shell `k ≤ shellCountLong` (`≲ log N` shells, absorbed in `L^σ`);
`bad_pair_prob_sub` (the corrected `bad_pair_prob`, subpower `L^{5σ}`) bounds each by
`C L^{5σ} U_r³ r² (r + m U_r)`; summing over the geometric radii `r = 2^k ε ≼ (N A_*)^{-1/2}`
(`badaux_shell_sum`) and using `bad_pair_exponent` gives `N⁻² (N² m³ ε² A_*⁴)⁻¹ = L^{a_0 + 8κ}/N²`;
all at `σ/7`. -/
theorem bad_pair_row_prob : PairDet fun N σ C e t =>
    ∀ z : Phase, e.mu t {z' | 1 ≤ e.Zstar N t z z'} ≤
      ENNReal.ofReal (C * lScale N ^ σ * (lScale N ^ (aZero e.β + 8 * e.κ) / (N : ℝ) ^ 2)) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  set σ' : ℝ := σ / 7 with hσ'
  have hσ'0 : 0 < σ' := by positivity
  obtain ⟨Cv, Nv, hvis⟩ := bad_pair_visits ω T β c C₀ κ χ W n fin ϕ Cg hD σ' hσ'0
  obtain ⟨Cp, Np, hprob⟩ := bad_pair_prob_sub Cv ω T β c C₀ κ χ W n fin ϕ Cg hD σ' hσ'0
  refine ⟨2 * |Cp| * (Cv ^ 2 + 1), max (max Nv Np) 2, fun f φ N Kε ob hS hN t ht z => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNv, hNp⟩, hN2⟩ := hN
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set L := lScale N with hLdef
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hL0 : 0 < L := by linarith
  set m := mLong β κ N with hmdef
  set ε := cutoffScale β N with hεdef
  set A := AStarLong β κ N with hAdef
  have hm0 : 0 < m := Real.rpow_pos_of_pos hL0 _
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hNpos _
  have hA0 : 0 < A := Real.rpow_pos_of_pos hL0 _
  have hNA : 0 < (N : ℝ) * A := by positivity
  set X : ℝ := Cv * L ^ σ' * ((N : ℝ) * A) ^ (-(1 / 2 : ℝ)) with hX
  set M : ℕ := ⌈X / ε⌉₊ + 1 with hM
  set S : Finset ℕ := (Finset.range M).filter (fun k => shellScaleLong β N k ≤ X) with hSdef
  set E : ℕ → Set Phase := fun k => {z' | (∃ s ∈ Set.Icc (-(m * Real.log N ^ 2))
        (m * Real.log N ^ 2), ‖e.ctx.relPos t s z z'‖ ≤ 2 * shellScaleLong β N k) ∧
      ‖z.2 - z'.2‖ ≤ Cv * L ^ σ' * ((N : ℝ) * m * shellScaleLong β N k * A)⁻¹} with hE
  have hsub : {z' | 1 ≤ e.Zstar N t z z'} ⊆ ⋃ k ∈ S, E k := by
    intro z' hz'
    obtain ⟨k, hk1, hk2, hk3⟩ := hvis f φ N Kε ob hS hNv t ht z z' hz'
    refine Set.mem_biUnion (x := k) ?_ ⟨hk2, hk3⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hk1⟩
    have h1 : (2 : ℝ) ^ k ≤ X / ε := by
      rw [le_div_iff₀ hε0]; exact hk1
    have h2 : ((k : ℕ) : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : ((k : ℕ) : ℝ) < ((⌈X / ε⌉₊ : ℕ) : ℝ) := lt_of_lt_of_le h2 (h1.trans (Nat.le_ceil _))
    have h4 : k < ⌈X / ε⌉₊ := by exact_mod_cast h3
    omega
  set Tk : ℕ → ℝ := fun k => ((N : ℝ) * m * (2 ^ k * ε) * A)⁻¹ ^ 3 * (2 ^ k * ε) ^ 2 *
      ((2 ^ k * ε) + m * ((N : ℝ) * m * (2 ^ k * ε) * A)⁻¹) with hTk
  have hTk0 : ∀ k, 0 ≤ Tk k := fun k => by rw [hTk]; positivity
  have hEk : ∀ k ∈ S, e.mu t (E k) ≤ ENNReal.ofReal (|Cp| * L ^ (5 * σ') * Tk k) := by
    intro k _
    refine (hprob f φ N Kε ob hS hNp t ht z k).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self Cp)
      (Real.rpow_nonneg hL0.le _)) (hTk0 k)
  set Q : ℝ := Cv ^ 2 * (L ^ σ') ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hSQ : ∀ k ∈ S, (N : ℝ) * A * (2 ^ k * ε) ^ 2 ≤ Q := by
    intro k hk
    have hk' : 2 ^ k * ε ≤ X := (Finset.mem_filter.1 hk).2
    have hr0 : 0 ≤ 2 ^ k * ε := by positivity
    have hX0 : 0 ≤ X := hr0.trans hk'
    have hsq : (2 ^ k * ε) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hr0 hk' 2
    have hq : (((N : ℝ) * A) ^ (-(1 / 2 : ℝ))) ^ 2 = ((N : ℝ) * A)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNA.le,
        show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    have hX2 : X ^ 2 = Q * ((N : ℝ) * A)⁻¹ := by
      rw [hX, mul_pow, mul_pow, hq, hQ]
    rw [hX2] at hsq
    have := mul_le_mul_of_nonneg_left hsq hNA.le
    rwa [show (N : ℝ) * A * (Q * ((N : ℝ) * A)⁻¹) = Q by field_simp] at this
  have hsum := badaux_shell_sum hNpos hm0 hA0 hε0 hQ0 S hSQ
  obtain ⟨hexp, -⟩ := bad_pair_exponent hD.β_mem hD.κ_mem hN2
  rw [← hmdef, ← hεdef, ← hAdef] at hexp
  rw [hexp] at hsum
  have hLσ' : 1 ≤ L ^ σ' := Real.one_le_rpow hL1 hσ'0.le
  have hL7 : L ^ (5 * σ') * (L ^ σ') ^ 2 = L ^ σ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0, hσ']
    congr 1; push_cast; ring
  have hY0 : 0 ≤ L ^ (aZero β + 8 * κ) / (N : ℝ) ^ 2 := by positivity
  calc e.mu t {z' | 1 ≤ e.Zstar N t z z'} ≤ e.mu t (⋃ k ∈ S, E k) := measure_mono hsub
    _ ≤ ∑ k ∈ S, e.mu t (E k) := measure_biUnion_finset_le S E
    _ ≤ ∑ k ∈ S, ENNReal.ofReal (|Cp| * L ^ (5 * σ') * Tk k) := Finset.sum_le_sum hEk
    _ = ENNReal.ofReal (∑ k ∈ S, |Cp| * L ^ (5 * σ') * Tk k) :=
        (ENNReal.ofReal_sum_of_nonneg fun k _ => by have := hTk0 k; positivity).symm
    _ ≤ ENNReal.ofReal (2 * |Cp| * (Cv ^ 2 + 1) * L ^ σ *
          (L ^ (aZero β + 8 * κ) / (N : ℝ) ^ 2)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum]
        have h2 : L ^ (5 * σ') * (Q + 1) ≤ (Cv ^ 2 + 1) * L ^ σ := by
          rw [← hL7, hQ]
          have h3 : 1 ≤ (L ^ σ') ^ 2 := one_le_pow₀ hLσ'
          have h4 : 0 ≤ L ^ (5 * σ') := by positivity
          have h5 : Cv ^ 2 * (L ^ σ') ^ 2 + 1 ≤ (Cv ^ 2 + 1) * (L ^ σ') ^ 2 := by
            nlinarith [sq_nonneg Cv]
          calc L ^ (5 * σ') * (Cv ^ 2 * (L ^ σ') ^ 2 + 1) ≤
              L ^ (5 * σ') * ((Cv ^ 2 + 1) * (L ^ σ') ^ 2) := mul_le_mul_of_nonneg_left h5 h4
            _ = (Cv ^ 2 + 1) * (L ^ (5 * σ') * (L ^ σ') ^ 2) := by ring
        calc |Cp| * L ^ (5 * σ') * ∑ k ∈ S, Tk k ≤
            |Cp| * L ^ (5 * σ') * (2 * (Q + 1) * (L ^ (aZero β + 8 * κ) / (N : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 2 * |Cp| * (L ^ (5 * σ') * (Q + 1)) * (L ^ (aZero β + 8 * κ) / (N : ℝ) ^ 2) := by
              ring
          _ ≤ 2 * |Cp| * ((Cv ^ 2 + 1) * L ^ σ) * (L ^ (aZero β + 8 * κ) / (N : ℝ) ^ 2) := by
              gcongr
          _ = _ := by ring

/-- rev3 L1205-1207 (B.4.7). Route: Lemma `forest` (B.2.5) and the two claims above. -/
theorem bad_pairs_count : BadPairsCountStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hκ0 : 0 < κ := hD.κ_mem.1
  have hκ1 : κ < 1 / 100000 := hD.κ_mem.2
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨ha0, ha1⟩ := aZero_bounds hD.β_mem
  obtain ⟨cf, hcf, Nf, hF⟩ := forest_lemma_general (c₁ := 1 / 2) (c₂ := κ / 42) (by norm_num)
    (by positivity)
  obtain ⟨C0, Np, hp⟩ := bad_pair_row_prob ω T β c C₀ κ χ W n fin ϕ Cg hD κ hκ0
  obtain ⟨Cm, Nm, hm⟩ := bad_pair_rel_measurable ω T β c C₀ κ χ W n fin ϕ Cg hD 1 one_pos
  obtain ⟨N1, ev1⟩ := eventually_mul_lScale_rpow_le |C0| (x := 9 * κ + aZero β) (y := 21)
    (by linarith)
  refine ⟨1, one_pos, fun σ hσ => ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩⟩
  refine ⟨max |C0| (max 1 (A / cf)), max (max Nf (max Np Nm)) (max N1 3), fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNf, hNp, hNm⟩, hN1', hN3⟩ := hN
  have hN2 : 2 ≤ N := hS.two_le
  have hN1 : 1 ≤ N := by omega
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have hprob : IsProbabilityMeasure (e.mu t) :=
    referenceDensity_isProbability hLD hLS hN2 ht
  have hpz : ∀ z : Phase, e.mu t {z' | 1 ≤ e.Zstar N t z z'} ≤
      ENNReal.ofReal (C0 * lScale N ^ κ * (lScale N ^ (aZero β + 8 * κ) / (N : ℝ) ^ 2)) :=
    hp f φ N Kε ob hS hNp t ht
  have hmz : MeasurableSet {q : Phase × Phase | 1 ≤ e.Zstar N t q.1 q.2} :=
    hm f φ N Kε ob hS hNm t ht
  set L := lScale N with hLdef
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hL : 0 < L := by linarith
  have hNL : (N : ℝ) = L ^ (42 : ℝ) := (pairtotal_scales β κ hN1).2.2.1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  set X : ℝ := L ^ (9 * κ + aZero β) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos hL _
  have hLκ : L ^ κ * L ^ (aZero β + 8 * κ) = X := by
    rw [← Real.rpow_add hL, hX]; ring_nf
  set π : ℝ := |C0| * L ^ κ * (L ^ (aZero β + 8 * κ) / (N : ℝ) ^ 2) with hπ
  have hπ0 : 0 ≤ π := by positivity
  have hπeq : π = |C0| * X / (N : ℝ) ^ 2 := by
    rw [hπ, ← hLκ]; ring
  have h42 : (N : ℝ) = L ^ (21 : ℝ) * L ^ (21 : ℝ) := by
    rw [hNL, ← Real.rpow_add hL]; norm_num
  have h1 : (N : ℝ) * π ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have e1 : (N : ℝ) ^ (-(1 / 2 : ℝ)) = (L ^ (21 : ℝ))⁻¹ := by
      rw [hNL, ← Real.rpow_mul hL.le, ← Real.rpow_neg hL.le]
      norm_num
    have hev : |C0| * X ≤ L ^ (21 : ℝ) := ev1 N hN1'
    have hL21 : 0 < L ^ (21 : ℝ) := Real.rpow_pos_of_pos hL _
    rw [e1, hπeq]
    have : (N : ℝ) * (|C0| * X / (N : ℝ) ^ 2) = |C0| * X / N := by field_simp
    rw [this, div_le_iff₀ hN0]
    calc |C0| * X ≤ L ^ (21 : ℝ) := hev
      _ = (L ^ (21 : ℝ))⁻¹ * (N : ℝ) := by rw [h42]; field_simp
  set CA : ℝ := max |C0| (max 1 (A / cf)) with hCA
  have hCA1 : 1 ≤ CA := (le_max_left 1 _).trans (le_max_right _ _)
  have hCA0 : |C0| ≤ CA := le_max_left _ _
  have hCAf : A / cf ≤ CA := (le_max_right 1 _).trans (le_max_right _ _)
  have hpe : pLong β κ N = L ^ (aZero β + 10 * κ) := rfl
  have hp1 : 1 ≤ pLong β κ N := by
    rw [hpe]; exact Real.one_le_rpow hL1 (by linarith)
  have hσL : 1 ≤ L ^ σ := Real.one_le_rpow hL1 hσ.le
  set u : ℝ := CA * L ^ σ * pLong β κ N with hu
  have hu1 : 1 ≤ u := by
    rw [hu]
    have := one_le_mul_of_one_le_of_one_le hCA1 hσL
    exact one_le_mul_of_one_le_of_one_le this hp1
  have h2 : (N : ℝ) ^ 2 * 1 * π ≤ (N : ℝ) ^ (-(κ / 42)) * u := by
    have e2 : (N : ℝ) ^ (-(κ / 42)) = (L ^ κ)⁻¹ := by
      rw [hNL, ← Real.rpow_mul hL.le, ← Real.rpow_neg hL.le]
      congr 1; ring
    have e3 : (N : ℝ) ^ 2 * 1 * π = |C0| * X := by
      rw [hπeq]; field_simp
    have e4 : L ^ (aZero β + 10 * κ) = X * L ^ κ := by
      rw [hX, ← Real.rpow_add hL]; ring_nf
    have hLκ0 : 0 < L ^ κ := Real.rpow_pos_of_pos hL _
    rw [e2, e3, hu, hpe, e4]
    have : (L ^ κ)⁻¹ * (CA * L ^ σ * (X * L ^ κ)) = CA * L ^ σ * X := by
      field_simp
    rw [this]
    have h5 : |C0| * X ≤ CA * X := mul_le_mul_of_nonneg_right hCA0 hX0.le
    have h6 : CA * X ≤ CA * L ^ σ * X := by
      have : 0 ≤ CA * X := by positivity
      nlinarith
    exact h5.trans h6
  have := hprob
  have hlog : 1 ≤ Real.log N := by
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact h3.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN3))
  have hforest := hF N hNf (e.mu t) Set.univ (fun z z' => 1 ≤ e.Zstar N t z z') MeasurableSet.univ
    hmz (fun z z' => by rw [bad_Zstar_comm e N t z z']) 1 π u zero_le_one hπ0 hu1
    (by simp) (fun z => (hpz z).trans (ENNReal.ofReal_le_ofReal (by
      rw [hπ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
        (Real.rpow_nonneg hL.le _)) (by positivity)))) h1 h2
  unfold ParamExcLong
  refine le_trans (measure_mono ?_) (hforest.trans (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.2 ?_)))
  · rintro Z ⟨-, hZ⟩
    classical
    simp only [Set.mem_ofPred_eq, not_le] at hZ ⊢
    simp only [Set.mem_univ, true_and]
    exact hZ.le
  · have hcu : A * pLong β κ N ≤ cf * u := by
      have : A ≤ cf * CA := by
        have := mul_le_mul_of_nonneg_left hCAf hcf.le
        rwa [mul_div_cancel₀ _ hcf.ne'] at this
      calc A * pLong β κ N ≤ cf * CA * pLong β κ N :=
            mul_le_mul_of_nonneg_right this (by linarith)
        _ ≤ cf * CA * L ^ σ * pLong β κ N := by
            have : 0 ≤ cf * CA * pLong β κ N := by positivity
            nlinarith
        _ = cf * u := by rw [hu]; ring
    have : cf * u ≤ cf * u * Real.log N := le_mul_of_one_le_right (by positivity) hlog
    linarith

end CoulombCutoff

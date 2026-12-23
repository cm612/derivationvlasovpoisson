module

public import CoulombCutoff.Long.S4Pair.PairTotalAux

/-!
# rev3 §4.2: totals over pairs (`eq:pairtotal`, node B.4.5)

Realises `eq:pairtotal` (rev3 L1153-1167): on `eq:occ`, with parameter `A`,
`|∑_{i<j} P^τ_{ij}| + |∑_{i<j} B^τ_{ij}| ≪ p` and `N⁻¹ |∑_{i<j} U^{K_ε - K^τ}_{ij}| ≲ A p`
(the constant in front of `A p` independent of `A` and of the occupation constants; "only the last
operator norm enters it").  Route: `eq:glz` for `N P^τ/τ`, `N B^τ`, `U^{K_ε-K^τ}` (A.I6.5)
= rev4 A.S4.6.

Lean form: `PairFixedTime`; `≪ p` is `≤ CA L^{-c₁} p` with `c₁` the `≪` exponent of the shell;
`≲ A p` is `≤ C A p` with `C` before `A`.
Differs from the paper: the sums are over unordered pairs `i < j` as printed.

Proof: `pairtotal_bound_of_data` (glz tail, scale arithmetic, union bound) from the kernel data
`pairtotal_data_PB`, `pairtotal_data_U` of `PairTotalAux`.

Main declarations: `PairTotalStatement`, `pairtotal_bound_of_data`, `pairtotal_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`eq:pairtotal`** (rev3 L1153-1167; B.4.5); see the module docstring. -/
def PairTotalStatement : Prop :=
  PairFixedTime fun N _ c₁ C A CA e t Z =>
    |pairwiseSum (e.primP N (tauLong e.β e.κ N) t) Z| +
        |pairwiseSum (e.primB N (tauLong e.β e.κ N) t) Z| ≤
      CA * lScale N ^ (-c₁) * pLong e.β e.κ N ∧
    (N : ℝ)⁻¹ * |pairwiseSum (e.UDiff N t) Z| ≤ C * A * pLong e.β e.κ N

/-! ### `eq:pairtotal` from the data -/

/-- **`eq:pairtotal` from the kernel data** (rev3 L1153-1167; B.4.5): `c₁ = κ/4`, `C =
8 e C_g (C_U + 1)`, `C_A = 1`. -/
theorem pairtotal_bound_of_data (hPB : PairTotalDataPBStatement)
    (hU : PairTotalDataUStatement) : PairTotalStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg' hD
  obtain ⟨Cg, hCg, hglz⟩ := glz_tail_exp
  obtain ⟨CU, hCU, hUd⟩ := hU ω T β c C₀ κ χ W n fin ϕ Cg' hD
  have hκ := hD.κ_mem
  have hκ0 : 0 < κ := hκ.1
  have hκ1 : κ < 1 / 100000 := hκ.2
  have hκ4 : 0 < κ / 4 := by linarith
  have hLD : LongData ω T β c κ W n fin ϕ Cg' :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨ha0, ha1⟩ := aZero_bounds hD.β_mem
  have hβ1 := hD.β_mem.2
  refine ⟨κ / 4, hκ4, fun σ _ => ?_⟩
  obtain ⟨CP, NP, hPd⟩ := hPB ω T β c C₀ κ χ W n fin ϕ Cg' hD (κ / 4) hκ4
  obtain ⟨CU', NU, hUd'⟩ := hUd (κ / 4) hκ4
  set E := Real.exp 1 with hE
  have hE0 : 0 < E := Real.exp_pos 1
  set C6 : ℝ := 8 * E * Cg * (CU + 1) with hC6
  have hC6 : 0 < C6 := by positivity
  refine ⟨C6, fun A hA C₁ C₂ _ => ?_⟩
  have hA0 : 0 < A := by linarith
  -- eventual inequalities (exponents: `a + γ ≤ 10.6 + 19κ`, `42 β ≤ 23.52`)
  obtain ⟨N1, ev1⟩ := eventually_mul_lScale_rpow_le (128 * E ^ 2 * Cg ^ 2 * A * |CP|)
    (show (0 : ℝ) < κ / 4 by linarith)
  obtain ⟨N2, ev2⟩ := eventually_mul_lScale_rpow_le (16 * E * Cg * A * |CP|)
    (show κ / 2 - gammaExp β κ < 0 by unfold gammaExp; linarith)
  obtain ⟨N3, ev3⟩ := eventually_mul_lScale_rpow_le (512 * E ^ 2 * Cg ^ 2 * A ^ 3 * |CP|)
    (show aExp β κ + gammaExp β κ + 3 * (κ / 4) < 42 by unfold aExp gammaExp; linarith)
  obtain ⟨N4, ev4⟩ := eventually_mul_lScale_rpow_le (32 * E * Cg * A ^ 2 * |CP|)
    (show aExp β κ + gammaExp β κ + 42 * β + 2 * (κ / 4) < 42 by
      unfold aExp gammaExp; linarith)
  obtain ⟨N5, ev5⟩ := eventually_mul_lScale_rpow_le |CU'| (show (0 : ℝ) < 3 * (κ / 4) by linarith)
  obtain ⟨N6, ev6⟩ := eventually_mul_lScale_rpow_le (128 * E ^ 2 * Cg ^ 2 * A * |CU'| / C6 ^ 2)
    (show aExp β κ + gammaExp β κ + κ / 4 < 42 by unfold aExp gammaExp; linarith)
  obtain ⟨N7, ev7⟩ := eventually_mul_lScale_rpow_le (16 * E * Cg * A * |CU'| / C6)
    (show aExp β κ + 2 * gammaExp β κ + κ / 4 < 42 by unfold aExp gammaExp; linarith)
  obtain ⟨N8, ev8⟩ := eventually_mul_lScale_rpow_le 2 (show (0 : ℝ) < aExp β κ by
    unfold aExp; linarith)
  refine ⟨1, max (max (max NP NU) (max N1 N2)) (max (max N3 N4) (max (max N5 N6) (max N7 N8))),
    fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNP, hNU⟩, hN1', hN2'⟩, ⟨hN3', hN4'⟩, ⟨hN5', hN6'⟩, hN7', hN8'⟩ := hN
  have hN2 : 2 ≤ N := hS.two_le
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg' W fin φ N, φ, Kε, ob⟩ with he
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have hprob : IsProbabilityMeasure (e.mu t) :=
    referenceDensity_isProbability hLD hLS hN2 ht
  -- scales
  set L := lScale N with hLdef
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hL : 0 < L := by linarith
  set x := L ^ (κ / 4) with hxdef
  have hx1 : 1 ≤ x := Real.one_le_rpow hL1 hκ4.le
  have hx : 0 < x := by linarith
  set p := pLong β κ N with hpdef
  set τ := tauLong β κ N with hτdef
  set ε := cutoffScale β N with hεdef
  have hp : 0 < p := Real.rpow_pos_of_pos hL _
  have hτ : 0 < τ := Real.rpow_pos_of_pos hL _
  have hε : 0 < ε := Real.rpow_pos_of_pos hNpos _
  obtain ⟨hpτ, hpdτ, hN42, hε42⟩ := pairtotal_scales β κ hN1
  have hτ1 : τ ≤ 1 := by
    have : 0 ≤ gammaExp β κ := by unfold gammaExp; linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hp2 : 2 ≤ p := by
    have := ev8 N hN8'
    rwa [Real.rpow_zero, mul_one] at this
  -- data
  obtain ⟨dP, dB⟩ := hPd f φ N Kε ob hS hNP t ht
  have dU := hUd' f φ N Kε ob hS hNU t ht
  have hCP : 0 ≤ CP := by
    have hb := dP.2.2.2.2.1
    have : 0 < L ^ (κ / 4) * τ := by positivity
    by_contra h
    push Not at h
    have : CP * L ^ (κ / 4) * τ < 0 := by
      have := mul_neg_of_neg_of_pos h this
      linarith [show CP * L ^ (κ / 4) * τ = CP * (L ^ (κ / 4) * τ) by ring]
    linarith
  have hCU' : 0 ≤ CU' := by
    have hb := dU.2.2.2.2.2.2.1
    have : 0 < L ^ (κ / 4) / τ ^ 2 := by positivity
    by_contra h
    push Not at h
    have : CU' * L ^ (κ / 4) / τ ^ 2 < 0 := by
      have := mul_neg_of_neg_of_pos h this
      linarith [show CU' * L ^ (κ / 4) / τ ^ 2 = CU' * (L ^ (κ / 4) / τ ^ 2) by ring]
    linarith
  rw [abs_of_nonneg hCP] at ev1 ev2 ev3 ev4
  rw [abs_of_nonneg hCU'] at ev5 ev6 ev7
  have e1 := ev1 N hN1'
  have e2 := ev2 N hN2'
  have e3 := ev3 N hN3'
  have e4 := ev4 N hN4'
  have e5 := ev5 N hN5'
  have e6 := ev6 N hN6'
  have e7 := ev7 N hN7'
  rw [Real.rpow_zero, mul_one] at e1 e5
  rw [Real.rpow_zero] at e2
  -- the exponents as products of the scales
  have x2 : L ^ (κ / 2 - gammaExp β κ) = x ^ 2 * τ := by
    rw [hxdef, hτdef, tauLong, ← Real.rpow_mul_natCast hL.le, ← Real.rpow_add hL]
    congr 1; push_cast; ring
  have x3 : L ^ (aExp β κ + gammaExp β κ + 3 * (κ / 4)) = p / τ * x ^ 3 := by
    rw [hpdτ, hxdef, ← Real.rpow_mul_natCast hL.le, ← Real.rpow_add hL]
    congr 1; push_cast; ring
  have x4 : L ^ (aExp β κ + gammaExp β κ + 42 * β + 2 * (κ / 4)) = p / τ / ε * x ^ 2 := by
    rw [show aExp β κ + gammaExp β κ + 42 * β + 2 * (κ / 4) =
        (aExp β κ + gammaExp β κ) - (-(42 * β)) + κ / 4 * ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hL, Real.rpow_sub hL, Real.rpow_mul_natCast hL.le, ← hpdτ, ← hε42]
  have x5 : L ^ (3 * (κ / 4)) = x ^ 3 := by
    rw [hxdef, ← Real.rpow_mul_natCast hL.le]; congr 1; push_cast; ring
  have x6 : L ^ (aExp β κ + gammaExp β κ + κ / 4) = p / τ * x := by
    rw [hpdτ, hxdef, ← Real.rpow_add hL]
  have x7 : L ^ (aExp β κ + 2 * gammaExp β κ + κ / 4) = p / τ / τ * x := by
    rw [show aExp β κ + 2 * gammaExp β κ + κ / 4 =
        (aExp β κ + gammaExp β κ) - (-gammaExp β κ) + κ / 4 by ring,
      Real.rpow_add hL, Real.rpow_sub hL, ← hpdτ]
    rfl
  rw [x2] at e2
  rw [x3] at e3
  rw [x4] at e4
  rw [x5] at e5
  rw [x6] at e6
  rw [x7] at e7
  rw [← hN42] at e3 e4 e6 e7
  -- common parameters
  have hq : 2 ≤ 2 * A * p := by
    have : (2 : ℝ) * 1 * 2 ≤ 2 * A * p :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num)) hp2 (by norm_num) (by positivity)
    linarith
  have hτeq : τ = x ^ 4 / p := by rw [eq_div_iff hp.ne', mul_comm]; exact hpτ
  -- the three events
  have hu : 0 < p / (2 * x) := by positivity
  have hsqP : Real.sqrt (CP * L ^ (κ / 4) / τ) ^ 2 = CP * x / τ :=
    Real.sq_sqrt (by positivity)
  obtain ⟨c1, c2, c3, c4⟩ := pairtotal_condsPB hE0 hCg hA0 hCP hp hτ hx hε hτeq e1 e2 e3 e4
  set SP : Set (Config N) := {Z | p / (2 * x) ≤ |(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
      (N : ℝ) / τ * e.primP N τ t (Z i) (Z j)|} with hSP
  set SB : Set (Config N) := {Z | p / (2 * x) ≤ |(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
      (N : ℝ) * e.primB N τ t (Z i) (Z j)|} with hSB
  set SU : Set (Config N) := {Z | C6 * A * p ≤ |(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
      e.UDiff N t (Z i) (Z j)|} with hSU
  have tP : Measure.pi (fun _ : Fin N => e.mu t) SP ≤ ENNReal.ofReal (Real.exp (-(2 * A * p))) :=
    hglz (e.mu t) _ dP N hN1 (2 * A * p) hq (p / (2 * x)) hu
      (by rw [hsqP]; exact c1) c2 (by rw [hsqP]; exact c3) c4
  have tB : Measure.pi (fun _ : Fin N => e.mu t) SB ≤ ENNReal.ofReal (Real.exp (-(2 * A * p))) :=
    hglz (e.mu t) _ dB N hN1 (2 * A * p) hq (p / (2 * x)) hu
      (by rw [hsqP]; exact c1) c2 (by rw [hsqP]; exact c3) c4
  have hsqU : Real.sqrt (CU' * L ^ (κ / 4) / τ) ^ 2 = CU' * x / τ :=
    Real.sq_sqrt (by positivity)
  have hU6 : 0 < C6 * A * p := by positivity
  obtain ⟨u1, u2, u3, u4⟩ := pairtotal_condsU hE0 hCg hA hCU hCU' hp hτ hx hτeq e5 e6 e7
  have tU : Measure.pi (fun _ : Fin N => e.mu t) SU ≤ ENNReal.ofReal (Real.exp (-(2 * A * p))) :=
    hglz (e.mu t) _ dU N hN1 (2 * A * p) hq (C6 * A * p) hU6
      (by rw [hsqU]; exact u1) u2 (by rw [hsqU]; exact u3) u4
  -- `3 e^{-2Ap} ≤ e^{-Ap}` since `A p ≥ 2`
  have hfin : Real.exp (-(2 * A * p)) + Real.exp (-(2 * A * p)) + Real.exp (-(2 * A * p)) ≤
      Real.exp (-(A * p)) := by
    have hAp : 2 ≤ A * p := by
      calc (2 : ℝ) = 1 * 2 := by ring
        _ ≤ A * p := mul_le_mul hA hp2 (by norm_num) hA0.le
    have := three_exp_neg_two_mul_le hAp
    rwa [← mul_assoc] at this
  have hsub : {Z : Config N | OccupationCondition β C₁ C₂ Z ∧
      ¬ ((|pairwiseSum (e.primP N (tauLong e.β e.κ N) t) Z| +
          |pairwiseSum (e.primB N (tauLong e.β e.κ N) t) Z| ≤
          1 * lScale N ^ (-(κ / 4)) * pLong e.β e.κ N) ∧
        (N : ℝ)⁻¹ * |pairwiseSum (e.UDiff N t) Z| ≤ C6 * A * pLong e.β e.κ N)} ⊆
      (SP ∪ SB) ∪ SU := by
    intro Z hZ
    obtain ⟨-, hZ⟩ := hZ
    simp only [hSP, hSB, hSU, Set.mem_union, Set.mem_ofPred_eq]
    have eP : (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
        (fun z z' => (N : ℝ) / τ * e.primP N τ t z z') (Z i) (Z j) =
        pairwiseSum (e.primP N τ t) Z / τ := by
      unfold pairwiseSum
      simp only [← Finset.mul_sum]
      field_simp
    have eB : (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i,
        (fun z z' => (N : ℝ) * e.primB N τ t z z') (Z i) (Z j) =
        pairwiseSum (e.primB N τ t) Z := by
      unfold pairwiseSum
      simp only [← Finset.mul_sum]
      field_simp
    have eU : (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, e.UDiff N t (Z i) (Z j) =
        (N : ℝ)⁻¹ * pairwiseSum (e.UDiff N t) Z := rfl
    rw [eP, eB, eU, abs_mul, abs_of_pos (inv_pos.2 hNpos)]
    have hLc : lScale N ^ (-(κ / 4)) = x⁻¹ := Real.rpow_neg hL.le _
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
    apply hZ
    refine ⟨?_, c3.le⟩
    rw [abs_div, abs_of_pos hτ] at c1
    have hPτ : |pairwiseSum (e.primP N τ t) Z| ≤ |pairwiseSum (e.primP N τ t) Z| / τ := by
      rw [le_div_iff₀ hτ]
      exact mul_le_of_le_one_right (abs_nonneg _) hτ1
    rw [hLc]
    have : 1 * x⁻¹ * p = 2 * (p / (2 * x)) := by field_simp
    rw [this]
    linarith
  calc Measure.pi (fun _ : Fin N => e.mu t) _ ≤ Measure.pi (fun _ : Fin N => e.mu t) ((SP ∪ SB) ∪ SU) :=
        measure_mono hsub
    _ ≤ Measure.pi (fun _ : Fin N => e.mu t) SP + Measure.pi (fun _ : Fin N => e.mu t) SB +
          Measure.pi (fun _ : Fin N => e.mu t) SU :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal (Real.exp (-(2 * A * p))) + ENNReal.ofReal (Real.exp (-(2 * A * p))) +
          ENNReal.ofReal (Real.exp (-(2 * A * p))) := add_le_add (add_le_add tP tB) tU
    _ = ENNReal.ofReal (Real.exp (-(2 * A * p)) + Real.exp (-(2 * A * p)) +
          Real.exp (-(2 * A * p))) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (Real.exp (-(A * p))) := ENNReal.ofReal_le_ofReal hfin

/-- rev3 `eq:pairtotal` (L1153-1167; B.4.5). Route: `eq:glz`, Schur, Young (= A.S4.6):
`pairtotal_bound_of_data` with the kernel data `pairtotal_data_PB`, `pairtotal_data_U`
(`PairTotalAux`). -/
theorem pairtotal_bound : PairTotalStatement :=
  pairtotal_bound_of_data pairtotal_data_PB pairtotal_data_U

end CoulombCutoff

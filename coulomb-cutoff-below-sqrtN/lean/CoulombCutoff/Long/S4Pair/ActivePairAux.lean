module

public import CoulombCutoff.Long.S4Pair.BadPairs
public import CoulombCutoff.Long.S4Pair.Res
public import CoulombCutoff.Long.S4Pair.Cap
public import CoulombCutoff.Long.S4Pair.ActivePairGAux
public import CoulombCutoff.Long.S3Shift.Domination
public import CoulombCutoff.Long.S3Shift.RowsBAux

/-!
# rev3 §4.3: pairwise bounds of `eq:active`, helper lemmas (node B.4.8)

Helper lemmas for `active_pair_long` (rev3 L1185, L1219-1224, L1105): the clauses
`H, Z^* ≥ 0`, `B_{ik}/m ≲ A_* Z^*_{ik}` (L1185) and the rescaling of `shift_domination` to an
arbitrary constant `C_b` (`|A_{ik}| ≤ C B_{ik}/m`), proved for every environment under the
hypotheses used; `J ≤ (m/ε) B` is `AvgCtx.jPair_le_bPair`.

Main declarations: `PairEnv.Hvis_nonneg`, `PairEnv.Zstar_nonneg`, `PairEnv.Bik_div_le`,
`PairEnv.Aik_le_of_domination`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

theorem lScale_pos' {N : ℕ} (hN : 1 ≤ N) : 0 < lScale N :=
  lt_of_lt_of_le one_pos (lScale_one_le hN)

theorem tauLong_pos' (β κ : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 < tauLong β κ N :=
  Real.rpow_pos_of_pos (lScale_pos' hN) _

theorem mLong_pos' (β κ : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 < mLong β κ N :=
  Real.rpow_pos_of_pos (lScale_pos' hN) _

theorem AStarLong_pos' (β κ : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 < AStarLong β κ N :=
  Real.rpow_pos_of_pos (lScale_pos' hN) _

theorem cutoffScale_pos' (β : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 < cutoffScale β N :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

/-- `I ≥ 0`, hence `H ≥ 0`. -/
theorem PairEnv.Hvis_nonneg (e : PairEnv) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (z z' : Phase) :
    0 ≤ e.Hvis N t z z' := by
  have hτ := tauLong_pos' e.β e.κ hN
  have hI : 0 ≤ e.Iint N t z z' := by
    unfold PairEnv.Iint
    refine intervalIntegral.integral_nonneg ?_ fun s _ => ?_
    · have : 0 ≤ Real.log N ^ 2 := sq_nonneg _
      nlinarith
    · positivity
  unfold PairEnv.Hvis
  positivity

/-- `Z^* ≥ 0`. -/
theorem PairEnv.Zstar_nonneg (e : PairEnv) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (z z' : Phase) :
    0 ≤ e.Zstar N t z z' := by
  have hm := mLong_pos' e.β e.κ hN
  have hA := AStarLong_pos' e.β e.κ hN
  unfold PairEnv.Zstar
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ?_ fun s _ => by positivity)
  have : 0 ≤ Real.log N ^ 2 := sq_nonneg _
  nlinarith

/-- **`B_{ik}/m ≤ e C_b A_* Z^*_{ik}`** (rev3 L1185): `B` integrates `(ε + |R|)^{-2} ≤ (ε² + |R|²)⁻¹`
over `s ∈ [-m, 0]` (in the variable of `R_s`), where `e^{-|s|/m} ≥ e^{-1}`, and `m ≤ m log² N`
(`N ≥ 3`). -/
theorem PairEnv.Bik_div_le (e : PairEnv) {Cb : ℝ} (hCb : 0 ≤ Cb) {N : ℕ} (hN : 3 ≤ N) (t : ℝ)
    (z z' : Phase) (hc : Continuous fun s : ℝ => e.ctx.relPos t s z z') :
    e.Bik Cb N t z z' / mLong e.β e.κ N ≤
      Real.exp 1 * Cb * (AStarLong e.β e.κ N * e.Zstar N t z z') := by
  have hN1 : 1 ≤ N := by omega
  have hm := mLong_pos' e.β e.κ hN1
  have hA := AStarLong_pos' e.β e.κ hN1
  have hε := cutoffScale_pos' e.β hN1
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN1
  set m := mLong e.β e.κ N with hmdef
  set ε := cutoffScale e.β N with hεdef
  set R : ℝ → Pos := fun s => e.ctx.relPos t s z z' with hR
  set h : ℝ → ℝ := fun s => (ε ^ 2 + ‖R s‖ ^ 2)⁻¹ with hh
  have hcN : Continuous fun s => R (-s) := hc.comp continuous_neg
  have hhc : Continuous h :=
    (continuous_const.add (hc.norm.pow 2)).inv₀ fun s =>
      (add_pos_of_pos_of_nonneg (pow_pos hε 2) (sq_nonneg _)).ne'
  have hh0 : ∀ s, 0 ≤ h s := fun s => by positivity
  have hL : (1 : ℝ) ≤ Real.log N ^ 2 := by
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have : (1 : ℝ) ≤ Real.log N := by
      rw [Real.le_log_iff_exp_le hNp]
      have := Real.exp_one_lt_d9
      linarith
    nlinarith
  -- step 1: pointwise
  have step1 : ∫ s in (0 : ℝ)..m,
      (if ‖R (-s)‖ ≤ 4 * m then (ε + ‖R (-s)‖) ^ (-(2 : ℝ)) else 0) ≤
      ∫ s in (0 : ℝ)..m, h (-s) := by
    refine intervalIntegral.integral_mono_on hm.le
      (intervalIntegrable_ite_rpow hcN hε (by norm_num : (0 : ℝ) ≤ 2) _ _)
      ((hhc.comp continuous_neg).intervalIntegrable _ _) fun s _ => ?_
    simp only [hh]
    split_ifs
    · rw [Real.rpow_neg (by positivity), Real.rpow_two]
      refine inv_anti₀ (add_pos_of_pos_of_nonneg (pow_pos hε 2) (sq_nonneg _)) ?_
      nlinarith [norm_nonneg (R (-s))]
    · positivity
  have step2 : ∫ s in (0 : ℝ)..m, h (-s) = ∫ s in (-m)..0, h s := by
    rw [intervalIntegral.integral_comp_neg (fun s => h s)]
    simp
  set w : ℝ → ℝ := fun s => Real.exp (-|s| / m) * h s with hw
  have hwc : Continuous w :=
    (Real.continuous_exp.comp (continuous_abs.neg.div_const m)).mul hhc
  have hw0 : ∀ s, 0 ≤ w s := fun s => mul_nonneg (Real.exp_pos _).le (hh0 s)
  have step3 : ∫ s in (-m)..0, h s ≤ Real.exp 1 * ∫ s in (-m)..0, w s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith) (hhc.intervalIntegrable _ _)
      ((continuous_const.mul hwc).intervalIntegrable _ _) fun s hs => ?_
    simp only [hw]
    have h1 : Real.exp (-|s| / m) * Real.exp 1 ≥ 1 := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : |s| ≤ m := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      have : |s| / m ≤ 1 := (div_le_one hm).2 this
      rw [neg_div]; linarith
    nlinarith [hh0 s]
  have step4 : ∫ s in (-m)..0, w s ≤ ∫ s in (-(m * Real.log N ^ 2))..(m * Real.log N ^ 2), w s := by
    refine intervalIntegral.integral_mono_interval ?_ (by linarith) ?_
      (Filter.Eventually.of_forall hw0) (hwc.intervalIntegrable _ _)
    · nlinarith
    · nlinarith
  have hBik : e.Bik Cb N t z z' = Cb / N * ∫ s in (0 : ℝ)..m,
      (if ‖R (-s)‖ ≤ 4 * m then (ε + ‖R (-s)‖) ^ (-(2 : ℝ)) else 0) := rfl
  have hZ : e.Zstar N t z z' = ((N : ℝ) * m * AStarLong e.β e.κ N)⁻¹ *
      ∫ s in (-(m * Real.log N ^ 2))..(m * Real.log N ^ 2), w s := rfl
  rw [hBik, hZ]
  have hI := step1.trans (step2.le.trans (step3.trans (mul_le_mul_of_nonneg_left step4
    (Real.exp_pos 1).le)))
  have hC : 0 ≤ Cb / N := by positivity
  calc Cb / N * _ / m ≤ Cb / N * (Real.exp 1 * ∫ s in (-(m * Real.log N ^ 2))..(m * Real.log N ^ 2), w s) / m := by
        gcongr
    _ = _ := by field_simp

/-- `B_{ik} ≥ 0` for `C_b ≥ 0`, `m ≥ 0`. -/
theorem PairEnv.Bik_nonneg (e : PairEnv) {Cb : ℝ} (hCb : 0 ≤ Cb) {N : ℕ} (hm : 0 ≤ mLong e.β e.κ N)
    (t : ℝ) (z z' : Phase) : 0 ≤ e.Bik Cb N t z z' := by
  unfold PairEnv.Bik AvgCtx.bPair
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hm fun s _ => ?_)
  split_ifs
  · exact Real.rpow_nonneg (by
      have := norm_nonneg (e.sctx.relPos t (-s) z z')
      have h2 : 0 ≤ cutoffScale e.β N := Real.rpow_nonneg (Nat.cast_nonneg N) _
      linarith) _
  · exact le_rfl

/-- The quantifier shell of a deterministic pairwise estimate of `eq:active`: the estimate `P` holds
for every constant `C ≥ C₀` (some `C₀` and `N₀`). -/
def ActivePairLeaf (P : (N : ℕ) → ℝ → ℝ → PairEnv → ℝ → Phase → Phase → ℝ → Prop) : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Cb : ℝ, 0 < Cb → ∀ σ : ℝ, 0 < σ → ∃ C₁ : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
    PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z z' : Phase, ∀ C : ℝ,
      C₁ ≤ C →
      P N σ Cb ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ t z z' C

/-- Continuity of `s ↦ R_s` for the characteristics of a solution. -/
theorem PairSol.relPos_continuous {ω T β c C₀ : ℝ} {fin : Phase → ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos} (hS : PairSol ω T β c C₀ fin f φ N Kε)
    (e : PairEnv) (he : e.φ = φ) (t : ℝ) (z z' : Phase) :
    Continuous fun s : ℝ => e.ctx.relPos t s z z' := by
  subst he
  have := shiftCtx_relPos_neg_continuous (χ := e.χ) (g := e.g) hS.char t z z'
  have h2 := this.comp continuous_neg
  simpa [PairEnv.ctx, AvgCtx.relPos, shiftCtx, AvgCtx.pathAt, Function.comp_def] using h2

/-- Clause `0 ≤ H`, `0 ≤ Z^*`. -/
theorem active_pair_nonneg :
    ActivePairLeaf fun N _ _ e t z z' _ => 0 ≤ e.Hvis N t z z' ∧ 0 ≤ e.Zstar N t z z' := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  refine ⟨0, 1, fun f φ N Kε ob hS hN t ht z z' C _ => ?_⟩
  exact ⟨PairEnv.Hvis_nonneg _ hN _ _ _, PairEnv.Zstar_nonneg _ hN _ _ _⟩

/-- Clause `B/m ≤ C A_* Z^*` (rev3 L1185). -/
theorem active_pair_B :
    ActivePairLeaf fun N _ Cb e t z z' C =>
      e.Bik Cb N t z z' / mLong e.β e.κ N ≤ C * (AStarLong e.β e.κ N * e.Zstar N t z z') := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  refine ⟨Real.exp 1 * Cb, 3, fun f φ N Kε ob hS hN t ht z z' C hC => ?_⟩
  refine (PairEnv.Bik_div_le _ hCb.le hN t z z' (hS.relPos_continuous _ rfl t z z')).trans ?_
  have hA := AStarLong_pos' β κ (by omega : 1 ≤ N)
  have hZ := PairEnv.Zstar_nonneg ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
    (by omega : 1 ≤ N) t z z'
  exact mul_le_mul_of_nonneg_right hC (by positivity)

/-- Clause `J ≤ C (m/ε) B`. -/
theorem active_pair_J :
    ActivePairLeaf fun N _ Cb e t z z' C =>
      e.Jik Cb N t z z' ≤ C * (mLong e.β e.κ N / cutoffScale e.β N) * e.Bik Cb N t z z' := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  refine ⟨1, 1, fun f φ N Kε ob hS hN t ht z z' C hC => ?_⟩
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
  have hm := mLong_pos' β κ hN
  have hε := cutoffScale_pos' β hN
  have hc : Continuous fun s : ℝ => e.sctx.relPos t (-s) z z' :=
    shiftCtx_relPos_neg_continuous hS.char χ _ t z z'
  have h1 := AvgCtx.jPair_le_bPair e.sctx hCb.le hε N hm t z z' hc
  have hB := PairEnv.Bik_nonneg e hCb.le (N := N) hm.le t z z'
  have : 0 ≤ mLong β κ N / cutoffScale β N := by positivity
  calc e.Jik Cb N t z z' ≤ mLong β κ N / cutoffScale β N * e.Bik Cb N t z z' := h1
    _ ≤ C * (mLong β κ N / cutoffScale β N) * e.Bik Cb N t z z' := by
        have : 1 * (mLong β κ N / cutoffScale β N) ≤ C * (mLong β κ N / cutoffScale β N) :=
          mul_le_mul_of_nonneg_right hC ‹_›
        nlinarith

/-- Clause `‖A_{ik}‖ ≤ C B_{ik}/m` (`shift_domination`, rescaled to the constant `C_b`). -/
theorem active_pair_A :
    ActivePairLeaf fun N _ Cb e t z z' C =>
      ‖e.Aik N t z z'‖ ≤ C * (e.Bik Cb N t z z' / mLong e.β e.κ N) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨Cb₀, N₁, H⟩ := shift_domination ω T β c κ W n fin ϕ Cg hLD χ hD.profile C₀
  refine ⟨|Cb₀| / Cb, max N₁ 1, fun f φ N Kε ob hS hN t ht z z' C hC => ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : 1 ≤ N := (le_max_right _ _).trans hN
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  obtain ⟨hd, -, -⟩ := H f φ hLS N hN1 Kε hS.kernel t ht z z'
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
  have hm := mLong_pos' β κ hN2
  have hB0 : e.sctx.bPair Cb₀ (cutoffScale β N) N (mLong β κ N) t z z' =
      Cb₀ / Cb * e.Bik Cb N t z z' := by
    unfold PairEnv.Bik AvgCtx.bPair
    field_simp
    rfl
  have hB := PairEnv.Bik_nonneg e hCb.le (N := N) hm.le t z z'
  have hAn : mLong β κ N * ‖e.Aik N t z z'‖ ≤ |Cb₀| / Cb * e.Bik Cb N t z z' := by
    have h1 : mLong β κ N * ‖e.Aik N t z z'‖ ≤
        e.sctx.bPair Cb₀ (cutoffScale β N) N (mLong β κ N) t z z' :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans hd
    rw [hB0] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hB)
    exact div_le_div_of_nonneg_right (le_abs_self _) hCb.le
  have hAn' : ‖e.Aik N t z z'‖ ≤ |Cb₀| / Cb * (e.Bik Cb N t z z' / mLong β κ N) := by
    rw [← mul_div_assoc, le_div_iff₀ hm]
    linarith
  exact hAn'.trans (mul_le_mul_of_nonneg_right hC (by positivity))

/-- Both gradient clauses of `eq:active` at once (`g^τ`, `h^τ`; shell sums of
`ActivePairGAux`; the leaf `shell_grad_long` and the visit estimate `visit_long`). -/
theorem active_pair_gh :
    ActivePairLeaf fun N σ _ e t z z' C =>
      (‖e.gP N (tauLong e.β e.κ N) t z z'‖ + ‖e.gP N (tauLong e.β e.κ N) t z' z‖ ≤
        C * lScale N ^ σ * (tauLong e.β e.κ N * MLong e.β N * e.Hvis N t z z' +
          tauLong e.β e.κ N ^ 2 / N)) ∧
      (‖e.hP N (tauLong e.β e.κ N) t z z'‖ + ‖e.hP N (tauLong e.β e.κ N) t z' z‖ ≤
        C * lScale N ^ σ * (MLong e.β N * e.Hvis N t z z' + tauLong e.β e.κ N / N)) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  have hσ2 : 0 < σ / 2 := half_pos hσ
  obtain ⟨C, N₁, HS⟩ := shell_grad_long ω T β c C₀ κ χ W n fin ϕ Cg hD (σ / 2) hσ2
  obtain ⟨Cv, N₂, HV⟩ := visit_long ω T β c C₀ κ χ W n fin ϕ Cg hD (σ / 2) hσ2
  obtain ⟨Cl, hCl, Hl⟩ := pg_log_le_lScale hσ2
  set B : ℝ := 20 * Cl * |C| * max |Cv| 1 + 8 * |C| with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨2 * B, max (max N₁ N₂) 3, fun f φ N Kε ob hS hN t ht z z' C' hC' => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN1, hN2⟩, hN3⟩ := hN
  have hN1' : 1 ≤ N := by omega
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  obtain ⟨hC0, H1⟩ := HS f φ N Kε ob hS hN1 t ht
  obtain ⟨hV1, -⟩ := HV f φ N Kε ob hS hN2 t ht
  have hβ := hD.β_mem
  have hκ := hD.κ_mem
  have hL1 : 1 ≤ lScale N := lScale_one_le hN1'
  have hL0 : 0 < lScale N := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1'
  have hτ := tauLong_pos' β κ hN1'
  have hτ1 := pg_tau_le_one hβ hκ.1 hN1'
  have hM1 := pg_one_le_MLong hβ.1 hN1'
  have hLh : lScale N ^ (σ / 2) ≤ lScale N ^ σ :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hLL : lScale N ^ (σ / 2) * lScale N ^ (σ / 2) = lScale N ^ σ := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  have hLh0 : 0 ≤ lScale N ^ (σ / 2) := Real.rpow_nonneg hL0.le _
  have hcnt : (((shellCountLong β κ N + 1 : ℕ)) : ℝ) ≤ 5 * (Cl * lScale N ^ (σ / 2)) :=
    (pg_shellCount_le hβ hκ hN3).trans (by linarith [Hl N hN3])
  have hC'0 : max Cv 1 ≤ max |Cv| 1 := max_le_max (le_abs_self _) le_rfl
  have habs : |C| = C := abs_of_nonneg hC0
  have key : ∀ x y : Phase,
      ‖e.gP N (tauLong β κ N) t x y‖ ≤ lScale N ^ σ * (B * (tauLong β κ N * MLong β N *
        e.Hvis N t x y) + B * (tauLong β κ N ^ 2 / N)) ∧
      ‖e.hP N (tauLong β κ N) t x y‖ ≤ lScale N ^ σ * (B * (MLong β N * e.Hvis N t x y) +
        B * (tauLong β κ N ^ 2 / N)) := by
    intro x y
    obtain ⟨hg, hh⟩ := H1 x y
    have hH0 := e.Hvis_nonneg_aux N t x y
    have hM0 : 0 ≤ MLong β N := by linarith
    have hc : 0 ≤ C * lScale N ^ (σ / 2) := by positivity
    have hCv := fun r h1 h2 hv => hV1 x y r h1 h2 hv
    have g1 := e.shell_bound hβ hκ hN1' t x y (c := C * lScale N ^ (σ / 2)) (a := tauLong β κ N)
      (Cv := Cv) hc hτ.le hCv hg
    have h1 := e.shell_bound hβ hκ hN1' t x y (c := C * lScale N ^ (σ / 2)) (a := 1)
      (Cv := Cv) hc zero_le_one hCv (by simpa only [mul_one] using hh)
    have hcoef : 20 * Cl * C * max Cv 1 ≤ B := by
      have : 20 * Cl * C * max Cv 1 ≤ 20 * Cl * |C| * max |Cv| 1 := by
        rw [habs]; gcongr
      have h8 : 0 ≤ 8 * |C| := by positivity
      linarith
    have hcoef2 : 8 * C ≤ B := by
      have : 0 ≤ 20 * Cl * |C| * max |Cv| 1 := by positivity
      rw [← habs]; linarith
    have hq0 : 0 ≤ tauLong β κ N ^ 2 / N := by positivity
    have o1 := pg_orient (Cl := Cl) (Cc := C) (Cp := max Cv 1) (a := tauLong β κ N)
      (Mv := MLong β N) (H := e.Hvis N t x y) (Nn := N) g1 hcnt hC0 (by positivity) hLh0 hLh hLL
      hCl.le hτ.le hM0 hH0 hNpos
    have o2 := pg_orient (Cl := Cl) (Cc := C) (Cp := max Cv 1) (a := 1)
      (Mv := MLong β N) (H := e.Hvis N t x y) (Nn := N) h1 hcnt hC0 (by positivity) hLh0 hLh hLL
      hCl.le zero_le_one hM0 hH0 hNpos
    have hL0' : 0 ≤ lScale N ^ σ := Real.rpow_nonneg hL0.le _
    refine ⟨o1.trans (mul_le_mul_of_nonneg_left ?_ hL0'),
      o2.trans (mul_le_mul_of_nonneg_left ?_ hL0')⟩
    · have a1 := mul_le_mul_of_nonneg_right hcoef (by positivity :
        0 ≤ tauLong β κ N * MLong β N * e.Hvis N t x y)
      have a2 := mul_le_mul_of_nonneg_right hcoef2 hq0
      have : 8 * C * tauLong β κ N ^ 2 / N = 8 * C * (tauLong β κ N ^ 2 / N) := by ring
      rw [this]
      nlinarith
    · have a1 := mul_le_mul_of_nonneg_right hcoef (by positivity :
        0 ≤ MLong β N * e.Hvis N t x y)
      have a2 := mul_le_mul_of_nonneg_right hcoef2 hq0
      have : 8 * C * tauLong β κ N ^ 2 / N = 8 * C * (tauLong β κ N ^ 2 / N) := by ring
      rw [this]
      nlinarith
  obtain ⟨kg1, kh1⟩ := key z z'
  obtain ⟨kg2, kh2⟩ := key z' z
  rw [← e.Hvis_symm N t z z'] at kg2 kh2
  have hH0 := e.Hvis_nonneg_aux N t z z'
  have hM0 : 0 ≤ MLong β N := by linarith
  have hL0' : 0 ≤ lScale N ^ σ := Real.rpow_nonneg hL0.le _
  have hq0 : 0 ≤ tauLong β κ N ^ 2 / N := by positivity
  have hBC : 2 * B ≤ C' := hC'
  constructor
  · have hq : 0 ≤ tauLong β κ N * MLong β N * e.Hvis N t z z' + tauLong β κ N ^ 2 / N := by
      positivity
    have := mul_le_mul_of_nonneg_right hBC (mul_nonneg hL0' hq)
    show _ ≤ C' * lScale N ^ σ * _
    nlinarith
  · have hq : 0 ≤ MLong β N * e.Hvis N t z z' + tauLong β κ N / N := by positivity
    have hττ : tauLong β κ N ^ 2 / N ≤ tauLong β κ N / N := by
      refine div_le_div_of_nonneg_right ?_ hNpos.le
      nlinarith
    have := mul_le_mul_of_nonneg_right hBC (mul_nonneg hL0' hq)
    have h3 : B * (tauLong β κ N ^ 2 / N) ≤ B * (tauLong β κ N / N) :=
      mul_le_mul_of_nonneg_left hττ hB0
    show _ ≤ C' * lScale N ^ σ * _
    nlinarith

/-- Clause `‖g^τ_{ij}‖ + ‖g^τ_{ji}‖ ≼ τ M H_{ij} + τ²/N` (rev3 L1219-1224; = rev4
`gP_tau_le_Hvisit`).  Informal proof: write `K^τ = ∑_r K_r` over the `O(log N)` dyadic shells
(`shellKernelLong_sum`; `primP` and its velocity gradient are linear in the kernel) and sum
`eq:cap` (`cap_bound_long`, `l = τ`) over the shells `r = r_k ≤ 2τ`.  On a shell with a visit to
`|R_s| ≤ 2r` during `[0, τ]`, `eq:visit` (`visit_long`, `r ≤ 4τ`) gives
`⟨u⟩⁻¹ min(1, r_0²/r²) ≤ C H`, and `|g^τ| ≼ τ/(N r² ⟨u⟩)` (the `⟨u⟩⁻¹` gain for `r ≤ 2τ`) is
`≼ τ M H` for `r ≤ r_0` (`N r² ≥ N ε² = 1/M`) and `≼ τ² H ≤ τ M H` for `r ≥ r_0`
(`τ/(N r²) = τ² r_0²/r²`, `N τ r_0² = 1`, `τ ≤ 1 ≤ M`).  A shell without a visit has vanishing
two-body part (`cap_bound_long`, first clause), leaving only the one-body terms `≼ τ r/N`, summing
to `≼ τ²/N` (`r ≤ 2τ`, `L^σ` absorbs the `log N` shells).  Risk: M-H (bookkeeping of the shell
sum and the gradient of the primitive). -/
theorem active_pair_g :
    ActivePairLeaf fun N σ _ e t z z' C =>
      ‖e.gP N (tauLong e.β e.κ N) t z z'‖ + ‖e.gP N (tauLong e.β e.κ N) t z' z‖ ≤
        C * lScale N ^ σ * (tauLong e.β e.κ N * MLong e.β N * e.Hvis N t z z' +
          tauLong e.β e.κ N ^ 2 / N) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  obtain ⟨C₁, N₀, H⟩ := active_pair_gh ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  exact ⟨C₁, N₀, fun f φ N Kε ob hS hN t ht z z' C hC => (H f φ N Kε ob hS hN t ht z z' C hC).1⟩

/-- Clause `‖h^τ_{ij}‖ + ‖h^τ_{ji}‖ ≼ M H_{ij} + τ/N` (rev3 L1219-1224): as `active_pair_g`, with
the position gradient (the same shell bounds without the factor `τ`). -/
theorem active_pair_h :
    ActivePairLeaf fun N σ _ e t z z' C =>
      ‖e.hP N (tauLong e.β e.κ N) t z z'‖ + ‖e.hP N (tauLong e.β e.κ N) t z' z‖ ≤
        C * lScale N ^ σ * (MLong e.β N * e.Hvis N t z z' + tauLong e.β e.κ N / N) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  obtain ⟨C₁, N₀, H⟩ := active_pair_gh ω T β c C₀ κ χ W n fin ϕ Cg hD Cb hCb σ hσ
  exact ⟨C₁, N₀, fun f φ N Kε ob hS hN t ht z z' C hC => (H f φ N Kε ob hS hN t ht z z' C hC).2⟩

end CoulombCutoff

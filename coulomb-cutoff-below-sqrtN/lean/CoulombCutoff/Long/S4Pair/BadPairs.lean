module

public import CoulombCutoff.Long.S4Pair.Visit
public import CoulombCutoff.Long.S4Pair.RAux
public import CoulombCutoff.Long.S4Pair.PairTotalAux
public import CoulombCutoff.Long.S2Law.Forest
public import CoulombCutoff.Long.S3Shift.ShiftImageAux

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

/-- rev3 L1195-1199 (B.4.7). Route: `eq:projection`. -/
theorem bad_pair_visits : BadPairVisitsStatement := by
  sorry

/-- Conditional probability of such a visit, given one particle (rev3 L1199-1203; B.4.7).  The
velocity constant `Cv` of the event is quantified before the constant `C` of the bound
(orchestrator restatement, DEVLOG 2026-12-18: with one shared constant, `C = 0` made the event
null and the statement void). -/
def BadPairProbStatement : Prop :=
  ∀ Cv : ℝ, PairDet fun N σ C e t =>
    ∀ z : Phase, ∀ k : ℕ,
      e.mu t {z' | (∃ s ∈ Set.Icc (-(mLong e.β e.κ N * Real.log N ^ 2))
            (mLong e.β e.κ N * Real.log N ^ 2),
          ‖e.ctx.relPos t s z z'‖ ≤ 2 * shellScaleLong e.β N k) ∧
        ‖z.2 - z'.2‖ ≤ Cv * lScale N ^ σ * UrLong e.β e.κ N (shellScaleLong e.β N k)} ≤
      ENNReal.ofReal (C * lScale N ^ σ *
        (UrLong e.β e.κ N (shellScaleLong e.β N k) ^ 3 * shellScaleLong e.β N k ^ 2 *
          (shellScaleLong e.β N k +
            mLong e.β e.κ N * UrLong e.β e.κ N (shellScaleLong e.β N k))))

/-- rev3 L1199-1203 (B.4.7). Route: mesh of step `r/U_r`, phase density bound. -/
theorem bad_pair_prob : BadPairProbStatement := by
  sorry

/-- `(N² m³ ε² A_*⁴)⁻¹ = L^{a_0 + 8κ} ≪ p` (rev3 L1203-1205; B.4.7), for `β ∈ [1/2, 14/25]`. -/
theorem bad_pair_exponent {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 2 ≤ N) :
    ((N : ℝ) ^ 2 * mLong β κ N ^ 3 * cutoffScale β N ^ 2 * AStarLong β κ N ^ 4)⁻¹ =
        lScale N ^ (aZero β + 8 * κ) ∧ aZero β + 8 * κ < aExp β κ := by
  sorry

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
  refine ⟨0, 0, fun f φ N Kε hS _ t _ => ?_⟩
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ with he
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
`bad_pair_prob` bounds each by `C L^σ U_r³ r² (r + m U_r)`; summing over the geometric radii
`r = 2^k ε ≼ (N A_*)^{-1/2}` and using `bad_pair_exponent` gives `N⁻² (N² m³ ε² A_*⁴)⁻¹ = L^{a_0 + 8κ}/N²`. -/
theorem bad_pair_row_prob : PairDet fun N σ C e t =>
    ∀ z : Phase, e.mu t {z' | 1 ≤ e.Zstar N t z z'} ≤
      ENNReal.ofReal (C * lScale N ^ σ * (lScale N ^ (aZero e.β + 8 * e.κ) / (N : ℝ) ^ 2)) := by
  sorry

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
  refine ⟨max |C0| (max 1 (A / cf)), max (max Nf (max Np Nm)) (max N1 3), fun f φ N Kε hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNf, hNp, hNm⟩, hN1', hN3⟩ := hN
  have hN2 : 2 ≤ N := hS.two_le
  have hN1 : 1 ≤ N := by omega
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ with he
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have hprob : IsProbabilityMeasure (e.mu t) :=
    referenceDensity_isProbability hLD hLS hN2 ht
  have hpz : ∀ z : Phase, e.mu t {z' | 1 ≤ e.Zstar N t z z'} ≤
      ENNReal.ofReal (C0 * lScale N ^ κ * (lScale N ^ (aZero β + 8 * κ) / (N : ℝ) ^ 2)) :=
    hp f φ N Kε hS hNp t ht
  have hmz : MeasurableSet {q : Phase × Phase | 1 ≤ e.Zstar N t q.1 q.2} :=
    hm f φ N Kε hS hNm t ht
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

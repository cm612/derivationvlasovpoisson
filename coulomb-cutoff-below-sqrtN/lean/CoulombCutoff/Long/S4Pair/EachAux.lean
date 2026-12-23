module

public import CoulombCutoff.Long.S4Pair.ActiveAux
public import CoulombCutoff.Long.S3Shift.RowsB
public import CoulombCutoff.Long.S3Shift.Domination

/-!
# rev3 §4.1: pieces of `eq:each` (node B.4.2)

Auxiliary to `ei_row_bounds` (`Each.lean`; rev3 L1102-1110); no numbered statement is realised
here.  The route of the paper ("taking the maximum in `eq:res` and using `eq:rowsB` gives
`max_i |e_i| ≼ M_1`; substitution in each row, using `J_i ≲ m B_i/ε`, gives `eq:each`"):
* `each_det_core` (deterministic, real arithmetic): from `|e_i| ≤ y_i + a_i + |R^*_i|`,
  `y_i ≤ C_Y`, `a_i ≤ K B_i/m`, `|R^*_i| ≤ K ∑_k J_{ik}(|e_i| + |e_k| + K(q_i + q_k))`,
  `K J_i ≤ 1/4`, `q ≤ Q` and `Q J_i ≤ Γ B_i/m`, the three clauses of `eq:each`;
* `each_bounds_core`: the clauses on the shell, from `Y_rows_long` (absolute rows of `Y`),
  `rowsB_bound` (`B_i ≼ m M_1`, `J_i ≤ L^{-c₀}`, both at parameter `A + 1`), `shift_domination`
  (`|d_{ik}|, m|A_{ik}| ≲ B_{ik}`, `|∇_{v}d_{ik}|, m|∇_{x}d_{ik}| ≲ J_{ik}`), `J_{ik} ≤ (m/ε) B_{ik}`
  (`AvgCtx.jPair_le_bPair`) and `m² M_1/ε ≤ L^{-c}` (`largecost_inequalities`).

Differs from the paper: the two exceptional events are combined at the parameter `A + 1`; the
loss `L^σ` of `max |e_i| ≼ M_1` comes from `eq:rowsB` at the exponent `min(σ, c)`.

Main declarations: `each_det_core`, `each_bounds_core`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-- `B_{ik}` is linear in its constant (copy of `PairEnv.bPair_rescale`, which is downstream). -/
theorem PairEnv.each_bPair_rescale (e : PairEnv) {Cb : ℝ} (hCb : Cb ≠ 0) (Cb' : ℝ) (N : ℕ)
    (t : ℝ) (z z' : Phase) :
    e.sctx.bPair Cb' (cutoffScale e.β N) N (mLong e.β e.κ N) t z z' =
      Cb' / Cb * e.Bik Cb N t z z' := by
  unfold PairEnv.Bik AvgCtx.bPair
  field_simp

/-- `J_{ik}` is linear in its constant. -/
theorem PairEnv.each_jPair_rescale (e : PairEnv) {Cb : ℝ} (hCb : Cb ≠ 0) (Cb' : ℝ) (N : ℕ)
    (t : ℝ) (z z' : Phase) :
    e.sctx.jPair Cb' (cutoffScale e.β N) N (mLong e.β e.κ N) t z z' =
      Cb' / Cb * e.Jik Cb N t z z' := by
  unfold PairEnv.Jik AvgCtx.jPair
  field_simp

/-- Union of two exceptional sets at parameter `A + 1` (copy of `taylor_paramExc_union`, which
is downstream). -/
theorem each_paramExc_union {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ)
    {g : ℝ → Phase → ℝ} {A : ℝ} {N : ℕ} (hN : 1 ≤ N) {t : ℝ} {S S₁ S₂ : Set (Config N)}
    (hsub : S ⊆ S₁ ∪ S₂) (h1 : ParamExcLong β κ g (A + 1) N t S₁)
    (h2 : ParamExcLong β κ g (A + 1) N t S₂) : ParamExcLong β κ g A N t S := by
  unfold ParamExcLong at h1 h2 ⊢
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_))
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hp1 : 1 ≤ pLong β κ N :=
    Real.one_le_rpow (lScale_one_le hN) (by
      have := (aZero_bounds hβ).1; unfold aExp; linarith)
  set p := pLong β κ N
  have e1 : Real.exp (-((A + 1) * p)) = Real.exp (-(A * p)) * Real.exp (-p) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-p) ≤ 1 / 2 := by
    have h7 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (h7.trans (Real.exp_le_exp.2 hp1))
  rw [e1]
  have := Real.exp_pos (-(A * p))
  nlinarith

/-- **Deterministic core of `eq:each`** (rev3 L1102-1110). With `e_i = |e_i|`, `R_i = |R^*_i|`,
`y_i = ∑_k |Y_{ik}|`, `a_i = ∑_k |A_{ik}|`, `q_i = 1 + B_i/m`: if `e_i ≤ y_i + a_i + R_i`,
`y_i ≤ C_Y`, `a_i ≤ K(q_i - 1)`, `R_i ≤ K ∑_k J_{ik}(e_i + e_k + K(q_i + q_k))`, `K J_i ≤ 1/4`,
`1 ≤ q_i ≤ Q` and `Q J_i ≤ Γ (q_i - 1)`, then `max e ≤ 2C_Y + 3KQ` (taking the maximum),
`e_i ≤ 2C q_i` (substitution in each row) and `R_i ≤ K(2C + K) ∑_k J_{ik}(q_i + q_k)`, with
`C = C_Y + K + 2K C_Y Γ + 5K²Γ`. -/
theorem each_det_core {N : ℕ} (hN : 1 ≤ N) (e R y a q : Fin N → ℝ) (J : Fin N → Fin N → ℝ)
    {K CY Q Γ : ℝ} (hK : 0 ≤ K) (hCY : 0 ≤ CY) (hΓ : 0 ≤ Γ)
    (he0 : ∀ i, 0 ≤ e i) (he : ∀ i, e i ≤ y i + a i + R i) (hy : ∀ i, y i ≤ CY)
    (ha : ∀ i, a i ≤ K * (q i - 1))
    (hR : ∀ i, R i ≤ K * ∑ k ∈ Finset.univ.erase i, J i k * (e i + e k + K * (q i + q k)))
    (hJ0 : ∀ i k, 0 ≤ J i k) (hq1 : ∀ i, 1 ≤ q i) (hqQ : ∀ i, q i ≤ Q)
    (hJrow : ∀ i, K * ∑ k ∈ Finset.univ.erase i, J i k ≤ 1 / 4)
    (hJB : ∀ i, Q * ∑ k ∈ Finset.univ.erase i, J i k ≤ Γ * (q i - 1)) :
    (∀ i, e i ≤ 2 * CY + 3 * K * Q) ∧
    (∀ i, e i ≤ 2 * (CY + K + 2 * K * CY * Γ + 5 * K ^ 2 * Γ) * q i) ∧
    (∀ i, R i ≤ K * (2 * (CY + K + 2 * K * CY * Γ + 5 * K ^ 2 * Γ) + K) *
        ∑ k ∈ Finset.univ.erase i, J i k * (q i + q k)) := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ e hne
  set E := e i₀ with hE
  have heE : ∀ i, e i ≤ E := fun i => hmax i (Finset.mem_univ i)
  have hQ1 : 1 ≤ Q := (hq1 i₀).trans (hqQ i₀)
  set Ji : Fin N → ℝ := fun i => ∑ k ∈ Finset.univ.erase i, J i k with hJi
  have hJi0 : ∀ i, 0 ≤ Ji i := fun i => Finset.sum_nonneg fun k _ => hJ0 i k
  -- the row bound `∑_k J_{ik}(e_i + e_k + K(q_i + q_k)) ≤ J_i (e_i + E + 2KQ)`
  have hS : ∀ i, ∑ k ∈ Finset.univ.erase i, J i k * (e i + e k + K * (q i + q k)) ≤
      Ji i * (e i + E + 2 * K * Q) := by
    intro i
    rw [hJi, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hJ0 i k)
    have h1 := heE k
    have h2 : K * (q i + q k) ≤ K * (2 * Q) :=
      mul_le_mul_of_nonneg_left (by linarith [hqQ i, hqQ k]) hK
    linarith
  have hRi : ∀ i, R i ≤ K * Ji i * (e i + E + 2 * K * Q) := fun i =>
    (hR i).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hS i) hK)
  have hKJ : ∀ i, K * Ji i ≤ 1 / 4 := hJrow
  have hKJ0 : ∀ i, 0 ≤ K * Ji i := fun i => mul_nonneg hK (hJi0 i)
  have hKQ : 0 ≤ K * Q := mul_nonneg hK (by linarith)
  -- (a): the maximum
  have hEb : E ≤ 2 * CY + 3 * K * Q := by
    have h1 := he i₀
    have h2 := hRi i₀
    have h3 : K * Ji i₀ * (e i₀ + E + 2 * K * Q) ≤ 1 / 4 * (e i₀ + E + 2 * K * Q) :=
      mul_le_mul_of_nonneg_right (hKJ i₀) (by linarith [he0 i₀])
    have h4 : a i₀ ≤ K * Q := (ha i₀).trans (mul_le_mul_of_nonneg_left
      (by linarith [hqQ i₀]) hK)
    have h5 := hy i₀
    rw [← hE] at h3
    linarith
  have hA : ∀ i, e i ≤ 2 * CY + 3 * K * Q := fun i => (heE i).trans hEb
  -- (b): substitution in each row
  set C1 := CY + K + 2 * K * CY * Γ + 5 * K ^ 2 * Γ with hC1
  have hB : ∀ i, e i ≤ 2 * C1 * q i := by
    intro i
    have hq := hq1 i
    have hJQ : Ji i ≤ Q * Ji i := le_mul_of_one_le_left (hJi0 i) hQ1
    have hJB' : Q * Ji i ≤ Γ * (q i - 1) := hJB i
    have t1 : K * Ji i * e i ≤ 1 / 4 * e i := mul_le_mul_of_nonneg_right (hKJ i) (he0 i)
    have t2 : K * Ji i * E ≤ 2 * K * CY * Γ * (q i - 1) + 3 * K ^ 2 * Γ * (q i - 1) := by
      have : K * Ji i * E ≤ K * Ji i * (2 * CY + 3 * K * Q) :=
        mul_le_mul_of_nonneg_left hEb (hKJ0 i)
      refine this.trans ?_
      have u1 : 2 * K * CY * Ji i ≤ 2 * K * CY * (Γ * (q i - 1)) :=
        mul_le_mul_of_nonneg_left (hJQ.trans hJB') (by positivity)
      have u2 : 3 * K ^ 2 * (Q * Ji i) ≤ 3 * K ^ 2 * (Γ * (q i - 1)) :=
        mul_le_mul_of_nonneg_left hJB' (by positivity)
      nlinarith
    have t3 : K * Ji i * (2 * K * Q) ≤ 2 * K ^ 2 * Γ * (q i - 1) := by
      have : 2 * K ^ 2 * (Q * Ji i) ≤ 2 * K ^ 2 * (Γ * (q i - 1)) :=
        mul_le_mul_of_nonneg_left hJB' (by positivity)
      nlinarith
    have h1 := he i
    have h2 := hRi i
    have h4 := ha i
    have h5 := hy i
    have hq0 : 0 ≤ q i - 1 := by linarith
    have hm1 : CY ≤ CY * q i := le_mul_of_one_le_right hCY hq
    have hm2 : K * (q i - 1) ≤ K * q i := mul_le_mul_of_nonneg_left (by linarith) hK
    have hm3 : 2 * K * CY * Γ * (q i - 1) ≤ 2 * K * CY * Γ * q i :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hm4 : 5 * K ^ 2 * Γ * (q i - 1) ≤ 5 * K ^ 2 * Γ * q i :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hC10 : 0 ≤ C1 * q i := mul_nonneg (by positivity) (by linarith)
    have key : 3 / 4 * e i ≤ C1 * q i := by
      have : C1 * q i = CY * q i + K * q i + 2 * K * CY * Γ * q i + 5 * K ^ 2 * Γ * q i := by
        rw [hC1]; ring
      rw [this]
      have e1 : K * Ji i * (e i + E + 2 * K * Q) =
          K * Ji i * e i + K * Ji i * E + K * Ji i * (2 * K * Q) := by ring
      linarith
    linarith
  -- (c): the remainder
  refine ⟨hA, hB, fun i => (hR i).trans ?_⟩
  have hsum : ∑ k ∈ Finset.univ.erase i, J i k * (e i + e k + K * (q i + q k)) ≤
      ∑ k ∈ Finset.univ.erase i, (2 * C1 + K) * (J i k * (q i + q k)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 := hB i
    have h2 := hB k
    have hJ := hJ0 i k
    have : e i + e k + K * (q i + q k) ≤ (2 * C1 + K) * (q i + q k) := by nlinarith
    calc J i k * (e i + e k + K * (q i + q k)) ≤ J i k * ((2 * C1 + K) * (q i + q k)) :=
          mul_le_mul_of_nonneg_left this hJ
      _ = (2 * C1 + K) * (J i k * (q i + q k)) := by ring
  calc K * ∑ k ∈ Finset.univ.erase i, J i k * (e i + e k + K * (q i + q k))
      ≤ K * ∑ k ∈ Finset.univ.erase i, (2 * C1 + K) * (J i k * (q i + q k)) :=
        mul_le_mul_of_nonneg_left hsum hK
    _ = K * (2 * C1 + K) * ∑ k ∈ Finset.univ.erase i, J i k * (q i + q k) := by
        rw [← Finset.mul_sum]; ring

/-- **`eq:each`** on the shell (rev3 L1102-1110; the body of `EachStatement`). See the module
docstring for the route. -/
theorem each_bounds_core :
    PairFixedTimeShift fun N σ _ Cb _ _ CA e t Zn =>
      ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
        (∀ i, ‖ev i‖ ≤ CA * lScale N ^ σ * M1Long e.β N) ∧
        (∀ i, ‖ev i‖ ≤ CA * e.qLab Cb N t Zn i) ∧
        (∀ i, ‖e.Rstar N t Zn ev i‖ ≤
          CA * ∑ k ∈ Finset.univ.erase i,
            e.Jik Cb N t (Zn i) (Zn k) * (e.qLab Cb N t Zn i + e.qLab Cb N t Zn k)) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨cY, hcY, HY⟩ := Y_rows_long ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨Cd, Nd, Hd⟩ := shift_domination ω T β c κ W n fin ϕ Cg hLD χ hD.profile C₀
  obtain ⟨cL, hcL, HL⟩ := largecost_inequalities hD.β_mem hD.κ_mem
  refine ⟨cY, hcY, fun Cb hCb σ hσ => ?_⟩
  obtain ⟨CYc, HY⟩ := HY Cb hCb σ hσ
  refine ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨CY, NY, HY⟩ := HY (A + 1) (by linarith) C₁ C₂ hC₁
  obtain ⟨c₀, hc₀, HR⟩ := rowsB_bound ω T β c κ W n fin ϕ Cg hLD χ hD.profile Cb hCb C₁ C₂ hC₁
  set σ' : ℝ := min σ cL with hσ'
  have hσ'0 : 0 < σ' := lt_min hσ hcL
  obtain ⟨Cσ, NR, HR⟩ := HR σ' hσ'0 (A + 1) (by linarith)
  set K : ℝ := |Cd| / Cb with hK
  have hK0 : 0 ≤ K := div_nonneg (abs_nonneg _) hCb.le
  obtain ⟨NK, hNK⟩ := eventually_le_lScale_rpow (4 * K) hc₀
  set Γ : ℝ := 1 + |Cσ| with hΓ
  have hΓ0 : 0 ≤ Γ := by positivity
  set CY' : ℝ := |CY| with hCY'
  set C1 : ℝ := CY' + K + 2 * K * CY' * Γ + 5 * K ^ 2 * Γ with hC1
  have hC10 : 0 ≤ C1 := by positivity
  refine ⟨max ((2 * CY' + 3 * K) * Γ) (max (2 * C1) (K * (2 * C1 + K))),
    max (max NY NR) (max (max Nd NK) 2), fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNY, hNR⟩, ⟨hNd, hNK'⟩, hN2⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have hRB := HR f φ hLS N hNR t ht
  unfold ParamExceptionalAt at hRB
  refine each_paramExc_union hD.β_mem hD.κ_mem.1 hN1 ?_ (HY f φ N Kε ob hS hNY t ht) hRB
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  rintro Z ⟨hO, hZ⟩
  by_cases hYr : (∀ i, ∑ k ∈ Finset.univ.erase i, ‖e.Yik N t Z i k‖ ≤ CY) ∧
      (∀ k, ∑ i ∈ Finset.univ.erase k, ‖e.Yik N t Z i k‖ ≤ CY)
  swap
  · exact Or.inl ⟨hO, hYr⟩
  by_cases hrow : (∀ i, e.Bi Cb N t Z i ≤ Cσ * lScale N ^ σ' * (mLong β κ N * M1Long β N)) ∧
      (∀ i, e.Ji Cb N t Z i ≤ lScale N ^ (-c₀))
  swap
  · exact Or.inr ⟨hO, fun h => hrow ⟨h.1, h.2.2.1⟩⟩
  exfalso
  refine hZ fun ev hev => ?_
  -- scales
  set m := mLong β κ N with hmd
  set ε := cutoffScale β N with hεd
  set L := lScale N with hLd
  set M₁ := M1Long β N with hM₁d
  have hm := mLong_pos' β κ hN1
  have hε := cutoffScale_pos' β hN1
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hL0 : 0 < L := by linarith
  have hM1 : 1 ≤ M₁ := by
    refine Real.one_le_rpow hL1 (le_max_of_le_left ?_)
    have := hD.β_mem.1; unfold aStar yExp; linarith
  have hLσ' : 1 ≤ L ^ σ' := Real.one_le_rpow hL1 hσ'0.le
  have hLσσ : L ^ σ' ≤ L ^ σ := Real.rpow_le_rpow_of_exponent_le hL1 (min_le_left _ _)
  obtain ⟨-, -, hmM, -⟩ := HL N hN1
  have hmM' : L ^ σ' * (m ^ 2 * M₁ / ε) ≤ 1 := by
    have h1 : L ^ σ' * L ^ (-cL) ≤ 1 := by
      rw [← Real.rpow_add hL0]
      exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith [min_le_right σ cL])
    calc L ^ σ' * (m ^ 2 * M₁ / ε) ≤ L ^ σ' * L ^ (-cL) :=
          mul_le_mul_of_nonneg_left hmM (by positivity)
      _ ≤ 1 := h1
  have hm2 : m ^ 2 / ε ≤ 1 := by
    have : m ^ 2 / ε ≤ L ^ σ' * (m ^ 2 * M₁ / ε) := by
      rw [mul_div_assoc', le_div_iff₀ hε, div_mul_cancel₀ _ hε.ne']
      have := mul_le_mul hLσ' hM1 zero_le_one (by positivity)
      nlinarith [sq_nonneg m]
    linarith
  -- the domination constants, rescaled to `Cb`
  have hBik0 : ∀ z z', 0 ≤ e.Bik Cb N t z z' := fun z z' =>
    PairEnv.Bik_nonneg e hCb.le (N := N) hm.le t z z'
  have hJik0 : ∀ z z', 0 ≤ e.Jik Cb N t z z' := fun z z' =>
    AvgCtx.jPair_nonneg _ hCb.le hε.le N hm.le t z z'
  have hDom : ∀ z z' : Phase,
      ‖e.dik N t z z'‖ + m * ‖e.Aik N t z z'‖ ≤ K * e.Bik Cb N t z z' ∧
      ‖fderiv ℝ (fun v : Pos => e.dik N t (z.1, v) z') z.2‖ +
          m * ‖fderiv ℝ (fun x : Pos => e.dik N t (x, z.2) z') z.1‖ ≤ K * e.Jik Cb N t z z' ∧
      ‖fderiv ℝ (fun v : Pos => e.dik N t z (z'.1, v)) z'.2‖ +
          m * ‖fderiv ℝ (fun x : Pos => e.dik N t z (x, z'.2)) z'.1‖ ≤
        K * e.Jik Cb N t z z' := by
    intro z z'
    obtain ⟨h1, h2, h3⟩ := Hd f φ hLS N hNd Kε hS.kernel t ht z z'
    have eB := e.each_bPair_rescale hCb.ne' Cd N t z z'
    have eJ := e.each_jPair_rescale hCb.ne' Cd N t z z'
    have hB := hBik0 z z'
    have hJ := hJik0 z z'
    have hCdB : Cd / Cb * e.Bik Cb N t z z' ≤ K * e.Bik Cb N t z z' :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self _) hCb.le) hB
    have hCdJ : Cd / Cb * e.Jik Cb N t z z' ≤ K * e.Jik Cb N t z z' :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self _) hCb.le) hJ
    refine ⟨?_, ?_, ?_⟩
    · have : ‖e.dik N t z z'‖ + m * ‖e.Aik N t z z'‖ ≤
          e.sctx.bPair Cd (cutoffScale β N) N (mLong β κ N) t z z' := h1
      rw [eB] at this; linarith
    · have : ‖fderiv ℝ (fun v : Pos => e.dik N t (z.1, v) z') z.2‖ +
          m * ‖fderiv ℝ (fun x : Pos => e.dik N t (x, z.2) z') z.1‖ ≤
          e.sctx.jPair Cd (cutoffScale β N) N (mLong β κ N) t z z' := h2
      rw [eJ] at this; linarith
    · have : ‖fderiv ℝ (fun v : Pos => e.dik N t z (z'.1, v)) z'.2‖ +
          m * ‖fderiv ℝ (fun x : Pos => e.dik N t z (x, z'.2)) z'.1‖ ≤
          e.sctx.jPair Cd (cutoffScale β N) N (mLong β κ N) t z z' := h3
      rw [eJ] at this; linarith
  -- the rows
  have hBi : ∀ i, e.Bi Cb N t Z i = ∑ k ∈ Finset.univ.erase i, e.Bik Cb N t (Z i) (Z k) :=
    fun i => rfl
  have hJi : ∀ i, e.Ji Cb N t Z i = ∑ k ∈ Finset.univ.erase i, e.Jik Cb N t (Z i) (Z k) :=
    fun i => rfl
  have hBi0 : ∀ i, 0 ≤ e.Bi Cb N t Z i := fun i => by
    rw [hBi]; exact Finset.sum_nonneg fun k _ => hBik0 _ _
  have hqB : ∀ i, e.qLab Cb N t Z i - 1 = e.Bi Cb N t Z i / m := fun i => by
    unfold PairEnv.qLab; ring
  have hdR : ∀ i, ‖e.dRow N t Z i‖ / m ≤ K * (e.qLab Cb N t Z i - 1) := by
    intro i
    rw [hqB, div_le_iff₀ hm, mul_div_assoc', div_mul_cancel₀ _ hm.ne']
    have hdr : e.dRow N t Z i = ∑ k ∈ Finset.univ.erase i, e.dik N t (Z i) (Z k) := rfl
    rw [hdr, hBi, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have := (hDom (Z i) (Z k)).1
    have : 0 ≤ m * ‖e.Aik N t (Z i) (Z k)‖ := by positivity
    linarith
  set Q : ℝ := 1 + |Cσ| * L ^ σ' * M₁ with hQ
  have hqQ : ∀ i, e.qLab Cb N t Z i ≤ Q := fun i => by
    have h := hrow.1 i
    have : e.Bi Cb N t Z i / m ≤ |Cσ| * L ^ σ' * M₁ := by
      rw [div_le_iff₀ hm]
      calc e.Bi Cb N t Z i ≤ Cσ * L ^ σ' * (m * M₁) := h
        _ ≤ |Cσ| * L ^ σ' * (m * M₁) := by gcongr; exact le_abs_self _
        _ = _ := by ring
    unfold PairEnv.qLab; linarith
  have hq1 : ∀ i, 1 ≤ e.qLab Cb N t Z i := fun i => by
    unfold PairEnv.qLab; have := div_nonneg (hBi0 i) hm.le; linarith
  have hKJ : ∀ i, K * ∑ k ∈ Finset.univ.erase i, e.Jik Cb N t (Z i) (Z k) ≤ 1 / 4 := by
    intro i
    rw [← hJi]
    have h1 := hrow.2 i
    have h4 : 4 * K ≤ L ^ c₀ := hNK N hNK'
    have hLc : L ^ c₀ * L ^ (-c₀) = 1 := by
      rw [← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
    have hJ0 : 0 ≤ e.Ji Cb N t Z i := by rw [hJi]; exact Finset.sum_nonneg fun k _ => hJik0 _ _
    have hLc0 : 0 ≤ L ^ (-c₀) := by positivity
    calc K * e.Ji Cb N t Z i ≤ K * L ^ (-c₀) := mul_le_mul_of_nonneg_left h1 hK0
      _ ≤ (L ^ c₀ / 4) * L ^ (-c₀) := mul_le_mul_of_nonneg_right (by linarith) hLc0
      _ = 1 / 4 := by rw [div_mul_eq_mul_div, hLc]
  have hJB : ∀ i, Q * ∑ k ∈ Finset.univ.erase i, e.Jik Cb N t (Z i) (Z k) ≤
      Γ * (e.qLab Cb N t Z i - 1) := by
    intro i
    have hJle : ∑ k ∈ Finset.univ.erase i, e.Jik Cb N t (Z i) (Z k) ≤
        m / ε * e.Bi Cb N t Z i := by
      rw [hBi, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => AvgCtx.jPair_le_bPair e.sctx hCb.le hε N hm t _ _
        (shiftCtx_relPos_neg_continuous hS.char χ _ t _ _)
    have hQ0 : 0 ≤ Q := by positivity
    have hQm : Q * (m ^ 2 / ε) ≤ Γ := by
      have : Q * (m ^ 2 / ε) = m ^ 2 / ε + |Cσ| * (L ^ σ' * (m ^ 2 * M₁ / ε)) := by
        rw [hQ]; ring
      rw [this, hΓ]
      have := mul_le_mul_of_nonneg_left hmM' (abs_nonneg Cσ)
      linarith
    rw [hqB]
    calc Q * ∑ k ∈ Finset.univ.erase i, e.Jik Cb N t (Z i) (Z k)
        ≤ Q * (m / ε * e.Bi Cb N t Z i) := mul_le_mul_of_nonneg_left hJle hQ0
      _ = Q * (m ^ 2 / ε) * (e.Bi Cb N t Z i / m) := by field_simp
      _ ≤ Γ * (e.Bi Cb N t Z i / m) :=
          mul_le_mul_of_nonneg_right hQm (div_nonneg (hBi0 i) hm.le)
  -- the residual equation, in norms
  have hYi : ∀ i, ∑ k ∈ Finset.univ.erase i, ‖e.Yik N t Z i k‖ ≤ CY' :=
    fun i => (hYr.1 i).trans (le_abs_self _)
  have hAi : ∀ i, ∑ k ∈ Finset.univ.erase i, ‖e.Aik N t (Z i) (Z k)‖ ≤
      K * (e.qLab Cb N t Z i - 1) := by
    intro i
    rw [hqB, mul_div_assoc', le_div_iff₀ hm, Finset.sum_mul, hBi, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have := (hDom (Z i) (Z k)).1
    have : 0 ≤ ‖e.dik N t (Z i) (Z k)‖ := norm_nonneg _
    nlinarith
  have hev : ∀ i, ‖ev i‖ ≤ ∑ k ∈ Finset.univ.erase i, ‖e.Yik N t Z i k‖ +
      ∑ k ∈ Finset.univ.erase i, ‖e.Aik N t (Z i) (Z k)‖ + ‖e.Rstar N t Z ev i‖ := by
    intro i
    rw [hev i]
    unfold PairEnv.Cik
    rw [Finset.sum_add_distrib]
    refine (norm_add₃_le).trans (add_le_add (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
      le_rfl)
  have hRst : ∀ i, ‖e.Rstar N t Z ev i‖ ≤ K * ∑ k ∈ Finset.univ.erase i,
      e.Jik Cb N t (Z i) (Z k) * (‖ev i‖ + ‖ev k‖ +
        K * (e.qLab Cb N t Z i + e.qLab Cb N t Z k)) := by
    intro i
    unfold PairEnv.Rstar
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    obtain ⟨-, h2, h3⟩ := hDom (Z i) (Z k)
    set D1 := fderiv ℝ (fun v : Pos => e.dik N t ((Z i).1, v) (Z k)) (Z i).2
    set D2 := fderiv ℝ (fun v : Pos => e.dik N t (Z i) ((Z k).1, v)) (Z k).2
    set D3 := fderiv ℝ (fun x : Pos => e.dik N t (x, (Z i).2) (Z k)) (Z i).1
    set D4 := fderiv ℝ (fun x : Pos => e.dik N t (Z i) (x, (Z k).2)) (Z k).1
    set Jk := e.Jik Cb N t (Z i) (Z k)
    have hJk := hJik0 (Z i) (Z k)
    have b1 : ‖D1 (ev i)‖ ≤ K * Jk * ‖ev i‖ :=
      (D1.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (by have := norm_nonneg D3; nlinarith) (norm_nonneg _))
    have b2 : ‖D2 (ev k)‖ ≤ K * Jk * ‖ev k‖ :=
      (D2.le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (by have := norm_nonneg D4; nlinarith) (norm_nonneg _))
    have hd3 : m * ‖D3‖ ≤ K * Jk := by have := norm_nonneg D1; linarith
    have hd4 : m * ‖D4‖ ≤ K * Jk := by have := norm_nonneg D2; linarith
    have b3 : ‖D3 (e.dRow N t Z i)‖ ≤ K * Jk * (K * e.qLab Cb N t Z i) := by
      refine (D3.le_opNorm _).trans ?_
      have h := hdR i
      have hq := hq1 i
      have e1 : ‖D3‖ * ‖e.dRow N t Z i‖ = (m * ‖D3‖) * (‖e.dRow N t Z i‖ / m) := by
        have hm0 : m ≠ 0 := hm.ne'
        field_simp
      rw [e1]
      have h0 : 0 ≤ ‖e.dRow N t Z i‖ / m := div_nonneg (norm_nonneg _) hm.le
      calc m * ‖D3‖ * (‖e.dRow N t Z i‖ / m) ≤ K * Jk * (K * (e.qLab Cb N t Z i - 1)) :=
            mul_le_mul hd3 h h0 (by positivity)
        _ ≤ K * Jk * (K * e.qLab Cb N t Z i) := by
            gcongr; linarith
    have b4 : ‖D4 (e.dRow N t Z k)‖ ≤ K * Jk * (K * e.qLab Cb N t Z k) := by
      refine (D4.le_opNorm _).trans ?_
      have h := hdR k
      have e1 : ‖D4‖ * ‖e.dRow N t Z k‖ = (m * ‖D4‖) * (‖e.dRow N t Z k‖ / m) := by
        have hm0 : m ≠ 0 := hm.ne'
        field_simp
      rw [e1]
      have h0 : 0 ≤ ‖e.dRow N t Z k‖ / m := div_nonneg (norm_nonneg _) hm.le
      calc m * ‖D4‖ * (‖e.dRow N t Z k‖ / m) ≤ K * Jk * (K * (e.qLab Cb N t Z k - 1)) :=
            mul_le_mul hd4 h h0 (by positivity)
        _ ≤ K * Jk * (K * e.qLab Cb N t Z k) := by
            gcongr; linarith
    calc ‖D1 (ev i) + D2 (ev k) - D3 (e.dRow N t Z i) - D4 (e.dRow N t Z k)‖
        ≤ ‖D1 (ev i)‖ + ‖D2 (ev k)‖ + ‖D3 (e.dRow N t Z i)‖ + ‖D4 (e.dRow N t Z k)‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ K * Jk * ‖ev i‖ + K * Jk * ‖ev k‖ + K * Jk * (K * e.qLab Cb N t Z i) +
          K * Jk * (K * e.qLab Cb N t Z k) := by gcongr
      _ = K * (Jk * (‖ev i‖ + ‖ev k‖ + K * (e.qLab Cb N t Z i + e.qLab Cb N t Z k))) := by
          ring
  obtain ⟨hA', hB', hC'⟩ := each_det_core hN1 (fun i => ‖ev i‖) (fun i => ‖e.Rstar N t Z ev i‖)
    (fun i => ∑ k ∈ Finset.univ.erase i, ‖e.Yik N t Z i k‖)
    (fun i => ∑ k ∈ Finset.univ.erase i, ‖e.Aik N t (Z i) (Z k)‖)
    (fun i => e.qLab Cb N t Z i) (fun i k => e.Jik Cb N t (Z i) (Z k))
    hK0 (abs_nonneg CY) hΓ0 (fun i => norm_nonneg _) hev hYi hAi hRst
    (fun i k => hJik0 _ _) hq1 hqQ hKJ hJB
  set CA := max ((2 * CY' + 3 * K) * Γ) (max (2 * C1) (K * (2 * C1 + K))) with hCA
  have hCA1 : (2 * CY' + 3 * K) * Γ ≤ CA := le_max_left _ _
  have hCA2 : 2 * C1 ≤ CA := (le_max_left _ _).trans (le_max_right _ _)
  have hCA3 : K * (2 * C1 + K) ≤ CA := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · -- `max |e_i| ≼ M_1`
    refine (hA' i).trans ?_
    have hQb : Q ≤ Γ * (L ^ σ * M₁) := by
      have h1 : 1 ≤ L ^ σ' * M₁ := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ L ^ σ' * M₁ := mul_le_mul hLσ' hM1 zero_le_one (by linarith)
      have h2 : |Cσ| * L ^ σ' * M₁ ≤ |Cσ| * (L ^ σ * M₁) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hLσσ (by linarith)) (abs_nonneg _)
      have h3 : L ^ σ' * M₁ ≤ L ^ σ * M₁ := mul_le_mul_of_nonneg_right hLσσ (by linarith)
      have h4 : 1 ≤ L ^ σ * M₁ := h1.trans h3
      calc Q = 1 + |Cσ| * L ^ σ' * M₁ := hQ
        _ ≤ L ^ σ * M₁ + |Cσ| * (L ^ σ * M₁) := add_le_add h4 h2
        _ = Γ * (L ^ σ * M₁) := by rw [hΓ]; ring
    have hLM : 0 ≤ L ^ σ * M₁ := by positivity
    calc 2 * CY' + 3 * K * Q ≤ (2 * CY' + 3 * K) * Q := by
          have : 1 ≤ Q := (hq1 i).trans (hqQ i)
          have h5 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * CY')
          linarith
      _ ≤ (2 * CY' + 3 * K) * (Γ * (L ^ σ * M₁)) :=
          mul_le_mul_of_nonneg_left hQb (by positivity)
      _ = (2 * CY' + 3 * K) * Γ * (L ^ σ * M₁) := by ring
      _ ≤ CA * (L ^ σ * M₁) := mul_le_mul_of_nonneg_right hCA1 hLM
      _ = CA * L ^ σ * M1Long e.β N := by ring
  · refine (hB' i).trans ?_
    exact mul_le_mul_of_nonneg_right hCA2 (by linarith [hq1 i])
  · refine (hC' i).trans ?_
    refine mul_le_mul_of_nonneg_right hCA3 (Finset.sum_nonneg fun k _ => ?_)
    exact mul_nonneg (hJik0 _ _) (by linarith [hq1 i, hq1 k])

end CoulombCutoff

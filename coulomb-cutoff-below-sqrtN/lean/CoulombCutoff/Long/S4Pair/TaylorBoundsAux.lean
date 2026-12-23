module

public import CoulombCutoff.Long.S4Pair.Each
public import CoulombCutoff.Long.S4Pair.ActivePairAux
public import CoulombCutoff.Long.S4Pair.PairTotalAux
public import CoulombCutoff.Long.S3Shift.Domination
public import CoulombCutoff.Long.S3Shift.DetAux
public import CoulombCutoff.Long.S3Shift.Quadrows
public import CoulombCutoff.Long.S3Shift.ShiftImageAux
public import CoulombCutoff.Long.S2Law.LogDerivative
public import CoulombCutoff.Long.S4Pair.TaylorRowsAux

/-!
# rev3 §4.4: pieces of the Taylor-remainder estimates (node B.4.11)

Auxiliary to `taylor_remainder_bound`, `Bi_ei_small` and `replace_bound` (`Taylor.lean`; rev3
L1285-1311); no numbered statement is realised here.

* Quantifier-shell combinators: `taylor_paramExc_union` (union of two exceptional sets at
  parameter `A + 1`, `2 e^{-(A+1)p} ≤ e^{-Ap}`), `taylor_pfts_one`, `taylor_pfts_two` (an estimate
  implied pointwise by one or two estimates of the shell `PairFixedTimeShift` that do not depend on
  `σ, C, A` holds in the shell).
* `taylor_dom_rows` (deterministic; `shift_domination` rescaled to the constant `C_b`):
  `|d_i| ≤ K/C_b · B_i`, `m |∑_{k≠i} A_{ik}| ≤ K/C_b · B_i`.
* `taylor_partial_v_le`, `taylor_partial_x_le`: a partial derivative is bounded by the full one.
* The decomposition of `∑_i B_i(|e_i| + B_i) ≪ p` (rev3 L1293-1305), with `r = L^{-10}`:
  - `ei_split_bound` (proved from the two estimates below and `taylor_dom_rows`):
    `|e_i| ≲_A r + N⁻¹ ∑_{k≠i} |(K^r - K^m)(x_i - x_k)| + B_i/m` (`eq:res`);
  - `yfar_row_bound` (proved in `TaylorRowsAux.lean`, `yfar_rows_core`):
    `|N⁻¹ ∑_{k≠i} (K_ε - K^r)(x_i - x_k) - E_t(x_i)| ≲_A r`
    ("Bernstein beyond `r` and the field comparison");
  - `rstar_row_le` (proved from `ei_row_bounds`, `rowsB_bound`): `|R^*_i| ≲_A B_i/m`;
  - `bi_majorant_small` (proved from the three estimates below): after multiplication by `B_i`
    and summation the majorant is `≪ p`;
  - `bi_sq_core` (Lemma `disjoint` through `qr_sq_rows_event`, as in `quadrows_bound`):
    `∑ B_i² ≲ L^{1/4} (m + p (m M_1)²)`; from it `bi_sum_far_small` (`r ∑ B_i ≪ p`, by
    Cauchy-Schwarz) and `bi_sq_div_small` (`∑ B_i²/m ≪ p`);
  - `bi_mid_small` (`N⁻¹ ∑_i B_i ∑_{k≠i} |K^r - K^m|_{ik} ≪ p`), by Cauchy-Schwarz from
    `bi_sq_core` and `mid_sq_rows` (proved in `TaylorRowsAux.lean`, `mid_rows_core`)
    (`∑_i (N⁻¹ ∑_{k≠i} |K^r - K^m|_{ik})² ≲ L^{1/4} (N r² + 1/m)`, Lemma `disjoint` as in
    `bi_sq_core`) (rev3 L1298-1305);
  - `bi_sq_small` (proved from `quadrows_bound`): `∑ B_i² ≤ 9 L⁻¹ p`.

Differs from the paper: the three-term majorant of rev3 L1297-1301 is split into three separate
`≪ p` estimates (`bi_sum_far_small`, `bi_sq_div_small`, `bi_mid_small`); `r ∑_i B_i` is bounded
by Cauchy-Schwarz from the bound on `∑_i B_i²` instead of by Lemma `disjoint` on the pairs, and
`∑_i B_i N⁻¹ ∑_k |K^r - K^m|_{ik}` by Cauchy-Schwarz from the bounds on `∑_i B_i²` and on the
squared middle rows instead of by Lemma `disjoint` on 3-tuples and equal partners.

Main declarations: `taylor_pfts_one`, `taylor_pfts_two`, `taylor_dom_rows`, `ei_split_bound`,
`bi_majorant_small`, `bi_sq_core`, `bi_sq_small`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-! ### Quantifier-shell combinators -/

/-- Union of two exceptional sets: if `S ⊆ S₁ ∪ S₂` and `S₁, S₂` are exceptional with parameter
`A + 1`, then `S` is exceptional with parameter `A` (`2 e^{-(A+1)p} ≤ e^{-Ap}` since `p ≥ 1`). -/
theorem taylor_paramExc_union {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ)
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

/-- **One estimate implies another in the shell** (generic): if `P` (not depending on `σ, C, A`)
holds in the shell `PairFixedTimeShift` and, for `N ≥ N₀`, `P` with exponent `c₁` and constant
`C_A'` implies `R` with exponent `c₂` and constant `C_A`, then `R` holds in the shell. -/
theorem taylor_pfts_one
    {P R : (N : ℕ) → ℝ → ℝ → ℝ → PairEnv → ℝ → Config N → Prop}
    (hP : PairFixedTimeShift fun N _ c₁ Cb _ _ CA e t Z => P N c₁ Cb CA e t Z)
    (H : ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
      ∀ c₁ : ℝ, 0 < c₁ → ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ Cb : ℝ, 0 < Cb → ∀ CA₁ : ℝ,
      ∃ CA : ℝ, ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ,
      ∀ Kε : Pos → Pos, ∀ ob : PairObs, PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ Z : Config N,
        P N c₁ Cb CA₁ ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ t Z →
        R N c₂ Cb CA ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ t Z) :
    PairFixedTimeShift fun N _ c₁ Cb _ _ CA e t Z => R N c₁ Cb CA e t Z := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c₁, hc₁, HP⟩ := hP ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c₂, hc₂, HR⟩ := H ω T β c C₀ κ χ W n fin ϕ Cg hD c₁ hc₁
  refine ⟨c₂, hc₂, fun Cb hCb σ hσ => ?_⟩
  obtain ⟨CP, HP⟩ := HP Cb hCb σ hσ
  refine ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨CA₁, N₁, HP⟩ := HP A hA C₁ C₂ hC₁
  obtain ⟨CA, N₂, HR⟩ := HR Cb hCb CA₁
  refine ⟨CA, max N₁ N₂, fun f φ N Kε ob hS hN t ht => ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans hN
  have h1 := HP f φ N Kε ob hS hN1 t ht
  unfold ParamExcLong at h1 ⊢
  refine le_trans (measure_mono ?_) h1
  rintro Z ⟨hO, hZ⟩
  exact ⟨hO, fun hp => hZ (HR f φ N Kε ob hS hN2 t ht Z hp)⟩

/-- **Two estimates imply a third in the shell** (generic): as `taylor_paramExc_union`, the two
estimates are used at parameter `A + 1`. -/
theorem taylor_pfts_two
    {P Q R : (N : ℕ) → ℝ → ℝ → ℝ → PairEnv → ℝ → Config N → Prop}
    (hP : PairFixedTimeShift fun N _ c₁ Cb _ _ CA e t Z => P N c₁ Cb CA e t Z)
    (hQ : PairFixedTimeShift fun N _ c₁ Cb _ _ CA e t Z => Q N c₁ Cb CA e t Z)
    (H : ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
      ∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ → ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ Cb : ℝ, 0 < Cb → ∀ CA₁ CA₂ : ℝ,
      ∃ CA : ℝ, ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ,
      ∀ Kε : Pos → Pos, ∀ ob : PairObs, PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ Z : Config N,
        P N c₁ Cb CA₁ ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ t Z →
        Q N c₂ Cb CA₂ ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ t Z →
        R N c₃ Cb CA ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ t Z) :
    PairFixedTimeShift fun N _ c₁ Cb _ _ CA e t Z => R N c₁ Cb CA e t Z := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c₁, hc₁, HP⟩ := hP ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c₂, hc₂, HQ⟩ := hQ ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c₃, hc₃, HR⟩ := H ω T β c C₀ κ χ W n fin ϕ Cg hD c₁ c₂ hc₁ hc₂
  refine ⟨c₃, hc₃, fun Cb hCb σ hσ => ?_⟩
  obtain ⟨CP, HP⟩ := HP Cb hCb σ hσ
  obtain ⟨CQ, HQ⟩ := HQ Cb hCb σ hσ
  refine ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨CA₁, N₁, HP⟩ := HP (A + 1) (by linarith) C₁ C₂ hC₁
  obtain ⟨CA₂, N₂, HQ⟩ := HQ (A + 1) (by linarith) C₁ C₂ hC₁
  obtain ⟨CA, N₃, HR⟩ := HR Cb hCb CA₁ CA₂
  refine ⟨CA, max (max N₁ N₂) (max N₃ 1), fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN1, hN2⟩, hN3, hN4⟩ := hN
  refine taylor_paramExc_union hD.β_mem hD.κ_mem.1 hN4 ?_ (HP f φ N Kε ob hS hN1 t ht)
    (HQ f φ N Kε ob hS hN2 t ht)
  rintro Z ⟨hO, hZ⟩
  by_cases hp : P N c₁ Cb CA₁ ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ t Z
  · by_cases hq : Q N c₂ Cb CA₂ ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ t Z
    · exact absurd (HR f φ N Kε ob hS hN3 t ht Z hp hq) hZ
    · exact Or.inr ⟨hO, hq⟩
  · exact Or.inl ⟨hO, hp⟩

/-! ### Deterministic bounds -/

/-- `B_{ik}` is linear in its constant: `B_{ik}(C') = C'/C_b · B_{ik}(C_b)`. -/
theorem PairEnv.bPair_rescale (e : PairEnv) {Cb : ℝ} (hCb : Cb ≠ 0) (Cb' : ℝ) (N : ℕ) (t : ℝ)
    (z z' : Phase) :
    e.sctx.bPair Cb' (cutoffScale e.β N) N (mLong e.β e.κ N) t z z' =
      Cb' / Cb * e.Bik Cb N t z z' := by
  unfold PairEnv.Bik AvgCtx.bPair
  field_simp

/-- **Domination of the rows** (`shift_domination`, B.3.3, rescaled to the constant `C_b`):
`|d_i| ≤ K/C_b · B_i` and `m |∑_{k≠i} A_{ik}| ≤ K/C_b · B_i`. -/
theorem taylor_dom_rows {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} {ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ,
      ∀ Kε : Pos → Pos, ∀ ob : PairObs, PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Cb : ℝ, 0 < Cb → ∀ (Zn : Config N) (i : Fin N),
        ‖(⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).dRow N t Zn i‖ ≤
            K / Cb *
              (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).Bi Cb N t Zn i ∧
        mLong β κ N * ‖∑ k ∈ Finset.univ.erase i,
            (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).Aik N t
              (Zn i) (Zn k)‖ ≤
          K / Cb *
            (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ : PairEnv).Bi Cb N t Zn i := by
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨Cb₀, N₁, H⟩ := shift_domination ω T β c κ W n fin ϕ Cg hLD χ hD.profile C₀
  refine ⟨|Cb₀|, abs_nonneg _, max N₁ 1, fun f φ N Kε ob hS hN t ht Cb hCb Zn i => ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : 1 ≤ N := (le_max_right _ _).trans hN
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hm := mLong_pos' β κ hN2
  have hpair : ∀ z z' : Phase,
      ‖e.dik N t z z'‖ + mLong β κ N * ‖e.Aik N t z z'‖ ≤ |Cb₀| / Cb * e.Bik Cb N t z z' := by
    intro z z'
    obtain ⟨hd, -, -⟩ := H f φ hLS N hN1 Kε hS.kernel t ht z z'
    have hB0 : e.sctx.bPair Cb₀ (cutoffScale β N) N (mLong β κ N) t z z' =
        Cb₀ / Cb * e.Bik Cb N t z z' := e.bPair_rescale hCb.ne' Cb₀ N t z z'
    have hB := PairEnv.Bik_nonneg e hCb.le (N := N) hm.le t z z'
    have h1 : ‖e.dik N t z z'‖ + mLong β κ N * ‖e.Aik N t z z'‖ ≤
        e.sctx.bPair Cb₀ (cutoffScale β N) N (mLong β κ N) t z z' := hd
    rw [hB0] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hB)
    exact div_le_div_of_nonneg_right (le_abs_self _) hCb.le
  have hBi : e.Bi Cb N t Zn i = ∑ k ∈ Finset.univ.erase i, e.Bik Cb N t (Zn i) (Zn k) := rfl
  constructor
  · have hdR : e.dRow N t Zn i = ∑ k ∈ Finset.univ.erase i, e.dik N t (Zn i) (Zn k) := rfl
    rw [hdR, hBi, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have := hpair (Zn i) (Zn k)
    have h0 : 0 ≤ mLong β κ N * ‖e.Aik N t (Zn i) (Zn k)‖ := by positivity
    linarith
  · rw [hBi, Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hm.le).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have := hpair (Zn i) (Zn k)
    have h0 : 0 ≤ ‖e.dik N t (Zn i) (Zn k)‖ := norm_nonneg _
    linarith

/-- A velocity partial derivative is bounded by the full derivative: for `F` differentiable at
`(x, v)`, `|D_v F(x, v) w| ≤ ‖DF(x, v)‖ |w|`. -/
theorem taylor_partial_v_le {F : Phase → Pos} {x v : Pos} (h : DifferentiableAt ℝ F (x, v))
    (w : Pos) : ‖fderiv ℝ (fun u : Pos => F (x, u)) v w‖ ≤ ‖fderiv ℝ F (x, v)‖ * ‖w‖ := by
  have hc := h.hasFDerivAt.comp v (hasFDerivAt_prodMk_right (𝕜 := ℝ) x v)
  rw [show (fun u : Pos => F (x, u)) = F ∘ Prod.mk x from rfl, hc.fderiv]
  refine ((fderiv ℝ F (x, v)).le_opNorm _).trans_eq ?_
  simp [Prod.norm_def]

/-- A position partial derivative is bounded by the full derivative. -/
theorem taylor_partial_x_le {F : Phase → Pos} {x v : Pos} (h : DifferentiableAt ℝ F (x, v))
    (w : Pos) : ‖fderiv ℝ (fun u : Pos => F (u, v)) x w‖ ≤ ‖fderiv ℝ F (x, v)‖ * ‖w‖ := by
  have hc := h.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x v)
  rw [show (fun u : Pos => F (u, v)) = F ∘ fun u => (u, v) from rfl, hc.fderiv]
  refine ((fderiv ℝ F (x, v)).le_opNorm _).trans_eq ?_
  simp [Prod.norm_def]

/-! ### The bound on `e_i` (rev3 L1293-1297) -/

/-- The cut radius `r = L^{-10}` of rev3 L1294. -/
noncomputable def rTaylor (N : ℕ) : ℝ := lScale N ^ (-10 : ℝ)

/-- `N⁻¹ ∑_{k≠i} |(K^r - K^m)(x_i - x_k)|`, the middle kernel of rev3 L1296. -/
noncomputable def PairEnv.midRow (e : PairEnv) (N : ℕ) (Zn : Config N) (i : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase i,
    ‖e.Kcut (rTaylor N) ((Zn i).1 - (Zn k).1) - e.Kmid N ((Zn i).1 - (Zn k).1)‖

/-- "Bernstein beyond `r` and the field comparison" (rev3 L1294-1295). -/
def YFarStatement : Prop :=
  PairFixedTimeShift fun N _ _ _ _ _ CA e t Zn =>
    ∀ i, ‖(N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i,
        (e.Kε ((Zn i).1 - (Zn k).1) - e.Kcut (rTaylor N) ((Zn i).1 - (Zn k).1)) -
        selfField e.ω e.f t (Zn i).1‖ ≤ CA * rTaylor N

/-- rev3 L1294-1295 (B.4.11); proved as `yfar_rows_core` (`TaylorRowsAux.lean`). Proof: fix `i`
and condition on `z_i`; the centred summands `X_k = N⁻¹ ((K_ε - K^r)(x_i - x_k) - mean)`, `k ≠ i`,
are independent, bounded by `b ≲ (N r²)⁻¹` (`|K_ε(y)| ≲ |y|^{-2}`, `K_ε - K^r = 0` for
`|y| ≤ r`) with variance sum `≲ N⁻¹ ∫_{|y| ≥ r} |y|^{-4} ρ_t ≲ (N r)⁻¹` (`ρ_t` bounded,
`yrows_spatial_le`). Signed vector Bernstein (`row_bernstein_signed_vector`, parameter `A + 3`)
and the union over the `N` centres (`6N e^{-(A+3)p} ≤ e^{-Ap}`) give a fluctuation
`≲_A √(p/(N r)) + p/(N r²) ≤ r` (exponents: `a ≤ 53/10 + 10κ`, `N = L^{42}`, `r = L^{-10}`). The mean is `(1 - 1/N)(E^{K_ε} - E^{K^r})(x_i) - E_t(x_i)`:
`|E_t - (1 - 1/N) E^{K_ε}| ≲ N⁻¹ + ε²` (`canonical_decomposition`, field bias) and
`|E^{K^r}(x)| ≤ ‖ρ_t‖_∞ ∫_{|y| ≤ 2r} |K_ε| ≲ r`. -/
theorem yfar_row_bound : YFarStatement := yfar_rows_core

/-- `|R^*_i| ≲_A B_i/m` (rev3 L1295). -/
def RstarRowStatement : Prop :=
  PairFixedTimeShift fun N _ _ Cb _ _ CA e t Zn =>
    ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
      ∀ i, ‖e.Rstar N t Zn ev i‖ ≤ CA * (e.Bi Cb N t Zn i / mLong e.β e.κ N)

/-- `rstar_row_le` (rev3 L1295, from `eq:each` L1105-1110; B.4.11): by `ei_row_bounds`
(`eq:each`, B.4.2), `|R^*_i| ≲_A ∑_{k≠i} J_{ik}(q_i + q_k)`, `q = 1 + B/m`; by `eq:rowsB`
(`rowsB_bound` at parameter `A + 1`, `σ = c` of `largecost_inequalities`), `q_k ≤ 1 + C L^c M_1`
for all `k`, and `J_{ik} ≤ (m/ε) B_{ik}` (`AvgCtx.jPair_le_bPair`); hence
`|R^*_i| ≲_A (m/ε)(1 + C L^c M_1) B_i ≤ (1 + C) B_i/m` since `m² M_1/ε ≤ L^{-c}`
(`largecost_inequalities`) and `M_1 ≥ 1`. -/
theorem rstar_row_le : RstarRowStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨c₁, hc₁, HE⟩ := ei_row_bounds ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨cL, hcL, HL⟩ := largecost_inequalities hD.β_mem hD.κ_mem
  refine ⟨c₁, hc₁, fun Cb hCb σ hσ => ?_⟩
  obtain ⟨CE, HE⟩ := HE Cb hCb σ hσ
  refine ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨CA₁, N₁, HE⟩ := HE (A + 1) (by linarith) C₁ C₂ hC₁
  obtain ⟨c₀, -, HR⟩ := rowsB_bound ω T β c κ W n fin ϕ Cg hLD χ hD.profile Cb hCb C₁ C₂ hC₁
  obtain ⟨Cσ, N₂, HR⟩ := HR cL hcL (A + 1) (by linarith)
  refine ⟨|CA₁| * (2 * (1 + |Cσ|)), max (max N₁ N₂) 1, fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN1, hN2⟩, hN3⟩ := hN
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have hRB := HR f φ hLS N hN2 t ht
  unfold ParamExceptionalAt at hRB
  refine taylor_paramExc_union hD.β_mem hD.κ_mem.1 hN3 ?_ (HE f φ N Kε ob hS hN1 t ht) hRB
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  rintro Z ⟨hO, hZ⟩
  by_cases hrow : ∀ i, e.Bi Cb N t Z i ≤ Cσ * lScale N ^ cL * (mLong β κ N * M1Long β N)
  · left
    refine ⟨hO, fun hEach => hZ fun ev hev i => ?_⟩
    obtain ⟨-, -, hR⟩ := hEach ev hev
    have hm := mLong_pos' β κ hN3
    have hε := cutoffScale_pos' β hN3
    have hL1 : 1 ≤ lScale N := lScale_one_le hN3
    have hL0 : 0 < lScale N := by linarith
    have hLc : 1 ≤ lScale N ^ cL := Real.one_le_rpow hL1 hcL.le
    have hM1 : 1 ≤ M1Long β N := by
      refine Real.one_le_rpow hL1 (le_max_of_le_left ?_)
      have := hD.β_mem.1; unfold aStar yExp; linarith
    obtain ⟨-, -, hmM, -⟩ := HL N hN3
    have hmM' : lScale N ^ cL * (mLong β κ N ^ 2 * M1Long β N / cutoffScale β N) ≤ 1 := by
      have h1 : lScale N ^ cL * lScale N ^ (-cL) = 1 := by
        rw [← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
      calc _ ≤ lScale N ^ cL * lScale N ^ (-cL) :=
            mul_le_mul_of_nonneg_left hmM (by positivity)
        _ = 1 := h1
    have hm2 : mLong β κ N ^ 2 / cutoffScale β N ≤ 1 := by
      have h0 : 0 ≤ mLong β κ N ^ 2 / cutoffScale β N := by positivity
      have : mLong β κ N ^ 2 / cutoffScale β N ≤
          lScale N ^ cL * (mLong β κ N ^ 2 * M1Long β N / cutoffScale β N) := by
        rw [mul_div_assoc', le_div_iff₀ hε, div_mul_cancel₀ _ hε.ne']
        have := mul_le_mul hLc hM1 zero_le_one (by positivity)
        nlinarith [sq_nonneg (mLong β κ N)]
      linarith
    have hB0 : ∀ k, 0 ≤ e.Bi Cb N t Z k := fun k => by
      show 0 ≤ ∑ l ∈ Finset.univ.erase k, e.Bik Cb N t (Z k) (Z l)
      exact Finset.sum_nonneg fun l _ => PairEnv.Bik_nonneg e hCb.le (N := N) hm.le t _ _
    set Q : ℝ := 1 + |Cσ| * lScale N ^ cL * M1Long β N with hQ
    have hq : ∀ k, e.qLab Cb N t Z k ≤ Q := fun k => by
      unfold PairEnv.qLab
      have hk := hrow k
      have : e.Bi Cb N t Z k / mLong β κ N ≤ |Cσ| * lScale N ^ cL * M1Long β N := by
        rw [div_le_iff₀ hm]
        calc e.Bi Cb N t Z k ≤ Cσ * lScale N ^ cL * (mLong β κ N * M1Long β N) := hk
          _ ≤ |Cσ| * lScale N ^ cL * (mLong β κ N * M1Long β N) := by
              gcongr; exact le_abs_self _
          _ = _ := by ring
      linarith
    have hq0 : ∀ k, 0 ≤ e.qLab Cb N t Z k := fun k => by
      unfold PairEnv.qLab
      have := div_nonneg (hB0 k) hm.le
      linarith
    have hS0 : 0 ≤ ∑ k ∈ Finset.univ.erase i,
        e.Jik Cb N t (Z i) (Z k) * (e.qLab Cb N t Z i + e.qLab Cb N t Z k) :=
      Finset.sum_nonneg fun k _ => mul_nonneg
        (AvgCtx.jPair_nonneg _ hCb.le hε.le N hm.le t _ _) (add_nonneg (hq0 i) (hq0 k))
    have hsum : ∑ k ∈ Finset.univ.erase i,
        e.Jik Cb N t (Z i) (Z k) * (e.qLab Cb N t Z i + e.qLab Cb N t Z k) ≤
          mLong β κ N / cutoffScale β N * (2 * Q) * e.Bi Cb N t Z i := by
      have hBi : e.Bi Cb N t Z i = ∑ k ∈ Finset.univ.erase i, e.Bik Cb N t (Z i) (Z k) := rfl
      rw [hBi, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hJ := AvgCtx.jPair_le_bPair e.sctx hCb.le hε N hm t (Z i) (Z k)
        (shiftCtx_relPos_neg_continuous hS.char χ _ t _ _)
      have hJ0 := AvgCtx.jPair_nonneg e.sctx hCb.le hε.le N hm.le t (Z i) (Z k)
      have hqq : e.qLab Cb N t Z i + e.qLab Cb N t Z k ≤ 2 * Q := by
        linarith [hq i, hq k]
      have hQ0 : 0 ≤ 2 * Q := by linarith [hq0 i, hq i]
      calc e.Jik Cb N t (Z i) (Z k) * (e.qLab Cb N t Z i + e.qLab Cb N t Z k)
          ≤ e.Jik Cb N t (Z i) (Z k) * (2 * Q) := mul_le_mul_of_nonneg_left hqq hJ0
        _ ≤ mLong β κ N / cutoffScale β N * e.Bik Cb N t (Z i) (Z k) * (2 * Q) :=
            mul_le_mul_of_nonneg_right hJ hQ0
        _ = _ := by ring
    have hmQ : mLong β κ N / cutoffScale β N * Q ≤ (1 + |Cσ|) / mLong β κ N := by
      rw [le_div_iff₀ hm]
      have key : mLong β κ N / cutoffScale β N * Q * mLong β κ N =
          mLong β κ N ^ 2 / cutoffScale β N +
            |Cσ| * (lScale N ^ cL * (mLong β κ N ^ 2 * M1Long β N / cutoffScale β N)) := by
        rw [hQ]; field_simp
      rw [key]
      have := mul_le_mul_of_nonneg_left hmM' (abs_nonneg Cσ)
      linarith
    have hBi0 := hB0 i
    calc ‖e.Rstar N t Z ev i‖
        ≤ CA₁ * ∑ k ∈ Finset.univ.erase i,
            e.Jik Cb N t (Z i) (Z k) * (e.qLab Cb N t Z i + e.qLab Cb N t Z k) := hR i
      _ ≤ |CA₁| * ∑ k ∈ Finset.univ.erase i,
            e.Jik Cb N t (Z i) (Z k) * (e.qLab Cb N t Z i + e.qLab Cb N t Z k) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hS0
      _ ≤ |CA₁| * (mLong β κ N / cutoffScale β N * (2 * Q) * e.Bi Cb N t Z i) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = |CA₁| * (2 * (mLong β κ N / cutoffScale β N * Q) * e.Bi Cb N t Z i) := by ring
      _ ≤ |CA₁| * (2 * ((1 + |Cσ|) / mLong β κ N) * e.Bi Cb N t Z i) := by
          gcongr
      _ = |CA₁| * (2 * (1 + |Cσ|)) * (e.Bi Cb N t Z i / mLong β κ N) := by ring
  · right
    exact ⟨hO, fun h => hrow h.1⟩

/-- `|e_i| ≲_A r + N⁻¹ ∑_{k≠i} |(K^r - K^m)(x_i - x_k)| + B_i/m` (rev3 L1295-1297). -/
def EiSplitStatement : Prop :=
  PairFixedTimeShift fun N _ _ Cb _ _ CA e t Zn =>
    ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
      ∀ i, ‖ev i‖ ≤
        CA * (rTaylor N + e.midRow N Zn i + e.Bi Cb N t Zn i / mLong e.β e.κ N)

/-- `∑_{k≠i} Y_{ik} = N⁻¹ ∑_{k≠i} (K_ε - K^m)(x_i - x_k) - E_t(x_i)` (`N ≥ 2`). -/
theorem PairEnv.sum_Yik (e : PairEnv) {N : ℕ} (hN : 2 ≤ N) (t : ℝ) (Zn : Config N) (i : Fin N) :
    ∑ k ∈ Finset.univ.erase i, e.Yik N t Zn i k =
      (N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i,
          (e.Kε ((Zn i).1 - (Zn k).1) - e.Kmid N ((Zn i).1 - (Zn k).1)) -
        selfField e.ω e.f t (Zn i).1 := by
  unfold PairEnv.Yik
  have h1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hc : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]; simp
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const, Finset.card_erase_of_mem
    (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, hc, mul_inv_cancel₀ (by linarith : (N : ℝ) - 1 ≠ 0), one_smul]

/-- `ei_split_bound` (rev3 L1293-1297; B.4.11), from `eq:res`: `e_i = ∑_{k≠i} Y_{ik} +
∑_{k≠i} A_{ik} + R^*_i`; the `Y` row splits as the far part (`yfar_row_bound`) plus the middle
part `N⁻¹ ∑ (K^r - K^m)`; `m|∑ A_{ik}| ≲ B_i` (`taylor_dom_rows`); `|R^*_i| ≲_A B_i/m`
(`rstar_row_le`). -/
theorem ei_split_bound : EiSplitStatement := by
  refine taylor_pfts_two (P := fun N _ _ CA e t Zn => ∀ i, ‖(N : ℝ)⁻¹ •
      ∑ k ∈ Finset.univ.erase i,
        (e.Kε ((Zn i).1 - (Zn k).1) - e.Kcut (rTaylor N) ((Zn i).1 - (Zn k).1)) -
        selfField e.ω e.f t (Zn i).1‖ ≤ CA * rTaylor N)
    (Q := fun N _ Cb CA e t Zn => ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
      ∀ i, ‖e.Rstar N t Zn ev i‖ ≤ CA * (e.Bi Cb N t Zn i / mLong e.β e.κ N))
    yfar_row_bound rstar_row_le ?_
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD c₁ c₂ _ _
  obtain ⟨K, hK0, Nd, Hd⟩ := taylor_dom_rows hD
  refine ⟨1, one_pos, fun Cb hCb CA₁ CA₂ => ?_⟩
  refine ⟨|CA₁| + 1 + K / Cb + |CA₂|, max Nd 2, fun f φ N Kε ob hS hN t ht Zn hP hQ ev hev i => ?_⟩
  have hNd : Nd ≤ N := (le_max_left _ _).trans hN
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hm := mLong_pos' β κ hN1
  have hr0 : 0 ≤ rTaylor N := Real.rpow_nonneg (lScale_pos' hN1).le _
  have hmid0 : 0 ≤ e.midRow N Zn i := by
    unfold PairEnv.midRow
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hB0 : 0 ≤ e.Bi Cb N t Zn i := by
    show 0 ≤ ∑ k ∈ Finset.univ.erase i, e.Bik Cb N t (Zn i) (Zn k)
    exact Finset.sum_nonneg fun k _ => PairEnv.Bik_nonneg e hCb.le (N := N) hm.le t _ _
  have hBm0 : 0 ≤ e.Bi Cb N t Zn i / mLong β κ N := div_nonneg hB0 hm.le
  obtain ⟨-, hA⟩ := Hd f φ N Kε ob hS hNd t ht Cb hCb Zn i
  have hA' : ‖∑ k ∈ Finset.univ.erase i, e.Aik N t (Zn i) (Zn k)‖ ≤
      K / Cb * (e.Bi Cb N t Zn i / mLong β κ N) := by
    rw [mul_div_assoc', le_div_iff₀ hm]; linarith
  have hR := hQ ev hev i
  have hF := hP i
  -- the decomposition of `e_i`
  have hsplit : (N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i,
        (e.Kε ((Zn i).1 - (Zn k).1) - e.Kmid N ((Zn i).1 - (Zn k).1)) =
      (N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i,
          (e.Kε ((Zn i).1 - (Zn k).1) - e.Kcut (rTaylor N) ((Zn i).1 - (Zn k).1)) +
        (N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i,
          (e.Kcut (rTaylor N) ((Zn i).1 - (Zn k).1) - e.Kmid N ((Zn i).1 - (Zn k).1)) := by
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    abel
  have hdec : ev i = ((N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i,
          (e.Kε ((Zn i).1 - (Zn k).1) - e.Kcut (rTaylor N) ((Zn i).1 - (Zn k).1)) -
        selfField e.ω e.f t (Zn i).1) +
      (N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i,
          (e.Kcut (rTaylor N) ((Zn i).1 - (Zn k).1) - e.Kmid N ((Zn i).1 - (Zn k).1)) +
      ∑ k ∈ Finset.univ.erase i, e.Aik N t (Zn i) (Zn k) + e.Rstar N t Zn ev i := by
    rw [hev i]
    unfold PairEnv.Cik
    rw [Finset.sum_add_distrib, e.sum_Yik hN2 t Zn i, hsplit]
    abel
  set far : Pos := (N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i,
      (e.Kε ((Zn i).1 - (Zn k).1) - e.Kcut (rTaylor N) ((Zn i).1 - (Zn k).1)) -
      selfField e.ω e.f t (Zn i).1 with hfar
  set mid : Pos := (N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i,
      (e.Kcut (rTaylor N) ((Zn i).1 - (Zn k).1) - e.Kmid N ((Zn i).1 - (Zn k).1)) with hmidv
  have hmidn : ‖mid‖ ≤ e.midRow N Zn i := by
    rw [hmidv, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
    unfold PairEnv.midRow
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  rw [hdec]
  calc ‖far + mid + ∑ k ∈ Finset.univ.erase i, e.Aik N t (Zn i) (Zn k) + e.Rstar N t Zn ev i‖
      ≤ ‖far‖ + ‖mid‖ + ‖∑ k ∈ Finset.univ.erase i, e.Aik N t (Zn i) (Zn k)‖ +
          ‖e.Rstar N t Zn ev i‖ := norm_add₄_le
    _ ≤ CA₁ * rTaylor N + e.midRow N Zn i + K / Cb * (e.Bi Cb N t Zn i / mLong β κ N) +
          CA₂ * (e.Bi Cb N t Zn i / mLong β κ N) := by gcongr
    _ ≤ (|CA₁| + 1 + K / Cb + |CA₂|) *
          (rTaylor N + e.midRow N Zn i + e.Bi Cb N t Zn i / mLong β κ N) := by
        have h1 : CA₁ * rTaylor N ≤ |CA₁| * rTaylor N :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hr0
        have h2 : CA₂ * (e.Bi Cb N t Zn i / mLong β κ N) ≤
            |CA₂| * (e.Bi Cb N t Zn i / mLong β κ N) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hBm0
        have hKC : 0 ≤ K / Cb := div_nonneg hK0 hCb.le
        have ha1 := abs_nonneg CA₁
        have ha2 := abs_nonneg CA₂
        nlinarith [mul_nonneg ha1 hmid0, mul_nonneg ha1 hBm0, mul_nonneg hKC hr0,
          mul_nonneg hKC hmid0, mul_nonneg ha2 hr0, mul_nonneg ha2 hmid0, hr0, hBm0]

/-! ### The majorant after multiplication by `B_i` (rev3 L1297-1305) -/

/-- Sum of two `≪ p` bounds: `a ≤ C_1 L^{-c_1} p`, `b ≤ C_2 L^{-c_2} p` give
`a + b ≤ (|C_1| + |C_2|) L^{-min(c_1, c_2)} p`. -/
theorem taylor_add_small {L p a b CA₁ CA₂ c₁ c₂ : ℝ} (hL : 1 ≤ L) (hp : 0 ≤ p)
    (ha : a ≤ CA₁ * L ^ (-c₁) * p) (hb : b ≤ CA₂ * L ^ (-c₂) * p) :
    a + b ≤ (|CA₁| + |CA₂|) * L ^ (-min c₁ c₂) * p := by
  have hL0 : 0 < L := by linarith
  have h1 : L ^ (-c₁) ≤ L ^ (-min c₁ c₂) :=
    Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_left _ _))
  have h2 : L ^ (-c₂) ≤ L ^ (-min c₁ c₂) :=
    Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg (min_le_right _ _))
  have hl1 : 0 ≤ L ^ (-c₁) := Real.rpow_nonneg hL0.le _
  have hl2 : 0 ≤ L ^ (-c₂) := Real.rpow_nonneg hL0.le _
  have ha' : CA₁ * L ^ (-c₁) * p ≤ |CA₁| * L ^ (-min c₁ c₂) * p :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) h1 hl1 (abs_nonneg _)) hp
  have hb' : CA₂ * L ^ (-c₂) * p ≤ |CA₂| * L ^ (-min c₁ c₂) * p :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _) h2 hl2 (abs_nonneg _)) hp
  linarith

/-- `r ∑_i B_i ≪ p` (rev3 L1298-1299). -/
def BiSumFarStatement : Prop :=
  PairFixedTimeShift fun N _ c₁ Cb _ _ CA e t Zn =>
    rTaylor N * ∑ i, e.Bi Cb N t Zn i ≤ CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- `∑_i B_i²/m ≪ p` (rev3 L1298-1302). -/
def BiSqDivStatement : Prop :=
  PairFixedTimeShift fun N _ c₁ Cb _ _ CA e t Zn =>
    ∑ i, e.Bi Cb N t Zn i ^ 2 / mLong e.β e.κ N ≤ CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- `B_{ik} ≤ 3 B^{enl}_{ik}` (the support `|R| ≤ 4m` is inside `|R| ≤ 8m`;
`ite_rpow_integral_le_enl` with the same path, `(4/3)² ≤ 3`). -/
theorem taylor_bPair_le_enl (c : AvgCtx) {Cb ε : ℝ} (hCb : 0 ≤ Cb) (hε : 0 < ε) (N : ℕ) {m : ℝ}
    (hm : 0 < m) (hεm : ε ≤ 16 * m) (t : ℝ) (z y : Phase)
    (h1 : Continuous fun s : ℝ => c.relPos t (-s) z y) :
    c.bPair Cb ε N m t z y ≤ 3 * c.bPairEnl Cb ε N m t z y := by
  have hB := ite_rpow_integral_le_enl h1 h1 hε hm.le hεm (by norm_num : (0 : ℝ) ≤ 2)
    (fun s _ => by rw [sub_self, norm_zero]; positivity)
  have hB0 : 0 ≤ ∫ s in (0 : ℝ)..m,
      (if ‖c.relPos t (-s) z y‖ ≤ 8 * m then (ε + ‖c.relPos t (-s) z y‖) ^ (-(2 : ℝ))
        else 0) :=
    intervalIntegral.integral_nonneg hm.le fun s _ => ite_rpow_nonneg hε.le _ (norm_nonneg _)
  unfold AvgCtx.bPair AvgCtx.bPairEnl
  have h3 := mul_le_mul_of_nonneg_left (hB.trans (mul_le_mul_of_nonneg_right
    four_thirds_rpow_two hB0)) (by positivity : (0 : ℝ) ≤ Cb / N)
  linarith

/-- `m M_1² ≤ L^{-4}` (`e ≥ max(21 - 3a_*/2, (21 + 3y)/2)`, `y ≤ 2.52`). -/
theorem taylor_m_M1sq_le {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ)
    {N : ℕ} (hN : 1 ≤ N) : mLong β κ N * M1Long β N ^ 2 ≤ lScale N ^ (-4 : ℝ) := by
  have hL0 : 0 < lScale N := lScale_pos' hN
  have hL1 := lScale_one_le hN
  have e1 : M1Long β N ^ 2 = lScale N ^ (2 * max (aStar β) (2 * yExp β)) := by
    unfold M1Long
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    ring_nf
  rw [e1]
  unfold mLong
  rw [← Real.rpow_add hL0]
  apply Real.rpow_le_rpow_of_exponent_le hL1
  have hm1 := le_max_left (21 - 3 * aStar β / 2) ((21 + 3 * yExp β) / 2)
  have hm2 := le_max_right (21 - 3 * aStar β / 2) ((21 + 3 * yExp β) / 2)
  have hy : yExp β ≤ 2.52 := by unfold yExp; linarith [hβ.2]
  have ha : aStar β ≤ 4.75 := by unfold aStar; linarith
  unfold eExp eZero
  rcases le_total (aStar β) (2 * yExp β) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- `∑_i B_i² ≤ C L^{1/4} (m + p (m M_1)²)` on the shell (the sharp form of `eq:quadrows`, used
for `bi_sq_div_small` and `bi_sum_far_small`). -/
def BiSqCoreStatement : Prop :=
  PairFixedTimeShift fun N _ _ Cb _ _ CA e t Zn =>
    ∑ i, e.Bi Cb N t Zn i ^ 2 ≤ CA * (lScale N ^ (1 / 16 : ℝ)) ^ 4 *
      (mLong e.β e.κ N + pLong e.β e.κ N * (mLong e.β e.κ N * M1Long e.β N) ^ 2)

/-- `bi_sq_core` (rev3 L1298-1302; B.4.11). Proof (the proof of `quadrows_bound` with the level
`u = q⁴ (m + p (m M_1)²)`, `q = L^{1/16}`): `qr_sq_rows_event` for the enlarged kernel `B^{enl}`
(which dominates `B`, `taylor_bPair_le_enl`), with `N³ ‖B^{enl}‖²_{row,1} ≼ N m⁴` and
`N² ‖B^{enl}‖²_{row,2} ≼ m` (`eq:bj`: `bjEnl_row_one`, `bjEnl_row_two_B`), so that the
expectation is `≼ m (N m³ + 1) ≪ u` (`N m³ ≤ 1`, `largecost_inequalities`); row sums
`≤ R ≼ m M_1` on `eq:rowsB` (`rowsBEnl_core` at parameter `A + 2`) with
`18 ⌈(A + 2) p⌉ R² ≼ p (m M_1)² ≪ u`. Rev3: "the expectation of the majorant is `≼ N m³ + 1`"
and "the incident bound is `≼ m M_1(1 + M_1)`". -/
theorem bi_sq_core : BiSqCoreStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨cL, hcL, HL⟩ := largecost_inequalities hD.β_mem hD.κ_mem
  set c₀ : ℝ := 1 / 16 with hc₀
  have hc₀0 : 0 < c₀ := by rw [hc₀]; norm_num
  refine ⟨1, one_pos, fun Cb hCb σ hσ => ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩⟩
  obtain ⟨K1, N1, h1⟩ := bjEnl_row_one ω T β c κ W n fin ϕ Cg hLD χ hD.profile Cb hCb c₀ hc₀0
  obtain ⟨K3, N3, h3⟩ := bjEnl_row_two_B ω T β c κ W n fin ϕ Cg hLD χ hD.profile Cb hCb c₀ hc₀0
  obtain ⟨Kr, Nr, hr⟩ := rowsBEnl_core ω T β c κ W n fin ϕ Cg hLD χ hD.profile Cb hCb C₁ C₂ hC₁
    c₀ hc₀0 (A + 2) (by linarith)
  set k1 := max K1 0 with hk1
  set k3 := max K3 0 with hk3
  set kr := max Kr 0 with hkr
  have hk10 : 0 ≤ k1 := le_max_right _ _
  have hk30 : 0 ≤ k3 := le_max_right _ _
  have hkr0 : 0 ≤ kr := le_max_right _ _
  set Kbig : ℝ := 4 * Real.exp 1 * (k1 ^ 2 + k3) + 18 * (A + 3) * kr ^ 2 + 2 with hKbig
  obtain ⟨Nq, hNq⟩ := eventually_le_lScale_rpow Kbig hc₀0
  refine ⟨18, max (max (max N1 N3) (max Nr Nq)) 2, fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN1, hN3⟩, ⟨hNr, hNq'⟩⟩, hN2⟩ := hN
  have hN1' : 1 ≤ N := by omega
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have := qr_referenceDensity_isProbability hLD hLS hN2 ht
  have hb1 := h1 f φ hLS N hN1 t ht
  have hb3 := h3 f φ hLS N hN3 t ht
  have hrN := hr f φ hLS N hNr t ht
  have hKq := hNq N hNq'
  obtain ⟨-, -, -, -, -, -, -, hNm3, -, -⟩ := HL N hN1'
  have hφc := qr_phi_continuous hD.ω_mem hLS
  set cx := shiftCtx ω χ (referenceDensity ϕ Cg W fin φ N) f φ with hcx
  set μ := vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t with hμ
  set ε := cutoffScale β N with hεd
  set m := mLong β κ N with hmd
  set p := pLong β κ N with hpd
  set M₁ := M1Long β N with hM₁d
  set L := lScale N with hLd
  set q := L ^ c₀ with hq
  have hL1 : 1 ≤ L := lScale_one_le hN1'
  have hL0 : 0 < L := by linarith
  have hq1 : 1 ≤ q := Real.one_le_rpow hL1 hc₀0.le
  have hq0 : 0 < q := by linarith
  have hε : 0 < ε := cutoffScale_pos' β hN1'
  have hm : 0 < m := mLong_pos' β κ hN1'
  have hM₁ : 0 < M₁ := Real.rpow_pos_of_pos hL0 _
  have ha1 : 1 ≤ aExp β κ := by
    have := (aZero_bounds hD.β_mem).1; unfold aExp; linarith [hD.κ_mem.1]
  have hp1 : 1 ≤ p := Real.one_le_rpow hL1 (by linarith)
  have hp0 : 0 < p := by linarith
  have hNm3' : (N : ℝ) * m ^ 3 ≤ 1 :=
    hNm3.trans (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith))
  have hq34 : q ^ 3 ≤ q ^ 4 := pow_le_pow_right₀ hq1 (by norm_num)
  have hq24 : q ^ 2 ≤ q ^ 4 := pow_le_pow_right₀ hq1 (by norm_num)
  -- the kernels
  set LB : Phase → Phase → ℝ := fun z z' => cx.bPairEnl Cb ε N m t z z' with hLB
  set Lb : Phase → Phase → ℝ := fun z z' =>
    cx.bPairEnl Cb ε N m t z z' + cx.jPairEnl Cb ε N m t z z' with hLb
  obtain ⟨hmB, -⟩ := cx.qrMeasurable_enl_pair hφc t hm.le Cb ε N
  have hLB0 : ∀ z z', 0 ≤ LB z z' := fun z z' => cx.qrBPairEnl_nonneg hCb.le hε.le N hm.le t z z'
  have hLBs : ∀ z z', LB z z' = LB z' z := fun z z' => cx.bPairEnl_comm Cb ε N m t z z'
  have hLBb : ∀ z z', LB z z' ≤ Lb z z' := fun z z' =>
    le_add_of_nonneg_right (cx.qrJPairEnl_nonneg hCb.le hε.le N hm.le t z z')
  -- expectations
  have hX1 : (N : ℝ≥0∞) * rowNormOne μ Lb ≤ ENNReal.ofReal (k1 * q * m ^ 2) :=
    hb1.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
  have hX1B : (N : ℝ≥0∞) * rowNormOne μ LB ≤ ENNReal.ofReal (k1 * q * m ^ 2) := by
    refine le_trans ?_ hX1
    gcongr
    exact qr_rowNormOne_mono μ hLB0 hLBb
  have hX3 : (N : ℝ≥0∞) ^ 2 * rowNorm μ LB ^ 2 ≤ ENNReal.ofReal (k3 * q * m) :=
    hb3.trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
  set E : ℝ := (N : ℝ) * (k1 * q * m ^ 2) ^ 2 + k3 * q * m with hE
  have hE3 : (N : ℝ≥0∞) ^ 3 * rowNormOne μ LB ^ 2 ≤ ENNReal.ofReal E :=
    (qr_cube_le hX1B (by positivity)).trans (ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ k3 * q * m := by positivity
      linarith))
  have hE2 : (N : ℝ≥0∞) ^ 2 * rowNorm μ LB ^ 2 ≤ ENNReal.ofReal E :=
    hX3.trans (ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ (N : ℝ) * (k1 * q * m ^ 2) ^ 2 := by positivity
      linarith))
  -- the level `u` and the ratio condition
  set u : ℝ := q ^ 4 * (m + p * (m * M₁) ^ 2) with hu
  have hu0 : 0 < u := by positivity
  have hu' : u = q ^ 4 * m + q ^ 4 * (p * (m * M₁) ^ 2) := by rw [hu]; ring
  have hpm : 0 ≤ q ^ 4 * (p * (m * M₁) ^ 2) := by positivity
  have hqm : 0 ≤ q ^ 4 * m := by positivity
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hA3' : 0 ≤ A + 3 := by linarith
  have hKa : 0 ≤ 4 * Real.exp 1 * k1 ^ 2 := by positivity
  have hKb : 0 ≤ 4 * Real.exp 1 * k3 := by positivity
  have hKc : 0 ≤ 18 * (A + 3) * kr ^ 2 := by positivity
  have hKe : Kbig = 4 * Real.exp 1 * k1 ^ 2 + 4 * Real.exp 1 * k3 + 18 * (A + 3) * kr ^ 2 + 2 := by
    rw [hKbig]; ring
  have hK1q : 4 * Real.exp 1 * k1 ^ 2 ≤ q := le_trans (by rw [hKe]; linarith) hKq
  have hK3q : 4 * Real.exp 1 * k3 ≤ q := le_trans (by rw [hKe]; linarith) hKq
  have hKrq : 18 * (A + 3) * kr ^ 2 ≤ q := le_trans (by rw [hKe]; linarith) hKq
  have hrat : 2 * E ≤ Real.exp (-1) * u := by
    have ta : 2 * Real.exp 1 * ((N : ℝ) * (k1 * q * m ^ 2) ^ 2) ≤ q ^ 4 * m / 2 := by
      calc 2 * Real.exp 1 * ((N : ℝ) * (k1 * q * m ^ 2) ^ 2)
          = (4 * Real.exp 1 * k1 ^ 2) * q ^ 2 * ((N : ℝ) * m ^ 3) * m / 2 := by ring
        _ ≤ q * q ^ 2 * 1 * m / 2 := by gcongr
        _ = q ^ 3 * m / 2 := by ring
        _ ≤ q ^ 4 * m / 2 := by gcongr
    have tb : 2 * Real.exp 1 * (k3 * q * m) ≤ q ^ 4 * m / 2 := by
      calc 2 * Real.exp 1 * (k3 * q * m) = (4 * Real.exp 1 * k3) * q * m / 2 := by ring
        _ ≤ q * q * m / 2 := by gcongr
        _ = q ^ 2 * m / 2 := by ring
        _ ≤ q ^ 4 * m / 2 := by gcongr
    have h2 : 2 * Real.exp 1 * E ≤ u := by
      have : 2 * Real.exp 1 * E = 2 * Real.exp 1 * ((N : ℝ) * (k1 * q * m ^ 2) ^ 2) +
          2 * Real.exp 1 * (k3 * q * m) := by rw [hE]; ring
      rw [this, hu']
      linarith
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ he1]
    calc 2 * E * Real.exp 1 = 2 * Real.exp 1 * E := by ring
      _ ≤ u := h2
  -- the parameters of Lemma 10
  set nn : ℕ := ⌈(A + 2) * p⌉₊ with hnn
  have hn_ge : (A + 2) * p ≤ nn := Nat.le_ceil _
  have hn_le : (nn : ℝ) ≤ (A + 3) * p := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (A + 2) * p by positivity)
    linarith
  have hn1 : 1 ≤ nn := by
    have hAp := mul_nonneg (show (0 : ℝ) ≤ A by linarith) hp0.le
    have : (1 : ℝ) ≤ nn := by linarith
    exact_mod_cast this
  set R : ℝ := kr * q * (m * M₁) with hR
  have hR0 : 0 ≤ R := by positivity
  have hRb : 18 * (nn : ℝ) * R ^ 2 ≤ u := by
    calc 18 * (nn : ℝ) * R ^ 2 ≤ 18 * ((A + 3) * p) * R ^ 2 := by gcongr
      _ = (18 * (A + 3) * kr ^ 2) * q ^ 2 * (p * (m * M₁) ^ 2) := by rw [hR]; ring
      _ ≤ q * q ^ 2 * (p * (m * M₁) ^ 2) := by gcongr
      _ = q ^ 3 * (p * (m * M₁) ^ 2) := by ring
      _ ≤ q ^ 4 * (p * (m * M₁) ^ 2) := by gcongr
      _ ≤ u := by rw [hu']; linarith
  have Ev := qr_sq_rows_event μ LB hmB hLB0 hLBs nn hn1 u hu0 E hE3 hE2 hrat R hR0 hRb
  have hnexp : ENNReal.ofReal (Real.exp (-(nn : ℝ))) ≤
      ENNReal.ofReal (Real.exp (-((A + 2) * p))) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  unfold ParamExceptionalAt at hrN
  unfold ParamExcLong
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add hrN Ev).trans ?_))
  · rintro Z ⟨hocc, hnot⟩
    set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
    by_cases hrows : ∀ i, cx.bRowEnl Cb ε m t Z i ≤ Kr * L ^ c₀ * (m * M₁)
    · right
      have hRZ : ∀ a, ∑ b ∈ Finset.univ.erase a, LB (Z a) (Z b) ≤ R := fun a =>
        (hrows a).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hq0.le) (by positivity))
      refine ⟨hRZ, ?_⟩
      by_contra hsm
      push Not at hsm
      apply hnot
      have hεm : ε ≤ 16 * m := by
        have := cutoffScale_le_mLong hD.β_mem hD.κ_mem hN1'; linarith
      have hrow : ∀ i, e.Bi Cb N t Z i ≤ 3 * ∑ k ∈ Finset.univ.erase i, LB (Z i) (Z k) := by
        intro i
        show ∑ k ∈ Finset.univ.erase i, e.Bik Cb N t (Z i) (Z k) ≤ _
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => taylor_bPair_le_enl e.sctx hCb.le hε N hm hεm t _ _
          (shiftCtx_relPos_neg_continuous hS.char χ _ t _ _)
      have hB0 : ∀ i, 0 ≤ e.Bi Cb N t Z i := fun i => by
        show 0 ≤ ∑ k ∈ Finset.univ.erase i, e.Bik Cb N t (Z i) (Z k)
        exact Finset.sum_nonneg fun k _ => PairEnv.Bik_nonneg e hCb.le (N := N) hm.le t _ _
      have hsq : ∑ i, e.Bi Cb N t Z i ^ 2 ≤
          9 * ∑ i, (∑ k ∈ Finset.univ.erase i, LB (Z i) (Z k)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        calc e.Bi Cb N t Z i ^ 2 ≤ (3 * ∑ k ∈ Finset.univ.erase i, LB (Z i) (Z k)) ^ 2 :=
              pow_le_pow_left₀ (hB0 i) (hrow i) 2
          _ = 9 * (∑ k ∈ Finset.univ.erase i, LB (Z i) (Z k)) ^ 2 := by ring
      show ∑ i, e.Bi Cb N t Z i ^ 2 ≤ 18 * q ^ 4 * (m + p * (m * M₁) ^ 2)
      calc ∑ i, e.Bi Cb N t Z i ^ 2 ≤ 9 * (2 * u) := by linarith
        _ = 18 * q ^ 4 * (m + p * (m * M₁) ^ 2) := by rw [hu]; ring
    · left
      exact ⟨hocc, hrows⟩
  · have h5 := qr_five_exp_le (A := A) hp1
    calc ENNReal.ofReal (Real.exp (-((A + 2) * p))) +
          2 * ENNReal.ofReal (Real.exp (-(nn : ℝ)))
        ≤ ENNReal.ofReal (Real.exp (-((A + 2) * p))) +
          2 * ENNReal.ofReal (Real.exp (-((A + 2) * p))) := by gcongr
      _ = ENNReal.ofReal (3 * Real.exp (-((A + 2) * p))) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
      _ ≤ ENNReal.ofReal (Real.exp (-(A * p))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := Real.exp_pos (-((A + 2) * p))
          linarith

/-- Arithmetic for `bi_sq_div_small`: `S ≤ K L^{1/4} (m + p (m M_1)²)`, `m M_1² ≤ L^{-4}` and
`L ≤ p` give `S/m ≤ 2|K| L^{-1/4} p`. -/
theorem taylor_sqdiv_arith {L p m M₁ S K : ℝ} (hL : 1 ≤ L) (hLp : L ≤ p) (hm : 0 < m)
    (hmM : m * M₁ ^ 2 ≤ L ^ (-4 : ℝ))
    (hS : S ≤ K * (L ^ (1 / 16 : ℝ)) ^ 4 * (m + p * (m * M₁) ^ 2)) :
    S / m ≤ 2 * |K| * L ^ (-(1 / 4) : ℝ) * p := by
  have hL0 : 0 < L := by linarith
  have hp0 : 0 < p := by linarith
  have hq4 : (L ^ (1 / 16 : ℝ)) ^ 4 = L ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hX0 : 0 ≤ m + p * (m * M₁) ^ 2 := by positivity
  have h1 : S ≤ |K| * L ^ (1 / 4 : ℝ) * (m + p * (m * M₁) ^ 2) := by
    refine hS.trans ?_
    rw [hq4]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K)
      (Real.rpow_nonneg hL0.le _)) hX0
  have a1 : L ^ (1 / 4 : ℝ) ≤ L ^ (-(1 / 4) : ℝ) * p := by
    have e1 : L ^ (1 / 4 : ℝ) = L ^ (-(1 / 4) : ℝ) * L ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hL0]; norm_num
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hL0.le _)
    calc L ^ (1 / 2 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ = L := Real.rpow_one L
      _ ≤ p := hLp
  have a2 : L ^ (1 / 4 : ℝ) * (p * (m * M₁ ^ 2)) ≤ L ^ (-(1 / 4) : ℝ) * p := by
    calc L ^ (1 / 4 : ℝ) * (p * (m * M₁ ^ 2)) ≤ L ^ (1 / 4 : ℝ) * (p * L ^ (-4 : ℝ)) := by
          gcongr
      _ = L ^ ((1 / 4 : ℝ) + (-4 : ℝ)) * p := by rw [Real.rpow_add hL0]; ring
      _ ≤ L ^ (-(1 / 4) : ℝ) * p :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) hp0.le
  rw [div_le_iff₀ hm]
  calc S ≤ |K| * L ^ (1 / 4 : ℝ) * (m + p * (m * M₁) ^ 2) := h1
    _ = |K| * m * (L ^ (1 / 4 : ℝ) + L ^ (1 / 4 : ℝ) * (p * (m * M₁ ^ 2))) := by ring
    _ ≤ |K| * m * (L ^ (-(1 / 4) : ℝ) * p + L ^ (-(1 / 4) : ℝ) * p) :=
        mul_le_mul_of_nonneg_left (add_le_add a1 a2) (by positivity)
    _ = 2 * |K| * L ^ (-(1 / 4) : ℝ) * p * m := by ring

/-- `bi_sq_div_small` (rev3 L1298-1302; B.4.11): from `bi_sq_core`, `m M_1² ≤ L^{-4}`
(`taylor_m_M1sq_le`) and `p ≥ L`: `∑_i B_i²/m ≲ L^{1/4} (1 + p m M_1²) ≲ L^{-1/4} p`. -/
theorem bi_sq_div_small : BiSqDivStatement := by
  refine taylor_pfts_one
    (P := fun N _ Cb CA (e : PairEnv) t Zn => ∑ i, e.Bi Cb N t Zn i ^ 2 ≤
      CA * (lScale N ^ (1 / 16 : ℝ)) ^ 4 *
        (mLong e.β e.κ N + pLong e.β e.κ N * (mLong e.β e.κ N * M1Long e.β N) ^ 2))
    (R := fun N c₁ Cb CA (e : PairEnv) t Zn =>
      ∑ i, e.Bi Cb N t Zn i ^ 2 / mLong e.β e.κ N ≤ CA * lScale N ^ (-c₁) * pLong e.β e.κ N)
    bi_sq_core ?_
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD c₁ _
  refine ⟨1 / 4, by norm_num, fun Cb _ CA₁ => ⟨2 * |CA₁|, 1, fun f φ N Kε ob _ hN t _ Z hP => ?_⟩⟩
  have hL1 : 1 ≤ lScale N := lScale_one_le hN
  have ha1 : 1 ≤ aExp β κ := by
    have := (aZero_bounds hD.β_mem).1; unfold aExp; linarith [hD.κ_mem.1]
  have hLp : lScale N ≤ pLong β κ N := by
    calc lScale N = lScale N ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ pLong β κ N := Real.rpow_le_rpow_of_exponent_le hL1 ha1
  rw [← Finset.sum_div]
  exact taylor_sqdiv_arith hL1 hLp (mLong_pos' β κ hN)
    (taylor_m_M1sq_le hD.β_mem hD.κ_mem.1 hN) hP

/-- The exponent inequalities for `bi_sum_far_small` and `bi_mid_small`: `2a + e ≥ 22.75`,
`a + 2e ≥ 23 + 2 max(a_*, 2y)` and `e ≥ 4 + 2 max(a_*, 2y)` (`e ≥ e_0 ≥ 21 - 3a_*/2`,
`e_0 ≥ (21 + 3y)/2`, `a ≥ a_*`, `0 ≤ y ≤ 2.52`). -/
theorem taylor_far_exps {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 ≤ κ) :
    91 / 4 ≤ 2 * aExp β κ + eExp β κ ∧
      23 + 2 * max (aStar β) (2 * yExp β) ≤ aExp β κ + 2 * eExp β κ ∧
      4 + 2 * max (aStar β) (2 * yExp β) ≤ eExp β κ := by
  have hy0 : 0 ≤ yExp β := by unfold yExp; linarith [hβ.1]
  have hy : yExp β ≤ 2.52 := by unfold yExp; linarith [hβ.2]
  have has : aStar β = (42 + 4 * yExp β) / 11 := rfl
  have ha0 := le_max_left (aStar β) ((29 * yExp β - 21) / 10)
  have he1 := le_max_left (21 - 3 * aStar β / 2) ((21 + 3 * yExp β) / 2)
  have he2 := le_max_right (21 - 3 * aStar β / 2) ((21 + 3 * yExp β) / 2)
  unfold aExp eExp aZero eZero
  refine ⟨by linarith, ?_⟩
  rcases le_total (aStar β) (2 * yExp β) with h | h
  · rw [max_eq_right h]; constructor <;> linarith
  · rw [max_eq_left h]; constructor <;> linarith

/-- Arithmetic for `bi_sum_far_small`: with `N = L^{42}`, `r = L^{-10}`, `m = L^{-e}`, `p = L^a`,
`M_1 = L^M`, `S² ≤ N Q` (Cauchy-Schwarz) and `Q ≤ K L^{1/4} (m + p (m M_1)²)`:
`r S ≤ (2|K| + 1) L^{-1/8} p`. -/
theorem taylor_far_arith {L Nr S Q K a e M : ℝ} (hL : 1 ≤ L) (hN : Nr = L ^ (42 : ℝ))
    (hSQ : S ^ 2 ≤ Nr * Q)
    (hQ : Q ≤ K * (L ^ (1 / 16 : ℝ)) ^ 4 *
      (L ^ (-e) + L ^ a * (L ^ (-e) * L ^ M) ^ 2))
    (E1 : 91 / 4 ≤ 2 * a + e) (E2 : 23 + 2 * M ≤ a + 2 * e) :
    L ^ (-10 : ℝ) * S ≤ (2 * |K| + 1) * L ^ (-(1 / 8) : ℝ) * L ^ a := by
  have hL0 : 0 < L := by linarith
  have hq4 : (L ^ (1 / 16 : ℝ)) ^ 4 = L ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hNr0 : 0 ≤ Nr := by rw [hN]; exact Real.rpow_nonneg hL0.le _
  set T := L ^ (-10 : ℝ) with hT
  have hT0 : 0 ≤ T := Real.rpow_nonneg hL0.le _
  have hX0 : 0 ≤ L ^ (-e) + L ^ a * (L ^ (-e) * L ^ M) ^ 2 := by positivity
  have hQ' : Q ≤ |K| * L ^ (1 / 4 : ℝ) * (L ^ (-e) + L ^ a * (L ^ (-e) * L ^ M) ^ 2) := by
    refine hQ.trans ?_
    rw [hq4]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K)
      (Real.rpow_nonneg hL0.le _)) hX0
  have step1 : (T * S) ^ 2 ≤
      T * T * (Nr * (|K| * L ^ (1 / 4 : ℝ) * (L ^ (-e) + L ^ a * (L ^ (-e) * L ^ M) ^ 2))) := by
    rw [show (T * S) ^ 2 = T * T * S ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (hSQ.trans (mul_le_mul_of_nonneg_left hQ' hNr0))
      (mul_nonneg hT0 hT0)
  have eq1 : T * T * (Nr * (|K| * L ^ (1 / 4 : ℝ) * (L ^ (-e) + L ^ a * (L ^ (-e) * L ^ M) ^ 2)))
      = |K| * (L ^ (-10 : ℝ) * L ^ (-10 : ℝ) * L ^ (42 : ℝ) * L ^ (1 / 4 : ℝ) * L ^ (-e) +
        L ^ (-10 : ℝ) * L ^ (-10 : ℝ) * L ^ (42 : ℝ) * L ^ (1 / 4 : ℝ) * L ^ a * L ^ (-e) *
          L ^ (-e) * L ^ M * L ^ M) := by
    rw [hT, hN]; ring
  have hR : L ^ (-(1 / 8) : ℝ) * L ^ (-(1 / 8) : ℝ) * L ^ a * L ^ a =
      L ^ ((-(1 / 8) : ℝ) + (-(1 / 8)) + a + a) := by
    simp only [Real.rpow_add hL0]
  have b1 : L ^ (-10 : ℝ) * L ^ (-10 : ℝ) * L ^ (42 : ℝ) * L ^ (1 / 4 : ℝ) * L ^ (-e) ≤
      L ^ (-(1 / 8) : ℝ) * L ^ (-(1 / 8) : ℝ) * L ^ a * L ^ a := by
    rw [hR, show L ^ (-10 : ℝ) * L ^ (-10 : ℝ) * L ^ (42 : ℝ) * L ^ (1 / 4 : ℝ) * L ^ (-e) =
      L ^ ((-10 : ℝ) + (-10) + 42 + 1 / 4 + (-e)) by simp only [Real.rpow_add hL0]]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have b2 : L ^ (-10 : ℝ) * L ^ (-10 : ℝ) * L ^ (42 : ℝ) * L ^ (1 / 4 : ℝ) * L ^ a * L ^ (-e) *
          L ^ (-e) * L ^ M * L ^ M ≤
      L ^ (-(1 / 8) : ℝ) * L ^ (-(1 / 8) : ℝ) * L ^ a * L ^ a := by
    rw [hR, show L ^ (-10 : ℝ) * L ^ (-10 : ℝ) * L ^ (42 : ℝ) * L ^ (1 / 4 : ℝ) * L ^ a *
        L ^ (-e) * L ^ (-e) * L ^ M * L ^ M =
      L ^ ((-10 : ℝ) + (-10) + 42 + 1 / 4 + a + (-e) + (-e) + M + M) by
        simp only [Real.rpow_add hL0]]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hK : 2 * |K| ≤ (2 * |K| + 1) ^ 2 := by nlinarith [abs_nonneg K]
  have hP0 : 0 ≤ L ^ (-(1 / 8) : ℝ) * L ^ (-(1 / 8) : ℝ) * L ^ a * L ^ a := by positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  calc (T * S) ^ 2 ≤ _ := step1
    _ = _ := eq1
    _ ≤ |K| * (L ^ (-(1 / 8) : ℝ) * L ^ (-(1 / 8) : ℝ) * L ^ a * L ^ a +
          L ^ (-(1 / 8) : ℝ) * L ^ (-(1 / 8) : ℝ) * L ^ a * L ^ a) :=
        mul_le_mul_of_nonneg_left (add_le_add b1 b2) (abs_nonneg K)
    _ = 2 * |K| * (L ^ (-(1 / 8) : ℝ) * L ^ (-(1 / 8) : ℝ) * L ^ a * L ^ a) := by ring
    _ ≤ (2 * |K| + 1) ^ 2 * (L ^ (-(1 / 8) : ℝ) * L ^ (-(1 / 8) : ℝ) * L ^ a * L ^ a) :=
        mul_le_mul_of_nonneg_right hK hP0
    _ = ((2 * |K| + 1) * L ^ (-(1 / 8) : ℝ) * L ^ a) ^ 2 := by ring

/-- `bi_sum_far_small` (rev3 L1298-1299; B.4.11): `r ∑_i B_i ≤ r √N (∑_i B_i²)^{1/2}`
(Cauchy-Schwarz) and `bi_sq_core`: `r² N L^{1/4} (m + p (m M_1)²) ≤ 2 L^{-1/4} p²`, i.e.
`2a + e ≥ 22.75` and `a + 2e ≥ 23 + 2 max(a_*, 2y)` (`taylor_far_exps`). Differs from the paper,
which applies Lemma `disjoint` to `∑_{(i,k)} r B_{ik}` directly. -/
theorem bi_sum_far_small : BiSumFarStatement := by
  refine taylor_pfts_one
    (P := fun N _ Cb CA (e : PairEnv) t Zn => ∑ i, e.Bi Cb N t Zn i ^ 2 ≤
      CA * (lScale N ^ (1 / 16 : ℝ)) ^ 4 *
        (mLong e.β e.κ N + pLong e.β e.κ N * (mLong e.β e.κ N * M1Long e.β N) ^ 2))
    (R := fun N c₁ Cb CA (e : PairEnv) t Zn =>
      rTaylor N * ∑ i, e.Bi Cb N t Zn i ≤ CA * lScale N ^ (-c₁) * pLong e.β e.κ N)
    bi_sq_core ?_
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD c₁ _
  refine ⟨1 / 8, by norm_num, fun Cb _ CA₁ =>
    ⟨2 * |CA₁| + 1, 1, fun f φ N Kε ob _ hN t _ Z hP => ?_⟩⟩
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hL1 : 1 ≤ lScale N := lScale_one_le hN
  have hNL : (N : ℝ) = lScale N ^ (42 : ℝ) := by
    unfold lScale
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hCS : (∑ i, e.Bi Cb N t Z i) ^ 2 ≤ (N : ℝ) * ∑ i, e.Bi Cb N t Z i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => e.Bi Cb N t Z i)
    simpa only [Finset.card_univ, Fintype.card_fin] using this
  obtain ⟨E1, E2, -⟩ := taylor_far_exps hD.β_mem hD.κ_mem.1.le
  exact taylor_far_arith hL1 hNL hCS hP E1 E2

/-- `∑_i B_i N⁻¹ ∑_{k≠i} |(K^r - K^m)(x_i - x_k)| ≪ p` (rev3 L1298-1302). -/
def BiMidStatement : Prop :=
  PairFixedTimeShift fun N _ c₁ Cb _ _ CA e t Zn =>
    ∑ i, e.Bi Cb N t Zn i * e.midRow N Zn i ≤ CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- `∑_i (N⁻¹ ∑_{k≠i} |(K^r - K^m)(x_i - x_k)|)² ≲ L^{1/4} (N r² + 1/m)` on the shell. -/
def MidSqStatement : Prop :=
  PairFixedTimeShift fun N _ _ _ _ _ CA e _ Zn =>
    ∑ i, e.midRow N Zn i ^ 2 ≤ CA * (lScale N ^ (1 / 16 : ℝ)) ^ 4 *
      ((N : ℝ) * rTaylor N ^ 2 + (mLong e.β e.κ N)⁻¹)

/-- rev3 L1298-1305 (B.4.11); proved as `mid_rows_core` (`TaylorRowsAux.lean`). Proof: as
`bi_sq_core`, Lemma `disjoint`
through `qr_sq_rows_event`, now for the symmetric kernel `k(z, z') = N⁻¹ |(K^r - K^m)(x - x')|`
with level `u = L^{1/4} (N r² + 1/m)`. Since `K^r - K^m = (χ(|y|/r) - χ(|y|/m)) K_ε` and
`|K_ε(y)| ≲ |y|^{-2}`, `|K^r - K^m|(y) ≲ |y|^{-2} 1_{m ≤ |y| ≤ 2r}`; with the bounded spatial
density of `g_t`: `N ‖k‖_{row,1} ≲ ∫_{|y| ≤ 2r} |y|^{-2} dy ≲ r` and
`N² ‖k‖²_{row,2} ≲ ∫_{|y| ≥ m} |y|^{-4} dy ≲ 1/m`, so the expectation is `≲ N r² + 1/m ≪ u`.
Row sums: "the middle kernel including `1/N` has absolute row sums `O_A(1)` by Bernstein"
(rev3; `yrows_bernstein_union`), so on that event (parameter `A + 2`) `R ≲_A L^{c}` and
`18 ⌈(A + 2) p⌉ R² ≲ p L^{2c} ≪ N r² = L^{22}`. -/
theorem mid_sq_rows : MidSqStatement := mid_rows_core

/-- Arithmetic for `bi_mid_small`: `X² ≤ Q_1 Q_2` (Cauchy-Schwarz), `Q_1 ≤ K_1 L^{1/4} (m + p (m M_1)²)`
and `Q_2 ≤ K_2 L^{1/4} (N r² + 1/m)` give `X ≤ (2|K_1||K_2| + 1) L^{-1/8} p`. -/
theorem taylor_mid_arith {L Nr X Q1 Q2 K1 K2 a e M : ℝ} (hL : 1 ≤ L) (hN : Nr = L ^ (42 : ℝ))
    (hX : X ^ 2 ≤ Q1 * Q2) (hQ2₀ : 0 ≤ Q2)
    (hQ1 : Q1 ≤ K1 * (L ^ (1 / 16 : ℝ)) ^ 4 * (L ^ (-e) + L ^ a * (L ^ (-e) * L ^ M) ^ 2))
    (hQ2 : Q2 ≤ K2 * (L ^ (1 / 16 : ℝ)) ^ 4 * (Nr * (L ^ (-10 : ℝ)) ^ 2 + (L ^ (-e))⁻¹))
    (ha : 1 ≤ a) (E1 : 91 / 4 ≤ 2 * a + e) (E2 : 23 + 2 * M ≤ a + 2 * e) (E3 : 4 + 2 * M ≤ e) :
    X ≤ (2 * (|K1| * |K2|) + 1) * L ^ (-(1 / 8) : ℝ) * L ^ a := by
  have hL0 : 0 < L := by linarith
  have hq4 : (L ^ (1 / 16 : ℝ)) ^ 4 = L ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
  have hinv : (L ^ (-e))⁻¹ = L ^ e := by rw [Real.rpow_neg hL0.le, inv_inv]
  set Y1 := L ^ (-e) + L ^ a * (L ^ (-e) * L ^ M) ^ 2 with hY1
  set Y2 := Nr * (L ^ (-10 : ℝ)) ^ 2 + (L ^ (-e))⁻¹ with hY2
  have hY1₀ : 0 ≤ Y1 := by positivity
  have hY2₀ : 0 ≤ Y2 := by
    rw [hY2, hN]; positivity
  have hQ1' : Q1 ≤ |K1| * L ^ (1 / 4 : ℝ) * Y1 := by
    refine hQ1.trans ?_
    rw [hq4]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K1)
      (Real.rpow_nonneg hL0.le _)) hY1₀
  have hQ2' : Q2 ≤ |K2| * L ^ (1 / 4 : ℝ) * Y2 := by
    refine hQ2.trans ?_
    rw [hq4]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K2)
      (Real.rpow_nonneg hL0.le _)) hY2₀
  have step1 : X ^ 2 ≤ (|K1| * L ^ (1 / 4 : ℝ) * Y1) * (|K2| * L ^ (1 / 4 : ℝ) * Y2) :=
    hX.trans (mul_le_mul hQ1' hQ2' hQ2₀ (by positivity))
  set P := L ^ (-(1 / 8) : ℝ) * L ^ (-(1 / 8) : ℝ) * L ^ a * L ^ a with hP
  have hR : P = L ^ ((-(1 / 8) : ℝ) + (-(1 / 8)) + a + a) := by
    rw [hP]; simp only [Real.rpow_add hL0]
  have hP0 : 0 ≤ P := by rw [hR]; exact Real.rpow_nonneg hL0.le _
  have eq1 : (|K1| * L ^ (1 / 4 : ℝ) * Y1) * (|K2| * L ^ (1 / 4 : ℝ) * Y2) =
      |K1| * |K2| * (
        L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) * L ^ (-e) * L ^ (42 : ℝ) * L ^ (-10 : ℝ) *
          L ^ (-10 : ℝ) +
        L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) * L ^ a * L ^ (-e) * L ^ (-e) * L ^ M * L ^ M *
          L ^ (42 : ℝ) * L ^ (-10 : ℝ) * L ^ (-10 : ℝ) +
        L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) * L ^ (-e) * L ^ e +
        L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) * L ^ a * L ^ (-e) * L ^ (-e) * L ^ M * L ^ M *
          L ^ e) := by
    rw [hY1, hY2, hN, hinv]; ring
  have b1 : L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) * L ^ (-e) * L ^ (42 : ℝ) * L ^ (-10 : ℝ) *
      L ^ (-10 : ℝ) ≤ P := by
    rw [hR, show L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) * L ^ (-e) * L ^ (42 : ℝ) * L ^ (-10 : ℝ) *
      L ^ (-10 : ℝ) = L ^ ((1 / 4 : ℝ) + 1 / 4 + (-e) + 42 + (-10) + (-10)) by
        simp only [Real.rpow_add hL0]]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have b2 : L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) * L ^ a * L ^ (-e) * L ^ (-e) * L ^ M * L ^ M *
      L ^ (42 : ℝ) * L ^ (-10 : ℝ) * L ^ (-10 : ℝ) ≤ P := by
    rw [hR, show L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) * L ^ a * L ^ (-e) * L ^ (-e) * L ^ M *
      L ^ M * L ^ (42 : ℝ) * L ^ (-10 : ℝ) * L ^ (-10 : ℝ) =
      L ^ ((1 / 4 : ℝ) + 1 / 4 + a + (-e) + (-e) + M + M + 42 + (-10) + (-10)) by
        simp only [Real.rpow_add hL0]]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have b3 : L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) * L ^ (-e) * L ^ e ≤ P := by
    rw [hR, show L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) * L ^ (-e) * L ^ e =
      L ^ ((1 / 4 : ℝ) + 1 / 4 + (-e) + e) by simp only [Real.rpow_add hL0]]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have b4 : L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) * L ^ a * L ^ (-e) * L ^ (-e) * L ^ M * L ^ M *
      L ^ e ≤ P := by
    rw [hR, show L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) * L ^ a * L ^ (-e) * L ^ (-e) * L ^ M *
      L ^ M * L ^ e = L ^ ((1 / 4 : ℝ) + 1 / 4 + a + (-e) + (-e) + M + M + e) by
        simp only [Real.rpow_add hL0]]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hk0 : 0 ≤ |K1| * |K2| := by positivity
  have hK : 4 * (|K1| * |K2|) ≤ (2 * (|K1| * |K2|) + 1) ^ 2 := by nlinarith
  refine le_of_sq_le_sq ?_ (by positivity)
  calc X ^ 2 ≤ _ := step1
    _ = _ := eq1
    _ ≤ |K1| * |K2| * (P + P + P + P) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add b1 b2) b3) b4) hk0
    _ = 4 * (|K1| * |K2|) * P := by ring
    _ ≤ (2 * (|K1| * |K2|) + 1) ^ 2 * P := mul_le_mul_of_nonneg_right hK hP0
    _ = ((2 * (|K1| * |K2|) + 1) * L ^ (-(1 / 8) : ℝ) * L ^ a) ^ 2 := by rw [hP]; ring

/-- `bi_mid_small` (rev3 L1298-1305; B.4.11): Cauchy-Schwarz
`∑_i B_i mid_i ≤ (∑_i B_i²)^{1/2} (∑_i mid_i²)^{1/2}` with `bi_sq_core` and the leaf
`mid_sq_rows`: `L^{1/2} (m + p (m M_1)²)(N r² + 1/m) ≲ L^{-1/4} p²` (`taylor_far_exps`).
Differs from the paper, which applies Lemma `disjoint` to the 3-tuples `B_{il} |K^r - K^m|_{ik}`
and to the equal partners (`eq:bj`, `eq:two`). -/
theorem bi_mid_small : BiMidStatement := by
  refine taylor_pfts_two
    (P := fun N _ Cb CA (e : PairEnv) t Zn => ∑ i, e.Bi Cb N t Zn i ^ 2 ≤
      CA * (lScale N ^ (1 / 16 : ℝ)) ^ 4 *
        (mLong e.β e.κ N + pLong e.β e.κ N * (mLong e.β e.κ N * M1Long e.β N) ^ 2))
    (Q := fun N _ _ CA (e : PairEnv) _ Zn => ∑ i, e.midRow N Zn i ^ 2 ≤
      CA * (lScale N ^ (1 / 16 : ℝ)) ^ 4 * ((N : ℝ) * rTaylor N ^ 2 + (mLong e.β e.κ N)⁻¹))
    (R := fun N c₁ Cb CA (e : PairEnv) t Zn =>
      ∑ i, e.Bi Cb N t Zn i * e.midRow N Zn i ≤ CA * lScale N ^ (-c₁) * pLong e.β e.κ N)
    bi_sq_core mid_sq_rows ?_
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD c₁ c₂ _ _
  refine ⟨1 / 8, by norm_num, fun Cb _ CA₁ CA₂ =>
    ⟨2 * (|CA₁| * |CA₂|) + 1, 1, fun f φ N Kε ob _ hN t _ Z hP hQ => ?_⟩⟩
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hL1 : 1 ≤ lScale N := lScale_one_le hN
  have hNL : (N : ℝ) = lScale N ^ (42 : ℝ) := by
    unfold lScale
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have ha1 : 1 ≤ aExp β κ := by
    have := (aZero_bounds hD.β_mem).1; unfold aExp; linarith [hD.κ_mem.1]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => e.Bi Cb N t Z i)
    (fun i => e.midRow N Z i)
  obtain ⟨E1, E2, E3⟩ := taylor_far_exps hD.β_mem hD.κ_mem.1.le
  exact taylor_mid_arith hL1 hNL hCS (Finset.sum_nonneg fun i _ => sq_nonneg _) hP hQ ha1
    E1 E2 E3

/-- The majorant of rev3 L1297 after multiplication by `B_i` and summation is `≪ p`. -/
def BiMajorantStatement : Prop :=
  PairFixedTimeShift fun N _ c₁ Cb _ _ CA e t Zn =>
    ∑ i, e.Bi Cb N t Zn i *
        (rTaylor N + e.midRow N Zn i + e.Bi Cb N t Zn i / mLong e.β e.κ N) ≤
      CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- `bi_majorant_small` (rev3 L1297-1305; B.4.11): sum of the three leaves. -/
theorem bi_majorant_small : BiMajorantStatement := by
  have h12 : PairFixedTimeShift fun N _ c₁ Cb _ _ CA (e : PairEnv) t Zn =>
      rTaylor N * ∑ i, e.Bi Cb N t Zn i + ∑ i, e.Bi Cb N t Zn i ^ 2 / mLong e.β e.κ N ≤
        CA * lScale N ^ (-c₁) * pLong e.β e.κ N := by
    refine taylor_pfts_two
      (P := fun N c₁ Cb CA (e : PairEnv) t Zn =>
        rTaylor N * ∑ i, e.Bi Cb N t Zn i ≤ CA * lScale N ^ (-c₁) * pLong e.β e.κ N)
      (Q := fun N c₁ Cb CA (e : PairEnv) t Zn =>
        ∑ i, e.Bi Cb N t Zn i ^ 2 / mLong e.β e.κ N ≤ CA * lScale N ^ (-c₁) * pLong e.β e.κ N)
      (R := fun N c₁ Cb CA (e : PairEnv) t Zn =>
        rTaylor N * ∑ i, e.Bi Cb N t Zn i + ∑ i, e.Bi Cb N t Zn i ^ 2 / mLong e.β e.κ N ≤
          CA * lScale N ^ (-c₁) * pLong e.β e.κ N)
      bi_sum_far_small bi_sq_div_small ?_
    intro ω T β c C₀ κ χ W n fin ϕ Cg hD c₁ c₂ hc₁ hc₂
    refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun Cb hCb CA₁ CA₂ => ⟨|CA₁| + |CA₂|, 1,
      fun f φ N Kε ob hS hN t ht Zn hP hQ => ?_⟩⟩
    exact taylor_add_small (lScale_one_le hN) (Real.rpow_nonneg (lScale_pos' hN).le _) hP hQ
  refine taylor_pfts_two
    (P := fun N c₁ Cb CA (e : PairEnv) t Zn =>
      rTaylor N * ∑ i, e.Bi Cb N t Zn i + ∑ i, e.Bi Cb N t Zn i ^ 2 / mLong e.β e.κ N ≤
        CA * lScale N ^ (-c₁) * pLong e.β e.κ N)
    (Q := fun N c₁ Cb CA (e : PairEnv) t Zn =>
      ∑ i, e.Bi Cb N t Zn i * e.midRow N Zn i ≤ CA * lScale N ^ (-c₁) * pLong e.β e.κ N)
    (R := fun N c₁ Cb CA (e : PairEnv) t Zn =>
      ∑ i, e.Bi Cb N t Zn i *
          (rTaylor N + e.midRow N Zn i + e.Bi Cb N t Zn i / mLong e.β e.κ N) ≤
        CA * lScale N ^ (-c₁) * pLong e.β e.κ N)
    h12 bi_mid_small ?_
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD c₁ c₂ hc₁ hc₂
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun Cb hCb CA₁ CA₂ => ⟨|CA₁| + |CA₂|, 1,
    fun f φ N Kε ob hS hN t ht Zn hP hQ => ?_⟩⟩
  have := taylor_add_small (lScale_one_le hN) (Real.rpow_nonneg (lScale_pos' hN).le _) hP hQ
  refine le_trans (le_of_eq ?_) this
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `∑_i B_i² ≪ p` (rev3 L1293, `eq:quadrows`). -/
def BiSqStatement : Prop :=
  PairFixedTimeShift fun N _ c₁ Cb _ _ CA e t Zn =>
    ∑ i, e.Bi Cb N t Zn i ^ 2 ≤ CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- `bi_sq_small` (rev3 L1293; B.4.11): `∑_i B_i² ≤ 9 ∑_i (B^{enl}_i)² ≤ 9 ≤ 9 L⁻¹ p` by the
second clause of `quadrows_bound` (B.3.6) and `p = L^a ≥ L`. -/
theorem bi_sq_small : BiSqStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  refine ⟨1, one_pos, fun Cb hCb σ hσ => ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩⟩
  obtain ⟨c₀, -, HQ⟩ := quadrows_bound ω T β c κ W n fin ϕ Cg hLD χ hD.profile Cb hCb C₁ C₂ hC₁
  obtain ⟨N₀, HQ⟩ := HQ A hA
  refine ⟨9, max N₀ 1, fun f φ N Kε ob hS hN t ht => ?_⟩
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have H := HQ f φ hLS N hN0 t ht
  unfold ParamExceptionalAt at H
  unfold ParamExcLong
  refine le_trans (measure_mono ?_) H
  rintro Z ⟨hO, hZ⟩
  refine ⟨hO, fun hqq => hZ ?_⟩
  have hq := hqq.2
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hm := mLong_pos' β κ hN1
  have hε := cutoffScale_pos' β hN1
  have hεm : cutoffScale β N ≤ 16 * mLong β κ N := by
    have := cutoffScale_le_mLong hD.β_mem hD.κ_mem hN1; linarith
  have hrow : ∀ i, e.Bi Cb N t Z i ≤
      3 * e.sctx.bRowEnl Cb (cutoffScale β N) (mLong β κ N) t Z i := by
    intro i
    show ∑ k ∈ Finset.univ.erase i, e.Bik Cb N t (Z i) (Z k) ≤
      3 * ∑ k ∈ Finset.univ.erase i,
        e.sctx.bPairEnl Cb (cutoffScale β N) N (mLong β κ N) t (Z i) (Z k)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => taylor_bPair_le_enl e.sctx hCb.le hε N hm hεm t _ _
      (shiftCtx_relPos_neg_continuous hS.char χ _ t _ _)
  have hB0 : ∀ i, 0 ≤ e.Bi Cb N t Z i := fun i => by
    show 0 ≤ ∑ k ∈ Finset.univ.erase i, e.Bik Cb N t (Z i) (Z k)
    exact Finset.sum_nonneg fun k _ => PairEnv.Bik_nonneg e hCb.le (N := N) hm.le t _ _
  have hsum : ∑ i, e.Bi Cb N t Z i ^ 2 ≤ 9 := by
    calc ∑ i, e.Bi Cb N t Z i ^ 2
        ≤ ∑ i, 9 * e.sctx.bRowEnl Cb (cutoffScale β N) (mLong β κ N) t Z i ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := hrow i
          have h0 := hB0 i
          nlinarith
      _ = 9 * ∑ i, e.sctx.bRowEnl Cb (cutoffScale β N) (mLong β κ N) t Z i ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 9 := by
          have : ∑ i, e.sctx.bRowEnl Cb (cutoffScale β N) (mLong β κ N) t Z i ^ 2 ≤ 1 := hq
          linarith
  refine hsum.trans ?_
  have hL1 : 1 ≤ lScale N := lScale_one_le hN1
  have hL0 : 0 < lScale N := by linarith
  have ha : 1 ≤ aExp β κ := by
    have := (aZero_bounds hD.β_mem).1; unfold aExp; linarith [hD.κ_mem.1]
  have hp : lScale N ^ (-(1 : ℝ)) * pLong β κ N = lScale N ^ (aExp β κ - 1) := by
    unfold pLong; rw [← Real.rpow_add hL0]; ring_nf
  have h1 : 1 ≤ lScale N ^ (aExp β κ - 1) := Real.one_le_rpow hL1 (by linarith)
  calc (9 : ℝ) ≤ 9 * lScale N ^ (aExp β κ - 1) := by linarith
    _ = 9 * lScale N ^ (-(1 : ℝ)) * pLong e.β e.κ N := by
        rw [mul_assoc, hp]

end CoulombCutoff

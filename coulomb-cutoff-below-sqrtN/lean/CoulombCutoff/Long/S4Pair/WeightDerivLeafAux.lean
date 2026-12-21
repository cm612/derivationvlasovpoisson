module

public import CoulombCutoff.Long.S4Pair.Active
public import CoulombCutoff.Short.S4Average.Translation
public import CoulombCutoff.Short.S4Average.AssemblyBadAux
public import CoulombCutoff.Long.S4Pair.RAbs
public import CoulombCutoff.Short.S4Average.LongSum

/-!
# rev3 §4.3: the derivative of the weights, decomposition (node B.4.9)

Auxiliary to `WeightDeriv.lean` (rev3 L1231-1254); realises no numbered statement of rev3 by
itself.  The five clauses of `WeightDerivStatement` are reduced to one unfinished probabilistic leaf, one proved weighted-row estimate, one
deterministic exponent count, the row-good set of `rowGood_exists_long` (B.4.8) and deterministic
facts proved here:
* `weightDeriv_abs_long` (leaf, risk M): `|\dot w_i| ≼ m⁻¹ + m M_1/ε + τ M_1/r_0` (L1238-1240);
* `weight_row_sum_long` (leaf, risk H): for `w_i > 0`, `l ∈ {m, τ}`,
  `|∑_{j≠i} w_j P^l_{ij}| ≼ D_0(1/(Nε) + b/(N r_0²)) + τ b + √(pτ/N) + p/(N b)` (L1241-1250);
* `wd_exponent_gap` (leaf, risk L): the product of the two right-hand sides is `≲ L^{-c}`
  (L1250-1252, "the derivative costs at most `L^{21-a_0/2-27κ/2}`, and `y ≤ a_0/2`");
* proved: `w_i ∈ {0, 1} ⇒ \dot w_i = 0` (`0 ≤ χ ≤ 1`, so the point is a local extremum of
  `(s, Y) ↦ w_i(s, Y)`, Fermat; no a.e. needed), `P^l` symmetric (`K_ε` odd), the nonnegativity of
  the two right-hand sides.

Notation: `wdX1`, `wdX3` are the right-hand sides of L1240 and L1243-1245 without the subpower;
`b = L^{-16}` is written out (it is `blong`, defined downstream in `WeightDeriv.lean`).

Main declarations: `wdX1`, `wdX3`, `WeightDerivAbsStatement`, `weightDeriv_abs_long`,
`WeightRowSumStatement`, `weight_row_sum_long`, `wd_exponent_gap`,
`PairEnv.wdLeaf_DNew_weight_eq_zero`, `PairEnv.wdLeaf_primP_symm`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-- `m⁻¹ + m M_1/ε + τ M_1/r_0`, the bound of `|\dot w_i|` (L1240) without the subpower. -/
noncomputable def wdX1 (β κ : ℝ) (N : ℕ) : ℝ :=
  (mLong β κ N)⁻¹ + mLong β κ N * M1Long β N / cutoffScale β N +
    tauLong β κ N * M1Long β N / r0Long β κ N

/-- `D_0(1/(Nε) + b/(N r_0²)) + τ b + √(pτ/N) + p/(N b)` with `b = L^{-16}`, the bound of the
weighted rows `|∑_{j≠i} w_j P^l_{ij}|` (L1243-1245) without the subpower. -/
noncomputable def wdX3 (β κ : ℝ) (N : ℕ) : ℝ :=
  D0Long κ N * (((N : ℝ) * cutoffScale β N)⁻¹ +
      lScale N ^ (-(16 : ℝ)) / ((N : ℝ) * r0Long β κ N ^ 2)) +
    tauLong β κ N * lScale N ^ (-(16 : ℝ)) +
    Real.sqrt (pLong β κ N * tauLong β κ N / N) +
    pLong β κ N / ((N : ℝ) * lScale N ^ (-(16 : ℝ)))

/-- `L^σ ≥ 0`. -/
theorem wdLeaf_lScale_rpow_nonneg (N : ℕ) (σ : ℝ) : 0 ≤ lScale N ^ σ := by
  unfold lScale
  positivity

/-- `wdX1 ≥ 0`. -/
theorem wdX1_nonneg (β κ : ℝ) (N : ℕ) : 0 ≤ wdX1 β κ N := by
  unfold wdX1 mLong M1Long cutoffScale r0Long tauLong lScale
  positivity

/-- `wdX3 ≥ 0`. -/
theorem wdX3_nonneg (β κ : ℝ) (N : ℕ) : 0 ≤ wdX3 β κ N := by
  have hL : ∀ σ : ℝ, 0 ≤ lScale N ^ σ := wdLeaf_lScale_rpow_nonneg N
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hε : 0 ≤ cutoffScale β N := by unfold cutoffScale; positivity
  have hr : 0 ≤ r0Long β κ N := by
    unfold r0Long tauLong
    exact Real.rpow_nonneg (mul_nonneg hN (hL _)) _
  have hτ : 0 ≤ tauLong β κ N := hL _
  have hp : 0 ≤ pLong β κ N := hL _
  have hD : 0 ≤ D0Long κ N := hL _
  unfold wdX3
  refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg hD (add_nonneg
    (inv_nonneg.2 (mul_nonneg hN hε)) (div_nonneg (hL _) (mul_nonneg hN (pow_nonneg hr 2)))))
    (mul_nonneg hτ (hL _))) (Real.sqrt_nonneg _)) (div_nonneg hp (mul_nonneg hN (hL _)))

/-- **Clause 1 of B.4.9** (leaf, risk M; rev3 L1235-1240): with parameter `A` on `eq:occ`, for
every `ev` solving `eq:res`, `|\dot w_i| ≤ C_A L^σ (m⁻¹ + m M_1/ε + τ M_1/r_0)`.
Informal proof: `\dot w_i = χ'(D_0⁻¹ S_i) D_0⁻¹ 𝔇 S_i`, `S_i = ∑_{k≠i}(H + Z^*)_{ik}`, `|χ'| ≲ 1`,
and `S_i ≤ 2 D_0` where `χ' ≠ 0` (`rowS_lt_of_weight_pos`).  `H = I/(1+I)`, `I = 𝓘_τ(r_0²(r_0² +
|R_s|²)^{-3/2})`, `Z^* = (N m A_*)⁻¹ 𝓘_m((ε² + |R_s|²)⁻¹)`: along the characteristics the time
derivative is the translation in `𝓘_l`, which after integration by parts costs `l⁻¹` times the
integral up to `O(N^{-50})` at the endpoints (the weight `e^{-|s|/m}` and the truncation at
`|s| ≤ m log² N`); the residual drift of the shifted dynamics (`d_i`, `e_i`) differentiates the
integrand in position (relative cost `C/r_0`, resp. `C/ε`) and in velocity (an extra `C|s|`); by
`eq:each` (`max_i(|d_i| + |e_i|) ≼ M_1`, B.4.6) and `S_i ≤ 2 D_0` this gives `m⁻¹ + τ M_1/r_0`
for `H` and `m⁻¹ + m M_1/ε` for `Z^*`.  Probabilistic only through `eq:each`. -/
def WeightDerivAbsStatement : Prop :=
  PairFixedTimeShift fun N σ _ _ _ _ CA e t Zn =>
    ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
      ∀ i, |e.DNew N (fun s Y => e.weight N s Y i) t Zn ev| ≤ CA * lScale N ^ σ * wdX1 e.β e.κ N

/-- rev3 L1235-1240 (leaf of B.4.9, risk M); see `WeightDerivAbsStatement`. -/
theorem weightDeriv_abs_long : WeightDerivAbsStatement := by
  sorry

/-- **Clause 3 of B.4.9** (leaf, risk H; rev3 L1241-1250): with parameter `A` on `eq:occ`, for
`w_i > 0` and `l ∈ {m, τ}`, `|∑_{j≠i} w_j P^l_{ij}| ≤ C_A L^σ (D_0(1/(Nε) + b/(N r_0²)) + τ b +
√(pτ/N) + p/(N b))`, `b = L^{-16}`.
Informal proof: split `P^l = P^l χ_{<b} + P^l χ_{≥b}` smoothly at `|R| = b` and centre each piece.
Below `b`: `|P^l_{ij}| ≲ τ M H_{ij} + …` by `eq:cap` and `eq:visit` (`active_pair_long`), summed
with `S_i ≤ 2 D_0` (`rowS_lt_of_weight_pos`) gives `D_0(1/(Nε) + b/(N r_0²))`, and the one-body
(centring) term is `≲ τ b`.  Above `b`: signed Bernstein for the full row `∑_{j≠i} P^l_{ij}χ_{≥b}`
with the row bound `eq:rowg` (B.4.4) gives `√(pτ/N)` with probability `1 - e^{-(A+1)p}`; the weights
`w_j ≠ 1` occur only for `j ∉ 𝒢₀` (`O(p)` labels, `rowGood_exists_long`), each costing
`≼ 1/(N b)`; union bound over `i` and `l`. -/
def WeightRowSumStatement : Prop :=
  PairFixedTimeShift fun N σ _ _ _ _ CA e t Zn =>
    ∀ i, 0 < e.weight N t Zn i → ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
      |∑ j ∈ Finset.univ.erase i, e.weight N t Zn j * e.primP N l t (Zn i) (Zn j)| ≤
        CA * lScale N ^ σ * wdX3 e.β e.κ N

/-- Stitch together the weighted near estimate and the full signed far estimate,
charging only the exceptional labels for changing the far weights. -/
theorem wdRow_stitch {ι : Type*} [DecidableEq ι] (J G : Finset ι)
    (w P Pn Pf H : ι → ℝ) {a b d B X : ℝ} (ha : 0 ≤ a)
    (hw : ∀ j ∈ J, w j ∈ Set.Icc (0 : ℝ) 1)
    (hwG : ∀ j ∈ G, w j = 1)
    (hh : ∑ j ∈ J, H j ≤ X)
    (hP : ∀ j ∈ J, P j = Pn j + Pf j)
    (hpn : ∀ j ∈ J, |Pn j| ≤ a * H j + b)
    (hpf : ∀ j ∈ J, |Pf j| ≤ d) (hFar : |∑ j ∈ J, Pf j| ≤ B) :
    |∑ j ∈ J, w j * P j| ≤ a * X + J.card * b + B + (J \ G).card * d := by
  have hNear : |∑ j ∈ J, w j * Pn j| ≤ a * X + J.card * b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j ∈ J, |w j * Pn j| ≤ a * H j + b := by
      intro j hj
      rw [abs_mul, abs_of_nonneg (hw j hj).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw j hj).2).trans (hpn j hj)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    gcongr
  have hDiff : |∑ j ∈ J, (w j - 1) * Pf j| ≤ (J \ G).card * d := by
    have Hdiff : ∑ j ∈ J \ G, (w j - 1) * Pf j = ∑ j ∈ J, (w j - 1) * Pf j := by
      refine Finset.sum_subset Finset.sdiff_subset ?_
      intro j hj hnot
      have hjG : j ∈ G := by simpa [Finset.mem_sdiff, hj] using hnot
      rw [hwG j hjG, sub_self, zero_mul]
    rw [← Hdiff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ j ∈ J \ G, |(w j - 1) * Pf j| ≤ ∑ j ∈ J \ G, d := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := (Finset.mem_sdiff.mp hj).1
        rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr (hw j hj').2), neg_sub]
        exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (hw j hj').1)).trans
          (hpf j hj')
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsplit : ∑ j ∈ J, w j * P j = (∑ j ∈ J, w j * Pn j) + (∑ j ∈ J, Pf j) +
      (∑ j ∈ J, (w j - 1) * Pf j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hP j hj]
    ring
  rw [hsplit]
  have hmain := abs_add_le ((∑ j ∈ J, w j * Pn j) + (∑ j ∈ J, Pf j))
    (∑ j ∈ J, (w j - 1) * Pf j)
  exact hmain.trans (add_le_add ((abs_add_le _ _).trans (add_le_add hNear hFar)) hDiff)

/-- Arithmetic of the near dyadic-shell cap after the lower bound on visits.
The geometric constants are kept explicit to permit using a visit at twice the shell radius. -/
theorem wdRow_near_arith {N ε r r₀ b u H Cv : ℝ} (hN : 0 < N) (hε : 0 < ε)
    (hεr : ε ≤ r) (hr₀ : 0 < r₀) (hrb : r ≤ b) (hu : 0 < u)
    (hH : 0 ≤ H) (hCv : 0 ≤ Cv) (hvisit : min 1 (r₀ ^ 2 / (2 * r) ^ 2) / u ≤ Cv * H) :
      1 / (N * r * u) ≤ 4 * Cv * H * ((N * ε)⁻¹ + b / (N * r₀ ^ 2)) := by
  have hr : 0 < r := hε.trans_le hεr
  have hb : 0 < b := hr.trans_le hrb
  have hA : 0 ≤ (N * ε)⁻¹ := by positivity
  have hB : 0 ≤ b / (N * r₀ ^ 2) := by positivity
  by_cases h : r₀ ^ 2 / (2 * r) ^ 2 ≤ 1
  · rw [min_eq_right h] at hvisit
    have hm := mul_le_mul_of_nonneg_right hvisit (by positivity : 0 ≤ 4 * r / (N * r₀ ^ 2))
    have he : r₀ ^ 2 / (2 * r) ^ 2 / u * (4 * r / (N * r₀ ^ 2)) = 1 / (N * r * u) := by
      field_simp; norm_num
    rw [he] at hm
    refine hm.trans ?_
    calc Cv * H * (4 * r / (N * r₀ ^ 2)) = 4 * Cv * H * (r / (N * r₀ ^ 2)) := by ring
      _ ≤ 4 * Cv * H * (b / (N * r₀ ^ 2)) := by
        gcongr
      _ ≤ 4 * Cv * H * ((N * ε)⁻¹ + b / (N * r₀ ^ 2)) := by gcongr; linarith
  · rw [min_eq_left (le_of_not_ge h)] at hvisit
    calc 1 / (N * r * u) = (1 / u) * (N * r)⁻¹ := by
          field_simp
      _ ≤ Cv * H * (N * ε)⁻¹ := mul_le_mul hvisit
        (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hεr hN.le)) (by positivity) (by positivity)
      _ ≤ 4 * Cv * H * ((N * ε)⁻¹ + b / (N * r₀ ^ 2)) := by
        have h1 : 0 ≤ Cv * H * (N * ε)⁻¹ := by positivity
        have h2 : 0 ≤ 4 * Cv * H * (b / (N * r₀ ^ 2)) := by positivity
        linarith


/-- A fixed radius partition of the already-centred shell primitives preserves centring. -/
noncomputable def wdRow_shells (e : PairEnv) (N : ℕ) : Finset ℕ :=
  Finset.range (shellCountLong e.β e.κ N + 1)

noncomputable def wdRow_nearShells (e : PairEnv) (N : ℕ) : Finset ℕ :=
  open Classical in (wdRow_shells e N).filter
    (fun k => shellScaleLong e.β N k ≤ lScale N ^ (-(16 : ℝ)))

noncomputable def wdRow_farShells (e : PairEnv) (N : ℕ) : Finset ℕ :=
  open Classical in (wdRow_shells e N).filter
    (fun k => ¬ shellScaleLong e.β N k ≤ lScale N ^ (-(16 : ℝ)))

noncomputable def wdRow_nearP (e : PairEnv) (N : ℕ) (l t : ℝ) (z z' : Phase) : ℝ :=
  ∑ k ∈ wdRow_nearShells e N, e.ctx.primPQ (e.shellKernelLong N k) N l t z z'

noncomputable def wdRow_farP (e : PairEnv) (N : ℕ) (l t : ℝ) (z z' : Phase) : ℝ :=
  ∑ k ∈ wdRow_farShells e N, e.ctx.primPQ (e.shellKernelLong N k) N l t z z'

theorem wdRow_split : PairDet fun N _ _ e t =>
    ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) → ∀ z z' : Phase,
      e.primP N l t z z' = wdRow_nearP e N l t z z' + wdRow_farP e N l t z z' := by
  classical
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C, N₀, h⟩ := rowgS_linear ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  refine ⟨C, N₀, fun f φ N Kε hS hN t ht l hl z z' => ?_⟩
  rw [(h f φ N Kε hS hN t ht l hl z z').1]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

theorem wdRow_near_bound : PairDet fun N σ C e t => 0 ≤ C ∧
    ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) → ∀ z z' : Phase,
      |wdRow_nearP e N l t z z'| ≤ C * lScale N ^ σ *
        (e.Hvis N t z z' * (((N : ℝ) * cutoffScale e.β N)⁻¹ +
          lScale N ^ (-(16 : ℝ)) / ((N : ℝ) * r0Long e.β e.κ N ^ 2)) +
          tauLong e.β e.κ N * lScale N ^ (-(16 : ℝ)) / N) := by
  classical
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  have hs2 : 0 < σ / 2 := by positivity
  obtain ⟨_, Nz, hz⟩ := cap_vanish_long ω T β c C₀ κ χ W n fin ϕ Cg hD (σ/2) hs2
  obtain ⟨Cp, Np, hp⟩ := cap_P_long ω T β c C₀ κ χ W n fin ϕ Cg hD (σ/2) hs2
  obtain ⟨Cc, Nc, hc⟩ := cap_centre_long ω T β c C₀ κ χ W n fin ϕ Cg hD (σ/2) hs2
  obtain ⟨Cv, Nv, hv⟩ := visit_long ω T β c C₀ κ χ W n fin ϕ Cg hD (σ/2) hs2
  obtain ⟨Cl, hCl, hlog⟩ := pg_log_le_lScale hs2
  let C := 5 * Cl * (4 * |Cp| * |Cv| + |Cc|)
  refine ⟨C, max (max Nz Np) (max (max Nc Nv) 3), fun f φ N Kε hS hN t ht =>
    ⟨by dsimp [C]; positivity, ?_⟩⟩
  intro l hl z z'
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNz, hNp⟩, ⟨hNc, hNv⟩, hN3⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩
  let b := lScale N ^ (-(16 : ℝ))
  let r₀ := r0Long β κ N
  let ε := cutoffScale β N
  let τ := tauLong β κ N
  let Lh := lScale N ^ (σ/2)
  let H := e.Hvis N t z z'
  let X := ((N : ℝ) * ε)⁻¹ + b / ((N : ℝ) * r₀ ^ 2)
  have hL : 0 < lScale N := pg_lScale_pos hN1
  have hLh : 0 ≤ Lh := by dsimp [Lh]; exact Real.rpow_nonneg hL.le _
  have hLL : Lh * Lh = lScale N ^ σ := by
    dsimp [Lh]
    rw [← Real.rpow_add hL]
    congr 1; ring
  have hb : 0 < b := Real.rpow_pos_of_pos hL _
  have hε : 0 < ε := pg_cutoff_pos β hN1
  have hτ : 0 < τ := pg_tau_pos β κ hN1
  have hr₀ : 0 < r₀ := Real.rpow_pos_of_pos (mul_pos hNpos hτ) _
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hH : 0 ≤ H := e.Hvis_nonneg_aux N t z z'
  obtain ⟨hl0, hlτ, -⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  have hJ : ((wdRow_nearShells e N).card : ℝ) ≤ 5 * Cl * Lh := by
    have hcJ : ((wdRow_nearShells e N).card : ℝ) ≤ (shellCountLong β κ N + 1 : ℕ) := by
      exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
    exact hcJ.trans ((pg_shellCount_le hD.β_mem hD.κ_mem hN3).trans
      ((mul_le_mul_of_nonneg_left (hlog N hN3) (by norm_num : (0 : ℝ) ≤ 5)).trans_eq (by ring)))
  have hpair : ∀ k ∈ wdRow_nearShells e N,
      |e.ctx.primPQ (e.shellKernelLong N k) N l t z z'| ≤
        (4 * |Cp| * |Cv| + |Cc|) * Lh * (H * X + τ * b / N) := by
    intro k hk
    have hk' : k ≤ shellCountLong β κ N :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    let r := shellScaleLong β N k
    have hrb : r ≤ b := (Finset.mem_filter.mp hk).2
    have hrε : ε ≤ r := by
      exact le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hr : 0 < r := hε.trans_le hrε
    have hrτ : r ≤ τ := hrb.trans (by
      have hy := yExp_mem_Icc hD.β_mem
      have ha := aZero_bounds hD.β_mem
      exact Real.rpow_le_rpow_of_exponent_le (lScale_one_le hN1)
        (by unfold gammaExp; linarith [ha.2, hD.κ_mem.2]))
    let P := e.ctx.primPQ (e.shellKernelLong N k) N l t z z'
    let U := e.ctx.primPUncQ (e.shellKernelLong N k) N l t z z'
    have hcent : |P - U| ≤ |Cc| * Lh * (τ * b / N) := by
      have hh := hc f φ N Kε hS hNc t ht l hl k hk' z z'
      have hB : 0 ≤ l * |e.ctx.primBQ (e.shellKernelLong N k) N l t z z' -
          e.ctx.primBUncQ (e.shellKernelLong N k) N l t z z'| := by positivity
      have hc₁ : |P - U| ≤ Cc * Lh * l * r / N := (le_add_of_nonneg_right hB).trans hh
      have hc₂ : Cc * Lh * l * r / N ≤ |Cc| * Lh * (τ * b / N) := by
        calc Cc * Lh * l * r / N ≤ |Cc| * Lh * l * r / N := by
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hLh)
                  hl0.le) hr.le) hNpos.le
          _ = |Cc| * Lh * (l * r / N) := by ring
          _ ≤ _ := by gcongr
      exact hc₁.trans hc₂
    have hU : |U| ≤ 4 * |Cp| * |Cv| * Lh * (H * X) := by
      by_cases hvis : ∃ s ∈ Set.Icc (0 : ℝ) l, ‖e.ctx.relPos t s z z'‖ ≤ 2 * r
      · obtain ⟨s, hs, hs'⟩ := hvis
        have hvisit := (hv f φ N Kε hS hNv t ht).1 z z' (2*r)
          (by linarith) (by linarith) ⟨s, ⟨hs.1, hs.2.trans hlτ⟩, hs'⟩
        have hvisit' : min 1 (r₀ ^ 2 / (2 * r) ^ 2) / angleBr (z.2 - z'.2) ≤ |Cv| * H :=
          hvisit.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hH)
        have hkcap := hp f φ N Kε hS hNp t ht l hl k hk' z z'
        have hB : 0 ≤ l * |e.ctx.primBUncQ (e.shellKernelLong N k) N l t z z'| := by positivity
        have hu : 0 < angleBr (z.2 - z'.2) := zero_lt_one.trans_le (one_le_angleBr _)
        have hkcap' : |U| ≤ |Cp| * Lh * (1 / (N * r * angleBr (z.2 - z'.2))) := by
          refine (le_add_of_nonneg_right hB).trans (hkcap.trans ?_)
          rw [← div_eq_mul_one_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hLh)
            (by positivity)
        have hh := wdRow_near_arith hNpos hε hrε hr₀ hrb hu hH (abs_nonneg Cv) hvisit'
        exact hkcap'.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by
          change |Cp| * Lh * (4 * |Cv| * H * X) = _
          ring))
      · push Not at hvis
        have hzero : U = 0 := (hz f φ N Kε hS hNz t ht l hl k hk' z z' hvis).1
        rw [hzero, abs_zero]
        positivity
    calc |e.ctx.primPQ (e.shellKernelLong N k) N l t z z'| = |(P - U) + U| := by
          change |P| = _; rw [sub_add_cancel]
      _ ≤ |P - U| + |U| := abs_add_le _ _
      _ ≤ |Cc| * Lh * (τ * b / N) + 4 * |Cp| * |Cv| * Lh * (H * X) := add_le_add hcent hU
      _ ≤ _ := by
        have h1 : 0 ≤ |Cc| * Lh * (H * X) := by positivity
        have h2 : 0 ≤ 4 * |Cp| * |Cv| * Lh * (τ * b / N) := by positivity
        linarith
  have hconst : 0 ≤ (4 * |Cp| * |Cv| + |Cc|) * Lh * (H * X + τ * b / N) := by positivity
  unfold wdRow_nearP
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpair).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hJ hconst).trans_eq ?_
  change 5 * Cl * Lh * ((4 * |Cp| * |Cv| + |Cc|) * Lh * (H * X + τ * b / N)) =
    C * lScale N ^ σ * (H * X + τ * b / N)
  rw [← hLL]
  dsimp [C]
  ring

open Set

-- General bounded continuous kernel version of the clamped representative.
theorem wdRow_Ukernel_rep {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l < 1) (Q : Pos → Pos) (hτc : Continuous Q) {BK : ℝ} (hτb : ∀ x, ‖Q x‖ ≤ BK) :
    ∃ U : ℝ → Phase → Phase → ℝ, Continuous (fun p : ℝ × Phase × Phase => U p.1 p.2.1 p.2.2) ∧
      ∀ σ ∈ Icc (0 : ℝ) (T + l), ∀ a b, e.ctx.Ukernel Q σ a b = U σ a b := by
  subst he
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set e : PairEnv := ⟨ω, β, κ, χ, f, g, φ, Kε⟩ with he
  have hT := hD.T_pos
  have hω' : ω = 1 ∨ ω = -1 := by
    have := hD.ω_mem
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  obtain ⟨Cr, Cσ, Csα, hRD⟩ := referenceDensity_bounds hD.ω_mem hD.T_pos hD.datum hD.mollifier
    hD.moll_const
  obtain ⟨-, hψd, hbt⟩ := hRD f hS.sol hS.init φ hS.char N hS.two_le
  have htr : ∀ s r z, g s (φ s r z) = g r z := fun s r z => by
    show initialReference ϕ Cg W fin N (φ 0 s (φ s r z)) = initialReference ϕ Cg W fin N (φ 0 r z)
    rw [IsVlasovCharacteristic.comp hω' hS.sol hS.char 0 s r z]
  have hmap : ∀ u, (vlasovMeasure g 0).map (φ u 0) = vlasovMeasure g u := fun u => by
    unfold vlasovMeasure
    rw [map_withDensity_of_measurePreserving
      (IsVlasovCharacteristic.measurePreserving_of_classical hω' hS.sol hS.char u 0)
      (IsVlasovCharacteristic.measurableEmbedding hω' hS.sol hS.char u 0) (S := φ 0 u)
      (fun x => by rw [IsVlasovCharacteristic.comp hω' hS.sol hS.char 0 u 0 x, hS.char.self])]
    congr 1
    funext z
    simp only [Function.comp_apply, htr]
  have h0m : (0 : ℝ) ∈ Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  obtain ⟨-, hpos, hint1, -⟩ := hbt 0 h0m
  have hint : Integrable (g 0) volume := by
    by_contra hni
    rw [integral_undef hni] at hint1
    exact zero_ne_one hint1
  have hprob : IsProbabilityMeasure (vlasovMeasure g 0) := by
    refine ⟨?_⟩
    rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun z => (hpos z).le),
      hint1]
    simp
  have hB : ∀ s ∈ Icc (-1 : ℝ) (T + 1), ∀ z, ‖score g s z‖ ≤ Cσ 1 * (N : ℝ) ^ (1 : ℝ) :=
    fun s hs z => by
      obtain ⟨-, -, -, -, -, -, -, hscore, -⟩ := hbt s hs
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hscore 1 one_pos z)
  have hφc := IsVlasovCharacteristic.continuous hω' hS.sol hS.char
  -- the clamp to `[0, T + l] ⊂ (-1, T + 1)`
  set a : ℝ := 0 with ha
  set b : ℝ := T + l with hb
  have hab : a ≤ b := by rw [ha, hb]; linarith
  set cl : ℝ → ℝ := fun s => max a (min b s) with hcl
  have hclc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hclm : ∀ s, cl s ∈ Ioo (-1 : ℝ) (T + 1) := fun s => by
    have h1 : a ≤ cl s := le_max_left _ _
    have h2 : cl s ≤ b := max_le hab (min_le_left _ _)
    exact ⟨by rw [ha] at h1; linarith, by rw [hb] at h2; linarith⟩
  have hcl_eq : ∀ s ∈ Icc a b, cl s = s := fun s hs => by
    simp only [hcl]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  set h : ℝ → Phase → Phase → ℝ := fun s x y => hQ (score g (cl s)) Q x y with hh
  set ζ : ℝ → Phase → Phase := fun s w => φ (cl s) 0 w with hζ
  have hψc : Continuous fun p : ℝ × Phase => score g (cl p.1) p.2 := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have h1 := (hψd (cl p.1) (hclm p.1) p.2).continuousAt
    exact h1.comp (f := fun p : ℝ × Phase => ((cl p.1, p.2) : ℝ × Phase))
      ((hclc.comp continuous_fst).prodMk continuous_snd).continuousAt
  have hc : Continuous fun p : ℝ × Phase × Phase => h p.1 p.2.1 p.2.2 := by
    simp only [hh, hQ]
    have h1 : Continuous fun p : ℝ × Phase × Phase => score g (cl p.1) p.2.1 :=
      hψc.comp (f := fun p : ℝ × Phase × Phase => ((p.1, p.2.1) : ℝ × Phase)) (by fun_prop)
    have h2 : Continuous fun p : ℝ × Phase × Phase => score g (cl p.1) p.2.2 :=
      hψc.comp (f := fun p : ℝ × Phase × Phase => ((p.1, p.2.2) : ℝ × Phase)) (by fun_prop)
    exact (h1.sub h2).inner (hτc.comp ((continuous_fst.comp (continuous_fst.comp
      continuous_snd)).sub (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  have hζc : Continuous fun p : ℝ × Phase => ζ p.1 p.2 :=
    hφc.comp (f := fun p : ℝ × Phase => ((cl p.1, 0, p.2) : ℝ × ℝ × Phase))
      ((hclc.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
  have hhb : ∀ s x y, |h s x y| ≤
      (Cσ 1 * (N : ℝ) ^ (1 : ℝ) + Cσ 1 * (N : ℝ) ^ (1 : ℝ)) * BK :=
    fun s x y => abs_hQ_le _ _ (hB (cl s) (Ioo_subset_Icc_self (hclm s))) hτb x y
  refine ⟨Wabs (vlasovMeasure g 0) h ζ, Wabs_continuous (vlasovMeasure g 0) h ζ hc hζc hhb, ?_⟩
  intro u hu x y
  have hcu : cl u = u := hcl_eq u hu
  have huI : u ∈ Ioo (-1 : ℝ) (T + 1) := hcu ▸ hclm u
  have hψu : Continuous (score g u) := continuous_iff_continuousAt.2 fun w =>
    (hψd u huI w).continuousAt.comp (f := fun w : Phase => ((u, w) : ℝ × Phase))
      (continuous_const.prodMk continuous_id).continuousAt
  have hpc : Continuous (φ u 0) :=
    hφc.comp (f := fun w : Phase => ((u, 0, w) : ℝ × ℝ × Phase))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hcontr : Continuous fun p : Phase × Phase => hQ (score g u) Q p.1 p.2 := by
    unfold hQ
    exact ((hψu.comp continuous_fst).sub (hψu.comp continuous_snd)).inner
      (hτc.comp ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)))
  have hm : Measurable fun p : Phase × Phase => hQ (score g u) Q p.1 p.2 :=
    hcontr.measurable
  show UQ (vlasovMeasure g u) (score g u) Q x y = Wabs (vlasovMeasure g 0) h ζ u x y
  unfold UQ projFirst projSecond Wabs
  simp only [hh, hζ, hcu]
  rw [← hmap u]
  have e1 : ∀ F : Phase → ℝ, AEStronglyMeasurable F ((vlasovMeasure g 0).map (φ u 0)) →
      ∫ w, F w ∂((vlasovMeasure g 0).map (φ u 0)) = ∫ w, F (φ u 0 w) ∂(vlasovMeasure g 0) :=
    fun F hF => integral_map hpc.aemeasurable hF
  have m1 : AEStronglyMeasurable (fun w => hQ (score g u) Q w y)
      ((vlasovMeasure g 0).map (φ u 0)) :=
    (hcontr.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have m2 : AEStronglyMeasurable (fun w => hQ (score g u) Q x w)
      ((vlasovMeasure g 0).map (φ u 0)) :=
    (hcontr.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have m3 : AEStronglyMeasurable (fun w => ∫ w', hQ (score g u) Q w w'
      ∂((vlasovMeasure g 0).map (φ u 0))) ((vlasovMeasure g 0).map (φ u 0)) := by
    have := hm.stronglyMeasurable.integral_prod_right' (ν := (vlasovMeasure g 0).map (φ u 0))
    exact this.aestronglyMeasurable
  have e4 : ∀ w, ∫ w', hQ (score g u) Q (φ u 0 w) w'
      ∂((vlasovMeasure g 0).map (φ u 0)) =
      ∫ w', hQ (score g u) Q (φ u 0 w) (φ u 0 w') ∂(vlasovMeasure g 0) := fun w =>
    e1 (fun w' => hQ (score g u) Q (φ u 0 w) w')
      ((hcontr.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  rw [e1 _ m1, e1 _ m2, e1 _ m3]
  simp only [e4]

/-- For an arbitrary bounded continuous kernel, the long-reference primitive is continuous and has mean zero in each sampled row. -/
theorem wdRow_prim_struct {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩) {l t : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1) (ht : t ∈ Icc (0 : ℝ) T)
    (Q : Pos → Pos) (hQc : Continuous Q) {BQ : ℝ} (hQb : ∀ x, ‖Q x‖ ≤ BQ) :
    Continuous (fun p : Phase × Phase => e.ctx.primPQ Q N l t p.1 p.2) ∧
      ∀ z, ∫ z', e.ctx.primPQ Q N l t z z' ∂(e.mu t) = 0 := by
  obtain ⟨U, hUc, hU⟩ := wdRow_Ukernel_rep hD hS e he hl0.le hl1 Q hQc hQb
  have hφc := e.measAux_continuous_φ hD hS he
  subst e
  let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩
  let G (p : Phase × Phase) (s : ℝ) := (1 - s / l) *
    U (t + s) (e.ctx.pathAt t s p.1) (e.ctx.pathAt t s p.2)
  have hGc : Continuous (Function.uncurry G) := by
    have hc (i : Phase × Phase → Phase) (hi : Continuous i) :
        Continuous fun p : (Phase × Phase) × ℝ => e.ctx.pathAt t p.2 (i p.1) :=
      hφc.comp (f := fun p : (Phase × Phase) × ℝ => ((t + p.2, t, i p.1) : ℝ × ℝ × Phase))
        (by fun_prop)
    dsimp [Function.uncurry, G]
    exact (by fun_prop : Continuous (fun p : (Phase × Phase) × ℝ => (1 - p.2 / l))).mul
      (hUc.comp ((continuous_const.add continuous_snd).prodMk
        ((hc Prod.fst continuous_fst).prodMk (hc Prod.snd continuous_snd))))
  have hts : ∀ s ∈ Icc 0 l, t + s ∈ Icc (0 : ℝ) (T + l) :=
    fun s hs => ⟨add_nonneg ht.1 hs.1, add_le_add ht.2 hs.2⟩
  have htl : ∀ s ∈ Icc 0 l, t + s ∈ Icc (-1 : ℝ) (T + 1) :=
    fun s hs => ⟨by linarith [(hts s hs).1], by linarith [(hts s hs).2]⟩
  have htO : ∀ s ∈ Icc 0 l, t + s ∈ Ioo (-1 : ℝ) (T + 1) :=
    fun s hs => ⟨by linarith [(hts s hs).1], by linarith [(hts s hs).2]⟩
  have hEQ (z z' : Phase) :
      e.ctx.primPQ Q N l t z z' = (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l, G (z, z') s := by
    unfold AvgCtx.primPQ
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hl0.le] at hs
    dsimp [G]
    rw [hU _ (hts s hs)]
  constructor
  · change Continuous (fun p : Phase × Phase => e.ctx.primPQ Q N l t p.1 p.2)
    simp_rw [hEQ]
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hGc 0 l).const_mul _
  · intro z
    obtain ⟨L, K, -, -, Cs, henv⟩ := capEnv_facts hD
    obtain ⟨hsh, -, -, -, -, hprob, hsc, hdiff, -⟩ := henv f φ N Kε hS
    have htI : t ∈ Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let Λ := Cs 1 * (N : ℝ) ^ (1 : ℝ)
    have hψ (s : ℝ) (hs : s ∈ Icc 0 l) :
        Measurable (score e.g (t+s)) ∧ ∀ z, ‖score e.g (t+s) z‖ ≤ Λ := by
      exact ⟨(pairtotal_score_continuous (hdiff _ (htO s hs))).measurable,
        fun z => le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hsc 1 one_pos _ (htl s hs) z)⟩
    have hUb : ∀ s ∈ Icc 0 l, ∀ a b, |U (t+s) a b| ≤ 8 * Λ * BQ := by
      intro s hs a b
      have := hprob _ (htl s hs)
      rw [← hU _ (hts s hs) a b]
      exact UQ_abs_le (vlasovMeasure e.g (t+s)) (hψ s hs).2 hQb a b
    have hU0 : ∀ s ∈ Icc 0 l, ∀ a, ∫ b, U (t+s) a b ∂(vlasovMeasure e.g (t+s)) = 0 := by
      intro s hs a
      have := hprob _ (htl s hs)
      simp_rw [← hU _ (hts s hs) a]
      exact UQ_integral_second _ _ _ (hψ s hs).1 (hψ s hs).2 hQc.measurable hQb a
    have : IsProbabilityMeasure (vlasovMeasure e.g t) := hprob t htI
    have hzero := pairtotal_weighted_centred hsh e.g (initialReference ϕ Cg W fin N)
      (fun _ _ => rfl) hl0 htI htl U hUc hUb hU0 (w := fun s => 1 - s / l) (by fun_prop) z
    change ∫ z', e.ctx.primPQ Q N l t z z' ∂(e.mu t) = 0
    simp_rw [hEQ]
    rw [integral_const_mul]
    change (N : ℝ)⁻¹ * (∫ z', (∫ s in (0 : ℝ)..l, (1 - s/l) *
      U (t+s) (e.sctx.pathAt t s z) (e.sctx.pathAt t s z')) ∂(vlasovMeasure e.g t)) = 0
    rw [hzero, mul_zero]

theorem wdRow_far_bound : PairDet fun N σ C e t => 0 < C ∧
    ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
      Measurable (Function.uncurry (wdRow_farP e N l t)) ∧
      (∀ z, ∫ z', wdRow_farP e N l t z z' ∂(e.mu t) = 0) ∧
      (∀ z z', |wdRow_farP e N l t z z'| ≤ C * lScale N ^ σ / (N * lScale N ^ (-(16 : ℝ)))) ∧
      (∀ z, ∫ z', (wdRow_farP e N l t z z') ^ 2 ∂(e.mu t) ≤
        C * lScale N ^ σ * tauLong e.β e.κ N / N^2) := by
  classical
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨Cm, Nm, hm⟩ := rowg_shell_facts ω T β c C₀ κ χ W n fin ϕ Cg hD (σ/4) (by positivity)
  obtain ⟨Cv, Nv, hv⟩ := rowg_visit_L1 ω T β c C₀ κ χ W n fin ϕ Cg hD (σ/4) (by positivity)
  obtain ⟨Cl, hCl, hlog⟩ := pg_log_le_lScale (show 0 < σ/2 by positivity)
  obtain ⟨Cq, hCq, hlogs⟩ := log_sq_le_lScale (σ := σ/2) (by positivity)
  obtain ⟨LQ, hLQ0, hLQ⟩ := shellKernelLong_lipschitz hD.profile C₀
  obtain ⟨L, K, -, -, Cs, henv⟩ := capEnv_facts hD
  let C := 25 * Cl * |Cm| + 50 * (|Cv| + 16) * |Cm| ^ 2 * Cq + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, max (max Nm Nv) 3, fun f φ N Kε hS hN t ht => ⟨hC, ?_⟩⟩
  intro l hl
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNm, hNv⟩, hN3⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hL : 0 < lScale N := pg_lScale_pos hN1
  let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩
  let J := wdRow_farShells e N
  let r (k : ℕ) := shellScaleLong β N k
  let b := lScale N ^ (-(16 : ℝ))
  let τ := tauLong β κ N
  let Λ := Cm * lScale N ^ (σ/4)
  have hb : 0 < b := Real.rpow_pos_of_pos hL _
  have hb1 : b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (lScale_one_le hN1) (by norm_num)
  obtain ⟨hl0, hlτ, hτ1⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  have hτ : 0 < τ := pg_tau_pos β κ hN1
  have hτlt : τ < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (Real.one_lt_rpow (by linarith : (1 : ℝ) < N) (by norm_num)) (by
      linarith [gammaExp_pos hD.β_mem.1 hD.κ_mem.1])
  obtain ⟨-, -, -, -, -, hprob, -, -, -⟩ := henv f φ N Kε hS
  have hμ : IsProbabilityMeasure (e.mu t) := hprob t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hCm, hm⟩ := hm f φ N Kε hS hNm t ht
  have hΛ : 0 ≤ Λ := mul_nonneg hCm (capAux_lScale_rpow_nonneg _ _)
  have hrr (k : ℕ) : 0 < r k := shellScaleLong_pos β hN1 k
  have hJ' {k} (hk : k ∈ J) : k ≤ shellCountLong β κ N :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
  have hJsub : J ⊆ wdRow_shells e N := Finset.filter_subset _ _
  have hJcnt : (J.card : ℝ) ≤ 5 * Cl * lScale N ^ (σ/2) := by
    have hcJ : (J.card : ℝ) ≤ (shellCountLong β κ N + 1 : ℕ) := by
      exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
    exact hcJ.trans ((pg_shellCount_le hD.β_mem hD.κ_mem hN3).trans
      ((mul_le_mul_of_nonneg_left (hlog N hN3) (by norm_num : (0 : ℝ) ≤ 5)).trans_eq (by ring)))
  have hrsum : ∑ k ∈ J, r k ≤ 8 * τ :=
    (Finset.sum_le_sum_of_subset_of_nonneg hJsub (fun k _ _ => (hrr k).le)).trans
      (shellScaleLong_sum_le hD.β_mem hD.κ_mem hN1)
  let P (k : ℕ) := e.ctx.primPQ (e.shellKernelLong N k) N l t
  have hkernel (k : ℕ) (hk : k ∈ J) :
      Continuous (fun p : Phase × Phase => P k p.1 p.2) ∧ ∀ z, ∫ z', P k z z' ∂(e.mu t) = 0 := by
    have hQl := hLQ e rfl hD.ω_mem N hN1 hS.kernel k
      (shellScaleLong_le_four_tau hD.β_mem hD.κ_mem hN1 (hJ' hk))
    have hQc := cap_continuous_of_lip (div_nonneg hLQ0 (pow_nonneg (hrr k).le 3)) hQl
    have hQb : ∀ x, ‖e.shellKernelLong N k x‖ ≤ 4 * (|C₀| + 1) / (r k)^2 := by
      intro x
      have hh := shellKernelLong_le e hD.profile hD.ω_mem hN1 hS.kernel k x
      by_cases hx : ‖x‖ ≤ 2 * r k
      · exact hh.1 hx
      · rw [hh.2 (not_le.mp hx), norm_zero]
        positivity
    exact wdRow_prim_struct hD hS e rfl hl0 (hlτ.trans_lt hτlt) ht _ hQc hQb
  have hP (k : ℕ) (hk : k ≤ shellCountLong β κ N) (z z' : Phase) :
      |P k z z'| ≤ min (Λ * e.shellVisit N k l t z z' / (N * (r k)^2))
        (Λ / (N * r k)) + Λ * l * r k / N := by
    have hpb : 0 ≤ l * |e.ctx.primBQ (e.shellKernelLong N k) N l t z z'| := by positivity
    exact (le_add_of_nonneg_right hpb).trans ((hm l hl z z').2.2 k hk).1
  have hPfar (k : ℕ) (hk : k ∈ J) (z z' : Phase) :
      |P k z z'| ≤ Λ / (N * b) + Λ * l * r k / N := by
    refine (hP k (hJ' hk) z z').trans (add_le_add_left ?_ _)
    have hbk : b < r k := not_le.mp (Finset.mem_filter.mp hk).2
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_left hΛ (by positivity)
      (mul_le_mul_of_nonneg_left hbk.le hNpos.le))
  have hPm : Measurable (Function.uncurry (wdRow_farP e N l t)) := by
    exact Finset.measurable_sum J fun k hk => (hkernel k hk).1.measurable
  have hSup (z z' : Phase) : |wdRow_farP e N l t z z'| ≤ C * lScale N ^ σ / (N * b) := by
    have hsum : (∑ k ∈ J, (Λ / (N * b) + Λ * l * r k / N)) =
        J.card * (Λ / (N * b)) + Λ * l * (∑ k ∈ J, r k) / N := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
    have h1 : (∑ k ∈ J, r k) ≤ J.card * (4 * τ) := by
      refine (Finset.sum_le_sum fun k hk => shellScaleLong_le_four_tau hD.β_mem hD.κ_mem hN1
        (hJ' hk)).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    have hlrb : l * (4 * τ) * b ≤ 4 := by
      have hlt : l ≤ 1 := hlτ.trans hτ1
      have hh := mul_le_mul hlt hτ1 hτ.le zero_le_one
      have hb' := mul_le_mul hh hb1 hb.le (by positivity)
      linarith
    have e1 : Λ * l * (J.card * (4 * τ)) / N ≤ 4 * (J.card * (Λ / (N*b))) := by
      have hNb : 0 < (N : ℝ)*b := by positivity
      have hh := mul_le_mul_of_nonneg_left hlrb (show 0 ≤ Λ * J.card by positivity)
      have ee : Λ * l * (J.card * (4 * τ)) / N =
          Λ * J.card * (l * (4 * τ) * b) / (N*b) := by field_simp
      rw [ee]
      exact (div_le_div_of_nonneg_right hh hNb.le).trans_eq (by ring)
    have e2 : (5 * Cl * lScale N ^ (σ/2)) * (Λ / (N*b)) * 5 ≤ C * lScale N ^ σ / (N*b) := by
      have hpow : lScale N ^ (σ/2) * lScale N ^ (σ/4) ≤ lScale N ^ σ := by
        rw [← Real.rpow_add hL]
        exact Real.rpow_le_rpow_of_exponent_le (lScale_one_le hN1) (by linarith)
      have hC' : 25 * Cl * Cm ≤ C := by
        dsimp [C]
        have h1 := mul_le_mul_of_nonneg_left (le_abs_self Cm) (show 0 ≤ 25 * Cl by positivity)
        have h2 : 0 ≤ 50 * (|Cv| + 16) * |Cm| ^ 2 * Cq := by positivity
        linarith
      have he : (5 * Cl * lScale N ^ (σ/2)) * (Λ / (N*b)) * 5 =
          ((5 * Cl * lScale N ^ (σ/2)) * (Cm * lScale N ^ (σ/4) * 5)) / (N*b) := by
        dsimp [Λ]; ring
      rw [he]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc (5 * Cl * lScale N ^ (σ/2)) * (Cm * lScale N ^ (σ/4) * 5) =
          (25 * Cl * Cm) * (lScale N ^ (σ/2) * lScale N ^ (σ/4)) := by ring
        _ ≤ C * lScale N ^ σ := mul_le_mul hC' hpow (by positivity) hC.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k hk => hPfar k hk z z').trans ?_)
    rw [hsum]
    have he := (mul_le_mul_of_nonneg_left h1 (show 0 ≤ Λ * l by positivity))
    have he' := div_le_div_of_nonneg_right he hNpos.le
    have hf := mul_le_mul_of_nonneg_right hJcnt (show 0 ≤ Λ / (N*b) by positivity)
    linarith
  refine ⟨hPm, ?_, hSup, ?_⟩
  · intro z
    unfold wdRow_farP
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun k hk => (hkernel k hk).2 z
    · intro k hk
      refine Integrable.of_bound ((hkernel k hk).1.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Λ / (N * b) + Λ * l * r k / N) (Filter.Eventually.of_forall fun z' => ?_)
      rw [Real.norm_eq_abs]
      exact hPfar k hk z z'
  · intro z
    let V (k : ℕ) (z' : Phase) := e.shellVisit N k l t z z'
    let R := Finset.range (shellCountLong β κ N + 1)
    have hK := shellCountLong_add_one_le hD.β_mem hD.κ_mem.1 hN3
    have hlog1 : 1 ≤ Real.log N := by
      rw [Real.le_log_iff_exp_le hNpos]
      linarith [Real.exp_one_lt_d9]
    have hV0 (k : ℕ) (z' : Phase) : 0 ≤ V k z' := (e.shellVisit_bounds N k hl0.le t z z').1
    have hVl (k : ℕ) (z' : Phase) : V k z' ≤ l := (e.shellVisit_bounds N k hl0.le t z z').2
    have hVm (k : ℕ) (hk : k ∈ R) : Measurable (V k) :=
      (hv f φ N Kε hS hNv t ht l hl k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) z).1
    have hVi (k : ℕ) (hk : k ∈ R) : ∫ z', V k z' ∂(e.mu t) ≤ |Cv| * l * r k ^ 3 := by
      have hint : Integrable (V k) (e.mu t) := Integrable.of_bound (hVm k hk).aestronglyMeasurable l
        (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hV0 k w)]; exact hVl k w)
      have hh := (hv f φ N Kε hS hNv t ht l hl k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) z).2
      have hle : Cv * l * r k ^ 3 ≤ |Cv| * l * r k ^ 3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hl0.le)
        (pow_nonneg (hrr k).le _)
      refine (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ |Cv| * l * r k ^ 3 from by have := hrr k; positivity)).mp ?_
      rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (hV0 k))]
      exact hh.trans (ENNReal.ofReal_le_ofReal hle)
    have hcore := (rowg_core (e.mu t) (shellCountLong β κ N + 1) (r := r) (V := V)
      hNpos hl0 hlτ hτ1 (by exact_mod_cast hK) hlog1 hΛ (abs_nonneg Cv) hrr
      (fun k hk => shellScaleLong_le_four_tau hD.β_mem hD.κ_mem hN1
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
      (shellScaleLong_sum_le hD.β_mem hD.κ_mem hN1) hV0 hVl hVm hVi).2.1
    let M (k : ℕ) (w : Phase) := min (Λ * V k w / (N * r k ^ 2)) (Λ / (N * r k)) + Λ * l * r k / N
    have hM0 (k : ℕ) (w : Phase) : 0 ≤ M k w := by
      have hk := hrr k
      have hv := hV0 k w
      dsimp [M]
      exact add_nonneg (le_min (by positivity) (by positivity)) (by positivity)
    have hΦ (w : Phase) : (wdRow_farP e N l t z w)^2 ≤ (∑ k ∈ R, M k w)^2 := by
      rw [← sq_abs (wdRow_farP e N l t z w)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k hk =>
        hP k (hJ' hk) z w).trans ?_)
      exact Finset.sum_le_sum_of_subset_of_nonneg hJsub (fun k _ _ => hM0 k w)
    have hint : Integrable (fun w => (wdRow_farP e N l t z w)^2) (e.mu t) := by
      refine Integrable.of_bound ((hPm.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
        ((C * lScale N ^ σ / (N*b))^2) (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hSup z w) 2
    have hh := (lintegral_mono fun w => ENNReal.ofReal_le_ofReal (hΦ w)).trans hcore
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun w => sq_nonneg _)] at hh
    have hβ : 0 ≤ 50 * (Λ*(Λ*|Cv|) + 16*Λ^2) * Real.log N ^ 2 * l / (N:ℝ)^2 := by positivity
    refine ((ENNReal.ofReal_le_ofReal_iff hβ).mp hh).trans ?_
    have hA : Λ ^ 2 = Cm ^ 2 * lScale N ^ (σ/2) := by
      dsimp [Λ]; rw [mul_pow, ← Real.rpow_mul_natCast hL.le]
      congr 1
      push_cast
      ring
    have hLL : lScale N ^ (σ/2) * lScale N ^ (σ/2) = lScale N ^ σ := by
      rw [← Real.rpow_add hL]; congr 1; ring
    calc 50 * (Λ * (Λ * |Cv|) + 16 * Λ ^ 2) * Real.log N ^ 2 * l / (N:ℝ)^2 =
        50 * (|Cv|+16) * (Cm^2 * lScale N ^ (σ/2)) * Real.log N ^ 2 * l / (N:ℝ)^2 := by rw [← hA]; ring
      _ ≤ 50 * (|Cv|+16) * (Cm^2 * lScale N ^ (σ/2)) *
          (Cq * lScale N ^ (σ/2)) * τ / (N:ℝ)^2 := by
        have hLq := hlogs N hN1
        gcongr
      _ = (50 * (|Cv|+16) * |Cm|^2 * Cq) * lScale N ^ σ * τ / (N:ℝ)^2 := by
        rw [← hLL, sq_abs]; ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hτ.le
        apply mul_le_mul_of_nonneg_right _ (capAux_lScale_rpow_nonneg _ _)
        dsimp [C]
        linarith [show 0 ≤ 25 * Cl * |Cm| by positivity]

theorem weight_row_sum_long : WeightRowSumStatement := by
  classical
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c₁, hc₁, hg⟩ := rowGood_exists_long ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨Ns, hscales⟩ := rabs_scales hD.β_mem hD.κ_mem
  refine ⟨c₁, hc₁, fun Cb hCb σ hσ => ?_⟩
  have hs : 0 < σ/2 := by positivity
  obtain ⟨Cg', hg⟩ := hg Cb hCb (σ/2) hs
  obtain ⟨_, Nsplit, hsplit⟩ := wdRow_split ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨Cn, Nnear, hnear⟩ := wdRow_near_bound ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨Cf, Nfar, hfar⟩ := wdRow_far_bound ω T β c C₀ κ χ W n fin ϕ Cg hD (σ/2) hs
  obtain ⟨L, K, -, -, Cs, henv⟩ := capEnv_facts hD
  refine ⟨Cg', fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨CgA, Nrow, hg⟩ := hg (A+1) (by linarith) C₁ C₂ hC₁
  let CA := 3 * |Cn| + Real.sqrt 3 *
    (Real.sqrt (2 * Cf * (A+5)) + 2/3 * Cf * (A+5)) + Cf * |CgA|
  refine ⟨CA, max (max Nsplit Nnear) (max (max Nfar Nrow) Ns), ?_⟩
  intro f φ N Kε hS hN t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNsplit, hNnear⟩, ⟨hNfar, hNrow⟩, hNs⟩ := hN
  obtain ⟨hN3, -, -, hlog, -, hp1⟩ := hscales N hNs
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < lScale N := pg_lScale_pos hN1
  let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩
  let μ := e.mu t
  let τ := tauLong β κ N
  let m := mLong β κ N
  let p := pLong β κ N
  let b := lScale N ^ (-(16 : ℝ))
  let D := D0Long κ N
  let Lh := lScale N ^ (σ/2)
  let Ls := lScale N ^ σ
  let X := ((N:ℝ) * cutoffScale β N)⁻¹ + b / ((N:ℝ) * r0Long β κ N ^ 2)
  let Tn := τ * b
  let Y := p * τ / N
  let Zb := p / ((N:ℝ)*b)
  let a := (A+4)*p
  let B := Cf * Lh / ((N:ℝ)*b)
  let Var := Cf * Lh * τ / (N:ℝ)^2
  let R := Real.sqrt 3 * (Real.sqrt (2 * ((N:ℝ) * Var) * (a + Real.log N)) +
    2/3 * B * (a + Real.log N))
  have hb : 0 < b := Real.rpow_pos_of_pos hL _
  have hτ : 0 < τ := pg_tau_pos β κ hN1
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hD0 : 0 < D := Real.rpow_pos_of_pos hL _
  have hLh : 0 < Lh := Real.rpow_pos_of_pos hL _
  have hLs : 0 < Ls := Real.rpow_pos_of_pos hL _
  have hLh1 : 1 ≤ Lh := Real.one_le_rpow (lScale_one_le hN1) hs.le
  have hLL : Lh * Lh = Ls := by dsimp [Lh, Ls]; rw [← Real.rpow_add hL]; congr 1; ring
  have hLmono : Lh ≤ Ls := Real.rpow_le_rpow_of_exponent_le (lScale_one_le hN1) (by linarith)
  have hX0 : 0 ≤ X := by
    have := capAux_cutoffScale_pos β hN1
    have : 0 < r0Long β κ N := Real.rpow_pos_of_pos (mul_pos hNpos hτ) _
    dsimp [X]; positivity
  have hTn : 0 ≤ Tn := by dsimp [Tn]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hZb : 0 ≤ Zb := by dsimp [Zb]; positivity
  obtain ⟨-, -, -, -, -, hprob, -, -, -⟩ := henv f φ N Kε hS
  have hμ : IsProbabilityMeasure μ := hprob t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hCn, hnear⟩ := hnear f φ N Kε hS hNnear t ht
  obtain ⟨hCf, hfar⟩ := hfar f φ N Kε hS hNfar t ht
  have hR : R ≤ (Real.sqrt 3 * (Real.sqrt (2 * Cf * (A+5)) + 2/3 * Cf * (A+5))) *
      Ls * (Real.sqrt Y + Zb) := by
    have haB : a + Real.log N ≤ (A+5)*p := by dsimp [a]; linarith
    have hQ : 2 * ((N:ℝ) * Var) * (a + Real.log N) ≤ 2 * Cf * (A+5) * (Lh * Y) := by
      have h := mul_le_mul_of_nonneg_left haB (show 0 ≤ 2 * ((N:ℝ) * Var) by dsimp [Var]; positivity)
      refine h.trans_eq ?_
      dsimp [Var,Y]; field_simp
    have hbeam : Real.sqrt (2 * ((N:ℝ) * Var) * (a + Real.log N)) ≤
        Real.sqrt (2 * Cf * (A+5)) * (Ls * Real.sqrt Y) := by
      refine (Real.sqrt_le_sqrt hQ).trans ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hLh.le]
      have hS : Real.sqrt Lh ≤ Lh := (Real.sqrt_le_iff.mpr ⟨hLh.le, by nlinarith⟩)
      gcongr
      exact hS.trans hLmono
    have hlinear : 2/3 * B * (a + Real.log N) ≤ 2/3 * Cf * (A+5) * (Ls * Zb) := by
      have h := mul_le_mul_of_nonneg_left haB (show 0 ≤ 2/3 * B by dsimp [B]; positivity)
      have he : 2/3 * B * ((A+5)*p) = 2/3 * Cf * (A+5) * (Lh * Zb) := by
        dsimp [B,Zb]; ring
      rw [he] at h
      exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLmono hZb) (by positivity))
    have h1 : 0 ≤ Real.sqrt (2 * Cf * (A+5)) * (Ls * Zb) := by positivity
    have h2 : 0 ≤ 2/3 * Cf * (A+5) * (Ls * Real.sqrt Y) := by positivity
    dsimp only [R]
    refine (mul_le_mul_of_nonneg_left (add_le_add hbeam hlinear) (Real.sqrt_nonneg _)).trans ?_
    have h4 : Real.sqrt (2 * Cf * (A+5)) * (Ls * Real.sqrt Y) + 2/3 * Cf * (A+5) * (Ls * Zb) ≤
        (Real.sqrt (2 * Cf * (A+5)) + 2/3 * Cf * (A+5)) * Ls * (Real.sqrt Y + Zb) := by linarith
    exact (mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)).trans_eq (by ring)
  let E (l : ℝ) : Set (Config N) :=
    {Z | ∃ i : Fin N, R ≤ |∑ j ∈ Finset.univ.erase i, wdRow_farP e N l t (Z i) (Z j)|}
  have hB (l : ℝ) (hl : l = m ∨ l = τ) : Measure.pi (fun _ : Fin N => μ) (E l) ≤
      ENNReal.ofReal (6 * Real.exp (-a)) := by
    obtain ⟨hMe, hcent, hsup, hvar⟩ := hfar l hl
    exact pi_row_union_signed μ hN1 (wdRow_farP e N l t) hMe B Var (by dsimp [B]; positivity)
      (by dsimp [Var]; positivity) hcent hsup hvar a (by dsimp [a]; positivity)
  have hExp : ENNReal.ofReal (6 * Real.exp (-a)) + ENNReal.ofReal (6 * Real.exp (-a)) ≤
      ENNReal.ofReal (Real.exp (-((A+1)*p))) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have he : Real.exp (-a) = Real.exp (-((A+1)*p)) * Real.exp (-(3*p)) := by
      dsimp [a]; rw [← Real.exp_add]; congr 1; ring
    have he3 : (12 : ℝ) ≤ Real.exp 3 := by
      have hh := Real.exp_one_gt_d9
      have e3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      rw [e3]; nlinarith [Real.exp_pos 1]
    have h4 : Real.exp (-(3*p)) ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith)
    have h5 : Real.exp (-3 : ℝ) * 12 ≤ 1 := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos 3)]; linarith
    rw [he]
    nlinarith [Real.exp_pos (-((A+1)*p)), Real.exp_pos (-(3*p))]
  have hFarEv := (measure_union_le (E m) (E τ)).trans
    ((add_le_add (hB m (Or.inl rfl)) (hB τ (Or.inr rfl))).trans hExp)
  have hG := hg f φ N Kε hS hNrow t ht
  unfold ParamExcLong at hG ⊢
  let EG : Set (Config N) := {Z | OccupationCondition β C₁ C₂ Z ∧
    ¬ ∃ G : Finset (Fin N), IsRowGoodLong e N t Z (σ/2) G ∧ (Gᶜ.card : ℝ) ≤ CgA * Lh * p}
  refine (measure_mono (?_ : _ ⊆ EG ∪ (E m ∪ E τ))).trans
    ((measure_union_le _ _).trans ((add_le_add hG hFarEv).trans (rabs_two_exp_le hp1)))
  intro z hz
  by_contra hb'
  have hzG : z ∉ EG := fun h => hb' (Or.inl h)
  have hzE : z ∉ E m ∪ E τ := fun h => hb' (Or.inr h)
  have hex : ∃ G : Finset (Fin N), IsRowGoodLong e N t z (σ/2) G ∧ (Gᶜ.card : ℝ) ≤ CgA * Lh * p := by
    by_contra hh
    exact hzG ⟨hz.1, hh⟩
  obtain ⟨G, hG', hGc⟩ := hex
  apply hz.2
  intro i hi l hl
  have hfarZ : |∑ j ∈ Finset.univ.erase i, wdRow_farP e N l t (z i) (z j)| ≤ R := by
    have hh : z ∉ E l := by
      rcases hl with rfl | rfl
      · exact fun hz => hzE (Or.inl hz)
      · exact fun hz => hzE (Or.inr hz)
    exact le_of_lt (lt_of_not_ge (fun hh' => hh ⟨i, hh'⟩))
  let J := (Finset.univ : Finset (Fin N)).erase i
  have hjN : (J.card : ℝ) ≤ N := by
    exact_mod_cast ((Finset.card_erase_le).trans_eq (by simp))
  have hbadcard : ((J \ G).card : ℝ) ≤ |CgA| * Lh * p := by
    have hs : J \ G ⊆ Gᶜ := fun j hj => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hj).2
    have hS : ((J \ G).card : ℝ) ≤ (Gᶜ.card : ℝ) := by exact_mod_cast Finset.card_le_card hs
    exact hS.trans (hGc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hLh.le) hp0.le))
  have hHi : ∑ j ∈ J, e.Hvis N t (z i) (z j) ≤ 2 * D := by
    refine le_of_lt (lt_of_le_of_lt ?_ (rowS_lt_of_weight_pos e hD.profile t z hD0 hi))
    unfold PairEnv.rowS
    refine Finset.sum_le_sum fun j hj => ?_
    exact le_add_of_nonneg_right (e.Zstar_nonneg hN1 t _ _)
  have hs := wdRow_stitch J G (e.weight N t z) (fun j => e.primP N l t (z i) (z j))
    (fun j => wdRow_nearP e N l t (z i) (z j)) (fun j => wdRow_farP e N l t (z i) (z j))
    (fun j => e.Hvis N t (z i) (z j)) (a := Cn * Ls * X) (b := Cn * Ls * Tn / N)
    (d := B) (B := R) (X := 2*D) (by positivity)
    (fun j _ => hD.profile.mem_Icc_fixedCore _)
    (fun j hj => weight_eq_one_of_rowGood e hD.profile t z (σ/2) hG' hD0 hj)
    hHi (fun j _ => hsplit f φ N Kε hS hNsplit t ht l hl _ _)
    (fun j _ => (hnear l hl _ _).trans_eq (by
      change Cn * Ls * (e.Hvis N t (z i) (z j) * X + Tn/N) = _
      ring))
    (fun j _ => (hfar l hl).2.2.1 _ _) hfarZ
  refine hs.trans ?_
  have hJterm : J.card * (Cn*Ls*Tn/N) ≤ Cn*Ls*Tn := by
    rw [← mul_div_assoc, div_le_iff₀ hNpos]
    nlinarith [mul_le_mul_of_nonneg_right hjN (show 0 ≤ Cn*Ls*Tn by positivity)]
  have hGterm : ((J \ G).card : ℝ) * B ≤ Cf * |CgA| * Ls * Zb := by
    refine (mul_le_mul_of_nonneg_right hbadcard (by dsimp [B]; positivity)).trans_eq ?_
    dsimp [B,Zb]; rw [← hLL]; ring
  let F := Real.sqrt 3 * (Real.sqrt (2 * Cf * (A+5)) + 2/3 * Cf * (A+5))
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hU : 0 ≤ D*X + Tn + Real.sqrt Y + Zb := by positivity
  have hEn : Cn * Ls * X * (2 * D) + Cn * Ls * Tn ≤
      (3 * |Cn|) * Ls * (D*X + Tn + Real.sqrt Y + Zb) := by
    rw [abs_of_nonneg hCn]
    calc Cn * Ls * X * (2*D) + Cn*Ls*Tn = Cn * Ls * (2*(D*X) + Tn) := by ring
      _ ≤ Cn * Ls * (3*(D*X + Tn + Real.sqrt Y + Zb)) := by
        gcongr
        linarith [show 0 ≤ D*X by positivity, Real.sqrt_nonneg Y]
      _ = _ := by ring
  have hEf : F * Ls * (Real.sqrt Y + Zb) ≤ F * Ls * (D*X + Tn + Real.sqrt Y + Zb) := by
    gcongr
    linarith [show 0 ≤ D*X by positivity]
  have hEg : Cf * |CgA| * Ls * Zb ≤ Cf * |CgA| * Ls * (D*X + Tn + Real.sqrt Y + Zb) := by
    gcongr
    linarith [show 0 ≤ D*X by positivity, Real.sqrt_nonneg Y]
  change _ ≤ CA * Ls * (D*X + Tn + Real.sqrt Y + Zb)
  change R ≤ F * Ls * (Real.sqrt Y + Zb) at hR
  rw [show CA = 3 * |Cn| + F + Cf * |CgA| by rfl]
  have hh := add_le_add (add_le_add hEn (hR.trans hEf)) (hGterm.trans hEg)
  have hh' := add_le_add_right (add_le_add_left hJterm (Cn * Ls * X * (2*D))) R
  linarith

/-- **The product of the two bounds is `≪ 1`** (leaf, risk L; rev3 L1250-1252): for
`β ∈ [1/2, 14/25]`, `κ ∈ (0, 10^{-5})` there are `c > 0`, `C` with
`wdX1 · wdX3 ≤ C L^{-c}` for `N ≥ 2`.
Informal proof: with `L = N^{1/42}`, `ε = L^{-(21+y)}`, `m = L^{-e}`, `τ = L^{-γ}`,
`r_0 = L^{-(42-γ)/2}`, `D_0 = L^{κ/4}`, `p = L^a`, `M_1 = L^{max(a_*,2y)}`, `b = L^{-16}`, both are
finite sums of powers of `L`. The three exponents of `wdX1` are at most
`B = 21 - a₀/2 - κ`, while the five exponents of `wdX3` are at most `-B - κ/2`.
The inequality `2y ≤ a₀` controls the critical term at `y = 7/3`, and the positive `κ`
gives a strict gap. The product is bounded by `15 L^{-κ/2}`. -/
theorem wd_exponent_gap {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) :
    ∃ c C : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → wdX1 β κ N * wdX3 β κ N ≤ C * lScale N ^ (-c) := by
  refine ⟨κ / 2, 15, by linarith [hκ.1], ?_⟩
  intro N hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let L := lScale N
  have hL1 : 1 ≤ L := by
    unfold L lScale
    exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hpow {x z : ℝ} (h : x ≤ z) : L ^ x ≤ L ^ z :=
    Real.rpow_le_rpow_of_exponent_le hL1 h
  have hNL : (N : ℝ) = L ^ (42 : ℝ) := by
    unfold L lScale
    rw [← Real.rpow_mul hn.le]
    norm_num
  have hε : cutoffScale β N = L ^ (-(42 * β)) := by
    unfold L lScale cutoffScale
    rw [← Real.rpow_mul hn.le]
    congr 1
    ring
  let y := yExp β
  let A := aZero β
  let M := max (aStar β) (2 * y)
  let e := eExp β κ
  let g := gammaExp β κ
  let a := aExp β κ
  let B := 21 - A / 2 - κ
  have hε' : cutoffScale β N = L ^ (-(21 + y)) := by
    rw [hε]
    congr 1
    unfold y yExp
    ring
  have hm : mLong β κ N = L ^ (-e) := rfl
  have ht : tauLong β κ N = L ^ (-g) := rfl
  have hp : pLong β κ N = L ^ a := rfl
  have hM : M1Long β N = L ^ M := rfl
  have hD : D0Long κ N = L ^ (κ / 4) := rfl
  have hr : r0Long β κ N = L ^ ((42 - g) * (-(1 / 2 : ℝ))) := by
    unfold r0Long
    rw [hNL, ht, ← Real.rpow_add hL, ← Real.rpow_mul hL.le]
    congr 1
  have hr2 : r0Long β κ N ^ 2 = L ^ (g - 42) := by
    rw [hr, ← Real.rpow_mul_natCast hL.le]
    congr 1
    push_cast
    ring
  have h1 : wdX1 β κ N =
      L ^ e + L ^ (-e + M + 21 + y) + L ^ (21 + M - 3 * g / 2) := by
    rw [wdX1, hm, hM, hε', ht, hr]
    simp only [← Real.rpow_add hL, ← Real.rpow_sub hL, ← Real.rpow_neg hL.le]
    rw [neg_neg, show -e + M - (-(21 + y)) = -e + M + 21 + y by ring,
      show -g + M - (42 - g) * (-(1 / 2 : ℝ)) = 21 + M - 3 * g / 2 by ring]
  have h2 : wdX3 β κ N =
      L ^ (κ / 4 + y - 21) + L ^ (κ / 4 - 16 - g) + L ^ (-16 - g) +
        L ^ ((κ - 42) / 2) + L ^ (a - 26) := by
    rw [wdX3, hD, hε', ht, hp, hr2, hNL, mul_add]
    change L ^ (κ / 4) * (L ^ (42 : ℝ) * L ^ (-(21 + y)))⁻¹ +
      L ^ (κ / 4) * (L ^ (-16 : ℝ) / (L ^ (42 : ℝ) * L ^ (g - 42))) +
      L ^ (-g) * L ^ (-16 : ℝ) + Real.sqrt (L ^ a * L ^ (-g) / L ^ (42 : ℝ)) +
      L ^ a / (L ^ (42 : ℝ) * L ^ (-16 : ℝ)) = _
    simp only [← Real.rpow_add hL, ← Real.rpow_sub hL, ← Real.rpow_neg hL.le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]
    have hag : a - g = κ := by unfold a g aExp gammaExp; ring
    rw [show κ / 4 + -(42 + -(21 + y)) = κ / 4 + y - 21 by ring,
      show κ / 4 + (-16 - (42 + (g - 42))) = κ / 4 - 16 - g by ring,
      show -g + -16 = -16 - g by ring,
      show (a + -g - 42) * (1 / 2 : ℝ) = (κ - 42) / 2 by linarith,
      show a - (42 + -16) = a - 26 by ring]
  have hy : 0 ≤ y ∧ y ≤ 252 / 100 := yExp_mem_Icc hβ
  have h2y : 2 * y ≤ A := by
    unfold A aZero
    rcases le_total y (7 / 3) with h | h
    · apply le_max_of_le_left
      change 2 * y ≤ (42 + 4 * y) / 11
      linarith
    · apply le_max_of_le_right
      change 2 * y ≤ (29 * y - 21) / 10
      linarith
  have hMA : M ≤ A :=
    max_le (by unfold A aZero; exact le_max_left _ _) h2y
  have hA : 42 / 11 ≤ A ∧ A ≤ 53 / 10 := by
    change 42 / 11 ≤ max ((42 + 4 * y) / 11) ((29 * y - 21) / 10) ∧
      max ((42 + 4 * y) / 11) ((29 * y - 21) / 10) ≤ 53 / 10
    exact ⟨le_max_of_le_left (by linarith [hy.1]), max_le (by linarith [hy.2]) (by linarith [hy.2])⟩
  have he1 : e ≤ B := by
    change max (21 - 3 * ((42 + 4 * y) / 11) / 2) ((21 + 3 * y) / 2) + 12 * κ ≤
      21 - A / 2 - κ
    rw [max_def]
    split <;> linarith [hy.1, hy.2, hA.2, hκ.2]
  have he2 : -e + M + 21 + y ≤ B := by
    have helo : (21 + 3 * y) / 2 + 12 * κ ≤ e := by
      change (21 + 3 * y) / 2 + 12 * κ ≤
        max (21 - 3 * aStar β / 2) ((21 + 3 * y) / 2) + 12 * κ
      exact add_le_add (le_max_right _ _) le_rfl
    dsimp [B]
    linarith [hy.1, hA.2, hκ.1]
  have he3 : 21 + M - 3 * g / 2 ≤ B := by
    change 21 + M - 3 * (A + 9 * κ) / 2 ≤ 21 - A / 2 - κ
    linarith [hκ.1]
  let E := -B - κ / 2
  have hf1 : κ / 4 + y - 21 ≤ E := by dsimp [E, B]; linarith [hκ.1]
  have hf2 : κ / 4 - 16 - g ≤ E := by
    change κ / 4 - 16 - (A + 9 * κ) ≤ -(21 - A / 2 - κ) - κ / 2
    linarith [hA.1, hκ.1]
  have hf3 : -16 - g ≤ E := by linarith [hκ.1]
  have hf4 : (κ - 42) / 2 ≤ E := by dsimp [E, B]; linarith [hA.1]
  have hf5 : a - 26 ≤ E := by
    change A + 10 * κ - 26 ≤ -(21 - A / 2 - κ) - κ / 2
    linarith [hA.2, hκ.2]
  have hx : wdX1 β κ N ≤ 3 * L ^ B := by
    rw [h1]
    linarith [hpow he1, hpow he2, hpow he3]
  have hz : wdX3 β κ N ≤ 5 * L ^ E := by
    rw [h2]
    linarith [hpow hf1, hpow hf2, hpow hf3, hpow hf4, hpow hf5]
  calc
    wdX1 β κ N * wdX3 β κ N ≤ (3 * L ^ B) * (5 * L ^ E) :=
      mul_le_mul hx hz (wdX3_nonneg β κ N) (by positivity)
    _ = 15 * lScale N ^ (-(κ / 2)) := by
      rw [show (3 * L ^ B) * (5 * L ^ E) = 15 * (L ^ B * L ^ E) by ring,
        ← Real.rpow_add hL, show B + E = -(κ / 2) by dsimp [E]; ring]

/-- `w_i ∈ {0, 1}` implies `\dot w_i = 0` (rev3 L1252-1253, "`w_i = 0` implies `\dot w_i = 0`
almost everywhere"): since `0 ≤ χ ≤ 1`, the point `(t, Z̃)` is a global extremum of
`(s, Y) ↦ w_i(s, Y)`, so the Fréchet derivative vanishes there (`IsLocalMin.fderiv_eq_zero`); this
holds at every point, not only almost everywhere. -/
theorem PairEnv.wdLeaf_DNew_weight_eq_zero (e : PairEnv) (hχ : IsCutoffProfile e.χ) {N : ℕ}
    (t : ℝ) (Zn : Config N) (ev : Fin N → Pos) (i : Fin N)
    (h : e.weight N t Zn i = 0 ∨ e.weight N t Zn i = 1) :
    e.DNew N (fun s Y => e.weight N s Y i) t Zn ev = 0 := by
  have hb : ∀ s (Y : Config N), 0 ≤ e.weight N s Y i ∧ e.weight N s Y i ≤ 1 := fun s Y =>
    hχ.mem_Icc_fixedCore _
  show fderiv ℝ (fun q : ℝ × Config N => e.weight N q.1 q.2 i) (t, Zn)
    (1, e.shiftedVel N t Zn ev) = 0
  rcases h with h | h
  · have hm : IsLocalMin (fun q : ℝ × Config N => e.weight N q.1 q.2 i) (t, Zn) :=
      Filter.Eventually.of_forall fun q => by
        show e.weight N t Zn i ≤ e.weight N q.1 q.2 i
        rw [h]
        exact (hb q.1 q.2).1
    rw [hm.fderiv_eq_zero]
    rfl
  · have hm : IsLocalMax (fun q : ℝ × Config N => e.weight N q.1 q.2 i) (t, Zn) :=
      Filter.Eventually.of_forall fun q => by
        show e.weight N q.1 q.2 i ≤ e.weight N t Zn i
        rw [h]
        exact (hb q.1 q.2).2
    rw [hm.fderiv_eq_zero]
    rfl

/-- `K^τ` of the environment is odd (as `PairEnv.comm_Ktau_neg`, which lives downstream). -/
theorem PairEnv.wdLeaf_Ktau_neg (e : PairEnv) {ε C₀ : ℝ} (hK : IsCutoffKernel e.ω ε C₀ e.Kε)
    (N : ℕ) (x : Pos) : e.Ktau N (-x) = -e.Ktau N x := by
  unfold PairEnv.Ktau PairEnv.Kcut kernelCut
  rw [norm_neg, hK.odd x, smul_neg]

/-- `P^l` of the environment is symmetric (`K_ε` odd; as `PairEnv.comm_primP_symm`, which lives
downstream). -/
theorem PairEnv.wdLeaf_primP_symm (e : PairEnv) {ε C₀ : ℝ} (hK : IsCutoffKernel e.ω ε C₀ e.Kε)
    (N : ℕ) (l t : ℝ) (a b : Phase) : e.primP N l t a b = e.primP N l t b a := by
  unfold PairEnv.primP AvgCtx.primPQ
  congr 1
  refine intervalIntegral.integral_congr (fun s _ => ?_)
  simp only [AvgCtx.Ukernel]
  rw [UQ_symm_odd _ _ _ (e.wdLeaf_Ktau_neg hK N)]

end CoulombCutoff

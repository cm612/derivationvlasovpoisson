module

public import CoulombCutoff.Long.S4Pair.Active
public import CoulombCutoff.Long.S4Pair.Each
public import CoulombCutoff.Short.S4Average.WeightDerivAux3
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

open MeasureTheory Set Filter Topology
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
  refine ⟨C, N₀, fun f φ N Kε ob hS hN t ht l hl z z' => ?_⟩
  rw [(h f φ N Kε ob hS hN t ht l hl z z').1]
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
  refine ⟨C, max (max Nz Np) (max (max Nc Nv) 3), fun f φ N Kε ob hS hN t ht =>
    ⟨by dsimp [C]; positivity, ?_⟩⟩
  intro l hl z z'
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNz, hNp⟩, ⟨hNc, hNv⟩, hN3⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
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
      have hh := hc f φ N Kε ob hS hNc t ht l hl k hk' z z'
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
        have hvisit := (hv f φ N Kε ob hS hNv t ht).1 z z' (2*r)
          (by linarith) (by linarith) ⟨s, ⟨hs.1, hs.2.trans hlτ⟩, hs'⟩
        have hvisit' : min 1 (r₀ ^ 2 / (2 * r) ^ 2) / angleBr (z.2 - z'.2) ≤ |Cv| * H :=
          hvisit.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hH)
        have hkcap := hp f φ N Kε ob hS hNp t ht l hl k hk' z z'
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
        have hzero : U = 0 := (hz f φ N Kε ob hS hNz t ht l hl k hk' z z' hvis).1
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
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩) {l : ℝ} (hl0 : 0 ≤ l)
    (hl1 : l < 1) (Q : Pos → Pos) (hτc : Continuous Q) {BK : ℝ} (hτb : ∀ x, ‖Q x‖ ≤ BK) :
    ∃ U : ℝ → Phase → Phase → ℝ, Continuous (fun p : ℝ × Phase × Phase => U p.1 p.2.1 p.2.2) ∧
      ∀ σ ∈ Icc (0 : ℝ) (T + l), ∀ a b, e.ctx.Ukernel Q σ a b = U σ a b := by
  subst he
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set e : PairEnv := ⟨ω, β, κ, χ, f, g, φ, Kε, ob⟩ with he
  have hT := hD.T_pos
  have hω' : ω = 1 ∨ ω = -1 := by
    have := hD.ω_mem
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  obtain ⟨Cr, Cσ, Csα, hRD⟩ := referenceDensity_bounds hD.ω_mem hD.T_pos hD.datum hD.mollifier
    hD.moll_const
  obtain ⟨-, -, hbt⟩ := hRD f hS.sol hS.init φ hS.char N hS.two_le
  obtain ⟨_, _, -, -, Cs, hEnv⟩ := capEnv_facts hD
  obtain ⟨-, -, -, -, -, -, hψb, hψd, -⟩ := hEnv f φ N Kε ob hS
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
  have hB : ∀ s ∈ Icc (-1 : ℝ) (T + 1), ∀ z, ‖e.ψ s z‖ ≤ Cs 1 * (N : ℝ) ^ (1 : ℝ) :=
    fun s hs z =>
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hψb 1 one_pos s hs z)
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
  set h : ℝ → Phase → Phase → ℝ := fun s x y => hQ (e.ψ (cl s)) Q x y with hh
  set ζ : ℝ → Phase → Phase := fun s w => φ (cl s) 0 w with hζ
  have hψc : Continuous fun p : ℝ × Phase => e.ψ (cl p.1) p.2 := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have h1 := (hψd (cl p.1) (hclm p.1) p.2).continuousAt
    exact h1.comp (f := fun p : ℝ × Phase => ((cl p.1, p.2) : ℝ × Phase))
      ((hclc.comp continuous_fst).prodMk continuous_snd).continuousAt
  have hc : Continuous fun p : ℝ × Phase × Phase => h p.1 p.2.1 p.2.2 := by
    simp only [hh, hQ]
    have h1 : Continuous fun p : ℝ × Phase × Phase => e.ψ (cl p.1) p.2.1 :=
      hψc.comp (f := fun p : ℝ × Phase × Phase => ((p.1, p.2.1) : ℝ × Phase)) (by fun_prop)
    have h2 : Continuous fun p : ℝ × Phase × Phase => e.ψ (cl p.1) p.2.2 :=
      hψc.comp (f := fun p : ℝ × Phase × Phase => ((p.1, p.2.2) : ℝ × Phase)) (by fun_prop)
    exact (h1.sub h2).inner (hτc.comp ((continuous_fst.comp (continuous_fst.comp
      continuous_snd)).sub (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  have hζc : Continuous fun p : ℝ × Phase => ζ p.1 p.2 :=
    hφc.comp (f := fun p : ℝ × Phase => ((cl p.1, 0, p.2) : ℝ × ℝ × Phase))
      ((hclc.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
  have hhb : ∀ s x y, |h s x y| ≤
      (Cs 1 * (N : ℝ) ^ (1 : ℝ) + Cs 1 * (N : ℝ) ^ (1 : ℝ)) * BK :=
    fun s x y => abs_hQ_le _ _ (hB (cl s) (Ioo_subset_Icc_self (hclm s))) hτb x y
  refine ⟨Wabs (vlasovMeasure g 0) h ζ, Wabs_continuous (vlasovMeasure g 0) h ζ hc hζc hhb, ?_⟩
  intro u hu x y
  have hcu : cl u = u := hcl_eq u hu
  have huI : u ∈ Ioo (-1 : ℝ) (T + 1) := hcu ▸ hclm u
  have hψu : Continuous (e.ψ u) := continuous_iff_continuousAt.2 fun w =>
    (hψd u huI w).continuousAt.comp (f := fun w : Phase => ((u, w) : ℝ × Phase))
      (continuous_const.prodMk continuous_id).continuousAt
  have hpc : Continuous (φ u 0) :=
    hφc.comp (f := fun w : Phase => ((u, 0, w) : ℝ × ℝ × Phase))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hcontr : Continuous fun p : Phase × Phase => hQ (e.ψ u) Q p.1 p.2 := by
    unfold hQ
    exact ((hψu.comp continuous_fst).sub (hψu.comp continuous_snd)).inner
      (hτc.comp ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)))
  have hm : Measurable fun p : Phase × Phase => hQ (e.ψ u) Q p.1 p.2 :=
    hcontr.measurable
  show UQ (vlasovMeasure g u) (e.ψ u) Q x y = Wabs (vlasovMeasure g 0) h ζ u x y
  unfold UQ projFirst projSecond Wabs
  simp only [hh, hζ, hcu]
  rw [← hmap u]
  have e1 : ∀ F : Phase → ℝ, AEStronglyMeasurable F ((vlasovMeasure g 0).map (φ u 0)) →
      ∫ w, F w ∂((vlasovMeasure g 0).map (φ u 0)) = ∫ w, F (φ u 0 w) ∂(vlasovMeasure g 0) :=
    fun F hF => integral_map hpc.aemeasurable hF
  have m1 : AEStronglyMeasurable (fun w => hQ (e.ψ u) Q w y)
      ((vlasovMeasure g 0).map (φ u 0)) :=
    (hcontr.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have m2 : AEStronglyMeasurable (fun w => hQ (e.ψ u) Q x w)
      ((vlasovMeasure g 0).map (φ u 0)) :=
    (hcontr.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have m3 : AEStronglyMeasurable (fun w => ∫ w', hQ (e.ψ u) Q w w'
      ∂((vlasovMeasure g 0).map (φ u 0))) ((vlasovMeasure g 0).map (φ u 0)) := by
    have := hm.stronglyMeasurable.integral_prod_right' (ν := (vlasovMeasure g 0).map (φ u 0))
    exact this.aestronglyMeasurable
  have e4 : ∀ w, ∫ w', hQ (e.ψ u) Q (φ u 0 w) w'
      ∂((vlasovMeasure g 0).map (φ u 0)) =
      ∫ w', hQ (e.ψ u) Q (φ u 0 w) (φ u 0 w') ∂(vlasovMeasure g 0) := fun w =>
    e1 (fun w' => hQ (e.ψ u) Q (φ u 0 w) w')
      ((hcontr.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  rw [e1 _ m1, e1 _ m2, e1 _ m3]
  simp only [e4]

/-- For an arbitrary bounded continuous kernel, the long-reference primitive is continuous and has mean zero in each sampled row. -/
theorem wdRow_prim_struct {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos} {ob : PairObs}
    (hS : PairSolObs ω T β c C₀ fin f φ N Kε ob) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩) {l t : ℝ}
    (hl0 : 0 < l) (hl1 : l < 1) (ht : t ∈ Icc (0 : ℝ) T)
    (Q : Pos → Pos) (hQc : Continuous Q) {BQ : ℝ} (hQb : ∀ x, ‖Q x‖ ≤ BQ) :
    Continuous (fun p : Phase × Phase => e.ctx.primPQ Q N l t p.1 p.2) ∧
      ∀ z, ∫ z', e.ctx.primPQ Q N l t z z' ∂(e.mu t) = 0 := by
  obtain ⟨U, hUc, hU⟩ := wdRow_Ukernel_rep hD hS e he hl0.le hl1 Q hQc hQb
  have hφc := e.measAux_continuous_φ hD hS he
  subst e
  let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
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
    obtain ⟨hsh, -, -, -, -, hprob, hsc, hdiff, -⟩ := henv f φ N Kε ob hS
    have htI : t ∈ Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let Λ := Cs 1 * (N : ℝ) ^ (1 : ℝ)
    have hψ (s : ℝ) (hs : s ∈ Icc 0 l) :
        Measurable (e.ψ (t+s)) ∧ ∀ z, ‖e.ψ (t+s) z‖ ≤ Λ := by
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
  refine ⟨C, max (max Nm Nv) 3, fun f φ N Kε ob hS hN t ht => ⟨hC, ?_⟩⟩
  intro l hl
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNm, hNv⟩, hN3⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hL : 0 < lScale N := pg_lScale_pos hN1
  let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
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
  obtain ⟨-, -, -, -, -, hprob, -, -, -⟩ := henv f φ N Kε ob hS
  have hμ : IsProbabilityMeasure (e.mu t) := hprob t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hCm, hm⟩ := hm f φ N Kε ob hS hNm t ht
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
      (hv f φ N Kε ob hS hNv t ht l hl k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) z).1
    have hVi (k : ℕ) (hk : k ∈ R) : ∫ z', V k z' ∂(e.mu t) ≤ |Cv| * l * r k ^ 3 := by
      have hint : Integrable (V k) (e.mu t) := Integrable.of_bound (hVm k hk).aestronglyMeasurable l
        (Filter.Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (hV0 k w)]; exact hVl k w)
      have hh := (hv f φ N Kε ob hS hNv t ht l hl k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) z).2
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
  intro f φ N Kε ob hS hN t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNsplit, hNnear⟩, ⟨hNfar, hNrow⟩, hNs⟩ := hN
  obtain ⟨hN3, -, -, hlog, -, hp1⟩ := hscales N hNs
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < lScale N := pg_lScale_pos hN1
  let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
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
  obtain ⟨-, -, -, -, -, hprob, -, -, -⟩ := henv f φ N Kε ob hS
  have hμ : IsProbabilityMeasure μ := hprob t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hCn, hnear⟩ := hnear f φ N Kε ob hS hNnear t ht
  obtain ⟨hCf, hfar⟩ := hfar f φ N Kε ob hS hNfar t ht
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
  have hG := hg f φ N Kε ob hS hNrow t ht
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
    hHi (fun j _ => hsplit f φ N Kε ob hS hNsplit t ht l hl _ _)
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

/-- Derivative of the inverse-square kernel in the long occupation weight. -/
noncomputable def longInvSqD (r : ℝ) (x v : Pos) : ℝ :=
  -(2 * inner ℝ x v) / (r ^ 2 + ‖x‖ ^ 2) ^ 2

/-- Chain rule for the inverse-square kernel in the long occupation weight. -/
theorem hasDerivAt_longInvSq {r : ℝ} (hr : 0 < r) {x : ℝ → Pos} {v : Pos} {t : ℝ}
    (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => (r ^ 2 + ‖x s‖ ^ 2)⁻¹) (longInvSqD r (x t) v) t := by
  have hd : HasDerivAt (fun s => r ^ 2 + ‖x s‖ ^ 2) (2 * inner ℝ (x t) v) t :=
    (hx.norm_sq).const_add _
  exact hd.inv (by positivity)

/-- The relative cost of differentiating the inverse-square kernel is at most `‖v‖/r`. -/
theorem abs_longInvSqD_le {r : ℝ} (hr : 0 < r) (x v : Pos) :
    |longInvSqD r x v| ≤ ‖v‖ / r * (r ^ 2 + ‖x‖ ^ 2)⁻¹ := by
  let den := r ^ 2 + ‖x‖ ^ 2
  have hp : 0 < den := by dsimp [den]; positivity
  have hx : 2 * r * ‖x‖ ≤ den := by dsimp [den]; nlinarith [sq_nonneg (r - ‖x‖)]
  have hi := abs_real_inner_le_norm x v
  change |-(2 * inner ℝ x v) / den ^ 2| ≤ ‖v‖ / r * den⁻¹
  rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_pos (sq_pos_of_pos hp), ← div_eq_mul_inv, div_div, div_le_div_iff₀ (sq_pos_of_pos hp) (mul_pos hr hp)]
  have h1 := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2 * r * den by positivity)
  have h2 := mul_le_mul_of_nonneg_right hx (show 0 ≤ ‖v‖ * den by positivity)
  nlinarith

/-- Differentiation under a fixed exponential window with a local uniform integrand derivative
bound. The function (F) is not required to be globally uniformly differentiable. -/
theorem longWindow_hasDerivAt {F F' : ℝ → ℝ → ℝ} {l W δ M : ℝ} (hl : 0 < l)
    (hW : 0 ≤ W) (hδ : 0 < δ)
    (hF : ∀ t, Continuous (F t))
    (hFc' : ContinuousOn (F' 0) (Icc (-W) W))
    (hD : ∀ s ∈ Icc (-W) W, ∀ t ∈ Ioo (-δ) δ,
      HasDerivAt (fun u => F u s) (F' t s) t)
    (hB : ∀ s ∈ Icc (-W) W, ∀ t ∈ Ioo (-δ) δ, ‖F' t s‖ ≤ M) :
    HasDerivAt
      (fun t => ∫ s in (-W)..W, Real.exp (-|s| / l) * F t s)
      (∫ s in (-W)..W, Real.exp (-|s| / l) * F' 0 s) 0 := by
  have hwc : Continuous (fun s : ℝ => Real.exp (-|s| / l)) := by fun_prop
  have hsub : uIoc (-W) W ⊆ Icc (-W) W := by
    rw [uIoc_of_le (by linarith)]
    exact Ioc_subset_Icc_self
  have hFc : ∀ t, Continuous (fun s => Real.exp (-|s| / l) * F t s) :=
    fun t => hwc.mul (hF t)
  have hF'c : ContinuousOn (fun s => Real.exp (-|s| / l) * F' 0 s) (uIoc (-W) W) :=
    (hwc.continuousOn.mul hFc').mono hsub
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := -W) (b := W) (x₀ := (0 : ℝ)) (bound := fun _ => M)
    (Ioo_mem_nhds (by linarith) hδ)
    (Eventually.of_forall fun t => (hFc t).aestronglyMeasurable)
    ((hFc 0).intervalIntegrable _ _)
    (hF'c.aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun s hs t ht => ?_)
    intervalIntegrable_const
    (Eventually.of_forall fun s hs t ht =>
      (hD s (hsub hs) t ht).const_mul (Real.exp (-|s| / l)))).2
  calc ‖Real.exp (-|s| / l) * F' t s‖
      = Real.exp (-|s| / l) * ‖F' t s‖ := by rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ ≤ 1 * ‖F' t s‖ :=
      mul_le_mul_of_nonneg_right
        (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (abs_nonneg _)) hl.le))
        (norm_nonneg _)
    _ ≤ M := by rw [one_mul]; exact hB s (hsub hs) t ht

/-- In a translated occupation window the transport term costs `l⁻¹` times the
occupation itself plus an exponentially small endpoint term. The relative pointwise
bound `B * g` for the extra drift costs only `B` times occupation. -/
theorem longWindow_abs_deriv_le {g g' b : ℝ → ℝ} {l W M B : ℝ}
    (hl : 0 < l) (hW : 0 ≤ W) (hg : ∀ s ∈ Icc (-W) W, HasDerivAt g (g' s) s)
    (hg' : ContinuousOn g' (Icc (-W) W)) (hb : ContinuousOn b (Icc (-W) W))
    (h0 : ∀ s ∈ Icc (-W) W, 0 ≤ g s) (hM : ∀ s ∈ Icc (-W) W, g s ≤ M)
    (hB : ∀ s ∈ Icc (-W) W, |b s| ≤ B * g s) :
    |∫ s in (-W)..W, Real.exp (-|s| / l) * (g' s + b s)| ≤
      M * Real.exp (-W / l) + (l⁻¹ + B) * ∫ s in (-W)..W, Real.exp (-|s| / l) * g s := by
  let w : ℝ → ℝ := fun s => Real.exp (-|s| / l)
  have hw : Continuous w := by unfold w; fun_prop
  have hgc : ContinuousOn g (Icc (-W) W) := fun s hs => (hg s hs).continuousAt.continuousWithinAt
  have hneg : -W ≤ W := by linarith
  have hi {k : ℝ → ℝ} (hk : ContinuousOn k (Icc (-W) W)) : IntervalIntegrable k volume (-W) W :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hneg])
  have hbd : |∫ s in (-W)..W, w s * b s| ≤ B * ∫ s in (-W)..W, w s * g s := by
    rw [← intervalIntegral.integral_const_mul]
    have hPoint : ∀ s ∈ Icc (-W) W, ‖w s * b s‖ ≤ B * (w s * g s) := by
      intro s hs
      rw [norm_mul, Real.norm_eq_abs (w s), abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
      calc w s * |b s| ≤ w s * (B * g s) :=
        mul_le_mul_of_nonneg_left (hB _ hs) (Real.exp_pos _).le
        _ = _ := by ring
    have hi' : IntervalIntegrable (fun s => B * (w s * g s)) volume (-W) W :=
      (hi (show ContinuousOn (fun s => w s * g s) (Icc (-W) W) from hw.continuousOn.mul hgc)).const_mul _
    have := intervalIntegral.norm_integral_le_of_norm_le (f := fun s => w s * b s) hneg
      (Eventually.of_forall fun s hs => hPoint s (Ioc_subset_Icc_self hs)) hi'
    simpa only [Real.norm_eq_abs] using this
  change |∫ s in (-W)..W, w s * (g' s + b s)| ≤
    M * Real.exp (-W / l) + (l⁻¹ + B) * ∫ s in (-W)..W, w s * g s
  have hI₁ : IntervalIntegrable (fun s => w s * g' s) volume (-W) W :=
    hi (hw.continuousOn.mul hg')
  have hI₂ : IntervalIntegrable (fun s => w s * b s) volume (-W) W :=
    hi (hw.continuousOn.mul hb)
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add hI₁ hI₂]
  refine (abs_add_le _ _).trans ?_
  have hA := abs_integral_exp_mul_deriv_le hl hW hg hg' h0 hM
  change |∫ s in (-W)..W, w s * g' s| ≤
    M * Real.exp (-W / l) + l⁻¹ * ∫ s in (-W)..W, w s * g s at hA
  linarith [add_le_add hA hbd]

/-- The configuration affine path corresponding to the directional derivative `DNew`. -/
noncomputable def PairEnv.wdAffine (e : PairEnv) {N : ℕ} (t : ℝ) (Z : Config N)
    (ev : Fin N → Pos) (s : ℝ) : Config N :=
  Z + s • e.shiftedVel N t Z ev

/-- Turn relative bounds on the long visibility-pair derivatives into a bound for one weight.
The endpoint error is paid once per label; all relative derivative errors are paid only over the
row mass, which is at most `2 D₀` where the weight is positive. -/
theorem PairEnv.wdAbs_of_pairDeriv (e : PairEnv) (hχ : IsCutoffProfile e.χ) {N : ℕ}
    (t : ℝ) (Z : Config N) (ev : Fin N → Pos) (i : Fin N) {K B E : ℝ}
    (hK : 0 ≤ K) (hχ' : ∀ x, |deriv e.χ x| ≤ K) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hD : 0 < D0Long e.κ N) (d : Fin N → ℝ)
    (hd : ∀ j ∈ Finset.univ.erase i, HasDerivAt (fun s =>
      e.Hvis N (t + s) (e.wdAffine t Z ev s i) (e.wdAffine t Z ev s j) +
      e.Zstar N (t + s) (e.wdAffine t Z ev s i) (e.wdAffine t Z ev s j)) (d j) 0)
    (hb : ∀ j ∈ Finset.univ.erase i, |d j| ≤ E +
      B * (e.Hvis N t (Z i) (Z j) + e.Zstar N t (Z i) (Z j))) :
    |e.DNew N (fun s Y => e.weight N s Y i) t Z ev| ≤
      K * ((N : ℝ) * E / D0Long e.κ N + 2 * B) := by
  let D := D0Long e.κ N
  let R := K * ((N : ℝ) * E / D + 2 * B)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hw : 0 ≤ e.weight N t Z i := (hχ.mem_Icc_fixedCore _).1
  rcases hw.eq_or_lt with hz | hp
  · rw [e.wdLeaf_DNew_weight_eq_zero hχ t Z ev i (Or.inl hz.symm), abs_zero]
    exact hR
  let F : ℝ × Config N → ℝ := fun q => e.weight N q.1 q.2 i
  by_cases hf : DifferentiableAt ℝ F (t, Z)
  swap
  · change |fderiv ℝ F (t, Z) (1, e.shiftedVel N t Z ev)| ≤ R
    simpa [fderiv_zero_of_not_differentiableAt hf] using hR
  let J := Finset.univ.erase i
  let S := e.rowS N t Z i
  have hS : S < 2 * D := rowS_lt_of_weight_pos e hχ t Z hD hp
  have hsum : HasDerivAt (fun s => e.rowS N (t + s) (e.wdAffine t Z ev s) i)
      (∑ j ∈ J, d j) 0 := HasDerivAt.fun_sum hd
  have hsum' := hsum.const_mul D⁻¹
  have h0 : D⁻¹ * e.rowS N (t + 0) (e.wdAffine t Z ev 0) i = D⁻¹ * S := by
    simp [PairEnv.wdAffine, S]
  have hcd : HasDerivAt (fun s => F (t + s, e.wdAffine t Z ev s))
      (deriv e.χ (D⁻¹ * S) * (D⁻¹ * ∑ j ∈ J, d j)) 0 := by
    have hc := (hχ.contDiff.differentiable (by norm_num) (D⁻¹ * S)).hasDerivAt
    exact hc.comp_of_eq 0 hsum' h0.symm
  have hA : HasDerivAt (fun s : ℝ => (t + s, e.wdAffine t Z ev s))
      (1, e.shiftedVel N t Z ev) 0 := by
    refine ((hasDerivAt_id (0 : ℝ)).const_add t).prodMk ?_
    have h := (hasDerivAt_id (0 : ℝ)).smul_const (e.shiftedVel N t Z ev)
    rw [one_smul] at h
    exact h.const_add Z
  have hpt : (t + 0, e.wdAffine t Z ev 0) = (t, Z) := by simp [PairEnv.wdAffine]
  have hf' : HasFDerivAt F (fderiv ℝ F (t, Z)) (t + 0, e.wdAffine t Z ev 0) := by
    rw [hpt]; exact hf.hasFDerivAt
  have hId : e.DNew N (fun s Y => e.weight N s Y i) t Z ev =
      deriv e.χ (D⁻¹ * S) * (D⁻¹ * ∑ j ∈ J, d j) := by
    have hff : HasDerivAt (fun s => F (t + s, e.wdAffine t Z ev s))
        (fderiv ℝ F (t, Z) (1, e.shiftedVel N t Z ev)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := F) (l' := fderiv ℝ F (t, Z)) 0 hf' hA
    exact hff.unique hcd
  have hCard : (J.card : ℝ) ≤ N := by
    have h : J.card ≤ N := by simpa using Finset.card_le_univ J
    exact_mod_cast h
  have hSum : |∑ j ∈ J, d j| ≤ (N : ℝ) * E + B * S := by
    calc |∑ j ∈ J, d j| ≤ ∑ j ∈ J, |d j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ J, (E + B * (e.Hvis N t (Z i) (Z j) + e.Zstar N t (Z i) (Z j))) :=
        Finset.sum_le_sum hb
      _ = (J.card : ℝ) * E + B * S := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        rfl
      _ ≤ (N : ℝ) * E + B * S := add_le_add (mul_le_mul_of_nonneg_right hCard hE) le_rfl
  change |e.DNew N (fun s Y => e.weight N s Y i) t Z ev| ≤ R
  rw [hId, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 hD.le)]
  calc |deriv e.χ (D⁻¹ * S)| * (D⁻¹ * |∑ j ∈ J, d j|)
      ≤ K * (D⁻¹ * |∑ j ∈ J, d j|) :=
        mul_le_mul_of_nonneg_right (hχ' _) (by positivity)
    _ ≤ K * (D⁻¹ * ((N : ℝ) * E + B * S)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSum (inv_nonneg.2 hD.le)) hK
    _ ≤ K * (D⁻¹ * ((N : ℝ) * E + B * (2 * D))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hS.le hB)) (inv_nonneg.2 hD.le)) hK
    _ = R := by
      have hD1 : D⁻¹ * (2 * D) = 2 := by
        calc D⁻¹ * (2 * D) = 2 * (D⁻¹ * D) := by ring
          _ = 2 := by rw [inv_mul_cancel₀ hD.ne', mul_one]
      calc _ = K * ((N : ℝ) * E / D + B * (D⁻¹ * (2 * D))) := by
            simp only [div_eq_mul_inv]; ring
        _ = R := by rw [hD1]; unfold R; ring

/-- The spatial component of a flow derivative applied to a mixed drift is the sum of
an unsuppressed position drift and a velocity drift with one factor of elapsed time. -/
theorem longFlow_position_mixed_le {ω : ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) {a b k : ℝ} (hab : a ≤ b)
    (hK : ∀ τ ∈ Icc a b, ∀ x, ‖fderiv ℝ (selfField ω f τ) x‖ ≤ k)
    {r t : ℝ} (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (z : Phase) (d v : Pos) :
    ‖(fderiv ℝ (φ r t) z (d, v)).1‖ ≤
      Real.exp ((1 + k) * (b - a)) * ‖d‖ +
      |r - t| * Real.exp ((1 + k) * |r - t|) * ‖v‖ := by
  obtain ⟨hC, hV⟩ := charC1Data_of_fderiv_bound hf hφ hab hK (‖z‖ + 1)
  have hn := hC.norm_le r hr t ht z (by linarith)
  have hpos : ‖(fderiv ℝ (φ r t) z (d, 0)).1‖ ≤
      Real.exp ((1 + k) * (b - a)) * ‖d‖ := by
    refine (norm_fst_le _).trans (((fderiv ℝ (φ r t) z).le_opNorm _).trans ?_)
    rw [show ‖((d, 0) : Phase)‖ = ‖d‖ by simp [Prod.norm_def]]
    exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)
  rw [show ((d, v) : Phase) = (d, 0) + (0, v) by simp, map_add]
  exact (norm_add_le _ _).trans (add_le_add hpos (hV r hr t ht z v))

/-- Moving affine particle pairs: the unperturbed relative velocity is the exact translation
term in the occupation integral; the rest is the spatial component of the flow derivative applied
to the shifted defects. -/
theorem PairEnv.wdRelPos_hasDerivAt (e : PairEnv)
    (hf : IsClassicalVPSolution e.ω e.f) (hφ : IsVlasovCharacteristic e.ω e.f e.φ)
    {N : ℕ} (t s : ℝ) (Z : Config N) (ev : Fin N → Pos) (i j : Fin N)
    (hi : DifferentiableAt ℝ (e.φ (t + s) t) (Z i))
    (hj : DifferentiableAt ℝ (e.φ (t + s) t) (Z j)) :
    HasDerivAt (fun u => e.ctx.relPos (t + u) s (e.wdAffine t Z ev u i) (e.wdAffine t Z ev u j))
      (e.ctx.relVel t s (Z i) (Z j) +
        ((fderiv ℝ (e.φ (t + s) t) (Z i) (-e.dRow N t Z i, ev i)).1 -
         (fderiv ℝ (e.φ (t + s) t) (Z j) (-e.dRow N t Z j, ev j)).1)) 0 := by
  have H (l : Fin N) (hl : DifferentiableAt ℝ (e.φ (t + s) t) (Z l)) :
      HasDerivAt (fun u => (e.ctx.pathAt (t + u) s (e.wdAffine t Z ev u l)).1)
        ((e.ctx.pathAt t s (Z l)).2 +
          (fderiv ℝ (e.φ (t + s) t) (Z l) (-e.dRow N t Z l, ev l)).1) 0 := by
    have hu : HasDerivAt (fun u => e.wdAffine t Z ev u l) (e.shiftedVel N t Z ev l) 0 := by
      have hh := (hasDerivAt_id (0 : ℝ)).smul_const (e.shiftedVel N t Z ev l)
      rw [one_smul] at hh
      exact hh.const_add (Z l)
    have hD : HasFDerivAt (e.φ (t + 0 + s) (t + 0)) (fderiv ℝ (e.φ (t + s) t) (Z l))
        (e.wdAffine t Z ev 0 l) := by
      simpa only [add_zero, PairEnv.wdAffine, zero_smul, Pi.add_apply, Pi.zero_apply] using hl.hasFDerivAt
    have hv := hφ.hasDerivAt_path (t := t) (σ := s) hf hu hD
    have hdiff : e.shiftedVel N t Z ev l - vlasovField (selfField e.ω e.f) t (Z l) =
        (-e.dRow N t Z l, ev l) := by
      apply Prod.ext
      · change (Z l).2 - e.dRow N t Z l - (Z l).2 = -e.dRow N t Z l
        abel
      · change selfField e.ω e.f t (Z l).1 + ev l - selfField e.ω e.f t (Z l).1 = ev l
        abel
    have hp := HasFDerivAt.comp_hasDerivAt (l := Prod.fst) (l' := ContinuousLinearMap.fst ℝ Pos Pos)
      0 hasFDerivAt_fst hv
    have hz : e.wdAffine t Z ev 0 l = Z l := by simp [PairEnv.wdAffine]
    simp only [add_zero, hz] at hp
    rw [hdiff] at hp
    exact hp
  convert (H i hi).sub (H j hj) using 1
  · rfl
  · unfold AvgCtx.relVel
    abel

/-- The saturating visibility weight preserves a relative derivative bound. -/
theorem longVisibility_deriv_le {I : ℝ → ℝ} {a d E B : ℝ}
    (hi : HasDerivAt I d a) (h0 : 0 ≤ I a) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (hd : |d| ≤ E + B * I a) :
    HasDerivAt (fun s => I s / (1 + I s)) (d / (1 + I a) ^ 2) a ∧
      |d / (1 + I a) ^ 2| ≤ E + B * (I a / (1 + I a)) := by
  have hp : 0 < 1 + I a := by linarith
  refine ⟨?_, ?_⟩
  · convert hi.div (hi.const_add 1) hp.ne' using 1
    ring
  · rw [abs_div, abs_of_nonneg (sq_nonneg (1 + I a))]
    refine (div_le_div_of_nonneg_right hd (sq_nonneg _)).trans ?_
    have hI : I a ≤ I a * (1 + I a) := by nlinarith [sq_nonneg (I a)]
    calc (E + B * I a) / (1 + I a) ^ 2
        = E / (1 + I a) ^ 2 + B * (I a / (1 + I a) ^ 2) := by ring
      _ ≤ E + B * (I a / (1 + I a)) := by
        refine add_le_add (div_le_self hE (by nlinarith [sq_nonneg (I a)]))
          (mul_le_mul_of_nonneg_left ?_ hB)
        rw [div_le_div_iff₀ (sq_pos_of_pos hp) hp]
        simpa [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right hI hp.le

/-- A log-squared exponential endpoint beats any prescribed power once the logarithm is large
enough. -/
theorem longEndpoint_le_rpow {N q : ℝ} (hN : 0 < N) (hq : q ≤ Real.log N)
    (hN1 : 1 ≤ N) : Real.exp (-(Real.log N ^ 2)) ≤ N ^ (-q) := by
  rw [Real.rpow_def_of_pos hN]
  apply Real.exp_le_exp.mpr
  have hn := Real.log_nonneg hN1
  nlinarith [mul_le_mul_of_nonneg_right hq hn]

/-- Differentiation of a bounded-window kernel along two moving phase curves,
with an arbitrary continuously varying directional derivative and a global derivative norm bound. -/
theorem AvgCtx.wdWindow_curve {c : AvgCtx} (hf : IsClassicalVPSolution c.ω c.f)
    (hφ : IsVlasovCharacteristic c.ω c.f c.φ) {a b ρ B ε₀ t l W : ℝ} (hl : 0 < l) (hW0 : 0 ≤ W)
    (hC1 : CharC1Data c.φ a b ρ B) (hε₀ : 0 < ε₀)
    (ha : a ≤ t - ε₀ - W)
    (hb : t + ε₀ + W ≤ b)
    {Y₁ Y₂ Y₁' Y₂' : ℝ → Phase} (hY₁ : ∀ s, HasDerivAt Y₁ (Y₁' s) s)
    (hY₂ : ∀ s, HasDerivAt Y₂ (Y₂' s) s) (hY₁' : Continuous Y₁') (hY₂' : Continuous Y₂')
    (hρ₁ : ∀ s, |s| ≤ ε₀ → ‖Y₁ s‖ < ρ) (hρ₂ : ∀ s, |s| ≤ ε₀ → ‖Y₂ s‖ < ρ)
    {K : Pos → ℝ} (hK : Continuous K) {KD : Pos → Pos → ℝ}
    (hKD : Continuous (Function.uncurry KD)) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hKDb : ∀ x v, ‖KD x v‖ ≤ M₀ * ‖v‖)
    (hKDeriv : ∀ (X : ℝ → Pos) (v : Pos) (s : ℝ), HasDerivAt X v s →
      HasDerivAt (fun u => K (X u)) (KD (X s) v) s) :
    HasDerivAt (fun s => ∫ σ in (-W)..W, Real.exp (-|σ|/l) * K (c.relPos (t+s) σ (Y₁ s) (Y₂ s)))
      (∫ σ in (-W)..W, Real.exp (-|σ|/l) *
        KD (c.relPos t σ (Y₁ 0) (Y₂ 0))
          ((c.pathDeriv t (t+σ) (Y₁ 0) (Y₁' 0)).1 -
            (c.pathDeriv t (t+σ) (Y₂ 0) (Y₂' 0)).1)) 0 := by
  have hφc := hφ.continuous_aux hf
  have hVc := hf.continuous_vlasovField
  have hY₁c : Continuous Y₁ := continuous_iff_continuousAt.2 fun s => (hY₁ s).continuousAt
  have hY₂c : Continuous Y₂ := continuous_iff_continuousAt.2 fun s => (hY₂ s).continuousAt
  -- membership of the times in the window
  have hmem : ∀ s σ : ℝ, |s| ≤ ε₀ → σ ∈ Icc (-W) W → t + s + σ ∈ Icc a b ∧ t + s ∈ Icc a b := by
    intro s σ hs hσ
    obtain ⟨hs1, hs2⟩ := abs_le.1 hs
    exact ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, ⟨by linarith, by linarith⟩⟩
  -- bounds
  have hbd : ∀ (Y Y' : ℝ → Phase), Continuous Y → Continuous Y' →
      (∀ s, |s| ≤ ε₀ → ‖Y s‖ < ρ) → ∃ P : ℝ, ∀ s, |s| ≤ ε₀ → ∀ σ ∈ Icc (-W) W,
        ‖c.pathDeriv (t + s) (t + s + σ) (Y s) (Y' s)‖ ≤ P := by
    intro Y Y' hYc hY'c hYρ
    obtain ⟨M₁, hM₁⟩ := exists_bound_rect (g := fun p : ℝ × ℝ =>
      vlasovField (selfField c.ω c.f) (t + p.1 + p.2) (c.φ (t + p.1 + p.2) (t + p.1) (Y p.1)))
      (hVc.comp ((by fun_prop : Continuous fun p : ℝ × ℝ => t + p.1 + p.2).prodMk
        (hφc.comp ((by fun_prop : Continuous fun p : ℝ × ℝ => t + p.1 + p.2).prodMk
          ((by fun_prop : Continuous fun p : ℝ × ℝ => t + p.1).prodMk
            (hYc.comp continuous_fst)))))) ε₀ W
    obtain ⟨M₂, hM₂⟩ := exists_bound_rect (g := fun p : ℝ × ℝ =>
      Y' p.1 - vlasovField (selfField c.ω c.f) (t + p.1) (Y p.1))
      ((hY'c.comp continuous_fst).sub (hVc.comp
        ((by fun_prop : Continuous fun p : ℝ × ℝ => t + p.1).prodMk (hYc.comp continuous_fst))))
      ε₀ W
    refine ⟨M₁ + max B 0 * M₂, fun s hs σ hσ => ?_⟩
    have hs' : s ∈ Icc (-ε₀) ε₀ := abs_le.1 hs
    obtain ⟨hr, hb'⟩ := hmem s σ hs hσ
    have hn := hC1.norm_le _ hr _ hb' (Y s) (hYρ s hs)
    unfold AvgCtx.pathDeriv
    refine (norm_add_le _ _).trans (add_le_add (hM₁ s hs' σ hσ) ?_)
    refine ((ContinuousLinearMap.le_opNorm _ _)).trans (mul_le_mul (hn.trans (le_max_left _ _))
      (hM₂ s hs' σ hσ) (norm_nonneg _) (le_max_right _ _))
  obtain ⟨P₁, hP₁⟩ := hbd Y₁ Y₁' hY₁c hY₁' hρ₁
  obtain ⟨P₂, hP₂⟩ := hbd Y₂ Y₂' hY₂c hY₂' hρ₂
  let F' (s σ : ℝ) := KD (c.relPos (t+s) σ (Y₁ s) (Y₂ s))
    ((c.pathDeriv (t+s) (t+s+σ) (Y₁ s) (Y₁' s)).1 -
      (c.pathDeriv (t+s) (t+s+σ) (Y₂ s) (Y₂' s)).1)
  have hcRel (s : ℝ) : Continuous fun σ => c.relPos (t+s) σ (Y₁ s) (Y₂ s) := by
    have hp (y : Phase) : Continuous fun σ : ℝ => c.pathAt (t+s) σ y :=
      hφc.comp ((continuous_const.add continuous_id).prodMk (continuous_const.prodMk continuous_const))
    exact (continuous_fst.comp (hp _)).sub (continuous_fst.comp (hp _))
  have hFc' : ContinuousOn (F' 0) (Icc (-W) W) := by
    have hpd : ∀ (y y' : Phase), ‖y‖ < ρ → ContinuousOn
        (fun σ => c.pathDeriv (t + 0) (t + 0 + σ) y y') (Icc (-W) W) := by
      intro y y' hy
      have hmaps : MapsTo (fun σ : ℝ => t + 0 + σ) (Icc (-W) W) (Icc a b) := fun σ hσ =>
        (hmem 0 σ (by rw [abs_zero]; exact hε₀.le) hσ).1
      have h0 : t + 0 ∈ Icc a b := (hmem 0 0 (by rw [abs_zero]; exact hε₀.le)
        ⟨by linarith, hW0⟩).2
      have h1 : ContinuousOn (fun σ => fderiv ℝ (c.φ (t + 0 + σ) (t + 0)) y) (Icc (-W) W) :=
        (hC1.continuousOn _ h0 y hy).comp (continuousOn_const.add continuousOn_id) hmaps
      have hl : Continuous fun σ : ℝ => t + 0 + σ := by fun_prop
      have h3 : Continuous fun σ : ℝ => c.φ (t + 0 + σ) (t + 0) y :=
        hφc.comp (hl.prodMk (continuous_const : Continuous fun _ : ℝ => ((t + 0 : ℝ), y)))
      have h2 : Continuous fun σ : ℝ =>
          vlasovField (selfField c.ω c.f) (t + 0 + σ) (c.φ (t + 0 + σ) (t + 0) y) :=
        hVc.comp (hl.prodMk h3)
      exact h2.continuousOn.add (h1.clm_apply continuousOn_const)
    have hR : Continuous fun σ : ℝ => c.relPos (t + 0) σ (Y₁ 0) (Y₂ 0) := by
      have hp : ∀ y : Phase, Continuous fun σ : ℝ => c.pathAt (t + 0) σ y := fun y =>
        hφc.comp ((continuous_const.add continuous_id).prodMk
          (continuous_const.prodMk continuous_const))
      exact (continuous_fst.comp (hp (Y₁ 0))).sub (continuous_fst.comp (hp (Y₂ 0)))
    have hd : ContinuousOn (fun σ => (c.pathDeriv (t + 0) (t + 0 + σ) (Y₁ 0) (Y₁' 0)).1 -
        (c.pathDeriv (t + 0) (t + 0 + σ) (Y₂ 0) (Y₂' 0)).1) (Icc (-W) W) :=
      (continuous_fst.comp_continuousOn (hpd _ _ (hρ₁ 0 (by rw [abs_zero]; exact hε₀.le)))).sub
        (continuous_fst.comp_continuousOn (hpd _ _ (hρ₂ 0 (by rw [abs_zero]; exact hε₀.le))))
    exact hKD.comp_continuousOn (hR.continuousOn.prodMk hd)
  have hdiff : ∀ σ ∈ Icc (-W) W, ∀ s, |s| ≤ ε₀ →
      HasDerivAt (fun s => K (c.relPos (t+s) σ (Y₁ s) (Y₂ s))) (F' s σ) s := by
    intro σ hσ s hs
    obtain ⟨hr, hb'⟩ := hmem s σ hs hσ
    have hp : ∀ (Y Y' : ℝ → Phase), (∀ s, HasDerivAt Y (Y' s) s) → ‖Y s‖ < ρ →
        HasDerivAt (fun s => (c.φ (t + s + σ) (t + s) (Y s)).1)
          (c.pathDeriv (t + s) (t + s + σ) (Y s) (Y' s)).1 s := by
      intro Y Y' hY hYρ
      have := hφ.hasDerivAt_path hf (hY s) (hC1.hasFDerivAt _ hr _ hb' (Y s) hYρ)
      exact HasFDerivAt.comp_hasDerivAt (l := Prod.fst) (l' := ContinuousLinearMap.fst ℝ Pos Pos)
        s hasFDerivAt_fst this
    have hR : HasDerivAt (fun s => c.relPos (t + s) σ (Y₁ s) (Y₂ s))
        ((c.pathDeriv (t + s) (t + s + σ) (Y₁ s) (Y₁' s)).1 -
          (c.pathDeriv (t + s) (t + s + σ) (Y₂ s) (Y₂' s)).1) s :=
      (hp Y₁ Y₁' hY₁ (hρ₁ s hs)).sub (hp Y₂ Y₂' hY₂ (hρ₂ s hs))
    exact hKDeriv _ _ _ hR
  have hbound : ∀ σ ∈ Icc (-W) W, ∀ s, |s| ≤ ε₀ → ‖F' s σ‖ ≤ M₀ * (P₁ + P₂) := by
    intro σ hσ s hs
    have hn : ‖(c.pathDeriv (t + s) (t + s + σ) (Y₁ s) (Y₁' s)).1 -
        (c.pathDeriv (t + s) (t + s + σ) (Y₂ s) (Y₂' s)).1‖ ≤ P₁ + P₂ :=
      (norm_sub_le _ _).trans (add_le_add ((norm_fst_le _).trans (hP₁ s hs σ hσ))
        ((norm_fst_le _).trans (hP₂ s hs σ hσ)))
    exact (hKDb _ _).trans (mul_le_mul_of_nonneg_left hn hM₀)
  have hsmall : ∀ s ∈ Ioo (-ε₀) ε₀, |s| ≤ ε₀ := fun s hs => abs_le.mpr ⟨hs.1.le, hs.2.le⟩
  have hW := longWindow_hasDerivAt (F' := F') hl hW0 hε₀ (fun s => hK.comp (hcRel s)) hFc'
    (fun σ hσ s hs => hdiff σ hσ s (hsmall s hs))
    (fun σ hσ s hs => hbound σ hσ s (hsmall s hs))
  simpa only [F', add_zero, Function.comp_apply] using hW

/-- Along the affine configuration path, split the moving-window derivative into translation
of the unperturbed orbit and the derivative in the shifted defects. -/
theorem PairEnv.wdWindow_affine
    (e : PairEnv) (hf : IsClassicalVPSolution e.ω e.f)
    (hφ : IsVlasovCharacteristic e.ω e.f e.φ)
    {a b ρ B ε₀ t l W : ℝ} (hl : 0 < l) (hW0 : 0 ≤ W)
    (hC1 : CharC1Data e.φ a b ρ B) (hε₀ : 0 < ε₀)
    (ha : a ≤ t - ε₀ - W) (hb : t + ε₀ + W ≤ b)
    {N : ℕ} (Z : Config N) (ev : Fin N → Pos) (i j : Fin N)
    (hρi : ∀ s, |s| ≤ ε₀ → ‖e.wdAffine t Z ev s i‖ < ρ)
    (hρj : ∀ s, |s| ≤ ε₀ → ‖e.wdAffine t Z ev s j‖ < ρ)
    {K : Pos → ℝ} (hK : Continuous K) {KD : Pos → Pos → ℝ}
    (hKD : Continuous (Function.uncurry KD)) {M C D : ℝ}
    (hK0 : ∀ x, 0 ≤ K x) (hKM : ∀ x, K x ≤ M) (hC : 0 ≤ C)
    (hKDb : ∀ x v, |KD x v| ≤ C * ‖v‖ * K x)
    (hKDadd : ∀ x u v, KD x (u+v) = KD x u + KD x v)
    (hKDeriv : ∀ (X : ℝ → Pos) (v : Pos) (s : ℝ), HasDerivAt X v s →
      HasDerivAt (fun u => K (X u)) (KD (X s) v) s)
    (_hD : 0 ≤ D)
    (hDb : ∀ s ∈ Icc (-W) W,
      ‖((fderiv ℝ (e.φ (t+s) t) (Z i) (-e.dRow N t Z i, ev i)).1 -
          (fderiv ℝ (e.φ (t+s) t) (Z j) (-e.dRow N t Z j, ev j)).1)‖ ≤ D) :
    let I : ℝ → ℝ := fun u => ∫ s in (-W)..W, Real.exp (-|s|/l) *
      K (e.ctx.relPos (t+u) s (e.wdAffine t Z ev u i) (e.wdAffine t Z ev u j))
    ∃ d : ℝ, HasDerivAt I d 0 ∧
      |d| ≤ M * Real.exp (-W/l) + (l⁻¹ + C * D) * I 0 := by
  intro I
  have hM : 0 ≤ M := (hK0 0).trans (hKM 0)
  have hadi (k : Fin N) (u : ℝ) :
      HasDerivAt (fun s => e.wdAffine t Z ev s k) (e.shiftedVel N t Z ev k) u := by
    have hh := (hasDerivAt_id u).smul_const (e.shiftedVel N t Z ev k)
    rw [one_smul] at hh
    exact hh.const_add (Z k)
  have hKd (x v : Pos) : ‖KD x v‖ ≤ (C * M) * ‖v‖ := by
    rw [Real.norm_eq_abs]
    refine (hKDb x v).trans ?_
    have h := mul_le_mul_of_nonneg_left (hKM x) (show 0 ≤ C * ‖v‖ by positivity)
    exact h.trans_eq (by ring)
  have H := AvgCtx.wdWindow_curve (c := e.sctx) hf hφ hl hW0 hC1 hε₀ ha hb
    (hadi i) (hadi j) continuous_const continuous_const hρi hρj hK hKD
    (mul_nonneg hC hM) hKd hKDeriv
  let R (s : ℝ) := e.ctx.relPos t s (Z i) (Z j)
  let V (s : ℝ) := e.ctx.relVel t s (Z i) (Z j)
  let Δ (s : ℝ) := (fderiv ℝ (e.φ (t+s) t) (Z i) (-e.dRow N t Z i, ev i)).1 -
    (fderiv ℝ (e.φ (t+s) t) (Z j) (-e.dRow N t Z j, ev j)).1
  let g (s : ℝ) := K (R s)
  let g' (s : ℝ) := KD (R s) (V s)
  let err (s : ℝ) := KD (R s) (Δ s)
  let d : ℝ := ∫ s in (-W)..W, Real.exp (-|s|/l) * (g' s + err s)
  have hz (k : Fin N) : e.wdAffine t Z ev 0 k = Z k := by simp [PairEnv.wdAffine]
  have hDvel (k : Fin N) : e.shiftedVel N t Z ev k -
      vlasovField (selfField e.ω e.f) t (Z k) = (-e.dRow N t Z k, ev k) := by
    apply Prod.ext
    · change (Z k).2 - e.dRow N t Z k - (Z k).2 = -e.dRow N t Z k
      abel
    · change selfField e.ω e.f t (Z k).1 + ev k - selfField e.ω e.f t (Z k).1 = ev k
      abel
  have hvel (s : ℝ) (k : Fin N) :
      (e.sctx.pathDeriv t (t+s) (Z k) (e.shiftedVel N t Z ev k)).1 =
        (e.ctx.pathAt t s (Z k)).2 +
          (fderiv ℝ (e.φ (t+s) t) (Z k) (-e.dRow N t Z k, ev k)).1 := by
    unfold AvgCtx.pathDeriv
    change (e.ctx.pathAt t s (Z k)).2 +
        (fderiv ℝ (e.φ (t+s) t) (Z k) (e.shiftedVel N t Z ev k -
          vlasovField (selfField e.ω e.f) t (Z k))).1 = _
    rw [hDvel]
  have hdiff : HasDerivAt I d 0 := by
    simp only [hz, hvel] at H
    convert H using 1
    · rfl
    · unfold d
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [g', err, ← hKDadd]
      congr 2
      change (e.ctx.pathAt t s (Z i)).2 - (e.ctx.pathAt t s (Z j)).2 +
          ((fderiv ℝ (e.φ (t+s) t) (Z i) (-e.dRow N t Z i, ev i)).1 -
            (fderiv ℝ (e.φ (t+s) t) (Z j) (-e.dRow N t Z j, ev j)).1) = _
      abel
  have hgc (s : ℝ) : HasDerivAt g (g' s) s := by
    have hpath (k : Fin N) := (AvgCtx.pathAt_hasDerivAt_char (c := e.sctx) hφ t (Z k) s).1
    exact hKDeriv _ _ _ ((hpath i).sub (hpath j))
  have hφc := hφ.continuous_aux hf
  have hpath (k : Fin N) : Continuous fun s : ℝ => e.ctx.pathAt t s (Z k) :=
    hφc.comp ((continuous_const.add continuous_id).prodMk (continuous_const.prodMk continuous_const))
  have hRc : Continuous R :=
    (continuous_fst.comp (hpath i)).sub (continuous_fst.comp (hpath j))
  have hVc : Continuous V :=
    (continuous_snd.comp (hpath i)).sub (continuous_snd.comp (hpath j))
  have ht : t ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hmaps : MapsTo (fun s : ℝ => t+s) (Icc (-W) W) (Icc a b) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hρi0 : ‖Z i‖ < ρ := by simpa [hz] using hρi 0 (by simpa using hε₀.le)
  have hρj0 : ‖Z j‖ < ρ := by simpa [hz] using hρj 0 (by simpa using hε₀.le)
  have hDbc (k : Fin N) (hk : ‖Z k‖ < ρ) :
      ContinuousOn (fun s => (fderiv ℝ (e.φ (t+s) t) (Z k) (-e.dRow N t Z k, ev k)).1) (Icc (-W) W) :=
    continuous_fst.comp_continuousOn (((hC1.continuousOn _ ht _ hk).comp
      (continuousOn_const.add continuousOn_id) hmaps).clm_apply continuousOn_const)
  have hΔc : ContinuousOn Δ (Icc (-W) W) := (hDbc i hρi0).sub (hDbc j hρj0)
  have herr : ContinuousOn err (Icc (-W) W) := hKD.comp_continuousOn (hRc.continuousOn.prodMk hΔc)
  have hgc' : ContinuousOn g' (Icc (-W) W) := (hKD.comp (hRc.prodMk hVc)).continuousOn
  have hdBound := longWindow_abs_deriv_le hl hW0 (fun s _ => hgc s) hgc' herr
    (fun s _ => hK0 _) (fun s _ => hKM _)
    (fun s hs => (hKDb _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hDb s hs) hC) (hK0 _)))
  refine ⟨d, hdiff, ?_⟩
  simpa only [I, hz, add_zero, g, R] using hdBound

set_option maxHeartbeats 800000 in
/-- Uniform displacement bound at a window length implies a relative derivative bound for
each of the two occupation weights. -/
theorem PairEnv.wdPair_deriv (e : PairEnv) (hf : IsClassicalVPSolution e.ω e.f)
    (hφ : IsVlasovCharacteristic e.ω e.f e.φ)
    {a b ρ B δ t : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hC1 : CharC1Data e.φ a b ρ B) (hδ : 0 < δ)
    (hβ : e.β ∈ Icc (1/2 : ℝ) (14/25)) (hκ : 0 < e.κ)
    (ha : a ≤ t - δ - tauLong e.β e.κ N * Real.log N ^ 2)
    (hb : t + δ + tauLong e.β e.κ N * Real.log N ^ 2 ≤ b)
    (Z : Config N) (ev : Fin N → Pos) (i j : Fin N)
    (hρi : ∀ s, |s| ≤ δ → ‖e.wdAffine t Z ev s i‖ < ρ)
    (hρj : ∀ s, |s| ≤ δ → ‖e.wdAffine t Z ev s j‖ < ρ)
    {D : ℝ} (hD : 0 ≤ D)
    (hDb : ∀ l, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
      ∀ s ∈ Icc (-(l * Real.log N ^ 2)) (l * Real.log N ^ 2),
      ‖((fderiv ℝ (e.φ (t+s) t) (Z i) (-e.dRow N t Z i, ev i)).1 -
          (fderiv ℝ (e.φ (t+s) t) (Z j) (-e.dRow N t Z j, ev j)).1)‖ ≤ D * l) :
    ∃ d : ℝ, HasDerivAt (fun s => e.Hvis N (t+s) (e.wdAffine t Z ev s i) (e.wdAffine t Z ev s j) +
      e.Zstar N (t+s) (e.wdAffine t Z ev s i) (e.wdAffine t Z ev s j)) d 0 ∧
        |d| ≤ ( (r0Long e.β e.κ N)⁻¹ +
            ((N:ℝ) * mLong e.β e.κ N * AStarLong e.β e.κ N)⁻¹ * (cutoffScale e.β N ^ 2)⁻¹) *
              Real.exp (-(Real.log N ^ 2)) +
          ((mLong e.β e.κ N)⁻¹ +
            2 * D * (mLong e.β e.κ N / cutoffScale e.β N +
              tauLong e.β e.κ N / r0Long e.β e.κ N)) *
            (e.Hvis N t (Z i) (Z j) + e.Zstar N t (Z i) (Z j)) := by
  let m := mLong e.β e.κ N
  let τ := tauLong e.β e.κ N
  let r := r0Long e.β e.κ N
  let ε := cutoffScale e.β N
  let A := AStarLong e.β e.κ N
  let E := Real.exp (-(Real.log N ^ 2))
  let C := ((N:ℝ)*m*A)⁻¹
  have hm : 0 < m := mLong_pos' _ _ hN
  have hτ : 0 < τ := pg_tau_pos _ _ hN
  have hε : 0 < ε := pg_cutoff_pos _ hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr : 0 < r := Real.rpow_pos_of_pos (mul_pos hNr hτ) _
  have hA : 0 < A := AStarLong_pos' _ _ hN
  have hmτ : m ≤ τ := mLong_le_tauLong hβ hκ hN
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hEform (l : ℝ) (hl : 0 < l) : Real.exp (-(l*Real.log N^2)/l) = E := by
    congr 1; field_simp
  have hK (x : Pos) : r ^ 2 / (r ^ 2 + ‖x‖ ^ 2) ^ (3 / 2 : ℝ) ≤ r⁻¹ := by
    have hrq : r ^ 2 / (r^2) ^ (3/2 : ℝ) = r⁻¹ := by
      rw [← Real.rpow_natCast_mul hr.le]
      rw [show ((2 : ℕ) : ℝ) * (3/2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    have hden : (r^2) ^ (3/2 : ℝ) ≤ (r ^ 2 + ‖x‖ ^ 2) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num)
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden).trans_eq hrq
  have hkcont : Continuous fun x : Pos => r ^ 2 / (r ^ 2 + ‖x‖ ^ 2) ^ (3 / 2 : ℝ) := by
    refine continuous_const.div ((by fun_prop : Continuous fun x : Pos =>
      r^2+‖x‖^2).rpow_const (fun _ => Or.inr (by norm_num))) (fun x => ne_of_gt (Real.rpow_pos_of_pos (show 0 < r^2+‖x‖^2 by positivity) _))
  have hz (k : Fin N) : e.wdAffine t Z ev 0 k = Z k := by simp [PairEnv.wdAffine]
  obtain ⟨dI, hI, hIb⟩ := e.wdWindow_affine hf hφ hτ (by positivity : 0 ≤ τ * Real.log N ^ 2)
    hC1 hδ ha hb Z ev i j hρi hρj hkcont (KD := kernD r) (continuous_kernD hr) (C := 3/(2*r)) (D := D*τ)
    (fun _ => by positivity) hK (by positivity)
    (fun x v => (abs_kernD_le hr x v).trans_eq (by ring))
    (kernD_add r) (fun _ _ _ h => hasDerivAt_kernel_comp hr h) (by positivity) (hDb τ (Or.inr rfl))
  have hIform (s : ℝ) : (∫ u in (-(τ * Real.log N^2))..(τ * Real.log N^2),
      Real.exp (-|u|/τ) * (r^2 / (r^2 + ‖e.ctx.relPos (t+s) u
        (e.wdAffine t Z ev s i) (e.wdAffine t Z ev s j)‖^2) ^ (3 / 2 : ℝ))) =
      e.Iint N (t+s) (e.wdAffine t Z ev s i) (e.wdAffine t Z ev s j) := by
    unfold PairEnv.Iint
    exact intervalIntegral.integral_congr fun _ _ => (mul_div_assoc _ _ _).symm
  dsimp only at hI hIb
  simp_rw [hIform] at hI hIb
  rw [hEform _ hτ, add_zero, hz, hz] at hIb
  have hI0 : 0 ≤ e.Iint N t (Z i) (Z j) := by
    unfold PairEnv.Iint
    exact intervalIntegral.integral_nonneg (by dsimp [τ] at hτ; nlinarith [sq_nonneg (Real.log N)])
      (fun s hs => by positivity)
  obtain ⟨hH, hHb⟩ := longVisibility_deriv_le hI
    (by simpa only [add_zero, hz] using hI0) (E := r⁻¹ * E)
    (B := τ⁻¹ + 3 / (2 * r) * (D * τ)) (by positivity) (by positivity)
    (by simpa only [add_zero, hz] using hIb)
  have hZkc : Continuous fun x : Pos => (ε ^ 2 + ‖x‖ ^ 2)⁻¹ :=
    (by fun_prop : Continuous fun x : Pos => ε ^ 2 + ‖x‖ ^ 2).inv₀ (fun _ => by positivity)
  have hZkdc : Continuous (Function.uncurry (longInvSqD ε)) := by
    unfold Function.uncurry longInvSqD
    have hh : Continuous fun p : Pos × Pos => (ε^2 + ‖p.1‖^2)^2 := by fun_prop
    exact ((continuous_fst.inner continuous_snd).const_mul 2).neg.div hh
      (fun p => ne_of_gt (sq_pos_of_pos (show 0 < ε^2 + ‖p.1‖^2 by positivity)))
  have hWm : m * Real.log N ^ 2 ≤ τ * Real.log N ^ 2 :=
    mul_le_mul_of_nonneg_right hmτ (sq_nonneg _)
  obtain ⟨dZ, hZ, hZb⟩ := e.wdWindow_affine hf hφ hm (by positivity : 0 ≤ m * Real.log N ^ 2)
    hC1 hδ (by linarith) (by linarith) Z ev i j hρi hρj hZkc (KD := longInvSqD ε) hZkdc (C := ε⁻¹) (D := D*m)
    (fun _ => by positivity)
    (fun x => inv_anti₀ (by positivity) (le_add_of_nonneg_right (sq_nonneg ‖x‖))) (by positivity)
    (fun x v => (abs_longInvSqD_le hε x v).trans_eq (by ring))
    (fun x u v => by simp only [longInvSqD, inner_add_right]; ring)
    (fun _ _ _ h => hasDerivAt_longInvSq hε h) (by positivity) (hDb m (Or.inl rfl))
  let Zint (s : ℝ) := ∫ u in (-(m * Real.log N^2))..(m * Real.log N^2),
    Real.exp (-|u|/m) * (ε^2 + ‖e.ctx.relPos (t+s) u
      (e.wdAffine t Z ev s i) (e.wdAffine t Z ev s j)‖^2)⁻¹
  have hZ' : HasDerivAt (fun s =>
      e.Zstar N (t+s) (e.wdAffine t Z ev s i) (e.wdAffine t Z ev s j)) (C*dZ) 0 :=
    (show HasDerivAt Zint dZ 0 from hZ).const_mul C
  have hZ0 : 0 ≤ Zint 0 := by
    unfold Zint
    exact intervalIntegral.integral_nonneg (by nlinarith [sq_nonneg (Real.log N)]) (fun _ _ => by positivity)
  have hZb' : |C*dZ| ≤ C * ((ε^2)⁻¹ * E) + (m⁻¹ + ε⁻¹ * (D*m)) * e.Zstar N t (Z i) (Z j) := by
    have hZeq : C * Zint 0 = e.Zstar N t (Z i) (Z j) := by simp only [Zint, add_zero, hz]; rfl
    change |dZ| ≤ _ + _ * Zint 0 at hZb
    rw [hEform _ hm] at hZb
    rw [abs_mul, abs_of_nonneg hC0, ← hZeq]
    exact (mul_le_mul_of_nonneg_left hZb hC0).trans_eq (by ring)
  have hHN : 0 ≤ e.Hvis N t (Z i) (Z j) := div_nonneg hI0 (by positivity)
  have hZN : 0 ≤ e.Zstar N t (Z i) (Z j) := by
    rw [← show C * Zint 0 = e.Zstar N t (Z i) (Z j) by simp only [Zint, add_zero, hz]; rfl]
    exact mul_nonneg hC0 hZ0
  let M := m⁻¹ + 2 * D * (m / ε + τ / r)
  have hMT : τ⁻¹ + 3/(2*r)*(D*τ) ≤ M := by
    have h1 := inv_anti₀ hm hmτ
    have h2 : 0 ≤ 2*D*(m/ε) := by positivity
    have h3 : 0 ≤ D * (τ/r) := by positivity
    dsimp [M]
    linarith [show 3/(2*r)*(D*τ) = (3/2)*D*(τ/r) by ring]
  have hMZ : m⁻¹ + ε⁻¹ * (D*m) ≤ M := by
    have h2 : 0 ≤ D * (m/ε) := by positivity
    have h3 : 0 ≤ 2*D*(τ/r) := by positivity
    dsimp [M]
    linarith [show ε⁻¹*(D*m) = D*(m/ε) by ring]
  have hHb' : |dI / (1 + e.Iint N (t + 0) (e.wdAffine t Z ev 0 i) (e.wdAffine t Z ev 0 j)) ^ 2| ≤
      r⁻¹ * E + M * e.Hvis N t (Z i) (Z j) := by
    have h := hHb
    simp only [add_zero, hz] at h
    change _ ≤ r⁻¹ * E + (τ⁻¹ + 3/(2*r)*(D*τ)) * e.Hvis N t (Z i) (Z j) at h
    simpa only [add_zero, hz] using h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hMT hHN))
  refine ⟨_, hH.add hZ', (abs_add_le _ _).trans ((add_le_add hHb'
    (hZb'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hMZ hZN)))).trans_eq ?_)⟩
  change r⁻¹ * E + M * e.Hvis N t (Z i) (Z j) +
    (C * ((ε^2)⁻¹ * E) + M * e.Zstar N t (Z i) (Z j)) =
      (r⁻¹ + C * (ε^2)⁻¹) * E + M * (e.Hvis N t (Z i) (Z j) + e.Zstar N t (Z i) (Z j))
  ring

theorem wd_endpoint_bound {β κ : ℝ} (hβ : β ∈ Icc (1/2 : ℝ) (14/25))
    (hκ : κ ∈ Ioo (0 : ℝ) (1/100000)) {N : ℕ} (hN : 1 ≤ N) (hlog : 3 ≤ Real.log N) :
    (N : ℝ) *
      (((r0Long β κ N)⁻¹ + ((N:ℝ) * mLong β κ N * AStarLong β κ N)⁻¹ *
        (cutoffScale β N ^ 2)⁻¹) * Real.exp (-(Real.log N ^ 2))) / D0Long κ N ≤ 2 := by
  let m := mLong β κ N
  let τ := tauLong β κ N
  let ε := cutoffScale β N
  let r := r0Long β κ N
  let A := AStarLong β κ N
  let D := D0Long κ N
  let E := Real.exp (-(Real.log N ^ 2))
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hN1
  have hL : 0 < lScale N := pg_lScale_pos hN
  have hm := pg_cutoff_le_tau hβ hκ hN
  have ht : 0 < τ := pg_tau_pos _ _ hN
  have ht1 : τ ≤ 1 := pg_tau_le_one hβ hκ.1 hN
  have hr : 0 < r := Real.rpow_pos_of_pos (mul_pos hn ht) _
  have hε : 0 < ε := pg_cutoff_pos _ hN
  have hA : 1 ≤ A := Real.one_le_rpow (lScale_one_le hN) (by
    have hh := le_max_left (0 : ℝ) (9 * yExp β / 10 - 21 / 10)
    linarith [hκ.1])
  have hD : 1 ≤ D := Real.one_le_rpow (lScale_one_le hN) (by linarith [hκ.1])
  have hεN : (N : ℝ)⁻¹ ≤ ε := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hβ.2])
  have hεm : ε ≤ m := cutoffScale_le_mLong hβ hκ hN
  have hNm : 1 ≤ N * m * A := by
    have hh : 1 ≤ N * m := calc
      (1 : ℝ) = N * (N : ℝ)⁻¹ := (mul_inv_cancel₀ hn.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hεN.trans hεm) hn.le
    exact hh.trans (le_mul_of_one_le_right (zero_le_one.trans hh) hA)
  have hQ : ((N:ℝ)*m*A)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hNm
  have hεI : ε⁻¹ ≤ (N : ℝ) := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hn) hεN
  have hεI2 : (ε^2)⁻¹ ≤ (N : ℝ)^2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hε.le) hεI 2
  have hrI : r⁻¹ ≤ (N : ℝ) := by
    have h1 : (N : ℝ) * τ * r^2 = 1 := pg_N_tau_r0_sq β κ hN
    have h2 : (N : ℝ) * τ ≤ N := mul_le_of_le_one_right hn.le ht1
    have h3 : 1 ≤ (N : ℝ)^2 * r^2 := by
      exact h1.symm.le.trans (mul_le_mul_of_nonneg_right
        (h2.trans (show (N : ℝ) ≤ N^2 by nlinarith)) (sq_nonneg _))
    rw [← one_div, div_le_iff₀ hr]
    have h4 : 0 ≤ (N : ℝ) * r := by positivity
    nlinarith [show ((N : ℝ) * r)^2 = (N : ℝ)^2 * r^2 by ring]
  have hExp : E ≤ (N : ℝ)^(-(3:ℝ)) := longEndpoint_le_rpow hn hlog hN1
  have hExp' : E ≤ ((N : ℝ)^3)⁻¹ := by
    rw [Real.rpow_neg hn.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hExp
    exact hExp
  have hP : r⁻¹ + ((N:ℝ)*m*A)⁻¹ * (ε^2)⁻¹ ≤ 2 * (N:ℝ)^2 := by
    have hS : ((N:ℝ)*m*A)⁻¹ * (ε^2)⁻¹ ≤ (N:ℝ)^2 :=
      (mul_le_of_le_one_left (by positivity) hQ).trans hεI2
    nlinarith [hrI]
  change (N:ℝ) * ((r⁻¹ + ((N:ℝ)*m*A)⁻¹ * (ε^2)⁻¹) * E) / D ≤ 2
  refine (div_le_self (by dsimp [E]; positivity) hD).trans ?_
  calc (N:ℝ) * ((r⁻¹ + ((N:ℝ)*m*A)⁻¹ * (ε^2)⁻¹) * E) ≤
      (N:ℝ) * ((2 * (N:ℝ)^2) * ((N:ℝ)^3)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hP hExp' (Real.exp_pos _).le (by positivity)) hn.le
    _ = 2 := by field_simp


set_option maxHeartbeats 1000000 in
theorem weightDeriv_abs_long : WeightDerivAbsStatement := by
  classical
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨ce, hce, HE⟩ := ei_row_bounds ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨Cd, Nd, Hd⟩ := shift_domination ω T β c κ W n fin ϕ Cg hLD χ hD.profile C₀
  obtain ⟨F, α, HF⟩ := vp_bounds_long ω hD.ω_mem T hD.T_pos W n fin hD.datum
  obtain ⟨Kχ, hKχ, hχ⟩ := profile_lipschitz hD.profile
  obtain ⟨NW, hNW⟩ := two_tau_log_sq_le hD.β_mem.1 hD.κ_mem.1 (δ := 1) one_pos
  obtain ⟨Nlog, hNlog⟩ := exists_nat_ge (Real.exp 3)
  let F' := max F 0
  let Bf := Real.exp ((1 + F') * (T+2))
  refine ⟨ce, hce, fun Cb hCb σ hσ => ?_⟩
  have hs : 0 < σ/2 := by positivity
  obtain ⟨Ce, HE⟩ := HE Cb hCb (σ/2) hs
  obtain ⟨Cl, hCl, hlog⟩ := log_sq_le_lScale (σ := σ/2) hs
  refine ⟨Ce, fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨Cev, Nev, HE⟩ := HE (A+1) (by linarith) C₁ C₂ hC₁
  obtain ⟨c₀, hc₀, HB⟩ := rowsB_bound ω T β c κ W n fin ϕ Cg hLD χ hD.profile Cb hCb C₁ C₂ hC₁
  obtain ⟨Cσ, NB, HB⟩ := HB (σ/2) hs (A+1) (by linarith)
  let Cr := |Cd| / Cb * |Cσ|
  let Cv := |Cev|
  let Cw := 2 * Bf * (Cr + Cl * Cv)
  have hCr : 0 ≤ Cr := by dsimp [Cr]; positivity
  have hCv : 0 ≤ Cv := by dsimp [Cv]; positivity
  have hBf : 0 < Bf := Real.exp_pos _
  have hCw : 0 ≤ Cw := by dsimp [Cw]; positivity
  let CA := Kχ * (4 + 4*Cw)
  refine ⟨CA, max (max (max Nev NB) (max Nd NW)) (max Nlog 2), fun f φ N Kε ob hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNev, hNB⟩, hNd, hNW'⟩, hNlog', hN2⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn3 : 3 ≤ Real.log N := (Real.le_log_iff_exp_le hNpos).2
    (hNlog.trans (by exact_mod_cast hNlog'))
  let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have hE := HE f φ N Kε ob hS hNev t ht
  have hB := HB f φ hLS N hNB t ht
  unfold ParamExceptionalAt at hB
  refine each_paramExc_union hD.β_mem hD.κ_mem.1 hN1 ?_ hE hB
  intro Z hZ
  by_contra hZ'
  have hgE : ∀ ev : Fin N → Pos, e.ResidualEq N t Z ev →
        (∀ i, ‖ev i‖ ≤ Cev * lScale N ^ (σ/2) * M1Long β N) ∧
        (∀ i, ‖ev i‖ ≤ Cev * e.qLab Cb N t Z i) ∧
        (∀ i, ‖e.Rstar N t Z ev i‖ ≤
          Cev * ∑ k ∈ Finset.univ.erase i, e.Jik Cb N t (Z i) (Z k) *
            (e.qLab Cb N t Z i + e.qLab Cb N t Z k)) := by
    by_contra hh
    exact hZ' (Or.inl ⟨hZ.1, hh⟩)
  have hgB : ∀ i, e.Bi Cb N t Z i ≤ Cσ * lScale N ^ (σ/2) * (mLong β κ N * M1Long β N) := by
    by_contra hh
    exact hZ' (Or.inr ⟨hZ.1, fun h => hh h.1⟩)
  apply hZ.2
  intro ev hev i
  let m := mLong β κ N
  let τ := tauLong β κ N
  let ε := cutoffScale β N
  let r := r0Long β κ N
  let Lh := lScale N ^ (σ/2)
  let Ls := lScale N ^ σ
  let M₁ := M1Long β N
  let Wh := τ * Real.log N ^ 2
  let D := Cw * Ls * M₁
  let BW := m⁻¹ + 2 * D * (m/ε + τ/r)
  let EW := (r⁻¹ + ((N:ℝ)*m*AStarLong β κ N)⁻¹ * (ε^2)⁻¹) * Real.exp (-(Real.log N ^ 2))
  have hm : 0 < m := mLong_pos' _ _ hN1
  have hτ : 0 < τ := pg_tau_pos _ _ hN1
  have hε : 0 < ε := pg_cutoff_pos _ hN1
  have hr : 0 < r := Real.rpow_pos_of_pos (mul_pos hNpos hτ) _
  have hApos := AStarLong_pos' β κ hN1
  have hD₀ : 0 < D0Long κ N := Real.rpow_pos_of_pos (pg_lScale_pos hN1) _
  have hL : 0 < lScale N := pg_lScale_pos hN1
  have hLh : 0 ≤ Lh := capAux_lScale_rpow_nonneg _ _
  have hLs : 1 ≤ Ls := Real.one_le_rpow (lScale_one_le hN1) hσ.le
  have hLsh : Lh ≤ Ls := Real.rpow_le_rpow_of_exponent_le (lScale_one_le hN1) (by linarith)
  have hLL : Lh*Lh = Ls := by dsimp [Lh,Ls]; rw [← Real.rpow_add hL]; congr 1; ring
  have hM : 0 ≤ M₁ := capAux_lScale_rpow_nonneg _ _
  have hDpos : 0 ≤ D := by dsimp [D]; positivity
  have hsAB : -(1:ℝ) ≤ T+1 := by linarith [hD.T_pos]
  have hF : ∀ t' ∈ Icc (-1 : ℝ) (T+1), ∀ x, ‖fderiv ℝ (selfField e.ω e.f t') x‖ ≤ F' :=
    fun t' ht' x => ((HF f hS.sol hS.init φ hS.char).fderiv_field_le t' ht' x).trans (le_max_left _ _)
  have htn : t ∈ Icc (-1 : ℝ) (T+1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hW : 2 * Wh ≤ 1 := by dsimp [Wh,τ]; linarith [hNW N hNW']
  have hwχ : ∀ x, |deriv e.χ x| ≤ Kχ := fun x => by
    rw [← Real.norm_eq_abs]
    exact norm_deriv_le_of_lip' hKχ (Eventually.of_forall fun y => by
      simpa only [Real.norm_eq_abs] using hχ y x)
  have heV (j : Fin N) : ‖ev j‖ ≤ Cv * Lh * M₁ :=
    ((hgE ev hev).1 j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hLh) hM)
  have hdR (j : Fin N) : ‖e.dRow N t Z j‖ ≤ Cr * Lh * (m * M₁) := by
    have hDom (u v : Phase) : ‖e.dik N t u v‖ ≤ (|Cd| / Cb) * e.Bik Cb N t u v := by
      have hh := (Hd f φ hLS N hNd Kε hS.kernel t ht u v).1
      have hB0 := PairEnv.Bik_nonneg e hCb.le (N := N) hm.le t u v
      have hAux : ‖e.dik N t u v‖ + m * ‖e.Aik N t u v‖ ≤ e.sctx.bPair Cd ε N m t u v := hh
      rw [e.each_bPair_rescale hCb.ne' Cd N t u v] at hAux
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ m * ‖e.Aik N t u v‖)).trans
        (hAux.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (le_abs_self Cd) hCb.le) hB0))
    have hsum : ‖e.dRow N t Z j‖ ≤ (|Cd| / Cb) * e.Bi Cb N t Z j := by
      change ‖∑ k ∈ Finset.univ.erase j, e.dik N t (Z j) (Z k)‖ ≤
        (|Cd| / Cb) * ∑ k ∈ Finset.univ.erase j, e.Bik Cb N t (Z j) (Z k)
      rw [Finset.mul_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hDom _ _)
    refine hsum.trans ((mul_le_mul_of_nonneg_left (hgB j) (by positivity)).trans ?_)
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_abs_self Cσ) hLh) (mul_nonneg hm.le hM)
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ |Cd|/Cb)).trans_eq (by dsimp [Cr]; ring)
  have hpair (j : Fin N) : ∃ d : ℝ, HasDerivAt (fun s =>
      e.Hvis N (t+s) (e.wdAffine t Z ev s i) (e.wdAffine t Z ev s j) +
      e.Zstar N (t+s) (e.wdAffine t Z ev s i) (e.wdAffine t Z ev s j)) d 0 ∧
      |d| ≤ EW + BW * (e.Hvis N t (Z i) (Z j) + e.Zstar N t (Z i) (Z j)) := by
    let δ : ℝ := 1/2
    let ρ := ‖Z i‖ + ‖Z j‖ + ‖e.shiftedVel N t Z ev i‖ + ‖e.shiftedVel N t Z ev j‖ + 1
    have hρ (k : Fin N) (s : ℝ) (hs : |s| ≤ δ) :
        ‖e.wdAffine t Z ev s k‖ ≤ ‖Z k‖ + ‖e.shiftedVel N t Z ev k‖ := by
      change ‖Z k + s • e.shiftedVel N t Z ev k‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have h := mul_le_of_le_one_left (norm_nonneg (e.shiftedVel N t Z ev k))
        (show |s| ≤ 1 by dsimp [δ] at hs; linarith)
      linarith
    have hρi : ∀ s, |s| ≤ δ → ‖e.wdAffine t Z ev s i‖ < ρ := fun s hs => by
      have := hρ i s hs; dsimp [ρ]; linarith [norm_nonneg (Z j), norm_nonneg (e.shiftedVel N t Z ev j)]
    have hρj : ∀ s, |s| ≤ δ → ‖e.wdAffine t Z ev s j‖ < ρ := fun s hs => by
      have := hρ j s hs; dsimp [ρ]; linarith [norm_nonneg (Z i), norm_nonneg (e.shiftedVel N t Z ev i)]
    obtain ⟨hC1, -⟩ := charC1Data_of_fderiv_bound hS.sol hS.char hsAB hF ρ
    have hDwind (l : ℝ) (hl : l = m ∨ l = τ)
        (s : ℝ) (hs : s ∈ Icc (-(l * Real.log N ^ 2)) (l * Real.log N ^ 2)) :
        ‖((fderiv ℝ (e.φ (t+s) t) (Z i) (-e.dRow N t Z i, ev i)).1 -
          (fderiv ℝ (e.φ (t+s) t) (Z j) (-e.dRow N t Z j, ev j)).1)‖ ≤ D*l := by
      obtain ⟨hl0, hlτ, -⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
      have hml : m ≤ l := by
        rcases hl with h | h
        · exact le_of_eq h.symm
        · rw [h]
          exact mLong_le_tauLong hD.β_mem hD.κ_mem.1 hN1
      have hwl : l * Real.log N ^ 2 ≤ Wh := mul_le_mul_of_nonneg_right hlτ (sq_nonneg _)
      have hsW : |s| ≤ l * Real.log N ^ 2 := abs_le.mpr hs
      have htS : t+s ∈ Icc (-1 : ℝ) (T+1) := ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
      have hshort : |t+s-t| ≤ T+2 := by rw [add_sub_cancel_left]; linarith [hD.T_pos]
      have hfv : Real.exp ((1+F') * |t+s-t|) ≤ Bf :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hshort (by dsimp [F']; positivity))
      have hSingle (k : Fin N) : ‖(fderiv ℝ (e.φ (t+s) t) (Z k) (-e.dRow N t Z k, ev k)).1‖ ≤
          Bf * (Cr + Cl * Cv) * (Ls * M₁) * l := by
        have h := longFlow_position_mixed_le hS.sol hS.char hsAB hF htS htn (Z k)
          (-e.dRow N t Z k) (ev k)
        rw [norm_neg, add_sub_cancel_left] at h
        have hE : Real.exp ((1+F')*(T+1-(-1))) = Bf := by congr 1; ring
        rw [hE] at h
        have hposTerm : Bf * ‖e.dRow N t Z k‖ ≤ Bf * Cr * (Ls*M₁) * l := by
          refine (mul_le_mul_of_nonneg_left (hdR k) hBf.le).trans ?_
          have hA := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul hLsh hml hm.le (by linarith)) hM)
            (show 0 ≤ Bf * Cr by positivity)
          linarith
        have hvelTerm : |s| * Real.exp ((1+F')*|s|) * ‖ev k‖ ≤ Bf * (Cl*Cv) * (Ls*M₁) * l := by
          have h1 := mul_le_mul hsW (by simpa only [add_sub_cancel_left] using hfv)
            (Real.exp_pos _).le (show 0 ≤ l * Real.log N^2 by positivity)
          have h2 := mul_le_mul h1 (heV k) (norm_nonneg _) (by positivity : 0 ≤ l * Real.log N ^ 2 * Bf)
          have h3 := mul_le_mul_of_nonneg_left (hlog N hN1)
            (show 0 ≤ l * Bf * (Cv * Lh * M₁) by positivity)
          rw [← hLL]
          linarith
        exact h.trans ((add_le_add hposTerm hvelTerm).trans_eq (by ring))
      refine (norm_sub_le _ _).trans ((add_le_add (hSingle i) (hSingle j)).trans_eq ?_)
      dsimp [D,Cw]; ring
    exact e.wdPair_deriv hS.sol hS.char hN1 hC1 (show 0 < δ by norm_num) hD.β_mem hD.κ_mem.1
      (by dsimp [δ]; linarith [ht.1]) (by dsimp [δ]; linarith [ht.2])
      Z ev i j hρi hρj hDpos hDwind
  choose d hd hb using hpair
  have hmain := e.wdAbs_of_pairDeriv hD.profile t Z ev i hKχ hwχ
    (show 0 ≤ BW from by dsimp [BW]; positivity) (show 0 ≤ EW from by dsimp [EW]; positivity)
    hD₀ d (fun j _ => hd j) (fun j _ => hb j)
  refine hmain.trans (mul_le_mul_of_nonneg_left (add_le_add (wd_endpoint_bound hD.β_mem hD.κ_mem hN1 hn3) le_rfl) hKχ |>.trans ?_)
  have hm1 : m ≤ 1 := (mLong_le_tauLong hD.β_mem hD.κ_mem.1 hN1).trans (pg_tau_le_one hD.β_mem hD.κ_mem.1 hN1)
  have hmI : 1 ≤ m⁻¹ := (one_le_inv₀ hm).mpr hm1
  have h1 : 1 ≤ Ls * m⁻¹ := le_trans hmI (le_mul_of_one_le_left (inv_nonneg.mpr hm.le) hLs)
  have h2 : m⁻¹ ≤ Ls*m⁻¹ := le_mul_of_one_le_left (inv_nonneg.mpr hm.le) hLs
  have h3 : 0 ≤ m*M₁/ε + τ*M₁/r := by positivity
  change Kχ * (2 + 2*BW) ≤ CA * Ls * (m⁻¹ + m*M₁/ε + τ*M₁/r)
  change Kχ * (2 + 2*(m⁻¹ + 2*(Cw*Ls*M₁)*(m/ε+τ/r))) ≤
    Kχ * (4+4*Cw) * Ls * (m⁻¹ + m*M₁/ε + τ*M₁/r)
  let Q := m*M₁/ε + τ*M₁/r
  have Hleft : 2 + 2*(m⁻¹ + 2*(Cw*Ls*M₁)*(m/ε+τ/r)) =
      (2 + 2*m⁻¹) + 4*Cw*Ls*Q := by dsimp [Q]; ring
  have Hright : (4+4*Cw) * Ls * (m⁻¹ + m*M₁/ε + τ*M₁/r) =
      4*(Ls*m⁻¹) + 4*Cw*Ls*Q + (4*Ls*Q + 4*Cw*Ls*m⁻¹) := by dsimp [Q]; ring
  have h4 : 0 ≤ 4*Ls*Q + 4*Cw*Ls*m⁻¹ := by
    have hQ : 0 ≤ Q := h3
    positivity
  have h5 : 2 + 2*m⁻¹ ≤ 4*(Ls*m⁻¹) := by linarith
  have hh : 2 + 2*(m⁻¹ + 2*(Cw*Ls*M₁)*(m/ε+τ/r)) ≤
      (4+4*Cw) * Ls * (m⁻¹ + m*M₁/ε + τ*M₁/r) := by
    rw [Hleft, Hright]
    exact (add_le_add h5 le_rfl).trans (le_add_of_nonneg_right h4)
  exact (mul_le_mul_of_nonneg_left hh hKχ).trans_eq (by ring)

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

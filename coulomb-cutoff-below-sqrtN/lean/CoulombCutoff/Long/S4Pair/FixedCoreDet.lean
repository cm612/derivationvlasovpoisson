module

public import CoulombCutoff.Long.S4Pair.FixedCoreDefs
public import CoulombCutoff.Long.S4Pair.Res
public import CoulombCutoff.Long.S4Pair.AssemblyAuxFlow
public import CoulombCutoff.Short.S4Average.AssemblyBadAux

/-!
# The fixed-time clause of Proposition 5: the deterministic step (node B.2.1, `fixed_time_core`)

The deterministic step (c) of the proof of `eq:fixed` (rev3 L1073-1446, L1440-1446; B.2.1) at a
configuration `Z` of the original variables whose new variables `Z̃ = tl t Z` satisfy the
fixed-time estimates `PairEnv.NewGood`:
* `PairEnv.exists_residualEq`: `eq:res` has a solution (it is a contraction since `J_i ≤ 1/4` and
  `|∇_v d_{ik}| ≤ J_{ik}`, rev3 L1102-1110, B.4.2);
* `PairEnv.abs_Pfull_le_of_newGood`: `|P| ≤ |P_0 - ∑ P^τ| + |∑ P^τ| + |T_1|` and
  `|T_1| ≼ ∑ B_i² ≤ ∑ B_i (|e_i| + B_i) ≪ p` (rev3 L1256-1259, L1285, L1293-1305);
* `fixedCore_tripleSum_le_colour`: averaging over the `3^N` colourings, each ordered triple of
  distinct labels receives the colours `(0, 1, 2)` in a `1/27` fraction of them (rev3 L1440-1446);
* `PairEnv.rcal_sub_flowDerivCap_eq`: at a regular point where the cutoff of `eq:inverse` is one
  near `t`, `𝓡 - Q = (𝓡 + 𝔇_N T_1) - 𝔇_N P_0` with `𝔇_N P_0` expanded (`taylor_identity`,
  `pair_derivative`, `ei_decomposition`; rev3 L1286-1292, L1313-1318);
* `PairEnv.abs_taylorRHS_sub_DP0Expand_le`: `|(𝓡 + 𝔇_N T_1) - 𝔇_N P_0| ≤ CU p + R + o(p)`
  (`eq:replace`, `eq:pairtotal`, B.4.9, `eq:active`, B.4.12, B.4.13 and `eq:R`).

Differs from the paper: the paper's "`|T_1| ≼ ∑ B_i² ≤ ∑ B_i(|e_i| + B_i)`" uses a solution `e` of
`eq:res` at every good point; its existence (a contraction, L1102-1110) is made explicit
(`exists_residualEq`).

Main declarations: `PairEnv.exists_residualEq`, `PairEnv.abs_Pfull_le_of_newGood`,
`fixedCore_tripleSum_le_colour`, `PairEnv.rcal_sub_flowDerivCap_eq`,
`PairEnv.abs_taylorRHS_sub_DP0Expand_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-! ### Existence of a solution of `eq:res` -/

/-- **`eq:res` has a solution** (rev3 L1102-1110, "a contraction since `∑_k J_{ik} ≪ 1`"; B.4.2):
if `J_i ≤ 1/4` for every `i` and the velocity derivatives of `d_{ik}` in either variable are
bounded by `J_{ik}`, then some `e` solves `e_i = ∑_{k≠i} C_{ik} + R^*_i(e)`.  Proof: `R^*` is
affine in `e` with linear part `L`, `‖L e‖_∞ ≤ 2 max_i J_i ‖e‖_∞ ≤ ‖e‖_∞/2`, so `1 - L` is injective,
hence surjective in finite dimension. -/
theorem PairEnv.exists_residualEq (e : PairEnv) {N : ℕ} {t : ℝ} {Zn : Config N} {Cb : ℝ}
    (hJi : ∀ i, e.Ji Cb N t Zn i ≤ 1 / 4)
    (hJ : ∀ i k, ‖fderiv ℝ (fun v : Pos => e.dik N t ((Zn i).1, v) (Zn k)) (Zn i).2‖ ≤
        e.Jik Cb N t (Zn i) (Zn k) ∧
      ‖fderiv ℝ (fun v : Pos => e.dik N t (Zn i) ((Zn k).1, v)) (Zn k).2‖ ≤
        e.Jik Cb N t (Zn i) (Zn k)) :
    ∃ ev : Fin N → Pos, e.ResidualEq N t Zn ev := by
  set A : Fin N → Fin N → Pos →L[ℝ] Pos := fun i k =>
    fderiv ℝ (fun v : Pos => e.dik N t ((Zn i).1, v) (Zn k)) (Zn i).2 with hA
  set B : Fin N → Fin N → Pos →L[ℝ] Pos := fun i k =>
    fderiv ℝ (fun v : Pos => e.dik N t (Zn i) ((Zn k).1, v)) (Zn k).2 with hB
  set X : Fin N → Pos := fun i => ∑ k ∈ Finset.univ.erase i,
      (fderiv ℝ (fun x : Pos => e.dik N t (x, (Zn i).2) (Zn k)) (Zn i).1 (e.dRow N t Zn i) +
        fderiv ℝ (fun x : Pos => e.dik N t (Zn i) (x, (Zn k).2)) (Zn k).1 (e.dRow N t Zn k))
    with hX
  let Lv : (Fin N → Pos) →ₗ[ℝ] (Fin N → Pos) :=
    { toFun := fun ev i => ∑ k ∈ Finset.univ.erase i, (A i k (ev i) + B i k (ev k))
      map_add' := fun u w => by
        funext i
        simp only [Pi.add_apply, map_add]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by abel
      map_smul' := fun r u => by
        funext i
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum, smul_add] }
  have hR : ∀ ev i, e.Rstar N t Zn ev i = Lv ev i - X i := by
    intro ev i
    simp only [PairEnv.Rstar, Lv, LinearMap.coe_mk, AddHom.coe_mk, hX, hA, hB]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by abel
  have hinj : Function.Injective ((LinearMap.id : (Fin N → Pos) →ₗ[ℝ] (Fin N → Pos)) - Lv) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ev hev
    have hfix : ∀ i, ev i = Lv ev i := fun i => by
      have := congrFun hev i
      simp only [LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply, Pi.zero_apply] at this
      exact sub_eq_zero.1 this
    have hM : ‖ev‖ ≤ ‖ev‖ / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      rw [hfix i]
      simp only [Lv, LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖∑ k ∈ Finset.univ.erase i, (A i k (ev i) + B i k (ev k))‖
          ≤ ∑ k ∈ Finset.univ.erase i, ‖A i k (ev i) + B i k (ev k)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.univ.erase i, (2 * ‖ev‖) * e.Jik Cb N t (Zn i) (Zn k) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 : ‖A i k (ev i)‖ ≤ e.Jik Cb N t (Zn i) (Zn k) * ‖ev‖ :=
            ((A i k).le_opNorm _).trans
              (mul_le_mul (hJ i k).1 (norm_le_pi_norm ev i) (norm_nonneg _)
                ((norm_nonneg _).trans (hJ i k).1))
          have h2 : ‖B i k (ev k)‖ ≤ e.Jik Cb N t (Zn i) (Zn k) * ‖ev‖ :=
            ((B i k).le_opNorm _).trans
              (mul_le_mul (hJ i k).2 (norm_le_pi_norm ev k) (norm_nonneg _)
                ((norm_nonneg _).trans (hJ i k).2))
          have := norm_add_le (A i k (ev i)) (B i k (ev k))
          linarith
        _ = (2 * ‖ev‖) * e.Ji Cb N t Zn i := by
          rw [← Finset.mul_sum]; rfl
        _ ≤ (2 * ‖ev‖) * (1 / 4) := mul_le_mul_of_nonneg_left (hJi i) (by positivity)
        _ ≤ ‖ev‖ / 2 := by linarith [norm_nonneg ev]
    have : ‖ev‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact norm_eq_zero.1 this
  obtain ⟨ev, hev⟩ := LinearMap.surjective_of_injective hinj
    (fun i => ∑ k ∈ Finset.univ.erase i, e.Cik N t Zn i k - X i)
  refine ⟨ev, fun i => ?_⟩
  have := congrFun hev i
  simp only [LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply] at this
  rw [hR ev i]
  have h2 : ev i = Lv ev i + (∑ k ∈ Finset.univ.erase i, e.Cik N t Zn i k - X i) := by
    rw [← this]; abel
  rw [h2]
  abel

/-! ### The bound on `P` -/

/-- **`|P| ≪ p` at a good point** (rev3 L1256-1259, L1285, L1293-1305; B.2.1 (c)): if the new
variables `Zn = tl t Z` satisfy `NewGood` and `S(Zn) = Z`, then
`|P(t, Z)| ≤ |P_0 - ∑ P^τ| + |∑ P^τ| + |T_1| ≤ (2K + K L^σ K) L^{-c} p`, using a solution of
`eq:res` (`exists_residualEq`) for `∑ B_i² ≤ ∑ B_i (|e_i| + B_i)`. -/
theorem PairEnv.abs_Pfull_le_of_newGood (e : PairEnv) {N : ℕ} (tl : ℝ → Config N → Config N)
    {t : ℝ} {Z Zn : Config N} {Cb σ K c CU : ℝ} (hCb : 0 ≤ Cb) (hm : 0 ≤ mLong e.β e.κ N)
    (hε : 0 ≤ cutoffScale e.β N) (hK : 0 ≤ K) (hZn : tl t Z = Zn) (hS : e.orig N t Zn = Z)
    (hG : e.NewGood N t Zn Cb σ K c CU)
    (hJ : ∀ i k, ‖fderiv ℝ (fun v : Pos => e.dik N t ((Zn i).1, v) (Zn k)) (Zn i).2‖ ≤
        e.Jik Cb N t (Zn i) (Zn k) ∧
      ‖fderiv ℝ (fun v : Pos => e.dik N t (Zn i) ((Zn k).1, v)) (Zn k).2‖ ≤
        e.Jik Cb N t (Zn i) (Zn k)) :
    |e.Pfull N tl t Z| ≤ (2 * K + K * lScale N ^ σ * K) * lScale N ^ (-c) * pLong e.β e.κ N := by
  obtain ⟨ev, hev⟩ := e.exists_residualEq hG.Ji_le hJ
  have hP : e.Pfull N tl t Z = e.P0 N t Zn - e.T1 N t Zn := by
    unfold PairEnv.Pfull PairEnv.T1; rw [hZn, hS]
  have hB0 : ∀ i, 0 ≤ e.Bi Cb N t Zn i := fun i => by
    unfold PairEnv.Bi AvgCtx.bRow
    exact Finset.sum_nonneg fun k _ => AvgCtx.bPair_nonneg_fixedCore _ hCb hε N hm t _ _
  have hsq : ∑ i, e.Bi Cb N t Zn i ^ 2 ≤ K * lScale N ^ (-c) * pLong e.β e.κ N := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hG.Bi_ei ev hev)
    have := hB0 i
    nlinarith [norm_nonneg (ev i)]
  have hL : 0 ≤ lScale N ^ σ := Real.rpow_nonneg (by unfold lScale; positivity) _
  have hKL : 0 ≤ K * lScale N ^ σ := mul_nonneg hK hL
  have hT1 : |e.T1 N t Zn| ≤ K * lScale N ^ σ * (K * lScale N ^ (-c) * pLong e.β e.κ N) :=
    hG.T1_le.trans (mul_le_mul_of_nonneg_left hsq hKL)
  have h1 := hG.P0_sub
  have h2 : |pairwiseSum (e.primP N (tauLong e.β e.κ N) t) Zn| ≤
      K * lScale N ^ (-c) * pLong e.β e.κ N :=
    le_trans (le_add_of_nonneg_right (abs_nonneg _)) hG.pair_P
  rw [hP]
  calc |e.P0 N t Zn - e.T1 N t Zn|
      ≤ |e.P0 N t Zn - pairwiseSum (e.primP N (tauLong e.β e.κ N) t) Zn| +
          |pairwiseSum (e.primP N (tauLong e.β e.κ N) t) Zn| + |e.T1 N t Zn| := by
        have a1 := abs_sub (e.P0 N t Zn) (e.T1 N t Zn)
        have a2 := abs_add_le (e.P0 N t Zn - pairwiseSum (e.primP N (tauLong e.β e.κ N) t) Zn)
          (pairwiseSum (e.primP N (tauLong e.β e.κ N) t) Zn)
        rw [sub_add_cancel] at a2
        linarith
    _ ≤ _ := by
        have e1 : (2 * K + K * lScale N ^ σ * K) * lScale N ^ (-c) * pLong e.β e.κ N =
            K * lScale N ^ (-c) * pLong e.β e.κ N + K * lScale N ^ (-c) * pLong e.β e.κ N +
              K * lScale N ^ σ * (K * lScale N ^ (-c) * pLong e.β e.κ N) := by ring
        rw [e1]; linarith

/-! ### Averaging over colourings -/

/-- Splitting off three distinct factors of a product over `Fin N`. -/
theorem fixedCore_prod_three {N : ℕ} {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (G : Fin N → ℝ) :
    ∏ l, G l = G i * G j * G k * ∏ l ∈ ((Finset.univ.erase i).erase j).erase k, G l := by
  rw [mul_assoc, mul_assoc, Finset.mul_prod_erase _ _ (by simp [hik.symm, hjk.symm]),
    Finset.mul_prod_erase _ _ (by simp [hij.symm]), Finset.mul_prod_erase _ _ (Finset.mem_univ _)]

/-- The number of colourings `ξ : Fin N → Fin 3` with `ξ_i = 0, ξ_j = 1, ξ_k = 2` for distinct
`i, j, k` is `3^N / 27`. -/
theorem fixedCore_colour_count {N : ℕ} {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    27 * ∑ ξ : Fin N → Fin 3, ((if ξ i = 0 then (1 : ℝ) else 0) * (if ξ j = 1 then 1 else 0) *
      (if ξ k = 2 then 1 else 0)) = (3 : ℝ) ^ N := by
  classical
  set F : Fin N → Fin 3 → ℝ := fun l c =>
    if l = i then (if c = 0 then 1 else 0) else if l = j then (if c = 1 then 1 else 0) else
      if l = k then (if c = 2 then 1 else 0) else 1 with hF
  set S := ((Finset.univ.erase i).erase j).erase k with hS
  have hmem : ∀ l ∈ S, l ≠ i ∧ l ≠ j ∧ l ≠ k := fun l hl => by
    simp only [hS, Finset.mem_erase] at hl
    exact ⟨hl.2.2.1, hl.2.1, hl.1⟩
  have h1 : ∀ ξ : Fin N → Fin 3, ∏ l, F l (ξ l) = (if ξ i = 0 then (1 : ℝ) else 0) *
      (if ξ j = 1 then 1 else 0) * (if ξ k = 2 then 1 else 0) := by
    intro ξ
    rw [fixedCore_prod_three hij hik hjk, Finset.prod_eq_one (fun l hl => ?_), mul_one]
    · simp [hF, hij.symm, hik.symm, hjk.symm]
    · obtain ⟨a, b, c⟩ := hmem l hl
      simp [hF, a, b, c]
  have h2 : ∏ l, ∑ c, F l c = (3 : ℝ) ^ S.card := by
    rw [fixedCore_prod_three hij hik hjk]
    have ei : ∑ c, F i c = 1 := by simp [hF]
    have ej : ∑ c, F j c = 1 := by simp [hF, hij.symm]
    have ek : ∑ c, F k c = 1 := by simp [hF, hik.symm, hjk.symm]
    rw [ei, ej, ek, Finset.prod_congr rfl (g := fun _ => (3 : ℝ)) (fun l hl => ?_)]
    · simp [hS]
    · obtain ⟨a, b, c⟩ := hmem l hl
      simp [hF, a, b, c]
  have hcard : S.card + 3 = N := by
    have := Finset.card_erase_of_mem (s := (Finset.univ.erase i).erase j)
      (a := k) (by simp [hik.symm, hjk.symm])
    have h' := Finset.card_erase_of_mem (s := Finset.univ.erase i) (a := j) (by simp [hij.symm])
    have h'' := Finset.card_erase_of_mem (s := (Finset.univ : Finset (Fin N))) (a := i)
      (Finset.mem_univ _)
    have hN : 3 ≤ N := by
      have : ({i, j, k} : Finset (Fin N)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hij, hik]),
          Finset.card_pair hjk]
      have := Finset.card_le_univ ({i, j, k} : Finset (Fin N))
      simp only [Fintype.card_fin] at this
      omega
    simp only [Finset.card_univ, Fintype.card_fin] at h''
    rw [hS, this, h', h'']
    omega
  rw [← Finset.sum_congr rfl (fun ξ _ => h1 ξ), ← Fintype.prod_sum, h2]
  have : (3 : ℝ) ^ N = 3 ^ (S.card + 3) := by rw [hcard]
  rw [this, pow_add]
  ring
/-- A sum over a colour class `{x ∈ 𝒢 | ξ_x = c}` as a sum over `𝒢` weighted by `[ξ_x = c]`. -/
theorem fixedCore_sum_colourClass {N : ℕ} (𝒢 : Finset (Fin N)) (ξ : Fin N → Fin 3) (c : Fin 3)
    (f : Fin N → ℝ) :
    ∑ x ∈ colourClass3 ξ 𝒢 c, f x = ∑ x ∈ 𝒢, (if ξ x = c then (1 : ℝ) else 0) * f x := by
  unfold colourClass3
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

/-- A colour sum as a weighted triple sum over distinct labels of `𝒢`, with weight
`[ξ_i = 0][ξ_j = 1][ξ_k = 2]`. -/
theorem fixedCore_colourSumX_eq {N : ℕ} (𝒢 : Finset (Fin N)) (D B' : Fin N → Fin N → Pos)
    (ξ : Fin N → Fin 3) :
    colourSumX D B' (colourClass3 ξ 𝒢 0) (colourClass3 ξ 𝒢 1) (colourClass3 ξ 𝒢 2) =
      ∑ i ∈ 𝒢, ∑ j ∈ 𝒢.erase i, ∑ k ∈ (𝒢.erase i).erase j,
        ((if ξ i = 0 then (1 : ℝ) else 0) * (if ξ j = 1 then 1 else 0) *
          (if ξ k = 2 then 1 else 0)) * inner ℝ (D i j) (B' i k) := by
  set w : Fin N → Fin N → Fin N → ℝ := fun i j k =>
    (if ξ i = 0 then (1 : ℝ) else 0) * (if ξ j = 1 then 1 else 0) * (if ξ k = 2 then 1 else 0)
    with hw
  have hR : ∀ i j, ∑ k ∈ (𝒢.erase i).erase j, w i j k * inner ℝ (D i j) (B' i k) =
      ∑ k ∈ 𝒢, w i j k * inner ℝ (D i j) (B' i k) := by
    intro i j
    rw [Finset.sum_erase _ (by simp only [hw]; split_ifs <;> simp_all),
      Finset.sum_erase _ (by simp only [hw]; split_ifs <;> simp_all)]
  have hR2 : ∀ i, ∑ j ∈ 𝒢.erase i, ∑ k ∈ 𝒢, w i j k * inner ℝ (D i j) (B' i k) =
      ∑ j ∈ 𝒢, ∑ k ∈ 𝒢, w i j k * inner ℝ (D i j) (B' i k) := by
    intro i
    refine Finset.sum_erase _ (Finset.sum_eq_zero fun k _ => ?_)
    simp only [hw]; split_ifs <;> simp_all
  show _ = ∑ i ∈ 𝒢, ∑ j ∈ 𝒢.erase i, ∑ k ∈ (𝒢.erase i).erase j,
    w i j k * inner ℝ (D i j) (B' i k)
  simp_rw [hR, hR2]
  unfold colourSumX colourA
  simp_rw [inner_sum, fixedCore_sum_colourClass, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [hw]; ring
/-- **Averaging over colourings** (rev3 L1440-1446; B.4.13 → B.2.1): if all colourings `ξ` but
`n_bad ≤ 3^N N^{-20}` have `|∑_{j∈J} X_j| ≤ b`, and every colour sum is bounded by
`∑_{i∈𝒢} (∑_{j≠i} |D_{ij}|)(∑_{k≠i} |B'_{ik}|) ≤ X`, then the triple sum over distinct labels of
`𝒢` satisfies `|∑_{i,j,k} D_{ij}·B'_{ik}| ≤ 27 (b + N^{-20} X)`.  Each ordered triple of distinct
labels receives the colours `(0, 1, 2)` in exactly `3^{N-3}` colourings. -/
theorem fixedCore_tripleSum_le_colour {N : ℕ} (𝒢 : Finset (Fin N)) (D B' : Fin N → Fin N → Pos)
    {b X : ℝ} (hb : 0 ≤ b)
    (hbad : (((Finset.univ : Finset (Fin N → Fin 3)).filter (fun ξ =>
        ¬ |colourSumX D B' (colourClass3 ξ 𝒢 0) (colourClass3 ξ 𝒢 1) (colourClass3 ξ 𝒢 2)| ≤ b)).card :
          ℝ) ≤ (3 : ℝ) ^ N * (N : ℝ) ^ (-(20 : ℝ)))
    (hX : ∑ i ∈ 𝒢, (∑ j ∈ Finset.univ.erase i, ‖D i j‖) * (∑ k ∈ Finset.univ.erase i, ‖B' i k‖) ≤
      X) :
    |tripleSum 𝒢 (fun i j k => inner ℝ (D i j) (B' i k))| ≤
      27 * (b + (N : ℝ) ^ (-(20 : ℝ)) * X) := by
  classical
  set cs : (Fin N → Fin 3) → ℝ := fun ξ =>
    colourSumX D B' (colourClass3 ξ 𝒢 0) (colourClass3 ξ 𝒢 1) (colourClass3 ξ 𝒢 2) with hcs
  set w : (Fin N → Fin 3) → Fin N → Fin N → Fin N → ℝ := fun ξ i j k =>
    (if ξ i = 0 then (1 : ℝ) else 0) * (if ξ j = 1 then 1 else 0) * (if ξ k = 2 then 1 else 0)
    with hw
  have hw01 : ∀ ξ i j k, 0 ≤ w ξ i j k ∧ w ξ i j k ≤ 1 := by
    intro ξ i j k; simp only [hw]; split_ifs <;> norm_num
  -- the sum over colourings
  have hsum : 27 * ∑ ξ, cs ξ = (3 : ℝ) ^ N * tripleSum 𝒢 (fun i j k => inner ℝ (D i j) (B' i k)) := by
    have h1 : ∀ ξ, cs ξ = ∑ i ∈ 𝒢, ∑ j ∈ 𝒢.erase i, ∑ k ∈ (𝒢.erase i).erase j,
        w ξ i j k * inner ℝ (D i j) (B' i k) := fun ξ => fixedCore_colourSumX_eq 𝒢 D B' ξ
    simp_rw [h1]
    rw [Finset.sum_comm]
    unfold tripleSum
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    refine (Finset.sum_comm (s := (Finset.univ : Finset (Fin N → Fin 3)))
      (t := 𝒢.erase i)).trans (Finset.sum_congr rfl fun j hj => ?_)
    refine (Finset.sum_comm (s := (Finset.univ : Finset (Fin N → Fin 3)))
      (t := (𝒢.erase i).erase j)).trans (Finset.sum_congr rfl fun k hk => ?_)
    have hij : i ≠ j := fun h => by simp [h] at hj
    have hik : i ≠ k := fun h => by simp [h] at hk
    have hjk : j ≠ k := fun h => by simp [h] at hk
    rw [← fixedCore_colour_count hij hik hjk, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ξ _ => by simp only [hw]; ring
  -- every colour sum is at most `X`
  have hcsX : ∀ ξ, |cs ξ| ≤ X := by
    intro ξ
    rw [show cs ξ = _ from fixedCore_colourSumX_eq 𝒢 D B' ξ]
    refine le_trans ?_ hX
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ (Finset.subset_univ _))
      (fun j _ _ => by positivity)).trans' (Finset.sum_le_sum fun j hj => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => by positivity)).trans'
      (Finset.sum_le_sum fun k _ => ?_)
    · intro k hk
      simp only [Finset.mem_erase] at hk ⊢
      exact ⟨hk.2.1, Finset.mem_univ _⟩
    · rw [abs_mul]
      calc |w ξ i j k| * |inner ℝ (D i j) (B' i k)| ≤ 1 * (‖D i j‖ * ‖B' i k‖) := by
            gcongr
            · rw [abs_of_nonneg (hw01 ξ i j k).1]; exact (hw01 ξ i j k).2
            · exact abs_real_inner_le_norm _ _
        _ = _ := one_mul _
  have hX0 : 0 ≤ X := (abs_nonneg _).trans (hcsX 0)
  -- splitting the colourings into good and bad ones
  have hgood : ∀ ξ ∈ (Finset.univ : Finset (Fin N → Fin 3)).filter (fun ξ => ¬ ¬ |cs ξ| ≤ b),
      |cs ξ| ≤ b := fun ξ hξ => by
    simp only [Finset.mem_filter, not_not] at hξ; exact hξ.2
  have hcard : ((Finset.univ : Finset (Fin N → Fin 3)).card : ℝ) = (3 : ℝ) ^ N := by
    simp
  have hbound : ∑ ξ, |cs ξ| ≤ (3 : ℝ) ^ N * b + (3 : ℝ) ^ N * (N : ℝ) ^ (-(20 : ℝ)) * X := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ξ => ¬ |cs ξ| ≤ b)]
    have e1 : ∑ ξ ∈ Finset.univ.filter (fun ξ => ¬ |cs ξ| ≤ b), |cs ξ| ≤
        ((Finset.univ.filter (fun ξ => ¬ |cs ξ| ≤ b)).card : ℝ) * X := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun ξ _ => hcsX ξ
    have e2 : ∑ ξ ∈ Finset.univ.filter (fun ξ => ¬ ¬ |cs ξ| ≤ b), |cs ξ| ≤
        ((Finset.univ.filter (fun ξ => ¬ ¬ |cs ξ| ≤ b)).card : ℝ) * b := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ hgood
    have e3 : ((Finset.univ.filter (fun ξ => ¬ ¬ |cs ξ| ≤ b)).card : ℝ) ≤ (3 : ℝ) ^ N := by
      rw [← hcard]; exact_mod_cast Finset.card_filter_le _ _
    have e4 := mul_le_mul_of_nonneg_right hbad hX0
    have e5 := mul_le_mul_of_nonneg_right e3 hb
    linarith
  have h3 : (0 : ℝ) < 3 ^ N := by positivity
  have key : (3 : ℝ) ^ N * |tripleSum 𝒢 (fun i j k => inner ℝ (D i j) (B' i k))| ≤
      (3 : ℝ) ^ N * (27 * (b + (N : ℝ) ^ (-(20 : ℝ)) * X)) := by
    rw [← abs_of_pos h3, ← abs_mul, ← hsum, abs_mul, abs_of_pos h3, abs_of_pos (by norm_num : (0:ℝ) < 27)]
    have := (Finset.abs_sum_le_sum_abs (fun ξ => cs ξ) Finset.univ).trans hbound
    have e : (3 : ℝ) ^ N * (27 * (b + (N : ℝ) ^ (-(20 : ℝ)) * X)) =
        27 * ((3 : ℝ) ^ N * b + (3 : ℝ) ^ N * (N : ℝ) ^ (-(20 : ℝ)) * X) := by ring
    rw [e]; linarith
  exact le_of_mul_le_mul_left key h3

/-! ### The identity for `𝓡 - Q` at a regular point -/

/-- **The fixed-time identity at a regular point** (rev3 L1086-1101, L1286-1292, L1313-1318,
L1509-1517; B.2.1 (c)): at a regular point `(t, Z)` (`regSet`) where the cutoff of `eq:inverse` is
one near `t` along the trajectory (`CutoffNear`), with `Z̃ = tl t Z` and `e = eVelPath` along
`shiftPath`: `e` solves `eq:res` at `Z̃`, and
`𝓡(t, Z) - Q(t, Z) = (𝓡 + 𝔇_N T_1)(Z̃) - 𝔇_N P_0(Z̃)` with `𝔇_N P_0` expanded (`DP0Expand`).
Informal proof: `Q = ∂_s P(s, Ψ_{s-t} Z)|_{s=t}` (chain rule; `Pfull` differentiable with
derivative `≤ M₀`); `P = P_0(Z̃(s)) - T_1(s, Ψ_{s-t}Z, Z̃(s))`; `taylor_identity` (with `Φ = Ψ`,
`Z₀ = Ψ_{-t} Z`, group law; `g > 0` and `g_s ∘ φ_{s,t} = g_t` since `g_t = g_0 ∘ φ_{0,t}`;
`referenceDensity_bounds` for `C¹` and the score) gives the derivative of the `T_1` term; near `t`
the cutoff is one, so `ṽ = v + d(Z̃)` and `ei_decomposition` gives `eq:res`; the derivative of the
path is `shiftedVel` (positions move with `v = ṽ - d`, velocities by definition of `e`); `ExtraDiff`
makes `P_0` differentiable at `(t, Z̃)` and the product rule with `pair_derivative` (whose `hU` is
the continuity of `u ↦ U^{K^τ}_u` along characteristics) gives `DP0Expand`.  Risk H (needs the
global continuity hypothesis `hU` of `pair_derivative`, see the report). -/
theorem PairEnv.rcal_sub_flowDerivCap_eq {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩) {Cb cc c₁ : ℝ}
    {tl : ℝ → Config N → Config N} (htl : e.IsShiftMap Cb cc c₁ T N tl)
    {Ψ : ℝ → Config N → Config N} (hΨ : IsParticleFlow Kε Ψ) {M₀ t : ℝ} {Z : Config N}
    (hreg : (t, Z) ∈ e.regSet Cb cc N T M₀ tl Ψ) (hnear : e.CutoffNear Cb cc N Ψ t Z) :
    e.ResidualEq N t (tl t Z) (fun i => e.eVelPath (shiftPath Ψ tl t Z) t i) ∧
    longRcal ω f e.g Kε t Z - flowDerivCap Kε (e.Pfull N tl) M₀ t Z =
      e.taylorRHS t (tl t Z) (e.dRow N t (tl t Z)) (fun i => e.eVelPath (shiftPath Ψ tl t Z) t i) -
        e.DP0Expand N t (tl t Z) (fun i => e.eVelPath (shiftPath Ψ tl t Z) t i) := by
  sorry

/-- `|K_ε(x)| ≤ max(C₀, 1) ε⁻²` for a cutoff kernel (as `IsCutoffKernel.norm_le_of_long`, which
lives downstream of this file). -/
theorem IsCutoffKernel.norm_le_fixedCore {ω ε C₀ : ℝ} {Kε : Pos → Pos}
    (hω : ω ∈ ({1, -1} : Set ℝ)) (hε : 0 < ε) (hK : IsCutoffKernel ω ε C₀ Kε) (x : Pos) :
    ‖Kε x‖ ≤ max C₀ 1 * (ε ^ 2)⁻¹ := by
  have hω1 : |ω| = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with rfl | rfl <;> simp
  rcases le_or_gt ε ‖x‖ with hx | hx
  · rw [hK.eq_outside x hx, coulombKernel, norm_smul, Real.norm_eq_abs, abs_mul, hω1, one_mul]
    have hx0 : 0 < ‖x‖ := hε.trans_le hx
    rw [abs_of_pos (by positivity : 0 < (‖x‖ ^ 3)⁻¹)]
    have e : (‖x‖ ^ 3)⁻¹ * ‖x‖ = (‖x‖ ^ 2)⁻¹ := by field_simp
    rw [e]
    calc (‖x‖ ^ 2)⁻¹ ≤ (ε ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le hx 2)
      _ = 1 * (ε ^ 2)⁻¹ := (one_mul _).symm
      _ ≤ max C₀ 1 * (ε ^ 2)⁻¹ := by gcongr; exact le_max_right _ _
  · have hC₀ := hK.nonneg_C₀ hε
    have h0 : Kε 0 = 0 := by
      have := hK.odd 0
      rw [neg_zero] at this
      have h2 : (2 : ℝ) • Kε 0 = 0 := by rw [two_smul]; nth_rewrite 1 [this]; exact neg_add_cancel _
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have h1 := hK.lipschitz x 0
    rw [h0, sub_zero, sub_zero] at h1
    calc ‖Kε x‖ ≤ C₀ * (ε ^ 3)⁻¹ * ‖x‖ := h1
      _ ≤ C₀ * (ε ^ 3)⁻¹ * ε := by gcongr
      _ = C₀ * (ε ^ 2)⁻¹ := by field_simp
      _ ≤ max C₀ 1 * (ε ^ 2)⁻¹ := by gcongr; exact le_max_left _ _

/-- **Splitting `K_ε = K^τ + (K_ε - K^τ)` in `U`** (rev3 L1157; B.2.1): `∑_{i<j} U^{K_ε} =
∑_{i<j} U^{K^τ} + ∑_{i<j} U^{K_ε - K^τ}` at `t ∈ [0, T]`.  Informal proof: `UQ_add` (linearity of
`Q ↦ U^Q`) with `μ_t = g_t dz` a probability measure, `ψ_t` measurable and bounded
(`referenceDensity_bounds`), `K^τ` and `K_ε - K^τ` continuous and bounded (`|K_ε| ≤ C ε⁻²`). -/
theorem PairEnv.pairwiseSum_UEps_split {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {N : ℕ} {Kε : Pos → Pos}
    (hS : PairSol ω T β c C₀ fin f φ N Kε) (e : PairEnv)
    (he : e = ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (Zn : Config N) :
    pairwiseSum (e.UEps t) Zn =
      pairwiseSum (e.ctx.Ukernel (e.Ktau N) t) Zn + pairwiseSum (e.UDiff N t) Zn := by
  subst he
  obtain ⟨C, Cσ, Csα, hRD⟩ := referenceDensity_bounds hD.ω_mem hD.T_pos hD.datum hD.mollifier
    hD.moll_const
  obtain ⟨-, hdiff, hbt⟩ := hRD f hS.sol hS.init φ hS.char N hS.two_le
  have htI : t ∈ Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htO : t ∈ Ioo (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨-, hpos, hint1, -, -, -, -, hscore, -⟩ := hbt t htI
  set g := referenceDensity ϕ Cg W fin φ N with hg
  -- `μ_t` is a probability measure
  have hint : Integrable (g t) volume := by
    by_contra hni
    rw [integral_undef hni] at hint1
    exact zero_ne_one hint1
  have hprob : IsProbabilityMeasure (vlasovMeasure g t) := by
    refine ⟨?_⟩
    rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun z => (hpos z).le),
      hint1]
    simp
  -- the score is measurable and bounded
  have hψm : Measurable (score g t) := by
    refine Continuous.measurable (continuous_iff_continuousAt.2 fun z => ?_)
    have h1 := (hdiff t htO z).continuousAt
    have h2 : ContinuousAt (fun z : Phase => ((t, z) : ℝ × Phase)) z :=
      (continuous_const.prodMk continuous_id).continuousAt
    exact h1.comp h2
  have hψb : ∃ B, ∀ z, ‖score g t z‖ ≤ B :=
    ⟨Cσ 1 * (N : ℝ) ^ (1 : ℝ), fun z =>
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hscore 1 one_pos z)⟩
  -- the kernels
  have hε : 0 < cutoffScale β N := by
    unfold cutoffScale
    have : (0 : ℝ) < N := by have := hS.two_le; positivity
    positivity
  have hKc : Continuous Kε := by
    have : LipschitzWith (Real.toNNReal (C₀ * (cutoffScale β N ^ 3)⁻¹)) Kε :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']
        exact (hS.kernel.lipschitz x y).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    exact this.continuous
  have hKb : ∀ x, ‖Kε x‖ ≤ max C₀ 1 * (cutoffScale β N ^ 2)⁻¹ :=
    hS.kernel.norm_le_fixedCore hD.ω_mem hε
  have hχc : Continuous χ := hD.profile.contDiff.continuous
  set e : PairEnv := ⟨ω, β, κ, χ, f, g, φ, Kε⟩ with he
  have hτc : Continuous (e.Ktau N) := by
    unfold PairEnv.Ktau PairEnv.Kcut kernelCut
    exact (hχc.comp (continuous_norm.div_const _)).smul hKc
  have hτb : ∀ x, ‖e.Ktau N x‖ ≤ max C₀ 1 * (cutoffScale β N ^ 2)⁻¹ := fun x => by
    unfold PairEnv.Ktau PairEnv.Kcut kernelCut
    rw [norm_smul, Real.norm_eq_abs]
    have h := hD.profile.mem_Icc_fixedCore (‖x‖ / tauLong e.β e.κ N)
    rw [abs_of_nonneg h.1]
    calc χ (‖x‖ / tauLong e.β e.κ N) * ‖Kε x‖ ≤ 1 * ‖Kε x‖ :=
          mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hKb x
  have hprob' : IsProbabilityMeasure (vlasovMeasure e.ctx.f t) := hprob
  have hsplit : ∀ z z', e.UEps t z z' = e.ctx.Ukernel (e.Ktau N) t z z' + e.UDiff N t z z' := by
    intro z z'
    have hfun : e.Kε = fun x => e.Ktau N x + (e.Kε x - e.Ktau N x) := by funext x; abel
    unfold PairEnv.UEps PairEnv.UDiff AvgCtx.Ukernel
    conv_lhs => rw [hfun]
    exact UQ_add _ _ _ _ hψm hψb hτc.measurable ⟨_, hτb⟩ (hKc.sub hτc).measurable
      ⟨_, fun x => (norm_sub_le _ _).trans (add_le_add (hKb x) (hτb x))⟩ z z'
  unfold pairwiseSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => hsplit _ _

/-! ### The bound on `𝓡 - Q` -/

/-- **`|(𝓡 + 𝔇_N T_1) - 𝔇_N P_0| ≤ CU p + R + o(p)`** (rev3 L1256-1266, L1306-1446; B.2.1 (c)):
for `e` solving `eq:res` and a maximal row-good `𝒢` at new variables satisfying `NewGood`, with
`|d_{ik}| ≤ B_{ik}` and `U^{K_ε} = U^{K^τ} + U^{K_ε - K^τ}` on pairs: the `U` terms combine with
`eq:replace` into `N⁻¹ ∑ U^{K_ε - K^τ}` (`≤ CU p`); the weight derivatives, `∑ w_i w_j B^τ`
(`eq:pairtotal` and the rows of `B^τ` at the `≼ p` omitted labels) and the common-label reductions
are `≪ p`; the triple sums are `≤ 27 (p L^{-κ/4} + N^{-20} X)` (`fixedCore_tripleSum_le_colour`,
`X` from the rows of `eq:active`); the `m`-terms live on pairs meeting `𝒢ᶜ` and are `≤ R`
(`eq:R`, `|d_i| ≤ B_i`). -/
theorem PairEnv.abs_taylorRHS_sub_DP0Expand_le (e : PairEnv) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    {Zn : Config N} {ev : Fin N → Pos} {𝒢 : Finset (Fin N)} {Cb σ K c CU : ℝ}
    (hχ : IsCutoffProfile e.χ) (hCb : 0 ≤ Cb) (hK : 0 ≤ K)
    (hG : e.NewGood N t Zn Cb σ K c CU) (hres : e.ResidualEq N t Zn ev)
    (h𝒢 : IsMaximalRowGood e N t Zn σ 𝒢)
    (hdom : ∀ i k, ‖e.dik N t (Zn i) (Zn k)‖ ≤ e.Bik Cb N t (Zn i) (Zn k))
    (hU : pairwiseSum (e.UEps t) Zn =
      pairwiseSum (e.ctx.Ukernel (e.Ktau N) t) Zn + pairwiseSum (e.UDiff N t) Zn) :
    |e.taylorRHS t Zn (e.dRow N t Zn) ev - e.DP0Expand N t Zn ev| ≤
      CU * pLong e.β e.κ N + e.Rlong Cb N t Zn ev 𝒢 +
        (6 * K * lScale N ^ (-c) * pLong e.β e.κ N +
          K * lScale N ^ σ * pLong e.β e.κ N * (K * lScale N ^ σ * lScale N ^ (-c)) +
          54 * (pLong e.β e.κ N * lScale N ^ (-(e.κ / 4)) + (N : ℝ) ^ (-(20 : ℝ)) *
            ((N : ℝ) * (K * lScale N ^ σ) ^ 2 * (D0Long e.κ N ^ 2 * MLong e.β N *
              AStarLong e.β e.κ N * (tauLong e.β e.κ N + mLong e.β e.κ N))))) := by
  classical
  -- elementary signs
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hL0 : 0 < lScale N := fixedCore_lScale_pos hN
  have hp0 : 0 ≤ pLong e.β e.κ N := (fixedCore_pLong_pos _ _ hN).le
  have hLc : 0 ≤ lScale N ^ (-c) := (Real.rpow_pos_of_pos hL0 _).le
  have hLσ : 0 ≤ lScale N ^ σ := (Real.rpow_pos_of_pos hL0 _).le
  have hKL : 0 ≤ K * lScale N ^ σ := mul_nonneg hK hLσ
  have hδ : 0 ≤ K * lScale N ^ (-c) * pLong e.β e.κ N := mul_nonneg (mul_nonneg hK hLc) hp0
  have hm0 : 0 < mLong e.β e.κ N := Real.rpow_pos_of_pos hL0 _
  have hτ0 : 0 ≤ tauLong e.β e.κ N := (Real.rpow_pos_of_pos hL0 _).le
  have hε : 0 ≤ cutoffScale e.β N := by unfold cutoffScale; positivity
  have hM0 : 0 ≤ MLong e.β N := by unfold MLong; positivity
  have hA0 : 0 ≤ AStarLong e.β e.κ N := (Real.rpow_pos_of_pos hL0 _).le
  have hD0 : 0 ≤ D0Long e.κ N := (Real.rpow_pos_of_pos hL0 _).le
  have hw := e.weight_mem_Icc hχ N t Zn
  obtain ⟨hcard, hw𝒢, hrows⟩ := hG.active 𝒢 h𝒢
  have hB0 : ∀ i, 0 ≤ e.Bi Cb N t Zn i := fun i => by
    unfold PairEnv.Bi AvgCtx.bRow
    exact Finset.sum_nonneg fun k _ => AvgCtx.bPair_nonneg_fixedCore _ hCb hε N hm0.le t _ _
  have hdB : ∀ i, ‖e.dRow N t Zn i‖ ≤ e.Bi Cb N t Zn i := fun i => by
    unfold PairEnv.dRow velocityShift PairEnv.Bi AvgCtx.bRow
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hdom i k)
  have hW1 : ∀ i j, |1 - e.weight N t Zn i * e.weight N t Zn j| ≤ 1 := fun i j => by
    have h1 := mul_nonneg (hw i).1 (hw j).1
    have h2 : e.weight N t Zn i * e.weight N t Zn j ≤ 1 :=
      (mul_le_mul_of_nonneg_right (hw i).2 (hw j).1).trans (by rw [one_mul]; exact (hw j).2)
    rw [abs_le]; constructor <;> linarith
  -- opaque names for the pair terms
  obtain ⟨U, hU'⟩ : ∃ U : Fin N → Fin N → ℝ,
      ∀ i j, U i j = e.ctx.Ukernel (e.Ktau N) t (Zn i) (Zn j) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Bt, hBt'⟩ : ∃ Bt : Fin N → Fin N → ℝ,
      ∀ i j, Bt i j = e.primB N (tauLong e.β e.κ N) t (Zn i) (Zn j) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨O, hO'⟩ : ∃ O : Fin N → Fin N → ℝ, ∀ i j,
      O i j = (1 - e.weight N t Zn i * e.weight N t Zn j) * Bt i j := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Gw, hGw'⟩ : ∃ Gw : Fin N → Fin N → ℝ, ∀ i j,
      Gw i j = e.weight N t Zn i * e.weight N t Zn j *
        inner ℝ (e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j)) (ev i) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Hw, hHw'⟩ : ∃ Hw : Fin N → Fin N → ℝ, ∀ i j,
      Hw i j = e.weight N t Zn i * e.weight N t Zn j *
        inner ℝ (e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j)) (e.dRow N t Zn i) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨GG, hGG'⟩ : ∃ GG : Fin N → Fin N → ℝ, ∀ i j, GG i j = Gw i j + Gw j i :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨HH, hHH'⟩ : ∃ HH : Fin N → Fin N → ℝ, ∀ i j, HH i j = Hw i j + Hw j i :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨E, hE'⟩ : ∃ E : Fin N → Fin N → ℝ, ∀ i j,
      E i j = (1 - e.weight N t Zn i * e.weight N t Zn j) *
        (e.primB N (mLong e.β e.κ N) t (Zn i) (Zn j) +
          inner ℝ (e.gP N (mLong e.β e.κ N) t (Zn i) (Zn j)) (ev i) +
          inner ℝ (e.gP N (mLong e.β e.κ N) t (Zn j) (Zn i)) (ev j) -
          inner ℝ (e.hP N (mLong e.β e.κ N) t (Zn i) (Zn j)) (e.dRow N t Zn i) -
          inner ℝ (e.hP N (mLong e.β e.κ N) t (Zn j) (Zn i)) (e.dRow N t Zn j)) :=
    ⟨_, fun _ _ => rfl⟩
  -- the decomposition of `𝔇_N P_0`
  have hA : e.DP0Expand N t Zn ev - e.weightDerivSum N t Zn ev =
      -((N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, U i j) + ∑ i, ∑ j ∈ Finset.Ioi i, Bt i j -
        ∑ i, ∑ j ∈ Finset.Ioi i, O i j + ∑ i, ∑ j ∈ Finset.Ioi i, GG i j -
        ∑ i, ∑ j ∈ Finset.Ioi i, HH i j + ∑ i, ∑ j ∈ Finset.Ioi i, E i j := by
    have h1 : e.DP0Expand N t Zn ev - e.weightDerivSum N t Zn ev =
        ∑ i, ∑ j ∈ Finset.Ioi i, (-((N : ℝ)⁻¹ * U i j) + Bt i j - O i j + GG i j - HH i j +
          E i j) := by
      unfold PairEnv.DP0Expand
      rw [add_sub_cancel_left]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hU', hO', hBt', hGG', hGw', hGw', hHH', hHw', hHw', hE']
      unfold PairEnv.DPairForm
      ring
    rw [h1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      Finset.mul_sum]
  -- 1. `eq:replace`
  have b1 := abs_le.1 (hG.replace ev hres)
  -- 2. the `U^{K_ε - K^τ}` term
  have hSU : ∑ i, ∑ j ∈ Finset.Ioi i, U i j = pairwiseSum (e.ctx.Ukernel (e.Ktau N) t) Zn := by
    unfold pairwiseSum; simp only [hU']
  have b2 : |(N : ℝ)⁻¹ * pairwiseSum (e.UDiff N t) Zn| ≤ CU * pLong e.β e.κ N := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hN0.le)]; exact hG.pair_U
  have b2' := abs_le.1 b2
  -- 3. the weight derivatives
  have b3 := abs_le.1 (hG.weight_deriv ev hres)
  -- 4. `∑ B^τ`
  have hSB : ∑ i, ∑ j ∈ Finset.Ioi i, Bt i j = pairwiseSum (e.primB N (tauLong e.β e.κ N) t) Zn := by
    unfold pairwiseSum; simp only [hBt']
  have b4 : |∑ i, ∑ j ∈ Finset.Ioi i, Bt i j| ≤ K * lScale N ^ (-c) * pLong e.β e.κ N := by
    rw [hSB]; exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) hG.pair_P
  have b4' := abs_le.1 b4
  -- 5. the omitted rows of `B^τ`
  have b5 : |∑ i, ∑ j ∈ Finset.Ioi i, O i j| ≤
      K * lScale N ^ σ * pLong e.β e.κ N * (K * lScale N ^ σ * lScale N ^ (-c)) := by
    refine (abs_sum_Ioi_le_of_vanish O 𝒢 (fun i hi j hj => by
      rw [hO', hw𝒢 i hi, hw𝒢 j hj]; ring)).trans ?_
    calc ∑ a ∈ 𝒢ᶜ, ∑ b ∈ Finset.univ.erase a, (|O a b| + |O b a|)
        ≤ ∑ a ∈ 𝒢ᶜ, K * lScale N ^ σ * lScale N ^ (-c) := by
          refine Finset.sum_le_sum fun a _ => le_trans (Finset.sum_le_sum fun b _ => ?_)
            (hG.rows_Btau a)
          rw [hO', hO', abs_mul, abs_mul, hBt', hBt']
          have := hW1 a b
          have := hW1 b a
          have := abs_nonneg (e.primB N (tauLong e.β e.κ N) t (Zn a) (Zn b))
          have := abs_nonneg (e.primB N (tauLong e.β e.κ N) t (Zn b) (Zn a))
          nlinarith
      _ = (𝒢ᶜ.card : ℝ) * (K * lScale N ^ σ * lScale N ^ (-c)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (mul_nonneg hKL hLc)
  have b5' := abs_le.1 b5
  -- the bound `X` on the rows entering the colourings
  set X : ℝ := (N : ℝ) * (K * lScale N ^ σ) ^ 2 * (D0Long e.κ N ^ 2 * MLong e.β N *
    AStarLong e.β e.κ N * (tauLong e.β e.κ N + mLong e.β e.κ N)) with hX
  have hcardN : (𝒢.card : ℝ) ≤ N := by
    have := Finset.card_le_univ 𝒢
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have hsumX : ∀ (Y : ℝ) (F : Fin N → ℝ), 0 ≤ Y → (∀ i ∈ 𝒢, F i ≤ Y) →
      (N : ℝ) * Y ≤ X → ∑ i ∈ 𝒢, F i ≤ X := by
    intro Y F hY hF hYX
    calc ∑ i ∈ 𝒢, F i ≤ 𝒢.card • Y := Finset.sum_le_card_nsmul _ _ _ hF
      _ = (𝒢.card : ℝ) * Y := nsmul_eq_mul _ _
      _ ≤ (N : ℝ) * Y := mul_le_mul_of_nonneg_right hcardN hY
      _ ≤ X := hYX
  have hq0 : ∀ i, 0 ≤ e.qLab Cb N t Zn i := fun i => by
    unfold PairEnv.qLab; have := hB0 i; positivity
  have hCrow : ∀ i ∈ 𝒢, ∑ k ∈ Finset.univ.erase i, ‖e.Cik N t Zn i k‖ ≤
      K * lScale N ^ σ * (D0Long e.κ N * AStarLong e.β e.κ N) := fun i hi => by
    have := (hrows i hi).2.2; have := hq0 i; linarith
  have hBq : ∀ i ∈ 𝒢, e.Bi Cb N t Zn i ≤
      mLong e.β e.κ N * (K * lScale N ^ σ * (D0Long e.κ N * AStarLong e.β e.κ N)) := by
    intro i hi
    have h1 : e.Bi Cb N t Zn i ≤ mLong e.β e.κ N * e.qLab Cb N t Zn i := by
      unfold PairEnv.qLab; rw [mul_add, mul_div_cancel₀ _ hm0.ne']; linarith
    have h2 : e.qLab Cb N t Zn i ≤ K * lScale N ^ σ * (D0Long e.κ N * AStarLong e.β e.κ N) := by
      have := (hrows i hi).2.2
      have : 0 ≤ ∑ k ∈ Finset.univ.erase i, ‖e.Cik N t Zn i k‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hm0.le)
  have hrowsum : ∀ (D : Fin N → Fin N → Pos) (i : Fin N) (b : ℝ),
      ∑ j ∈ Finset.univ.erase i, (‖D i j‖ + ‖D j i‖) ≤ b →
      ∑ j ∈ Finset.univ.erase i, ‖D i j‖ ≤ b := fun D i b h =>
    le_trans (Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (norm_nonneg _)) h
  have hXg : ∑ i ∈ 𝒢, (∑ j ∈ Finset.univ.erase i, ‖e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j)‖) *
      (∑ k ∈ Finset.univ.erase i, ‖e.Cik N t Zn i k‖) ≤ X := by
    refine hsumX ((K * lScale N ^ σ * (D0Long e.κ N * tauLong e.β e.κ N * MLong e.β N)) *
      (K * lScale N ^ σ * (D0Long e.κ N * AStarLong e.β e.κ N))) _
      (mul_nonneg (mul_nonneg hKL (mul_nonneg (mul_nonneg hD0 hτ0) hM0))
        (mul_nonneg hKL (mul_nonneg hD0 hA0))) (fun i hi => ?_) ?_
    · exact mul_le_mul (hrowsum (fun i j => e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j)) i _
        (hrows i hi).1) (hCrow i hi) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (mul_nonneg hKL (mul_nonneg (mul_nonneg hD0 hτ0) hM0))
    · rw [hX]
      have h0 : 0 ≤ (N : ℝ) * (K * lScale N ^ σ) ^ 2 * (D0Long e.κ N ^ 2 * MLong e.β N *
          AStarLong e.β e.κ N) := by positivity
      have := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm0.le :
        tauLong e.β e.κ N ≤ tauLong e.β e.κ N + mLong e.β e.κ N) h0
      calc _ = (N : ℝ) * (K * lScale N ^ σ) ^ 2 * (D0Long e.κ N ^ 2 * MLong e.β N *
            AStarLong e.β e.κ N) * tauLong e.β e.κ N := by ring
        _ ≤ _ := this
        _ = _ := by ring
  have hXh : ∑ i ∈ 𝒢, (∑ j ∈ Finset.univ.erase i, ‖e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j)‖) *
      (∑ k ∈ Finset.univ.erase i, ‖e.dik N t (Zn i) (Zn k)‖) ≤ X := by
    refine hsumX ((K * lScale N ^ σ * (D0Long e.κ N * MLong e.β N)) *
      (mLong e.β e.κ N * (K * lScale N ^ σ * (D0Long e.κ N * AStarLong e.β e.κ N)))) _
      (mul_nonneg (mul_nonneg hKL (mul_nonneg hD0 hM0))
        (mul_nonneg hm0.le (mul_nonneg hKL (mul_nonneg hD0 hA0)))) (fun i hi => ?_) ?_
    · have hdi : ∑ k ∈ Finset.univ.erase i, ‖e.dik N t (Zn i) (Zn k)‖ ≤ e.Bi Cb N t Zn i := by
        unfold PairEnv.Bi AvgCtx.bRow
        exact Finset.sum_le_sum fun k _ => hdom i k
      exact mul_le_mul (hrowsum (fun i j => e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j)) i _
        (hrows i hi).2.1) (hdi.trans (hBq i hi)) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (mul_nonneg hKL (mul_nonneg hD0 hM0))
    · rw [hX]
      have h0 : 0 ≤ (N : ℝ) * (K * lScale N ^ σ) ^ 2 * (D0Long e.κ N ^ 2 * MLong e.β N *
          AStarLong e.β e.κ N) := by positivity
      have := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hτ0 :
        mLong e.β e.κ N ≤ tauLong e.β e.κ N + mLong e.β e.κ N) h0
      calc _ = (N : ℝ) * (K * lScale N ^ σ) ^ 2 * (D0Long e.κ N ^ 2 * MLong e.β N *
            AStarLong e.β e.κ N) * mLong e.β e.κ N := by ring
        _ ≤ _ := this
        _ = _ := by ring
  have hb0 : 0 ≤ pLong e.β e.κ N * lScale N ^ (-(e.κ / 4)) :=
    mul_nonneg hp0 (Real.rpow_pos_of_pos hL0 _).le
  have hcol := hG.colour ev hres 𝒢 h𝒢
  -- 6. the velocity terms
  have hSG : ∑ i, ∑ j ∈ Finset.Ioi i, GG i j = ∑ i, ∑ j ∈ Finset.univ.erase i,
      e.weight N t Zn i * e.weight N t Zn j *
        inner ℝ (e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j)) (ev i) := by
    simp only [hGG']
    rw [sum_Ioi_add_swap Gw]
    simp only [hGw']
  have b6 : |∑ i, ∑ j ∈ Finset.Ioi i, GG i j| ≤ K * lScale N ^ (-c) * pLong e.β e.κ N +
      27 * (pLong e.β e.κ N * lScale N ^ (-(e.κ / 4)) + (N : ℝ) ^ (-(20 : ℝ)) * X) := by
    rw [hSG]
    have h1 := hG.vel_common ev hres 𝒢 h𝒢
    have h2 := fixedCore_tripleSum_le_colour 𝒢
      (fun i j => e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j)) (fun i k => e.Cik N t Zn i k) hb0
      (le_trans (by
        exact_mod_cast Finset.card_le_card (fun ξ hξ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ ⊢
          exact fun h => hξ h.2)) hcol) hXg
    have := abs_sub_abs_le_abs_sub (∑ i, ∑ j ∈ Finset.univ.erase i,
      e.weight N t Zn i * e.weight N t Zn j *
        inner ℝ (e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j)) (ev i))
      (tripleSum 𝒢 (fun i j k => inner ℝ (e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j))
        (e.Cik N t Zn i k)))
    linarith
  have b6' := abs_le.1 b6
  -- 7. the position terms
  have hSH : ∑ i, ∑ j ∈ Finset.Ioi i, HH i j = ∑ i, ∑ j ∈ Finset.univ.erase i,
      e.weight N t Zn i * e.weight N t Zn j *
        inner ℝ (e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j)) (e.dRow N t Zn i) := by
    simp only [hHH']
    rw [sum_Ioi_add_swap Hw]
    simp only [hHw']
  have b7 : |∑ i, ∑ j ∈ Finset.Ioi i, HH i j| ≤ K * lScale N ^ (-c) * pLong e.β e.κ N +
      27 * (pLong e.β e.κ N * lScale N ^ (-(e.κ / 4)) + (N : ℝ) ^ (-(20 : ℝ)) * X) := by
    rw [hSH]
    have h1 := hG.pos_common ev hres 𝒢 h𝒢
    have h2 := fixedCore_tripleSum_le_colour 𝒢
      (fun i j => e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j)) (fun i k => e.dik N t (Zn i) (Zn k))
      hb0
      (le_trans (by
        exact_mod_cast Finset.card_le_card (fun ξ hξ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ ⊢
          exact fun h => hξ h.1)) hcol) hXh
    have := abs_sub_abs_le_abs_sub (∑ i, ∑ j ∈ Finset.univ.erase i,
      e.weight N t Zn i * e.weight N t Zn j *
        inner ℝ (e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j)) (e.dRow N t Zn i))
      (tripleSum 𝒢 (fun i j k => inner ℝ (e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j))
        (e.dik N t (Zn i) (Zn k))))
    linarith
  have b7' := abs_le.1 b7
  -- 8. the `m`-terms on pairs meeting `𝒢ᶜ`
  obtain ⟨r, hr'⟩ : ∃ r : Fin N → Fin N → ℝ, ∀ i j, r i j =
      if i ∈ 𝒢 ∧ j ∈ 𝒢 then 0 else
        |e.primB N (mLong e.β e.κ N) t (Zn i) (Zn j)| +
          ‖e.hP N (mLong e.β e.κ N) t (Zn i) (Zn j)‖ * e.Bi Cb N t Zn i +
          ‖e.gP N (mLong e.β e.κ N) t (Zn i) (Zn j)‖ * ‖ev i‖ := ⟨_, fun _ _ => rfl⟩
  have hEr : ∀ i j, |E i j| ≤ r i j + r j i := by
    intro i j
    by_cases h : i ∈ 𝒢 ∧ j ∈ 𝒢
    · rw [hE', hw𝒢 i h.1, hw𝒢 j h.2, hr', hr']; simp [h.1, h.2]
    · have h' : ¬ (j ∈ 𝒢 ∧ i ∈ 𝒢) := fun h' => h ⟨h'.2, h'.1⟩
      rw [hE', hr', hr']
      simp only [h, h', ↓reduceIte]
      rw [abs_mul]
      have i1 := abs_real_inner_le_norm (e.gP N (mLong e.β e.κ N) t (Zn i) (Zn j)) (ev i)
      have i2 := abs_real_inner_le_norm (e.gP N (mLong e.β e.κ N) t (Zn j) (Zn i)) (ev j)
      have i3 := abs_real_inner_le_norm (e.hP N (mLong e.β e.κ N) t (Zn i) (Zn j))
        (e.dRow N t Zn i)
      have i4 := abs_real_inner_le_norm (e.hP N (mLong e.β e.κ N) t (Zn j) (Zn i))
        (e.dRow N t Zn j)
      have j3 := mul_le_mul_of_nonneg_left (hdB i)
        (norm_nonneg (e.hP N (mLong e.β e.κ N) t (Zn i) (Zn j)))
      have j4 := mul_le_mul_of_nonneg_left (hdB j)
        (norm_nonneg (e.hP N (mLong e.β e.κ N) t (Zn j) (Zn i)))
      have k1 := abs_nonneg (e.primB N (mLong e.β e.κ N) t (Zn j) (Zn i))
      have hS : |e.primB N (mLong e.β e.κ N) t (Zn i) (Zn j) +
          inner ℝ (e.gP N (mLong e.β e.κ N) t (Zn i) (Zn j)) (ev i) +
          inner ℝ (e.gP N (mLong e.β e.κ N) t (Zn j) (Zn i)) (ev j) -
          inner ℝ (e.hP N (mLong e.β e.κ N) t (Zn i) (Zn j)) (e.dRow N t Zn i) -
          inner ℝ (e.hP N (mLong e.β e.κ N) t (Zn j) (Zn i)) (e.dRow N t Zn j)| ≤
          (|e.primB N (mLong e.β e.κ N) t (Zn i) (Zn j)| +
            ‖e.hP N (mLong e.β e.κ N) t (Zn i) (Zn j)‖ * e.Bi Cb N t Zn i +
            ‖e.gP N (mLong e.β e.κ N) t (Zn i) (Zn j)‖ * ‖ev i‖) +
          (|e.primB N (mLong e.β e.κ N) t (Zn j) (Zn i)| +
            ‖e.hP N (mLong e.β e.κ N) t (Zn j) (Zn i)‖ * e.Bi Cb N t Zn j +
            ‖e.gP N (mLong e.β e.κ N) t (Zn j) (Zn i)‖ * ‖ev j‖) := by
        have a0 := abs_le.1 (le_refl |e.primB N (mLong e.β e.κ N) t (Zn i) (Zn j)|)
        have a1 := abs_le.1 i1
        have a2 := abs_le.1 i2
        have a3 := abs_le.1 i3
        have a4 := abs_le.1 i4
        rw [abs_le]; constructor <;> linarith
      have hS0 := abs_nonneg (e.primB N (mLong e.β e.κ N) t (Zn i) (Zn j) +
          inner ℝ (e.gP N (mLong e.β e.κ N) t (Zn i) (Zn j)) (ev i) +
          inner ℝ (e.gP N (mLong e.β e.κ N) t (Zn j) (Zn i)) (ev j) -
          inner ℝ (e.hP N (mLong e.β e.κ N) t (Zn i) (Zn j)) (e.dRow N t Zn i) -
          inner ℝ (e.hP N (mLong e.β e.κ N) t (Zn j) (Zn i)) (e.dRow N t Zn j))
      exact (mul_le_mul_of_nonneg_right (hW1 i j) hS0).trans ((one_mul _).le.trans hS)
  have b8 : |∑ i, ∑ j ∈ Finset.Ioi i, E i j| ≤ e.Rlong Cb N t Zn ev 𝒢 := by
    have hR : e.Rlong Cb N t Zn ev 𝒢 = ∑ i, ∑ j ∈ Finset.Ioi i, (r i j + r j i) := by
      rw [sum_Ioi_add_swap r]
      unfold PairEnv.Rlong
      simp only [hr']
    rw [hR]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hEr i j))
  have b8' := abs_le.1 b8
  -- assembling
  have key : e.taylorRHS t Zn (e.dRow N t Zn) ev - e.DP0Expand N t Zn ev =
      (e.taylorRHS t Zn (e.dRow N t Zn) ev + (N : ℝ)⁻¹ * pairwiseSum (e.UEps t) Zn) -
        (N : ℝ)⁻¹ * pairwiseSum (e.UDiff N t) Zn - e.weightDerivSum N t Zn ev -
        ∑ i, ∑ j ∈ Finset.Ioi i, Bt i j + ∑ i, ∑ j ∈ Finset.Ioi i, O i j -
        ∑ i, ∑ j ∈ Finset.Ioi i, GG i j + ∑ i, ∑ j ∈ Finset.Ioi i, HH i j -
        ∑ i, ∑ j ∈ Finset.Ioi i, E i j := by
    have := hA
    rw [hSU] at this
    rw [hU]
    linear_combination -this
  rw [key, abs_le]
  constructor <;> linarith

end CoulombCutoff

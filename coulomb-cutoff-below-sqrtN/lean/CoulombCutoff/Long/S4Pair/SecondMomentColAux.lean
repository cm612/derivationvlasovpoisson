module

public import CoulombCutoff.Long.S4Pair.SecondMomentAux
public import CoulombCutoff.Long.S4Pair.SecondMomentLeafAux

/-!
# rev3 §4.6: pieces of the per-colouring estimates of `conditional_second_moment` (B.4.13)

Auxiliary to `second_moment_coeff_one_colouring` and `second_moment_sums_one_colouring`
(`SecondMoment.lean`; rev3 L1364-1440, = rev4 A.S4.19-21); no numbered statement is realised here.

* Deterministic pieces: `d_{ii} = 0` (`PairEnv.secmom_dik_self`, the kernel is odd), so
  `|∑_{k∈K'} d_{ik}| ≤ ∑_{k≠i} |d_{ik}|` (`secmom_norm_sum_le_row`); monotonicity of the row-good
  condition in its subpower (`secmom_isRowGoodLong_mono`), existence of a maximal row-good set
  (`secmom_exists_maximalRowGood`, `∅` is row-good) and `|𝒢ᶜ| ≤ |𝒢₀ᶜ|` for a maximal `𝒢`
  (`secmom_compl_card_le`).
* The union over prescribed omissions (rev3 L1374-1376: "we can first test each prescribed
  omission of at most `C_A p` labels; there are at most `exp(O_A(p log N))` choices"):
  `#{G : |Gᶜ| ≤ r} ≤ (N + 1)^r` (`secmom_card_omissions`), the union bound
  (`secmom_measure_union_omissions`), and the numerics `(N + 1)^r e^{-p L^{κ/8}} ≤ e^{-(A+3)p}`
  for `r ≤ C L^{κ/16} p` (`secmom_union_numerics`); four exceptional sets at `A + 3` combine to
  one at `A` (`secmom_exc_combine`).
* `|C| L^{σ} D_0 A_* ≤ L^{1/2}` for `σ ≤ κ/16` (`secmom_trunc_numerics`): the truncation
  `min(|a_i|², L)` of rev3 L1401-1404 does not truncate.
* `H_{h^τ}` (`PairEnv.HDh`, L1405-1407, `D = h^τ`), the Bernstein bound on its sampled rows
  (`secmom_HDh_rows`, L1411-1412; from `hrow_bernstein_rows` and `SecondMomentLeafAux`) and the
  velocity coefficient bound for one prescribed omission (`secmom_vel_sq_omission`, L1384-1404;
  conditional Bernstein `smla_bernstein_cond` given the sorried leaf `smla_vel_mean_sq`).

Differs from the paper: the union over omissions is made over all `G` with
`|Gᶜ| ≤ C L^{κ/16} p` (the paper: `≤ C_A p`); the size of the omission of a maximal row-good set
is bounded through a row-good set at the subpower `min(σ, κ/16)` (`rowGood` is monotone in the
subpower), so the count `exp(O(L^{κ/16} p log N))` is absorbed by the per-omission exceptions
`e^{-p L^{κ/8}}` (the paper's are `e^{-c p L^{2κ}}`, `2e^{-c p L^{κ/4}}`).

Main declarations: `PairEnv.secmom_dik_self`, `secmom_norm_sum_le_row`, `secmom_card_omissions`,
`secmom_measure_union_omissions`, `secmom_union_numerics`, `secmom_exc_combine`,
`secmom_trunc_numerics`, `PairEnv.HDh`, `secmom_HDh_rows`, `secmom_vel_sq_omission`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open scoped ENNReal

/-! ### Deterministic pieces -/

/-- `d_{ii} = 0`: the relative path of a point with itself is `0` and `K^m(0) = χ(0) K_ε(0) = 0`
(the kernel is odd). -/
theorem PairEnv.secmom_dik_self (e : PairEnv) {ε C₀ : ℝ}
    (hK : IsCutoffKernel e.ω ε C₀ e.Kε) (N : ℕ) (t : ℝ) (z : Phase) : e.dik N t z z = 0 := by
  unfold PairEnv.dik AvgCtx.dPair AvgCtx.shiftK AvgCtx.relPos
  simp [hK.apply_zero]

/-- `|∑_{k∈K'} F_{ik}| ≤ ∑_{k≠i} |F_{ik}|` for a pair function vanishing on the diagonal. -/
theorem secmom_norm_sum_le_row {N : ℕ} (F : Fin N → Fin N → Pos) (hF : ∀ i, F i i = 0)
    (K' : Finset (Fin N)) (i : Fin N) :
    ‖∑ k ∈ K', F i k‖ ≤ ∑ k ∈ Finset.univ.erase i, ‖F i k‖ := by
  classical
  rw [← Finset.sum_erase K' (hF i)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
    norm_nonneg _)
  intro k hk
  exact Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hk, Finset.mem_univ _⟩

/-- `|d_{ik}| ≤ B_{ik}` at any constant `C_b ≥ C_d`, from the domination
`|d_{ik}| + m|A_{ik}| ≤ B_{ik}(C_d)` (`shift_domination`; `B` is linear in its constant). -/
theorem PairEnv.secmom_dik_le_Bik (e : PairEnv) {Cd Cb : ℝ} (hCb : 0 < Cb) (hCd : Cd ≤ Cb)
    {N : ℕ} (hm : 0 ≤ mLong e.β e.κ N) (t : ℝ) (z z' : Phase)
    (h : ‖e.dik N t z z'‖ + mLong e.β e.κ N * ‖e.Aik N t z z'‖ ≤
      e.sctx.bPair Cd (cutoffScale e.β N) N (mLong e.β e.κ N) t z z') :
    ‖e.dik N t z z'‖ ≤ e.Bik Cb N t z z' := by
  rw [e.each_bPair_rescale hCb.ne' Cd N t z z'] at h
  have hB := PairEnv.Bik_nonneg e hCb.le (N := N) hm t z z'
  have h1 : Cd / Cb ≤ 1 := (div_le_one hCb).2 hCd
  have hA : 0 ≤ mLong e.β e.κ N * ‖e.Aik N t z z'‖ := mul_nonneg hm (norm_nonneg _)
  nlinarith

/-- `B_i ≤ B^{enl}_i(3 C_b)` (`B_{ik} ≤ 3 B^{enl}_{ik}`, `taylor_bPair_le_enl`, and the
enlarged kernel is linear in its constant). -/
theorem PairEnv.secmom_Bi_le_enl (e : PairEnv) {Cb : ℝ} (hCb : 0 ≤ Cb) {N : ℕ}
    (hm : 0 < mLong e.β e.κ N) (hε : 0 < cutoffScale e.β N)
    (hεm : cutoffScale e.β N ≤ 16 * mLong e.β e.κ N) (t : ℝ) (Zn : Config N)
    (hc : ∀ z z' : Phase, Continuous fun s : ℝ => e.sctx.relPos t (-s) z z') (i : Fin N) :
    e.Bi Cb N t Zn i ≤ e.sctx.bRowEnl (3 * Cb) (cutoffScale e.β N) (mLong e.β e.κ N) t Zn i := by
  show ∑ k ∈ Finset.univ.erase i, e.Bik Cb N t (Zn i) (Zn k) ≤
    ∑ k ∈ Finset.univ.erase i,
      e.sctx.bPairEnl (3 * Cb) (cutoffScale e.β N) N (mLong e.β e.κ N) t (Zn i) (Zn k)
  refine Finset.sum_le_sum fun k _ => ?_
  have h := taylor_bPair_le_enl e.sctx hCb hε N hm hεm t (Zn i) (Zn k) (hc _ _)
  have e3 : 3 * e.sctx.bPairEnl Cb (cutoffScale e.β N) N (mLong e.β e.κ N) t (Zn i) (Zn k) =
      e.sctx.bPairEnl (3 * Cb) (cutoffScale e.β N) N (mLong e.β e.κ N) t (Zn i) (Zn k) := by
    unfold AvgCtx.bPairEnl; ring
  exact h.trans e3.le

/-- The row-good condition is monotone in its subpower `σ` (only the `H_D` threshold
`D_0 L^σ τ³ M` depends on it). -/
theorem secmom_isRowGoodLong_mono (e : PairEnv) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (Zn : Config N)
    {σ σ' : ℝ} (hσ : σ' ≤ σ) {𝒢 : Finset (Fin N)} (h : IsRowGoodLong e N t Zn σ' 𝒢) :
    IsRowGoodLong e N t Zn σ 𝒢 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun i hi => (h4 i hi).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hL1 : 1 ≤ lScale N := lScale_one_le hN
  have hL0 : 0 < lScale N := by linarith
  have hD : 0 ≤ D0Long e.κ N := Real.rpow_nonneg hL0.le _
  have hτ : 0 ≤ tauLong e.β e.κ N := Real.rpow_nonneg hL0.le _
  have hM : 0 ≤ MLong e.β N := by unfold MLong; positivity
  have hσσ : lScale N ^ σ' ≤ lScale N ^ σ := Real.rpow_le_rpow_of_exponent_le hL1 hσ
  have := mul_le_mul_of_nonneg_right hσσ (by positivity : 0 ≤ tauLong e.β e.κ N ^ 3 * MLong e.β N)
  have := mul_le_mul_of_nonneg_left this hD
  simpa [mul_assoc] using this

/-- The empty set is row-good, so a row-good set of maximal cardinality exists. -/
theorem secmom_exists_maximalRowGood (e : PairEnv) {N : ℕ} (hN : 1 ≤ N) (t : ℝ)
    (Zn : Config N) (σ : ℝ) : ∃ 𝒢 : Finset (Fin N), IsMaximalRowGood e N t Zn σ 𝒢 := by
  classical
  have h0 : IsRowGoodLong e N t Zn σ ∅ := by
    refine ⟨fun i hi => absurd hi (Finset.notMem_empty _), fun k => ?_,
      fun i j _ _ => ⟨Finset.notMem_empty _, Finset.notMem_empty _⟩,
      fun i hi => absurd hi (Finset.notMem_empty _)⟩
    simp only [Finset.erase_empty, Finset.sum_empty]
    exact Real.rpow_nonneg (lScale_pos' hN).le _
  set S := (Finset.univ : Finset (Finset (Fin N))).filter (fun G => IsRowGoodLong e N t Zn σ G)
  have hS : S.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩⟩
  obtain ⟨G, hG, hmax⟩ := Finset.exists_max_image S Finset.card hS
  refine ⟨G, (Finset.mem_filter.1 hG).2, fun G' hG' => hmax G' ?_⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hG'⟩

/-- A maximal row-good set omits at most as many labels as any row-good set. -/
theorem secmom_compl_card_le (e : PairEnv) {N : ℕ} (t : ℝ) (Zn : Config N) (σ : ℝ)
    {𝒢 𝒢₀ : Finset (Fin N)} (h𝒢 : IsMaximalRowGood e N t Zn σ 𝒢)
    (h𝒢₀ : IsRowGoodLong e N t Zn σ 𝒢₀) : 𝒢ᶜ.card ≤ 𝒢₀ᶜ.card := by
  classical
  have := h𝒢.2 𝒢₀ h𝒢₀
  rw [Finset.card_compl, Finset.card_compl]
  omega

/-! ### The union over prescribed omissions -/

/-- `#{G ⊆ [N] : |Gᶜ| ≤ r} ≤ (N + 1)^r` (each complement is the range of a map
`Fin r → Option (Fin N)`). -/
theorem secmom_card_omissions (N r : ℕ) :
    ((Finset.univ : Finset (Finset (Fin N))).filter (fun G => Gᶜ.card ≤ r)).card ≤
      (N + 1) ^ r := by
  classical
  set g : (Fin r → Option (Fin N)) → Finset (Fin N) :=
    fun f => (Finset.univ.filter (fun k => ∃ i, f i = some k))ᶜ with hg
  have hsub : (Finset.univ : Finset (Finset (Fin N))).filter (fun G => Gᶜ.card ≤ r) ⊆
      Finset.univ.image g := by
    intro G hG
    have hc : Gᶜ.card ≤ r := (Finset.mem_filter.1 hG).2
    rw [Finset.mem_image]
    set emb := Gᶜ.orderEmbOfFin (rfl : Gᶜ.card = Gᶜ.card) with hemb
    refine ⟨fun i => if h : (i : ℕ) < Gᶜ.card then some (emb ⟨i, h⟩) else none,
      Finset.mem_univ _, ?_⟩
    ext k
    have hrange := Gᶜ.range_orderEmbOfFin (rfl : Gᶜ.card = Gᶜ.card)
    simp only [hg, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hk
      by_contra hkG
      apply hk
      have : k ∈ Set.range emb := by
        rw [hemb, hrange]; simpa using hkG
      obtain ⟨j, hj⟩ := this
      refine ⟨⟨j, lt_of_lt_of_le j.2 hc⟩, ?_⟩
      simp [j.2, hj]
    · rintro hkG ⟨i, hi⟩
      by_cases h : (i : ℕ) < Gᶜ.card
      · simp only [h, dite_true, Option.some.injEq] at hi
        have : k ∈ Set.range emb := ⟨_, hi⟩
        rw [hemb, hrange] at this
        simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe] at this
        exact this hkG
      · simp [h] at hi
  calc ((Finset.univ : Finset (Finset (Fin N))).filter (fun G => Gᶜ.card ≤ r)).card
      ≤ (Finset.univ.image g).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin r → Option (Fin N))).card := Finset.card_image_le
    _ = (N + 1) ^ r := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
          Fintype.card_fin]

/-- The union bound over the prescribed omissions `|Gᶜ| ≤ r`. -/
theorem secmom_measure_union_omissions {N : ℕ} (ν : Measure (Config N)) (r : ℕ)
    (S : Finset (Fin N) → Set (Config N)) {δ : ℝ}
    (hS : ∀ G : Finset (Fin N), ν (S G) ≤ ENNReal.ofReal δ) :
    ν (⋃ G ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun G => Gᶜ.card ≤ r), S G) ≤
      ENNReal.ofReal (((N : ℝ) + 1) ^ r * δ) := by
  classical
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun G _ => hS G).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc := secmom_card_omissions N r
  calc (((Finset.univ : Finset (Finset (Fin N))).filter (fun G => Gᶜ.card ≤ r)).card : ℝ≥0∞) *
        ENNReal.ofReal δ
      ≤ (((N + 1) ^ r : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ := by gcongr
    _ = ENNReal.ofReal (((N : ℝ) + 1) ^ r * δ) := by
        rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
        push_cast
        rfl

/-- **Numerics of the union over omissions**: for `r ≤ C L^{κ/16} p` and `N` large,
`(N + 1)^r e^{-p L^{κ/8}} ≤ e^{-(A+3) p}` (`log(N + 1) ≤ (N + 1)^s / s`, `L^{κ/16} = N^{κ/672}`). -/
theorem secmom_union_numerics {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (C A : ℝ) (p : ℕ → ℝ)
    (hp : ∀ N, 0 ≤ p N) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ r : ℕ, (r : ℝ) ≤ C * lScale N ^ (κ / 16) * p N →
      ((N : ℝ) + 1) ^ r * Real.exp (-(p N * lScale N ^ (κ / 8))) ≤
        Real.exp (-((A + 3) * p N)) := by
  set s : ℝ := κ / 1344 with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_le_lScale_rpow (2 * (|A| + 3)) (by positivity : 0 < κ / 8)
  have hT : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ s) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hs0).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 (hT.eventually_ge_atTop (8 * (|C| + 1) / s))
  refine ⟨max (max N₁ N₂) 1, fun N hN r hr => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN1', hN2'⟩, hN1⟩ := hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNone : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set L := lScale N with hL
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hL0 : 0 < L := by linarith
  set q := p N with hq
  have hq0 : 0 ≤ q := hp N
  -- `L^{κ/16} = N^{2s}`, `L^{κ/8} = N^{4s}`
  have hL16 : L ^ (κ / 16) = (N : ℝ) ^ (2 * s) := by
    rw [hL, lScale, ← Real.rpow_mul hNpos.le]; congr 1; rw [hs]; ring
  have hL8 : L ^ (κ / 8) = (N : ℝ) ^ (2 * s) * (N : ℝ) ^ (2 * s) := by
    rw [← Real.rpow_add hNpos, hL, lScale, ← Real.rpow_mul hNpos.le]; congr 1; rw [hs]; ring
  -- `log (N + 1) ≤ 2 N^s / s`
  have hlog : Real.log ((N : ℝ) + 1) ≤ 2 * (N : ℝ) ^ s / s := by
    have h1 := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1) hs0
    have h2 : ((N : ℝ) + 1) ^ s ≤ (2 * (N : ℝ)) ^ s :=
      Real.rpow_le_rpow (by positivity) (by linarith) hs0.le
    have h3 : (2 * (N : ℝ)) ^ s ≤ 2 * (N : ℝ) ^ s := by
      rw [Real.mul_rpow (by norm_num) hNpos.le]
      gcongr
      calc (2 : ℝ) ^ s ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hs]; linarith)
        _ = 2 := Real.rpow_one 2
    calc Real.log ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ s / s := h1
      _ ≤ 2 * (N : ℝ) ^ s / s := by gcongr; exact h2.trans h3
  have hlog0 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hNs : 8 * (|C| + 1) / s ≤ (N : ℝ) ^ s := hN₂ N hN2'
  have hNs0 : 0 ≤ (N : ℝ) ^ s := Real.rpow_nonneg hNpos.le _
  -- `|C| L^{κ/16} log(N + 1) ≤ L^{κ/8} / 2`
  have hkey1 : |C| * L ^ (κ / 16) * Real.log ((N : ℝ) + 1) ≤ L ^ (κ / 8) / 2 := by
    rw [hL16, hL8]
    have h2s : (N : ℝ) ^ (2 * s) = (N : ℝ) ^ s * (N : ℝ) ^ s := by
      rw [← Real.rpow_add hNpos]; ring_nf
    have hlog' : |C| * Real.log ((N : ℝ) + 1) ≤ (N : ℝ) ^ (2 * s) / 4 := by
      rw [h2s]
      have hC : |C| * (2 * (N : ℝ) ^ s / s) ≤ (N : ℝ) ^ s * (N : ℝ) ^ s / 4 := by
        have : 8 * (|C| + 1) ≤ (N : ℝ) ^ s * s := by
          rwa [div_le_iff₀ hs0] at hNs
        rw [mul_div_assoc', div_le_div_iff₀ hs0 (by norm_num)]
        nlinarith [abs_nonneg C]
      exact (mul_le_mul_of_nonneg_left hlog (abs_nonneg C)).trans hC
    have hN2s0 : 0 ≤ (N : ℝ) ^ (2 * s) := Real.rpow_nonneg hNpos.le _
    calc |C| * (N : ℝ) ^ (2 * s) * Real.log ((N : ℝ) + 1)
        = (N : ℝ) ^ (2 * s) * (|C| * Real.log ((N : ℝ) + 1)) := by ring
      _ ≤ (N : ℝ) ^ (2 * s) * ((N : ℝ) ^ (2 * s) / 4) :=
          mul_le_mul_of_nonneg_left hlog' hN2s0
      _ ≤ (N : ℝ) ^ (2 * s) * (N : ℝ) ^ (2 * s) / 2 := by nlinarith
  have hkey2 : A + 3 ≤ L ^ (κ / 8) / 2 := by
    have := hN₁ N hN1'; have := le_abs_self A; linarith
  -- assemble
  have hr' : (r : ℝ) * Real.log ((N : ℝ) + 1) ≤ |C| * L ^ (κ / 16) * q * Real.log ((N : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (hr.trans (by
      have : C * L ^ (κ / 16) ≤ |C| * L ^ (κ / 16) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hL0.le _)
      exact mul_le_mul_of_nonneg_right this hq0)) hlog0
  have hexp : ((N : ℝ) + 1) ^ r = Real.exp (r * Real.log ((N : ℝ) + 1)) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (N : ℝ) + 1), ← Real.exp_natCast_mul,
      Real.exp_log (by positivity)]
  rw [hexp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : |C| * L ^ (κ / 16) * q * Real.log ((N : ℝ) + 1) ≤ q * (L ^ (κ / 8) / 2) := by
    have := mul_le_mul_of_nonneg_left hkey1 hq0
    nlinarith
  have h2 : (A + 3) * q ≤ q * (L ^ (κ / 8) / 2) := by nlinarith
  nlinarith

/-- Four exceptional sets at parameter `A + 3` combine to one at parameter `A` (`p ≥ 1`,
`4 e^{-3} ≤ 1`). -/
theorem secmom_exc_combine {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) {A p : ℝ}
    (hp : 1 ≤ p) {S X₁ X₂ X₃ X₄ : Set Ω} (hsub : S ⊆ X₁ ∪ X₂ ∪ X₃ ∪ X₄)
    (h₁ : ν X₁ ≤ ENNReal.ofReal (Real.exp (-((A + 3) * p))))
    (h₂ : ν X₂ ≤ ENNReal.ofReal (Real.exp (-((A + 3) * p))))
    (h₃ : ν X₃ ≤ ENNReal.ofReal (Real.exp (-((A + 3) * p))))
    (h₄ : ν X₄ ≤ ENNReal.ofReal (Real.exp (-((A + 3) * p)))) :
    ν S ≤ ENNReal.ofReal (Real.exp (-(A * p))) := by
  set δ := Real.exp (-((A + 3) * p)) with hδ
  have hδ0 : 0 ≤ δ := (Real.exp_pos _).le
  have hU : ν S ≤ ENNReal.ofReal (4 * δ) := by
    refine (measure_mono hsub).trans ?_
    refine (measure_union_le _ _).trans ?_
    have h123 : ν (X₁ ∪ X₂ ∪ X₃) ≤ ENNReal.ofReal (3 * δ) := by
      refine (measure_union_le _ _).trans ?_
      refine (add_le_add ((measure_union_le _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_
      rw [← ENNReal.ofReal_add hδ0 hδ0, ← ENNReal.ofReal_add (by positivity) hδ0]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine (add_le_add h123 h₄).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) hδ0]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine hU.trans (ENNReal.ofReal_le_ofReal ?_)
  have e1 : δ = Real.exp (-(A * p)) * Real.exp (-(3 * p)) := by
    rw [hδ, ← Real.exp_add]; ring_nf
  have e2 : 4 * Real.exp (-(3 * p)) ≤ 1 := by
    have h7 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h3 : Real.exp 3 ≤ Real.exp (3 * p) := Real.exp_le_exp.2 (by linarith)
    have h8 : (8 : ℝ) ≤ Real.exp 3 := by
      have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [this]
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h7 3
    rw [Real.exp_neg]
    rw [mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith
  rw [e1]
  have := Real.exp_pos (-(A * p))
  nlinarith

/-- **The truncation does not truncate** (rev3 L1403-1404): for `0 ≤ σ ≤ κ/16` and `N` large,
`|C| L^σ D_0 A_* ≤ L^{1/2}` (`D_0 A_* ≤ L^{0.17 + 8κ}`, `y ≤ 2.52`). -/
theorem secmom_trunc_numerics {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) (C : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ σ : ℝ, 0 ≤ σ → σ ≤ κ / 16 →
      |C| * lScale N ^ σ * (D0Long κ N * AStarLong β κ N) ≤ lScale N ^ (1 / 2 : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := eventually_le_lScale_rpow |C| (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨max N₁ 1, fun N hN σ hσ0 hσ => ?_⟩
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hL1 : 1 ≤ lScale N := lScale_one_le hN1
  have hL0 : 0 < lScale N := by linarith
  have hC := hN₁ N ((le_max_left _ _).trans hN)
  have hy : yExp β ≤ 2.52 := by unfold yExp; linarith [hβ.2]
  have hmx : max 0 (9 * yExp β / 10 - 21 / 10) ≤ 0.2 := max_le (by norm_num) (by linarith)
  have hprod : lScale N ^ σ * (D0Long κ N * AStarLong β κ N) ≤ lScale N ^ (1 / 4 : ℝ) := by
    unfold D0Long AStarLong
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [hκ.2])
  have h14 : lScale N ^ (1 / 4 : ℝ) * lScale N ^ (1 / 4 : ℝ) = lScale N ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hL0]; norm_num
  calc |C| * lScale N ^ σ * (D0Long κ N * AStarLong β κ N)
      = |C| * (lScale N ^ σ * (D0Long κ N * AStarLong β κ N)) := by ring
    _ ≤ lScale N ^ (1 / 4 : ℝ) * lScale N ^ (1 / 4 : ℝ) :=
        mul_le_mul hC hprod (by unfold D0Long AStarLong; positivity) (Real.rpow_nonneg hL0.le _)
    _ = lScale N ^ (1 / 2 : ℝ) := h14

/-! ### `H_{h^τ}` and the two leaves -/

/-- `H_{h^τ}(y, y') = N ∫ |h^τ(y, z)| |h^τ(y', z)| dμ(z)` (rev3 L1405-1407, `D = h^τ`), a lower
Lebesgue integral in `ℝ≥0∞` as `PairEnv.HDg`. -/
noncomputable def PairEnv.HDh (e : PairEnv) (N : ℕ) (t : ℝ) (y y' : Phase) : ℝ≥0∞ :=
  (N : ℝ≥0∞) * ∫⁻ z, ‖e.hP N (tauLong e.β e.κ N) t y z‖ₑ * ‖e.hP N (tauLong e.β e.κ N) t y' z‖ₑ
    ∂(e.mu t)

/-- **Sampled rows of `H_{h^τ}`** (rev3 L1408-1412: "for the former Bernstein bounds the maximal
sampled row including the diagonal by `≼ p τ M`"), with parameter `A`.
Informal proof: by `eq:cap`-`eq:rowg` (`D = h^τ`), `sup H_{h^τ} ≼ τ M` and
`N sup_y ∫ H_{h^τ}(y, ·) dμ ≼ τ²` (`N ∫|h^τ(y,z)| dμ(z) ≼ 1`, `|h^τ| ≼ τM`, Fubini).  For a fixed
label `i`, given `z_i` the `H_{h^τ}(z_i, z_{i'})`, `i' ≠ i`, are independent, bounded by
`C L^σ τ M`, with total mean `≼ τ²`; Bernstein (`bernstein_sum_le`) gives
`∑_{i'≠i} H_{h^τ}(z_i, z_{i'}) ≤ C_A L^σ p τ M` outside `e^{-(A+1)p}/N`, and the diagonal is
`≤ sup`.  Union over `i` (`N e^{-(A+1)p} ≤ e^{-Ap}`).  The constant depends on `A` (Bernstein
at level `p`).  Lean route: `hrow_bernstein_rows` with `smla_hDh_sup`, `smla_hDh_row`
(`SecondMomentLeafAux`), level `A p + log N`. -/
theorem secmom_HDh_rows :
    ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
    ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
    ∀ σ : ℝ, 0 < σ → ∀ A : ℝ, 1 ≤ A → ∀ C₁ C₂ : ℝ, 0 < C₁ → ∃ C : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
    PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExcLong β κ (referenceDensity ϕ Cg W fin φ N) A N t
        {Z | OccupationCondition β C₁ C₂ Z ∧
          ¬ ∀ i, ∑ i', PairEnv.HDh ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
              N t (Z i) (Z i') ≤
            ENNReal.ofReal (C * lScale N ^ σ *
              (pLong β κ N * tauLong β κ N * MLong β N))} := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ A hA C₁ C₂ hC₁
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨Cs, Ns, hs⟩ := smla_hDh_sup ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨Cr, Nr, hr⟩ := smla_hDh_row ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨Nl, hl⟩ := smla_log_le_pLong hD.β_mem hD.κ_mem.1.le
  refine ⟨(2 * A + 5) * (|Cs| + 1) + 2 * |Cr|, max (max Ns Nr) (max Nl 2), ?_⟩
  intro f φ N Kε ob hS hN t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNs, hNr⟩, hNl, hN2⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set e : PairEnv := ⟨ω, β, κ, χ, f, g, φ, Kε, ob⟩ with he
  have hP : IsProbabilityMeasure (vlasovMeasure g t) :=
    referenceDensity_isProbability hLD hLS hN2 ht
  have : IsProbabilityMeasure (e.mu t) := hP
  set L := lScale N with hLd
  set p := pLong β κ N with hpd
  set τ := tauLong β κ N with hτd
  set M := MLong β N with hMd
  have hL0 : 0 < L := lScale_pos' hN1
  have hτ0 : 0 < τ := tauLong_pos' β κ hN1
  have hτ1 : τ ≤ 1 := pg_tau_le_one hD.β_mem hD.κ_mem.1 hN1
  have hM1 : 1 ≤ M := pg_one_le_MLong hD.β_mem.1 hN1
  have hp1 : 1 ≤ p := one_le_pLong hD.β_mem.1 hD.κ_mem.1.le hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hlogp : Real.log N ≤ p := hl N hNl
  have hLσ : 0 ≤ L ^ σ := Real.rpow_nonneg hL0.le _
  -- the kernel and its bounds
  set b : ℝ := (|Cs| + 1) * L ^ σ * (τ * M) with hbd
  have hb : 0 < b := by positivity
  have hsup : ∀ y y', e.HDh N t y y' ≤ ENNReal.ofReal b := fun y y' =>
    (hs f φ N Kε ob hS hNs t ht y y').trans (ENNReal.ofReal_le_ofReal (by
      rw [hbd]
      have : 0 ≤ L ^ σ * (τ * M) := by positivity
      nlinarith [le_abs_self Cs]))
  have hfin : ∀ y y', e.HDh N t y y' ≠ ⊤ := fun y y' =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsup y y')
  set h : Phase → Phase → ℝ := fun y y' => (e.HDh N t y y').toReal with hhd
  have hmeas : Measurable fun p : Phase × Phase => e.HDh N t p.1 p.2 :=
    smla_hDh_measurable hD hS ht
  have hh : Measurable (Function.uncurry h) := hmeas.ennreal_toReal
  have h0 : ∀ y y', h y y' ∈ Set.Icc (0 : ℝ) b := fun y y' =>
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal hb.le (hsup y y')⟩
  set a : ℝ := |Cr| * L ^ σ * τ ^ 2 with had
  have ha : ∀ z, ((N - 1 : ℕ) : ℝ) * ∫ z', h z z' ∂(e.mu t) ≤ a := by
    intro z
    have hrow : ENNReal.ofReal N * ∫⁻ y', e.HDh N t z y' ∂(e.mu t) ≤
        ENNReal.ofReal (Cr * L ^ σ * τ ^ 2) := hr f φ N Kε ob hS hNr t ht z
    have hint : ∫ z', h z z' ∂(e.mu t) = (∫⁻ y', e.HDh N t z y' ∂(e.mu t)).toReal :=
      integral_toReal (hmeas.comp (measurable_const.prodMk measurable_id)).aemeasurable
        (Filter.Eventually.of_forall fun y' => (hfin z y').lt_top)
    have hI0 : 0 ≤ (∫⁻ y', e.HDh N t z y' ∂(e.mu t)).toReal := ENNReal.toReal_nonneg
    have hN1' : ((N - 1 : ℕ) : ℝ) ≤ N := by
      exact_mod_cast Nat.sub_le N 1
    have h2 : (N : ℝ) * (∫⁻ y', e.HDh N t z y' ∂(e.mu t)).toReal ≤ a := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrow
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hNpos.le, ENNReal.toReal_ofReal'] at this
      refine this.trans (max_le ?_ (by rw [had]; positivity))
      rw [had]
      have : 0 ≤ L ^ σ * τ ^ 2 := by positivity
      nlinarith [le_abs_self Cr]
    rw [hint]
    calc ((N - 1 : ℕ) : ℝ) * (∫⁻ y', e.HDh N t z y' ∂(e.mu t)).toReal
        ≤ (N : ℝ) * (∫⁻ y', e.HDh N t z y' ∂(e.mu t)).toReal :=
          mul_le_mul_of_nonneg_right hN1' hI0
      _ ≤ a := h2
  set s : ℝ := A * p + Real.log N with hsd
  have hs0 : 0 ≤ s := by have : 0 ≤ A * p := by nlinarith
                         linarith
  have HB := hrow_bernstein_rows (e.mu t) h b hb hh h0 a ha s hs0
  have hNe : (N : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-s)) =
      ENNReal.ofReal (Real.exp (-(A * p))) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hNpos.le]
    congr 1
    rw [hsd, neg_add, Real.exp_add, Real.exp_neg (Real.log N), Real.exp_log hNpos]
    field_simp
  unfold ParamExcLong
  refine le_trans (measure_mono ?_) (HB.trans hNe.le)
  -- the inclusion
  rintro Z ⟨-, hZ⟩
  show ¬ _
  intro hall
  apply hZ
  intro i
  have hi := hall i
  have hsplit : ∑ i', e.HDh N t (Z i) (Z i') =
      e.HDh N t (Z i) (Z i) + ∑ j ∈ Finset.univ.erase i, e.HDh N t (Z i) (Z j) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hsum : ∑ j ∈ Finset.univ.erase i, e.HDh N t (Z i) (Z j) =
      ENNReal.ofReal (∑ j ∈ Finset.univ.erase i, h (Z i) (Z j)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ => ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_toReal (hfin _ _)).symm
  rw [hsplit, hsum]
  refine le_trans (add_le_add (hsup _ _) (ENNReal.ofReal_le_ofReal hi.le)) ?_
  rw [← ENNReal.ofReal_add hb.le (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- numerics
  have hpτM : 0 ≤ p * τ * M := by positivity
  have e1 : b ≤ (|Cs| + 1) * L ^ σ * (p * τ * M) := by
    rw [hbd]
    have : τ * M ≤ p * τ * M := by nlinarith
    have h4 : 0 ≤ (|Cs| + 1) * L ^ σ := by positivity
    nlinarith
  have e2 : a ≤ |Cr| * L ^ σ * (p * τ * M) := by
    rw [had]
    have : τ ^ 2 ≤ p * τ * M := by
      have h5 : τ ^ 2 ≤ τ := by nlinarith
      have h6 : τ ≤ τ * M := by nlinarith
      have h7 : τ * M ≤ p * (τ * M) := by nlinarith
      nlinarith
    have h4 : 0 ≤ |Cr| * L ^ σ := by positivity
    nlinarith
  have e3 : s * b ≤ (A + 1) * ((|Cs| + 1) * L ^ σ * (p * τ * M)) := by
    have hsle : s ≤ (A + 1) * p := by rw [hsd]; nlinarith
    have hb' : 0 ≤ b := hb.le
    calc s * b ≤ (A + 1) * p * b := mul_le_mul_of_nonneg_right hsle hb'
      _ = (A + 1) * ((|Cs| + 1) * L ^ σ * (p * τ * M)) := by rw [hbd]; ring
  have hX : 0 ≤ (|Cs| + 1) * L ^ σ * (p * τ * M) := by positivity
  have hY : 0 ≤ |Cr| * L ^ σ * (p * τ * M) := by positivity
  calc b + 2 * (a + s * b)
      ≤ (|Cs| + 1) * L ^ σ * (p * τ * M) + 2 * (|Cr| * L ^ σ * (p * τ * M) +
          (A + 1) * ((|Cs| + 1) * L ^ σ * (p * τ * M))) := by linarith
    _ ≤ ((2 * A + 5) * (|Cs| + 1) + 2 * |Cr|) * L ^ σ * (p * τ * M) := by nlinarith

/-- **Velocity coefficients for one prescribed omission** (rev3 L1384-1404, second half of
`eq:a`): for fixed disjoint label sets `I, K'` (the classes `0, 2` of a colouring restricted to a
prescribed `G`), with `a_i = ∑_{k∈K'} C_{ik}`, `∑_{i∈I} min(|a_i|², L) ≤ C L^σ/m` outside an
exception of measure `≤ e^{-p L^{κ/8}}` (small enough to absorb the union over the
`exp(O(L^{κ/16} p log N))` prescribed omissions).
Informal proof: let `D_1(z, y)` be `N C(z, y)` centred in `y`; the subtracted mean is `O(m)`
(spatial integration of `K_ε - K^m` and `A`, comparison of the field of `g_t` with `E_t`), its row
`L¹` norm is bounded and its squared row norm `≼ 1/m` (`eq:bj` for `A`, direct integration for
`Y`).  Then `H_1(y, y') = ∫ D_1(z, y)·D_1(z, y') dμ(z)` is separately centred with bounded row
`L¹` and supremum `≼ 1/m`, and for `a(z) = ∑_{k∈K'} C(z, z_k)`,
`N ∫ |a|² dμ ≤ C N m² + (2/N) ∑_{k,l∈K'} H_1(z_k, z_l) ≼ 1/m` (`N m³ ≪ 1`; diagonal by the
supremum, off the diagonal `eq:glz` at order `q = L^{a+2κ}`, exception `e^{-q}`).  Given `K'`
(`I ∩ K' = ∅`), the `min(|a(z_i)|², L)`, `i ∈ I`, are independent with values in `[0, L]`;
Bernstein at the same order gives `∑_{i∈I} min(|a(z_i)|², L) ≼ 1/m + L^{1+a+2κ} ≲ 1/m`
(`1 + a + 2κ < e`), exception `e^{-c p L^{2κ}} ≤ e^{-p L^{κ/8}}`.
Lean route: the mean bound `N ∫ |a|² dμ ≼ L^σ/m` outside `e^{-2 p L^{κ/8}}` is the sorried leaf
`smla_vel_mean_sq` (risk H: `eq:glz`, the field comparison); Bernstein conditional on `K'` is
`smla_bernstein_cond`. -/
theorem secmom_vel_sq_omission :
    ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
    ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
    ∀ σ : ℝ, 0 < σ → ∀ C₁ C₂ : ℝ, 0 < C₁ → ∃ C : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
    PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ I K' : Finset (Fin N), Disjoint I K' →
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        {Z | OccupationCondition β C₁ C₂ Z ∧
          ¬ ∑ i ∈ I, min (‖∑ k ∈ K',
              PairEnv.Cik ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ N t Z i k‖ ^ 2)
              (lScale N) ≤ C * lScale N ^ σ / mLong β κ N} ≤
        ENNReal.ofReal (Real.exp (-(pLong β κ N * lScale N ^ (κ / 8)))) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ C₁ C₂ hC₁
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  obtain ⟨Cm, Nm, hm⟩ := smla_vel_mean_sq ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ C₁ C₂ hC₁
  refine ⟨2 * |Cm| + 4, max Nm 2, ?_⟩
  intro f φ N Kε ob hS hN t ht I K' hIK
  simp only [max_le_iff] at hN
  obtain ⟨hNm, hN2⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set e : PairEnv := ⟨ω, β, κ, χ, f, g, φ, Kε, ob⟩ with he
  set μ := vlasovMeasure g t with hμ
  have hP : IsProbabilityMeasure μ := referenceDensity_isProbability hLD hLS hN2 ht
  set L := lScale N with hLd
  set p := pLong β κ N with hpd
  set m := mLong β κ N with hmd
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hL0 : 0 < L := by linarith
  have hm0 : 0 < m := mLong_pos' β κ hN1
  have hp1 : 1 ≤ p := one_le_pLong hD.β_mem.1 hD.κ_mem.1.le hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hLσ : 0 ≤ L ^ σ := Real.rpow_nonneg hL0.le _
  have hLκ : 1 ≤ L ^ (κ / 8) := Real.one_le_rpow hL1 (by linarith [hD.κ_mem.1])
  -- the truncated squares as a function of `z_{K'}` and the free point
  set F : Config N → Phase → ℝ := fun Z z =>
    min (‖∑ k ∈ K', e.cPairLong N t z (Z k)‖ ^ 2) L with hFd
  have hcm : Measurable fun q : Phase × Phase => e.cPairLong N t q.1 q.2 :=
    clr_cPair_measurable hD hS t
  have hk : ∀ k, Measurable fun q : Config N × Phase => e.cPairLong N t q.2 (q.1 k) := by
    intro k
    have h1 : Measurable fun q : Config N × Phase => ((q.2, q.1 k) : Phase × Phase) :=
      measurable_snd.prodMk ((measurable_pi_apply k).comp measurable_fst)
    have h2 := hcm.comp h1
    exact h2
  have hsm : Measurable fun q : Config N × Phase => ∑ k ∈ K', e.cPairLong N t q.2 (q.1 k) :=
    Finset.measurable_sum K' fun k _ => hk k
  have hF : Measurable fun q : Config N × Phase => F q.1 q.2 :=
    (hsm.norm.pow_const 2).min measurable_const
  have hFI : ∀ Z Z' : Config N, (∀ i, i ∉ I → Z i = Z' i) → F Z = F Z' := by
    intro Z Z' h
    funext z
    have : ∑ k ∈ K', e.cPairLong N t z (Z k) = ∑ k ∈ K', e.cPairLong N t z (Z' k) :=
      Finset.sum_congr rfl fun k hk => by rw [h k (Finset.disjoint_right.1 hIK hk)]
    simp only [hFd, this]
  have hF0 : ∀ Z z, F Z z ∈ Set.Icc (0 : ℝ) L := fun Z z =>
    ⟨le_min (sq_nonneg _) hL0.le, min_le_right _ _⟩
  set tt : ℝ := 2 * (p * L ^ (κ / 8)) with htt
  have htt0 : 0 ≤ tt := by positivity
  have HB := smla_bernstein_cond μ I F hF hFI hL0 hF0 htt0
  have HM := hm f φ N Kε ob hS hNm t ht K'
  -- the inclusion
  have hsub : {Z : Config N | OccupationCondition β C₁ C₂ Z ∧
      ¬ ∑ i ∈ I, min (‖∑ k ∈ K', e.Cik N t Z i k‖ ^ 2) L ≤ (2 * |Cm| + 4) * L ^ σ / m} ⊆
      {Z | OccupationCondition β C₁ C₂ Z ∧
          ¬ (N : ℝ≥0∞) * ∫⁻ z, ‖∑ k ∈ K', e.cPairLong N t z (Z k)‖ₑ ^ 2 ∂μ ≤
            ENNReal.ofReal (Cm * L ^ σ / m)} ∪
        {Z | 2 * ((I.card : ℝ) * ∫ z, F Z z ∂μ + tt * L) ≤ ∑ i ∈ I, F Z (Z i)} := by
    rintro Z ⟨hocc, hbad⟩
    by_cases hZ : (N : ℝ≥0∞) * ∫⁻ z, ‖∑ k ∈ K', e.cPairLong N t z (Z k)‖ₑ ^ 2 ∂μ ≤
        ENNReal.ofReal (Cm * L ^ σ / m)
    · right
      show _ ≤ _
      -- `∫ F ≤ ∫⁻ |a|²`
      have hlin : ∫⁻ z, ‖∑ k ∈ K', e.cPairLong N t z (Z k)‖ₑ ^ 2 ∂μ ≠ ⊤ := by
        intro htop
        have hN0 : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
        rw [htop, ENNReal.mul_top hN0] at hZ
        exact ENNReal.ofReal_ne_top (top_le_iff.1 hZ)
      have hFZ : Measurable (F Z) := by
        have h1 : Measurable fun z : Phase => ((Z, z) : Config N × Phase) :=
          measurable_const.prodMk measurable_id
        have h2 := hF.comp h1
        exact h2
      have hint : ∫ z, F Z z ∂μ ≤ (∫⁻ z, ‖∑ k ∈ K', e.cPairLong N t z (Z k)‖ₑ ^ 2 ∂μ).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => (hF0 Z z).1)
          hFZ.aestronglyMeasurable]
        refine ENNReal.toReal_mono hlin (lintegral_mono fun z => ?_)
        simp only [hFd]
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
      have hNint : (N : ℝ) * ∫ z, F Z z ∂μ ≤ |Cm| * L ^ σ / m := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hZ
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal'] at h1
        calc (N : ℝ) * ∫ z, F Z z ∂μ
            ≤ (N : ℝ) * (∫⁻ z, ‖∑ k ∈ K', e.cPairLong N t z (Z k)‖ₑ ^ 2 ∂μ).toReal :=
              mul_le_mul_of_nonneg_left hint hNpos.le
          _ ≤ max (Cm * L ^ σ / m) 0 := h1
          _ ≤ |Cm| * L ^ σ / m := max_le (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self _) hLσ) hm0.le) (by positivity)
      have hIc : (I.card : ℝ) ≤ N := by
        exact_mod_cast (Finset.card_le_univ I).trans_eq (Fintype.card_fin N)
      have hE0 : 0 ≤ ∫ z, F Z z ∂μ := integral_nonneg fun z => (hF0 Z z).1
      have hnum := smla_vel_numerics hD.β_mem hD.κ_mem.1.le hN1 hσ.le
      have hsum : ∑ i ∈ I, F Z (Z i) = ∑ i ∈ I, min (‖∑ k ∈ K', e.Cik N t Z i k‖ ^ 2) L := rfl
      rw [hsum]
      refine le_trans ?_ (not_le.1 hbad).le
      have h3 : (I.card : ℝ) * ∫ z, F Z z ∂μ ≤ |Cm| * L ^ σ / m :=
        (mul_le_mul_of_nonneg_right hIc hE0).trans hNint
      have h4 : tt * L ≤ 2 * (L ^ σ / m) := by rw [htt]; nlinarith
      have h5 : (2 * |Cm| + 4) * L ^ σ / m = 2 * (|Cm| * L ^ σ / m) + 4 * (L ^ σ / m) := by ring
      rw [h5]
      linarith
    · left
      exact ⟨hocc, hZ⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add HM HB).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hx : 1 ≤ p * L ^ (κ / 8) := by nlinarith
  have := smla_two_exp_le hx
  rw [htt]
  linarith

end CoulombCutoff

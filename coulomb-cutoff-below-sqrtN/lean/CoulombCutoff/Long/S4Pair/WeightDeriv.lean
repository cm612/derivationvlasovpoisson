module

public import CoulombCutoff.Long.S4Pair.Active
public import CoulombCutoff.Long.S4Pair.WeightDerivLeafAux

/-!
# rev3 §4.3: the derivative of the weights (node B.4.9)

Realises L1231-1254: `|\dot w_i| ≼ m⁻¹ + m M_1/ε + τ M_1/r_0`; for `w_i > 0` and `l ∈ {m, τ}`,
`|∑_{j≠i} w_j P^l_{ij}| ≼ D_0(1/(Nε) + b/(N r_0²)) + τ b + √(pτ/N) + p/(N b)` with `b = L^{-16}`
(notation clash with the cutoff `b` of §5, Q32); the product of the two is `≪ 1`; the derivative
vanishes off `O(p)` labels and `w_i = 0` implies `\dot w_i = 0`; hence the total cost
`∑_{i<j} 𝔇(w_i w_j)(P^τ_{ij} - P^m_{ij})` is `≪ p`.  (= rev4 A.S4.11.)

Lean form: `PairFixedTimeShift`; `\dot w_i = 𝔇_N w_i` is `PairEnv.DNew` along the shifted dynamics
(`d_i = velocityShift`, for `ev` solving `eq:res`), `𝔇(w_iw_j)` by the product rule (rev4
`Qfixed`).
Differs from the paper: "almost everywhere" is replaced by the Fréchet derivative `fderiv` (junk
value `0` where not differentiable; the statements are claims about its value); the vanishing
off `O(p)` labels is the clause `w_i = 0 → 𝔇 w_i = 0` together with `B.4.8`.

Proof (`dot_weight_long`): clauses 1 and 3 are the leaves `weightDeriv_abs_long`,
`weight_row_sum_long` (`WeightDerivLeafAux.lean`), combined with the row-good set of
`rowGood_exists_long` (B.4.8) by `pairFixedTimeShift_and` at the subpower `σ' = min(σ, c/8)`; clause 2
and the vanishing on `𝒢₀` are Fermat (`PairEnv.wdLeaf_DNew_weight_eq_zero`); clause 4 is the product
of clauses 1 and 3 with the exponent gap `wd_exponent_gap` (`≲ L^{-c}`), `c₁ = c/4`; clause 5 uses
the symmetry of `P^l` to write the sum as `∑_i \dot w_i ∑_{j≠i} w_j (P^τ_{ij} - P^m_{ij})`, whose
summands vanish on `𝒢₀` and are `≲ L^{2σ'-c}` off it, with `#𝒢₀ᶜ ≼ p`.

Main declarations: `blong`, `WeightDerivStatement`, `wdPredAbs`, `wdPredRow`, `wdPredCount`,
`dot_weight_long`.
-/

@[expose] public section

namespace CoulombCutoff

/-- The splitting scale `b = L^{-16}` of L1241 (not the cutoff `b` of §5). -/
noncomputable def blong (N : ℕ) : ℝ := lScale N ^ (-(16 : ℝ))

/-- **Derivative of the weights** (rev3 L1231-1254; B.4.9). -/
def WeightDerivStatement : Prop :=
  PairFixedTimeShift fun N σ c₁ _ _ _ CA e t Zn =>
    ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
      (∀ i, |e.DNew N (fun s Y => e.weight N s Y i) t Zn ev| ≤
        CA * lScale N ^ σ * ((mLong e.β e.κ N)⁻¹ +
          mLong e.β e.κ N * M1Long e.β N / cutoffScale e.β N +
          tauLong e.β e.κ N * M1Long e.β N / r0Long e.β e.κ N)) ∧
      (∀ i, e.weight N t Zn i = 0 → e.DNew N (fun s Y => e.weight N s Y i) t Zn ev = 0) ∧
      (∀ i, 0 < e.weight N t Zn i → ∀ l : ℝ,
        (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
        |∑ j ∈ Finset.univ.erase i, e.weight N t Zn j * e.primP N l t (Zn i) (Zn j)| ≤
          CA * lScale N ^ σ *
            (D0Long e.κ N * (((N : ℝ) * cutoffScale e.β N)⁻¹ +
                blong N / ((N : ℝ) * r0Long e.β e.κ N ^ 2)) +
              tauLong e.β e.κ N * blong N +
              Real.sqrt (pLong e.β e.κ N * tauLong e.β e.κ N / N) +
              pLong e.β e.κ N / ((N : ℝ) * blong N))) ∧
      (∀ i, 0 < e.weight N t Zn i → ∀ l : ℝ,
        (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
        |e.DNew N (fun s Y => e.weight N s Y i) t Zn ev| *
          |∑ j ∈ Finset.univ.erase i, e.weight N t Zn j * e.primP N l t (Zn i) (Zn j)| ≤
            CA * lScale N ^ (-c₁)) ∧
      |∑ i, ∑ j ∈ Finset.Ioi i,
          (e.DNew N (fun s Y => e.weight N s Y i) t Zn ev * e.weight N t Zn j +
            e.weight N t Zn i * e.DNew N (fun s Y => e.weight N s Y j) t Zn ev) *
          (e.primP N (tauLong e.β e.κ N) t (Zn i) (Zn j) -
            e.primP N (mLong e.β e.κ N) t (Zn i) (Zn j))| ≤
        CA * lScale N ^ (-c₁) * pLong e.β e.κ N

/-- Clause 1 of `WeightDerivStatement` as a predicate (auxiliary to `dot_weight_long`). -/
def wdPredAbs (N : ℕ) (σ _Cb CA : ℝ) (e : PairEnv) (t : ℝ) (Zn : Config N) : Prop :=
  ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
    ∀ i, |e.DNew N (fun s Y => e.weight N s Y i) t Zn ev| ≤ CA * lScale N ^ σ * wdX1 e.β e.κ N

/-- Clause 3 of `WeightDerivStatement` as a predicate (auxiliary to `dot_weight_long`). -/
def wdPredRow (N : ℕ) (σ _Cb CA : ℝ) (e : PairEnv) (t : ℝ) (Zn : Config N) : Prop :=
  ∀ i, 0 < e.weight N t Zn i → ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
    |∑ j ∈ Finset.univ.erase i, e.weight N t Zn j * e.primP N l t (Zn i) (Zn j)| ≤
      CA * lScale N ^ σ * wdX3 e.β e.κ N

/-- The row-good set of `RowGoodExistsStatement` as a predicate (auxiliary to
`dot_weight_long`). -/
def wdPredCount (N : ℕ) (σ _Cb CA : ℝ) (e : PairEnv) (t : ℝ) (Zn : Config N) : Prop :=
  ∃ 𝒢₀ : Finset (Fin N), IsRowGoodLong e N t Zn σ 𝒢₀ ∧
    ((𝒢₀ᶜ.card : ℕ) : ℝ) ≤ CA * lScale N ^ σ * pLong e.β e.κ N

/-- rev3 L1231-1254 (B.4.9). Route: translation in `𝓘_l`, integration by parts, `eq:each`,
signed Bernstein with a split at `b`, Lemma `delete`. -/
theorem dot_weight_long : WeightDerivStatement := by
  have h12 : PairFixedTimeShift fun N σ _ Cb _ _ CA e t Z =>
      wdPredAbs N σ Cb CA e t Z ∧ wdPredRow N σ Cb CA e t Z :=
    pairFixedTimeShift_and
      (fun N σ _ CA CA' e t Zn hCA h ev hev i => (h ev hev i).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA
          (wdLeaf_lScale_rpow_nonneg N σ)) (wdX1_nonneg _ _ _)))
      (fun N σ _ CA CA' e t Zn hCA h i hi l hl => (h i hi l hl).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA
          (wdLeaf_lScale_rpow_nonneg N σ)) (wdX3_nonneg _ _ _)))
      weightDeriv_abs_long weight_row_sum_long
  have hall : PairFixedTimeShift fun N σ _ Cb _ _ CA e t Z =>
      (wdPredAbs N σ Cb CA e t Z ∧ wdPredRow N σ Cb CA e t Z) ∧ wdPredCount N σ Cb CA e t Z :=
    pairFixedTimeShift_and
      (fun N σ _ CA CA' e t Zn hCA h =>
        ⟨fun ev hev i => (h.1 ev hev i).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA
            (wdLeaf_lScale_rpow_nonneg N σ)) (wdX1_nonneg _ _ _)),
        fun i hi l hl => (h.2 i hi l hl).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA
            (wdLeaf_lScale_rpow_nonneg N σ)) (wdX3_nonneg _ _ _))⟩)
      (fun N σ _ CA CA' e t Zn hCA h => by
        obtain ⟨G, hG, hc⟩ := h
        exact ⟨G, hG, hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA
          (wdLeaf_lScale_rpow_nonneg N σ)) (by unfold pLong; exact wdLeaf_lScale_rpow_nonneg N _))⟩)
      h12 rowGood_exists_long
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨c0, -, H⟩ := hall ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨cg, Cw, hcg, hgap⟩ := wd_exponent_gap hD.β_mem hD.κ_mem
  refine ⟨cg / 4, by positivity, fun Cb hCb σ hσ => ?_⟩
  set σ' := min σ (cg / 8) with hσ'
  have hσ'0 : 0 < σ' := lt_min hσ (by positivity)
  have hσ'c : σ' ≤ cg / 8 := min_le_right _ _
  obtain ⟨C, H⟩ := H Cb hCb σ' hσ'0
  refine ⟨C, fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨CA, N₁, H⟩ := H A hA C₁ C₂ hC₁
  set u : ℝ := |CA| + 1 with hu
  set v : ℝ := |Cw| + 1 with hv
  refine ⟨2 * u ^ 3 * v, max N₁ 2, fun f φ N Kε ob hS hN t ht => ?_⟩
  have h1 := H f φ N Kε ob hS ((le_max_left _ _).trans hN) t ht
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  unfold ParamExcLong at h1 ⊢
  refine le_trans (MeasureTheory.measure_mono ?_) h1
  rintro Z ⟨hO, hZ⟩
  refine ⟨hO, fun hP => hZ ?_⟩
  obtain ⟨⟨hd, hr⟩, 𝒢₀, hG, hcard⟩ := hP
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hχ : IsCutoffProfile e.χ := hD.profile
  -- scalar facts
  have hL1 : 1 ≤ lScale N := lScale_one_le (by omega)
  have hL0 : 0 < lScale N := by linarith
  have hX1 : 0 ≤ wdX1 β κ N := wdX1_nonneg _ _ _
  have hX3 : 0 ≤ wdX3 β κ N := wdX3_nonneg _ _ _
  have hgapN := hgap N hN2
  have hp0 : 0 ≤ pLong β κ N := by unfold pLong; exact wdLeaf_lScale_rpow_nonneg N _
  have hσσ : lScale N ^ σ' ≤ lScale N ^ σ :=
    Real.rpow_le_rpow_of_exponent_le hL1 (min_le_left _ _)
  have hLs : 0 ≤ lScale N ^ σ' := wdLeaf_lScale_rpow_nonneg N σ'
  have hLc : 0 ≤ lScale N ^ (-(cg / 4)) := wdLeaf_lScale_rpow_nonneg N _
  have hD0 : 0 < D0Long κ N := by unfold D0Long; exact Real.rpow_pos_of_pos hL0 _
  have hu1 : 1 ≤ u := by have := abs_nonneg CA; linarith
  have hv1 : 1 ≤ v := by have := abs_nonneg Cw; linarith
  have hCAu : |CA| ≤ u := by linarith
  have hu3 : u ≤ u ^ 3 := by
    simpa using pow_le_pow_right₀ hu1 (show 1 ≤ 3 by norm_num)
  have hu23 : u ^ 2 ≤ u ^ 3 := pow_le_pow_right₀ hu1 (by norm_num)
  have hCA2 : |CA| ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hCAu 2
  have hCA3 : |CA| ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hCAu 3
  have hK1 : CA ≤ 2 * u ^ 3 * v := by
    have : u ^ 3 ≤ u ^ 3 * v := le_mul_of_one_le_right (by positivity) hv1
    linarith [le_abs_self CA]
  have hK2 : |CA| ^ 2 * v ≤ 2 * u ^ 3 * v := by
    have : 0 ≤ u ^ 3 * v := by positivity
    nlinarith
  have hK3 : 2 * |CA| ^ 3 * v ≤ 2 * u ^ 3 * v := by
    have h0 : (0 : ℝ) ≤ v := by linarith
    nlinarith
  have hexp1 : lScale N ^ (2 * σ' - cg) ≤ lScale N ^ (-(cg / 4)) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hexp2 : lScale N ^ σ' * lScale N ^ (2 * σ' - cg) ≤ lScale N ^ (-(cg / 4)) := by
    rw [← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hB0 : 0 ≤ |CA| ^ 2 * v * lScale N ^ (2 * σ' - cg) :=
    mul_nonneg (by positivity) (wdLeaf_lScale_rpow_nonneg N _)
  -- the product of the two bounds
  have hprod : ∀ a b : ℝ, |a| ≤ CA * lScale N ^ σ' * wdX1 β κ N →
      |b| ≤ CA * lScale N ^ σ' * wdX3 β κ N →
      |a| * |b| ≤ |CA| ^ 2 * v * lScale N ^ (2 * σ' - cg) := by
    intro a b ha hb
    have ha' : |a| ≤ |CA| * (lScale N ^ σ' * wdX1 β κ N) := by
      rw [mul_assoc] at ha
      exact ha.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hLs hX1))
    have hb' : |b| ≤ |CA| * (lScale N ^ σ' * wdX3 β κ N) := by
      rw [mul_assoc] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hLs hX3))
    have hpow : lScale N ^ (2 * σ' - cg) = lScale N ^ σ' * lScale N ^ σ' * lScale N ^ (-cg) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      congr 1
      ring
    have hg' : wdX1 β κ N * wdX3 β κ N ≤ v * lScale N ^ (-cg) :=
      hgapN.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cw])
        (wdLeaf_lScale_rpow_nonneg N _))
    calc |a| * |b| ≤ (|CA| * (lScale N ^ σ' * wdX1 β κ N)) *
          (|CA| * (lScale N ^ σ' * wdX3 β κ N)) :=
          mul_le_mul ha' hb' (abs_nonneg _) (mul_nonneg (abs_nonneg _) (mul_nonneg hLs hX1))
      _ = |CA| ^ 2 * (lScale N ^ σ' * lScale N ^ σ') * (wdX1 β κ N * wdX3 β κ N) := by ring
      _ ≤ |CA| ^ 2 * (lScale N ^ σ' * lScale N ^ σ') * (v * lScale N ^ (-cg)) :=
          mul_le_mul_of_nonneg_left hg' (mul_nonneg (by positivity) (mul_nonneg hLs hLs))
      _ = |CA| ^ 2 * v * lScale N ^ (2 * σ' - cg) := by rw [hpow]; ring
  intro ev hev
  have hdw0 : ∀ i, e.DNew N (fun s Y => e.weight N s Y i) t Z ev ≠ 0 →
      0 < e.weight N t Z i := fun i hne => by
    rcases (hχ.mem_Icc_fixedCore ((D0Long e.κ N)⁻¹ * e.rowS N t Z i)).1.lt_or_eq with h | h
    · exact h
    · exact absurd (e.wdLeaf_DNew_weight_eq_zero hχ t Z ev i (Or.inl h.symm)) hne
  have hprodi : ∀ i, 0 < e.weight N t Z i → ∀ l : ℝ,
      (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
      |e.DNew N (fun s Y => e.weight N s Y i) t Z ev| *
        |∑ j ∈ Finset.univ.erase i, e.weight N t Z j * e.primP N l t (Z i) (Z j)| ≤
        |CA| ^ 2 * v * lScale N ^ (2 * σ' - cg) := fun i hi l hl =>
    hprod _ _ (hd ev hev i) (hr i hi l hl)
  refine ⟨fun i => ?_, fun i h0 => e.wdLeaf_DNew_weight_eq_zero hχ t Z ev i (Or.inl h0),
    fun i hi l hl => ?_, fun i hi l hl => ?_, ?_⟩
  · exact (hd ev hev i).trans (mul_le_mul_of_nonneg_right (mul_le_mul hK1 hσσ hLs
      (by positivity)) hX1)
  · exact (hr i hi l hl).trans (mul_le_mul_of_nonneg_right (mul_le_mul hK1 hσσ hLs
      (by positivity)) hX3)
  · refine (hprodi i hi l hl).trans ?_
    calc |CA| ^ 2 * v * lScale N ^ (2 * σ' - cg) ≤ |CA| ^ 2 * v * lScale N ^ (-(cg / 4)) :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ ≤ 2 * u ^ 3 * v * lScale N ^ (-(cg / 4)) := mul_le_mul_of_nonneg_right hK2 hLc
  · -- clause 5
    set dw : Fin N → ℝ := fun i => e.DNew N (fun s Y => e.weight N s Y i) t Z ev with hdw
    set w : Fin N → ℝ := fun i => e.weight N t Z i with hw
    set Pτ : Fin N → Fin N → ℝ := fun i j => e.primP N (tauLong e.β e.κ N) t (Z i) (Z j)
      with hPτ
    set Pm : Fin N → Fin N → ℝ := fun i j => e.primP N (mLong e.β e.κ N) t (Z i) (Z j)
      with hPm
    set b : Fin N → Fin N → ℝ := fun i j => dw i * w j * (Pτ i j - Pm i j) with hb
    have hsymτ : ∀ i j, Pτ j i = Pτ i j := fun i j =>
      e.wdLeaf_primP_symm hS.kernel N _ t (Z j) (Z i)
    have hsymm : ∀ i j, Pm j i = Pm i j := fun i j =>
      e.wdLeaf_primP_symm hS.kernel N _ t (Z j) (Z i)
    have hsum : ∑ i, ∑ j ∈ Finset.Ioi i, (dw i * w j + w i * dw j) * (Pτ i j - Pm i j) =
        ∑ i, dw i * ((∑ j ∈ Finset.univ.erase i, w j * Pτ i j) -
          ∑ j ∈ Finset.univ.erase i, w j * Pm i j) := by
      have h1 : ∑ i, ∑ j ∈ Finset.Ioi i, (dw i * w j + w i * dw j) * (Pτ i j - Pm i j) =
          ∑ i, ∑ j ∈ Finset.Ioi i, (b i j + b j i) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [hb, hsymτ i j, hsymm i j]
        ring
      rw [h1, sum_Ioi_add_swap b]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hb]
      ring
    show |∑ i, ∑ j ∈ Finset.Ioi i, (dw i * w j + w i * dw j) * (Pτ i j - Pm i j)| ≤
      2 * u ^ 3 * v * lScale N ^ (-(cg / 4)) * pLong β κ N
    rw [hsum]
    set F : Fin N → ℝ := fun i => |dw i| * (|∑ j ∈ Finset.univ.erase i, w j * Pτ i j| +
      |∑ j ∈ Finset.univ.erase i, w j * Pm i j|) with hF
    have hle : |∑ i, dw i * ((∑ j ∈ Finset.univ.erase i, w j * Pτ i j) -
        ∑ j ∈ Finset.univ.erase i, w j * Pm i j)| ≤ ∑ i, F i := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
    have hF0 : ∀ i ∈ 𝒢₀, F i = 0 := fun i hi => by
      have h1 : e.weight N t Z i = 1 := weight_eq_one_of_rowGood e hχ t Z σ' hG hD0 hi
      have h2 : dw i = 0 := e.wdLeaf_DNew_weight_eq_zero hχ t Z ev i (Or.inr h1)
      simp only [hF, h2, abs_zero, zero_mul]
    have hFle : ∀ i ∈ 𝒢₀ᶜ, F i ≤ 2 * (|CA| ^ 2 * v * lScale N ^ (2 * σ' - cg)) := fun i _ => by
      by_cases h0 : dw i = 0
      · simp only [hF, h0, abs_zero, zero_mul]
        positivity
      · have hwi := hdw0 i h0
        have hA := hprodi i hwi _ (Or.inr rfl)
        have hB := hprodi i hwi _ (Or.inl rfl)
        simp only [hF, mul_add]
        linarith
    have hsub : ∑ i, F i = ∑ i ∈ 𝒢₀ᶜ, F i :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hF0 i (by
        simpa only [Finset.mem_compl, not_not] using hi)).symm
    have hcard' : ((𝒢₀ᶜ.card : ℕ) : ℝ) ≤ |CA| * lScale N ^ σ' * pLong β κ N := by
      refine hcard.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_abs_self _) hLs) hp0)
    refine hle.trans ?_
    rw [hsub]
    refine (Finset.sum_le_card_nsmul _ _ _ hFle).trans ?_
    rw [nsmul_eq_mul]
    calc ((𝒢₀ᶜ.card : ℕ) : ℝ) * (2 * (|CA| ^ 2 * v * lScale N ^ (2 * σ' - cg))) ≤
          (|CA| * lScale N ^ σ' * pLong β κ N) *
            (2 * (|CA| ^ 2 * v * lScale N ^ (2 * σ' - cg))) :=
          mul_le_mul_of_nonneg_right hcard' (by positivity)
      _ = 2 * |CA| ^ 3 * v * (lScale N ^ σ' * lScale N ^ (2 * σ' - cg)) * pLong β κ N := by
          ring
      _ ≤ 2 * |CA| ^ 3 * v * lScale N ^ (-(cg / 4)) * pLong β κ N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp2 (by positivity)) hp0
      _ ≤ 2 * u ^ 3 * v * lScale N ^ (-(cg / 4)) * pLong β κ N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK3 hLc) hp0

end CoulombCutoff

module

public import CoulombCutoff.Short.S4Average.Active
public import CoulombCutoff.Short.S4Average.Good

/-!
# Restriction to `𝒢`

Realises rev4 L659-663 (node A.S4.16; R4.4.16): in `eq:translation`, the long derivative sum
`∑_{i,j} w_i w_j g_{ij} · ΔF_i` is restricted to `i, j ∈ 𝒢` at a cost `≲ D₀² τ M² = o(1)` per
omitted label, by `eq:active`.
Lean form: `AvgCtx.longSum` is the sum before restriction (`ΔF_i = forceDefect`), `AvgCtx.lastSum`
(`Defs.lean`) the restricted one (`ΔF_i = ∑_{k≠i} C_{ik}`); the statement is deterministic:
given `ActiveBounds` with constant `K` and `w_i = 1` on `𝒢`, the difference is at most
`2 |𝒢ᶜ| (K D₀ M)(K D₀ τ M)`.
Differs from the paper: the cost is made explicit (factor 2 for omitted `i` and omitted `j`).

Main declarations: `AvgCtx.longSum`, `restrict_good_cost`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The long derivative sum `∑_{i≠j} w_i w_j g^τ_{ij} · ΔF_i` (rev4 L662; A.S4.16). -/
noncomputable def AvgCtx.longSum (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N) : ℝ :=
  ∑ i, ∑ j ∈ Finset.univ.erase i, c.weight N t Z i * c.weight N t Z j *
    inner ℝ (c.gP N (tauScale N) t (Z i) (Z j)) (forceDefect c.ω c.f t Z i)

/-- A cutoff profile is nonnegative. -/
theorem IsCutoffProfile.nonneg {χ : ℝ → ℝ} (h : IsCutoffProfile χ) (s : ℝ) : 0 ≤ χ s := by
  have := h.antitone (le_max_left s 2)
  rw [h.eq_zero _ (le_max_right s 2)] at this
  exact this

/-- A cutoff profile is at most `1`. -/
theorem IsCutoffProfile.le_one {χ : ℝ → ℝ} (h : IsCutoffProfile χ) (s : ℝ) : χ s ≤ 1 := by
  have := h.antitone (min_le_left s 1)
  rwa [h.eq_one _ (min_le_right s 1)] at this

/-- **Restriction to `𝒢` costs `o(1)` per omitted label** (A.S4.16; R4.4.16). -/
theorem restrict_good_cost :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ N : ℕ, 2 ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ Z : Config N, ∀ K : ℝ, 0 ≤ K → c.ActiveBounds N t Z K → ∀ 𝒢 : Finset (Fin N),
      (∀ i ∈ 𝒢, c.weight N t Z i = 1) →
      |c.longSum N t Z - c.lastSum N t Z 𝒢| ≤
        2 * (𝒢ᶜ.card : ℝ) * ((K * D0Scale N * Mscale N) * (K * D0Scale N * tauScale N * Mscale N)) := by
  intro χ hχ ω _ T _ c' _ C Ψ N hN c hc t _ Z K hK hact 𝒢 h𝒢
  set a := K * D0Scale N * Mscale N with ha
  set b := K * D0Scale N * tauScale N * Mscale N with hb
  have hD : 0 ≤ D0Scale N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hM : 0 ≤ Mscale N := inv_nonneg.2 (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _))
  have hτ : 0 ≤ tauScale N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  set w := c.weight N t Z with hw
  set g : Fin N → Fin N → Pos := fun i j => c.gP N (tauScale N) t (Z i) (Z j) with hg
  set F : Fin N → Pos := fun i => forceDefect c.ω c.f t Z i with hF
  set T' : Fin N → Fin N → ℝ := fun i j => w i * w j * inner ℝ (g i j) (F i) with hT
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    rw [hw, AvgCtx.weight, hc.1]; exact hχ.nonneg _
  have hw1 : ∀ i, w i ≤ 1 := fun i => by
    rw [hw, AvgCtx.weight, hc.1]; exact hχ.le_one _
  -- `‖ΔF_i‖ ≤ a` for active `i`
  have hFa : ∀ i, 0 < w i → ‖F i‖ ≤ a := fun i hi => by
    show ‖forceDefect c.ω c.f t Z i‖ ≤ a
    rw [forceDefect_eq_sum_Cik _ _ hN]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) fun k _ _ => norm_nonneg _).trans (hact i hi).1)
  -- `|T i j| ≤ ‖g i j‖ a` for active `i`, and `T i j = 0` if `w i = 0` or `w j = 0`
  have hTle : ∀ i j, 0 < w i → |T' i j| ≤ ‖g i j‖ * a := fun i j hi => by
    rw [hT]
    simp only
    rw [abs_mul, abs_mul, abs_of_nonneg (hw0 i), abs_of_nonneg (hw0 j)]
    calc w i * w j * |inner ℝ (g i j) (F i)| ≤ 1 * 1 * (‖g i j‖ * ‖F i‖) :=
          mul_le_mul (mul_le_mul (hw1 i) (hw1 j) (hw0 j) zero_le_one)
            (abs_real_inner_le_norm _ _) (abs_nonneg _) (by norm_num)
      _ ≤ ‖g i j‖ * a := by
          rw [one_mul, one_mul]; exact mul_le_mul_of_nonneg_left (hFa i hi) (norm_nonneg _)
  have hT0i : ∀ i j, w i = 0 → T' i j = 0 := fun i j h => by simp [hT, h]
  have hT0j : ∀ i j, w j = 0 → T' i j = 0 := fun i j h => by simp [hT, h]
  -- rewrite the two sums
  have hlong : c.longSum N t Z = ∑ i, ∑ j ∈ Finset.univ.erase i, T' i j := rfl
  have hlast : c.lastSum N t Z 𝒢 = ∑ i ∈ 𝒢, ∑ j ∈ 𝒢.erase i, T' i j := by
    unfold AvgCtx.lastSum lastSumOf
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [← inner_sum, hT]
    simp only
    rw [h𝒢 i hi, h𝒢 j (Finset.mem_of_mem_erase hj), one_mul, one_mul]
    show _ = inner ℝ (c.gP N (tauScale N) t (Z i) (Z j)) (forceDefect c.ω c.f t Z i)
    rw [forceDefect_eq_sum_Cik _ _ hN]
  have hsplit : ∀ i ∈ 𝒢, ∑ j ∈ Finset.univ.erase i, T' i j =
      ∑ j ∈ 𝒢.erase i, T' i j + ∑ j ∈ 𝒢ᶜ, T' i j := fun i hi => by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (· ∈ 𝒢)]
    congr 1
    · congr 1; ext j; simp [and_comm]
    · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        Finset.mem_compl]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨⟨fun hji => h (hji ▸ hi), trivial⟩, h⟩
  have hdiff : c.longSum N t Z - c.lastSum N t Z 𝒢 =
      ∑ j ∈ 𝒢ᶜ, ∑ i ∈ 𝒢, T' i j + ∑ i ∈ 𝒢ᶜ, ∑ j ∈ Finset.univ.erase i, T' i j := by
    rw [hlong, hlast, ← Finset.sum_add_sum_compl 𝒢, Finset.sum_congr rfl hsplit,
      Finset.sum_add_distrib, Finset.sum_comm (s := 𝒢) (t := 𝒢ᶜ)]
    ring
  -- first part: `j ∉ 𝒢`
  have h1 : |∑ j ∈ 𝒢ᶜ, ∑ i ∈ 𝒢, T' i j| ≤ (𝒢ᶜ.card : ℝ) * (a * b) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_of_le_of_eq (Finset.sum_le_sum (g := fun _ => a * b) fun j hj => ?_)
      (by rw [Finset.sum_const, nsmul_eq_mul])
    rcases (hw0 j).eq_or_lt with h0 | hpos
    · simp [hT0j _ _ h0.symm, mul_nonneg ha0 hb0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hj𝒢 : j ∉ 𝒢 := Finset.mem_compl.1 hj
    calc ∑ i ∈ 𝒢, |T' i j| ≤ ∑ i ∈ 𝒢, ‖g i j‖ * a := Finset.sum_le_sum fun i hi =>
          hTle i j (by rw [h𝒢 i hi]; exact one_pos)
      _ = (∑ i ∈ 𝒢, ‖g i j‖) * a := (Finset.sum_mul _ _ _).symm
      _ ≤ b * a := by
          refine mul_le_mul_of_nonneg_right ?_ ha0
          refine le_trans ?_ (hact j hpos).2
          refine (Finset.sum_le_sum_of_subset_of_nonneg (s := 𝒢) (t := Finset.univ.erase j)
            (fun i hi => Finset.mem_erase.2 ⟨fun hij => hj𝒢 (hij ▸ hi), Finset.mem_univ _⟩)
            fun i _ _ => norm_nonneg _).trans ?_
          exact Finset.sum_le_sum fun i _ => le_add_of_nonneg_left (norm_nonneg _)
      _ = a * b := mul_comm _ _
  -- second part: `i ∉ 𝒢`
  have h2 : |∑ i ∈ 𝒢ᶜ, ∑ j ∈ Finset.univ.erase i, T' i j| ≤ (𝒢ᶜ.card : ℝ) * (a * b) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_of_le_of_eq (Finset.sum_le_sum (g := fun _ => a * b) fun i _ => ?_)
      (by rw [Finset.sum_const, nsmul_eq_mul])
    rcases (hw0 i).eq_or_lt with h0 | hpos
    · simp [hT0i _ _ h0.symm, mul_nonneg ha0 hb0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.univ.erase i, |T' i j| ≤ ∑ j ∈ Finset.univ.erase i, ‖g i j‖ * a :=
          Finset.sum_le_sum fun j _ => hTle i j hpos
      _ = (∑ j ∈ Finset.univ.erase i, ‖g i j‖) * a := (Finset.sum_mul _ _ _).symm
      _ ≤ b * a := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ (hact i hpos).2) ha0
          exact Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (norm_nonneg _)
      _ = a * b := mul_comm _ _
  rw [hdiff]
  calc |∑ j ∈ 𝒢ᶜ, ∑ i ∈ 𝒢, T' i j + ∑ i ∈ 𝒢ᶜ, ∑ j ∈ Finset.univ.erase i, T' i j|
      ≤ |∑ j ∈ 𝒢ᶜ, ∑ i ∈ 𝒢, T' i j| + |∑ i ∈ 𝒢ᶜ, ∑ j ∈ Finset.univ.erase i, T' i j| :=
        abs_add_le _ _
    _ ≤ (𝒢ᶜ.card : ℝ) * (a * b) + (𝒢ᶜ.card : ℝ) * (a * b) := add_le_add h1 h2
    _ = _ := by ring
end CoulombCutoff

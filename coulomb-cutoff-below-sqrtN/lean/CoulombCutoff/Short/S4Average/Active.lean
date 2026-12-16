module

public import CoulombCutoff.Short.S4Average.Weights
public import CoulombCutoff.Short.S3Product.Parameter
public import CoulombCutoff.Short.S4Average.ActiveAux

/-!
# Active labels: `eq:active`

Realises `eq:active` (rev4 (4.8), L595-601; node A.S4.10; R4.4.10): with parameter `A`, if
`w_i > 0` then `∑_k |C_{ik}| ≲_A D₀ M` and `∑_j (|g^τ_{ij}| + |g^τ_{ji}|) ≲ D₀ τ M`
("use `H` within `m` and Bernstein beyond `m`"; "`eq:caps`, `eq:visit` with `r₀ ≥ ε`, sum over
shells").
Lean form: the predicate `AvgCtx.ActiveBounds c N t Z K` (both bounds with the same factor `K`) and
the theorem that it holds with `K = C_A (log N)^κ` outside an exceptional set of parameter `A`;
`C_A, κ, N₀` after `∀ A`.  `M = Mscale N = (Nε²)⁻¹`.
Differs from the paper: the first bound is also allowed a `log` power (harmless: `N^{-1/12}`
margins absorb it, see `averaging_exponent_inequalities`).
Proof (`ActiveAux.lean`; `κ = 1`): `w_i > 0` gives `∑_{k≠i} H_{ik} < 2 D₀`.  First bound:
`N⁻¹|K_ε(x_i - x_k)| ≤ h_far + 4 M H_{ik}` (`H ≥ 1/4` within `m`) and Bernstein for the rows of
`h_far` (`farRow_bernstein`, the only exceptional set).  Second bound: deterministic, from the
pairwise `|g^τ| ≲ (log N) τ M H + τ²/N` (`gP_tau_le_Hvisit`) and the symmetry of `H`.

Main declarations: `AvgCtx.ActiveBounds`, `active_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The bounds of `eq:active` with constant `K`: for every label with `w_i > 0`,
`∑_k |C_{ik}| ≤ K D₀ M` and `∑_{j≠i} (|g^τ_{ij}| + |g^τ_{ji}|) ≤ K D₀ τ M` (A.S4.10). -/
def AvgCtx.ActiveBounds (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N) (K : ℝ) : Prop :=
  ∀ i, 0 < c.weight N t Z i →
    ∑ k, ‖Cik c.ω c.f t Z i k‖ ≤ K * D0Scale N * Mscale N ∧
    ∑ j ∈ Finset.univ.erase i, (‖c.gP N (tauScale N) t (Z i) (Z j)‖ +
        ‖c.gP N (tauScale N) t (Z j) (Z i)‖) ≤ K * D0Scale N * tauScale N * Mscale N

/-- **`eq:active`** (A.S4.10; R4.4.10). -/
theorem active_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ A : ℝ, 1 ≤ A → ∃ C_A κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | ¬ c.ActiveBounds N t Z (C_A * Real.log N ^ κ)} := by
  intro χ hχ ω hω T hT c' hc' C Ψ A hA
  obtain ⟨Ca, Cb, hCa, hCb, N₁, hg⟩ := gP_tau_le_Hvisit χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₇, κ₇, N₇, hH7⟩ := Hvisit_row_le χ hχ ω hω T hT c' hc' C Ψ
  set K₁ := kernelMassConst c' C with hK₁
  have hK₁0 : 0 ≤ K₁ := kernelMassConst_nonneg c' C
  set C_A : ℝ := 2 * (K₁ + (A + 8)) + 8 + |C| + 4 * Ca + 2 * Cb with hC_A
  refine ⟨C_A, 1, max (max N₁ N₇) 3, ?_⟩
  intro N hN c hc t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN1', hN7'⟩, hN3⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsb := AvgCtx.slicedBounds_of_fits hc hmem
  have hω' : c.ω ∈ ({1, -1} : Set ℝ) := hc.2.1 ▸ hω
  have hχc : IsCutoffProfile c.χ := hc.1 ▸ hχ
  obtain ⟨-, hHs, -⟩ := hH7 N hN7' c hc t ht
  have hB := farRow_bernstein hω' hc' hsb hN1 (A := A) (by linarith)
  refine le_trans (measure_mono ?_) hB
  intro Z hZ
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_exists, not_le] at hcon
  apply hZ
  intro i hw
  have hrow := c.rowH_lt_of_weight_pos hχc hN1 t Z i hw
  have hlog1 : 1 ≤ Real.log N := Gamma_one_le_log hN3
  have hD1 : 1 ≤ D0Scale N := Real.one_le_rpow (by exact_mod_cast hN1) (by norm_num)
  have hM1 := one_le_Mscale hN1
  have hτ0 := tauScale_pos hN1
  have hτ1 := tauScale_le_one hN1
  have hrow0 : 0 ≤ c.rowH N t Z i := Finset.sum_nonneg fun k _ => c.Hvisit_nonneg N t _ _
  rw [Real.rpow_one]
  constructor
  · -- `∑_k |C_ik| ≲ D₀ M`: `H` within `m`, Bernstein beyond `m`
    have hC : 0 ≤ C := (norm_nonneg _).trans (hsb.field 0)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hii : ‖Cik c.ω c.f t Z i i‖ = 0 := by simp [Cik]
    rw [hii, zero_add]
    have hterm : ∀ k ∈ Finset.univ.erase i, ‖Cik c.ω c.f t Z i k‖ ≤
        farKernel c.ω N (Z i) (Z k) + 4 * Mscale N * c.Hvisit N t (Z i) (Z k) +
          ((N : ℝ) - 1)⁻¹ * C := by
      intro k hk
      have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
      have h1 := norm_Cik_le hN2 Z hik (hsb.field (Z i).1)
      have h2 := kernel_le_far_add_Hvisit hω' c hN1 t (Z i) (Z k)
      linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hN1r : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have e1 : ((N - 1 : ℕ) : ℝ) * (((N : ℝ) - 1)⁻¹ * C) = C := by
      rw [Nat.cast_sub hN1, Nat.cast_one, ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
    rw [e1]
    have hfar := hcon i
    have hrowH : ∑ k ∈ Finset.univ.erase i, c.Hvisit N t (Z i) (Z k) = c.rowH N t Z i := rfl
    rw [hrowH]
    have hDM : 1 ≤ D0Scale N * Mscale N := by nlinarith
    have hLDM : 1 ≤ Real.log N * D0Scale N * Mscale N := by nlinarith
    have b1 : 4 * Mscale N * c.rowH N t Z i ≤ 8 * (Real.log N * D0Scale N * Mscale N) := by
      nlinarith
    have b2 : 2 * (K₁ + (A + 8)) ≤ 2 * (K₁ + (A + 8)) * (Real.log N * D0Scale N * Mscale N) :=
      le_mul_of_one_le_right (by linarith) hLDM
    have b3 : C ≤ |C| * (Real.log N * D0Scale N * Mscale N) :=
      (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C) hLDM)
    have b4 : 0 ≤ (4 * Ca + 2 * Cb) * (Real.log N * D0Scale N * Mscale N) := by positivity
    have e2 : C_A * Real.log N * D0Scale N * Mscale N =
        2 * (K₁ + (A + 8)) * (Real.log N * D0Scale N * Mscale N) +
        8 * (Real.log N * D0Scale N * Mscale N) +
        |C| * (Real.log N * D0Scale N * Mscale N) +
        (4 * Ca + 2 * Cb) * (Real.log N * D0Scale N * Mscale N) := by rw [hC_A]; ring
    rw [e2]
    linarith
  · -- `∑_j (|g^τ_ij| + |g^τ_ji|) ≲ D₀ τ M`: `eq:caps`, `eq:visit`, shells
    have hterm : ∀ j ∈ Finset.univ.erase i,
        ‖c.gP N (tauScale N) t (Z i) (Z j)‖ + ‖c.gP N (tauScale N) t (Z j) (Z i)‖ ≤
          2 * (Ca * Real.log N * tauScale N * Mscale N) * c.Hvisit N t (Z i) (Z j) +
            2 * (Cb * tauScale N ^ 2 / N) := by
      intro j _
      have h1 := hg N hN1' c hc t ht (Z i) (Z j)
      have h2 := hg N hN1' c hc t ht (Z j) (Z i)
      rw [hHs (Z j) (Z i)] at h2
      linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hrowH : ∑ k ∈ Finset.univ.erase i, c.Hvisit N t (Z i) (Z k) = c.rowH N t Z i := rfl
    rw [hrowH]
    have hX : 0 ≤ Ca * Real.log N * tauScale N * Mscale N := by positivity
    have b1 : 2 * (Ca * Real.log N * tauScale N * Mscale N) * c.rowH N t Z i ≤
        4 * Ca * (Real.log N * D0Scale N * tauScale N * Mscale N) := by
      have := mul_le_mul_of_nonneg_left hrow.le (by positivity : 0 ≤ 2 * (Ca * Real.log N *
        tauScale N * Mscale N))
      nlinarith
    have hcard : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    have b2 : ((N - 1 : ℕ) : ℝ) * (2 * (Cb * tauScale N ^ 2 / N)) ≤
        2 * Cb * (Real.log N * D0Scale N * tauScale N * Mscale N) := by
      have h1 : ((N - 1 : ℕ) : ℝ) * (2 * (Cb * tauScale N ^ 2 / N)) ≤
          N * (2 * (Cb * tauScale N ^ 2 / N)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      have h2 : (N : ℝ) * (2 * (Cb * tauScale N ^ 2 / N)) = 2 * Cb * tauScale N * tauScale N := by
        field_simp
      have hDM : 1 ≤ D0Scale N * Mscale N := by nlinarith
      have hLDM : 1 ≤ Real.log N * D0Scale N * Mscale N := by nlinarith
      have h3 : tauScale N ≤ Real.log N * D0Scale N * tauScale N * Mscale N := by
        have : tauScale N * 1 ≤ tauScale N * (Real.log N * D0Scale N * Mscale N) :=
          mul_le_mul_of_nonneg_left hLDM hτ0.le
        linarith
      have h4 : 2 * Cb * tauScale N * tauScale N ≤ 2 * Cb * tauScale N := by
        have : 0 ≤ 2 * Cb * tauScale N := by positivity
        nlinarith
      have h5 : 2 * Cb * tauScale N ≤ 2 * Cb * (Real.log N * D0Scale N * tauScale N * Mscale N) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith
    have b3 : 0 ≤ (2 * (K₁ + (A + 8)) + 8 + |C|) *
        (Real.log N * D0Scale N * tauScale N * Mscale N) := by positivity
    have e2 : C_A * Real.log N * D0Scale N * tauScale N * Mscale N =
        (2 * (K₁ + (A + 8)) + 8 + |C|) * (Real.log N * D0Scale N * tauScale N * Mscale N) +
        4 * Ca * (Real.log N * D0Scale N * tauScale N * Mscale N) +
        2 * Cb * (Real.log N * D0Scale N * tauScale N * Mscale N) := by rw [hC_A]; ring
    rw [e2]
    linarith

end CoulombCutoff

module

public import CoulombCutoff.Short.S4Average.AssemblyDefs
public import CoulombCutoff.Short.S4Average.AssemblyPolyAux

/-!
# Assembly, clause 1: polynomial bound on `Q`

Realises the sentence "The same formulas give polynomial bounds on `𝔇_N P` for velocities bounded
by `N²`" (rev4 L739-746; node A.S4.23a, first clause of `averaging_core`): for a context fitting
the data, `|Q(t, Z)| ≤ N^κ` for `t ∈ [0,T]` and `|V_i| ≤ N²`. Route: `|U| ≲ ε^{-2}`, `|B^l|`,
`|g^l| ≲ N^{O(1)}` (`gP_sup_bound`-type bounds), `|ΔF_i| ≲ N ε^{-2}`, `0 ≤ w ≤ 1`, and
`|𝔇_N(w_i w_j)| ≲ N^{O(1)}` (WeightDeriv), summed over `N²` pairs.
Lean route: each pair term is `≤ A N⁸` (`Dpair_poly_nat`, `primP_poly_nat`,
`DNop_weight_poly` in `AssemblyPolyAux`: `Qfixed` writes `𝔇_N(w_i w_j)` as
`𝔇_N w_i · w_j + w_i · 𝔇_N w_j`, and the `fderiv` of each `w_k` is bounded through a Lipschitz
bound at the base point, uniform over the fitting contexts by Grönwall from `eq:bounds`), so
`|Q| ≤ A N^{10} ≤ N^{11}` for `N ≥ A`; `κ = 11`.

Main declaration: `Qfixed_poly_bound`.
-/

@[expose] public section

namespace CoulombCutoff

/-- **Clause 1 of Proposition 3** (A.S4.23a): polynomial bound on `Qfixed` for velocities
`≤ N²`, with `κ, N₁` depending only on `χ, ω, T, c', C, Ψ`. -/
theorem Qfixed_poly_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ κ : ℝ, ∃ N₁ : ℕ, ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
      ∀ N : ℕ, N₁ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
        (∀ i, ‖(Z i).2‖ ≤ (N : ℝ) ^ 2) → |c.Qfixed N t Z| ≤ (N : ℝ) ^ κ := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨Mχ, hM0, hM⟩ := profile_lipschitz hχ
  obtain ⟨Cs, Ng, hg⟩ := gP_sup_bound_l χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨NW, hNW⟩ := window_eventually_le_half
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = Real.exp (max 1 |C| * (T + 2)) * (2 + (|C| * (T + 2) + |C|)) +
      (1 + (|C| * (T + 2) + |C|)) := ⟨_, rfl⟩
  obtain ⟨AD, hAD⟩ : ∃ AD : ℝ, AD = 24 * |Ψ| + 2 * (|Cs| * (1 + |C|)) := ⟨_, rfl⟩
  obtain ⟨A₄, hA₄⟩ : ∃ A₄ : ℝ, A₄ = 2 * AD + 8 * Mχ * (3 * A₁ + 2) * (32 * |Ψ|) := ⟨_, rfl⟩
  have hA₁0 : 0 ≤ A₁ := by
    rw [hA₁]; have : 0 ≤ |C| * (T + 2) := mul_nonneg (abs_nonneg C) (by linarith)
    positivity
  have hAD0 : 0 ≤ AD := by rw [hAD]; positivity
  refine ⟨11, max (max Ng NW) (max 1 ⌈A₄⌉₊), ?_⟩
  intro c hc N hN t ht Z hZ
  have hNg : Ng ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNW' : NW ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNA : A₄ ≤ N := (Nat.le_ceil A₄).trans
    (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hτ := tauScale_pos hN1
  have hτ1 := tauScale_le_one hN1
  have hm := mScale_pos hN1
  have hm1 : mScale N ≤ 1 := (mScale_le_tauScale hN1).trans hτ1
  have hN38 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 8 := pow_le_pow_right₀ hNr (by norm_num)
  have hχc : IsCutoffProfile c.χ := hc.1 ▸ hχ
  have hpair : ∀ i j, |c.weight N t Z i * c.weight N t Z j * c.Dpair N (tauScale N) t Z i j +
      (1 - c.weight N t Z i * c.weight N t Z j) * c.Dpair N (mScale N) t Z i j +
      (DNop c.ω (fun s Y => c.weight N s Y i) t Z * c.weight N t Z j +
        c.weight N t Z i * DNop c.ω (fun s Y => c.weight N s Y j) t Z) *
        (c.primP N (tauScale N) t (Z i) (Z j) - c.primP N (mScale N) t (Z i) (Z j))| ≤
      A₄ * (N : ℝ) ^ 8 := by
    intro i j
    obtain ⟨a0, a1⟩ := weight_mem_Icc hχc N t Z i
    obtain ⟨b0, b1⟩ := weight_mem_Icc hχc N t Z j
    have hp0 : 0 ≤ c.weight N t Z i * c.weight N t Z j := mul_nonneg a0 b0
    have hp1 : c.weight N t Z i * c.weight N t Z j ≤ 1 :=
      (mul_le_mul a1 b1 b0 zero_le_one).trans (by norm_num)
    have h0 := pair_term_abs_le (D₁ := c.Dpair N (tauScale N) t Z i j)
      (D₂ := c.Dpair N (mScale N) t Z i j)
      (G := DNop c.ω (fun s Y => c.weight N s Y i) t Z * c.weight N t Z j +
        c.weight N t Z i * DNop c.ω (fun s Y => c.weight N s Y j) t Z)
      (P₁ := c.primP N (tauScale N) t (Z i) (Z j)) (P₂ := c.primP N (mScale N) t (Z i) (Z j))
      hp0 hp1
    refine h0.trans ?_
    have h1 := Dpair_poly_nat hχ hω hc hN1 ht hτ hτ1
      (hg N hNg c hc t ht (tauScale N) (Or.inr rfl)) Z i j
    have h2 := Dpair_poly_nat hχ hω hc hN1 ht hm hm1
      (hg N hNg c hc t ht (mScale N) (Or.inl rfl)) Z i j
    have h3i := DNop_weight_poly hω hc hM0 hM hN1 (hNW N hNW') ht hZ i
    have h3j := DNop_weight_poly hω hc hM0 hM hN1 (hNW N hNW') ht hZ j
    have h4 := primP_poly_nat hχ hω hc hN1 ht hτ hτ1 (Z i) (Z j)
    have h5 := primP_poly_nat hχ hω hc hN1 ht hm hm1 (Z i) (Z j)
    rw [← hAD] at h1 h2
    rw [← hA₁] at h3i h3j
    have h3 : |DNop c.ω (fun s Y => c.weight N s Y i) t Z * c.weight N t Z j +
        c.weight N t Z i * DNop c.ω (fun s Y => c.weight N s Y j) t Z| ≤
        8 * Mχ * (3 * A₁ + 2) * (N : ℝ) ^ 6 := by
      have k1 : |DNop c.ω (fun s Y => c.weight N s Y i) t Z * c.weight N t Z j| ≤
          |DNop c.ω (fun s Y => c.weight N s Y i) t Z| := by
        rw [abs_mul, abs_of_nonneg b0]; exact mul_le_of_le_one_right (abs_nonneg _) b1
      have k2 : |c.weight N t Z i * DNop c.ω (fun s Y => c.weight N s Y j) t Z| ≤
          |DNop c.ω (fun s Y => c.weight N s Y j) t Z| := by
        rw [abs_mul, abs_of_nonneg a0]; exact mul_le_of_le_one_left (abs_nonneg _) a1
      have k3 := abs_add_le (DNop c.ω (fun s Y => c.weight N s Y i) t Z * c.weight N t Z j)
        (c.weight N t Z i * DNop c.ω (fun s Y => c.weight N s Y j) t Z)
      linarith
    have k : |DNop c.ω (fun s Y => c.weight N s Y i) t Z * c.weight N t Z j +
        c.weight N t Z i * DNop c.ω (fun s Y => c.weight N s Y j) t Z| *
        (|c.primP N (tauScale N) t (Z i) (Z j)| + |c.primP N (mScale N) t (Z i) (Z j)|) ≤
        8 * Mχ * (3 * A₁ + 2) * (N : ℝ) ^ 6 * (32 * |Ψ| * (N : ℝ) ^ 2) := by
      refine mul_le_mul h3 (by linarith) (by positivity) (by positivity)
    have e : 8 * Mχ * (3 * A₁ + 2) * (N : ℝ) ^ 6 * (32 * |Ψ| * (N : ℝ) ^ 2) =
        8 * Mχ * (3 * A₁ + 2) * (32 * |Ψ|) * (N : ℝ) ^ 8 := by ring
    have hAD8 : AD * (N : ℝ) ^ 3 ≤ AD * (N : ℝ) ^ 8 := mul_le_mul_of_nonneg_left hN38 hAD0
    have e2 : A₄ * (N : ℝ) ^ 8 = 2 * (AD * (N : ℝ) ^ 8) +
        8 * Mχ * (3 * A₁ + 2) * (32 * |Ψ|) * (N : ℝ) ^ 8 := by rw [hA₄]; ring
    rw [e2]
    linarith
  unfold AvgCtx.Qfixed
  refine (abs_sum_pairs_le _ hpair).trans ?_
  calc (N : ℝ) * ((N : ℝ) * (A₄ * (N : ℝ) ^ 8)) = A₄ * (N : ℝ) ^ 10 := by ring
    _ ≤ (N : ℝ) * (N : ℝ) ^ 10 := mul_le_mul_of_nonneg_right hNA (by positivity)
    _ = (N : ℝ) ^ (11 : ℝ) := by
        rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring

end CoulombCutoff

module
public import ThermalChaos.Chaos.LongTime
public import ThermalChaos.Paths.Encounters

/-! Gate E2b, assembly of the frozen headline statements of E2a from the E2b lemmas.  Each theorem
here has *exactly* the statement of the E2a headline of the same name with suffix `_of_lemmas` and is
proved without `sorry` from the E2b statements (whose own proofs are the remaining work).  This makes
the implication "lemmas ⟹ headline" a compiled fact: no missing input, no cycle (the E2b lemmas
below never mention the headlines). -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory InformationTheory Set
open scoped ENNReal

/-- `attraction` (E2a, `Setting/Law.lean`) from `row_estimate` (A2), `loss_explicit` and
`loss_of_explicit` (A3), `common_set_entropy` (A12d, which uses A4-A11 and R1) and
`attraction_conclusion_of_common_set` (A13, which uses R2). -/
theorem attraction_of_lemmas (g : Geometry) (hg : ValidGeometry g) (β Cρ T : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ,
      ∀ ρ, Equilibrium g .attract β Cρ ρ →
        ∀ N ≥ N₀, 2 ≤ N → AttractionConclusion g β T C α ρ N := by
  obtain ⟨a₀, ha₀, -, ha⟩ := row_estimate g hg β Cρ hβ hCρ
  have hrow := ha a₀ ha₀ le_rfl
  obtain ⟨A₀, hA₀, hA⟩ := loss_explicit g hg .attract β Cρ a₀ hβ hCρ hrow
  have hloss := loss_of_explicit g .attract β Cρ a₀ A₀ (hA A₀ le_rfl)
  obtain ⟨κ, hκ, C, α, hC, hα, N₀, h⟩ :=
    common_set_entropy g hg β Cρ a₀ hβ hCρ hrow A₀ hA₀ hloss T hT
  refine ⟨max C (Real.sqrt C), α, lt_max_of_lt_left hC, hα, N₀, fun ρ hρ N hN hN2 => ?_⟩
  exact attraction_conclusion_of_common_set g hg β Cρ T hβ hCρ hT ρ hρ N hN2 C α hC _
    (h ρ hρ N hN hN2)

/-- `repulsive_entropy` (E2a) from `repel_global`, `repel_kl_bound` (R1) and `repel_marginal_tv` (R2). -/
theorem repulsive_entropy_of_lemmas (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ, Equilibrium g .repel β Cρ ρ →
      ∀ N : ℕ, 2 ≤ N →
      (∀ Z : Config g N, distinct g (fun i => lift g (Z i)) → lifetime g .repel Z = ⊤) ∧
      (∀ t ≥ 0, klDiv (F g .repel β ρ N t) (Q g β ρ N) ≤ ENNReal.ofReal C) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, ∀ t ≥ 0,
        tvDist (marginal g hk (F g .repel β ρ N t)) (Q g β ρ k) / 2 ≤
          C * Real.sqrt ((k:ℝ)/N) := by
  obtain ⟨C₁, hC₁, h1⟩ := repel_kl_bound g hg β Cρ hβ hCρ
  obtain ⟨C₂, hC₂, h2⟩ := repel_marginal_tv g hg β Cρ hβ hCρ
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun ρ hρ N hN => ⟨repel_global g hg N hN, ?_, ?_⟩⟩
  · intro t ht
    exact (h1 ρ hρ N hN t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · intro k hk1 hk t ht
    exact (h2 ρ hρ N hN k hk1 hk t ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

/-- Unconditional form of `rem:time` (TeX L753-765): there is `A > 0`, depending only on
`(g, β, Cρ)`, such that for `T_N = (2A)^{-1} log log N` (i) the marginals converge in total variation
for `k = o(N/√log N)`, uniformly in `ρ`; (ii) there is a symmetric measurable good set `𝒢_N ⊆
{T_N < ζ_N}` with vanishing discarded mass and `sup_{t ≤ T_N} H(Law(Z(t)|𝒢_N) | Q) ≤ C √(log N)`.
Derived from `row_estimate`, `loss_explicit` (with `A := max A₀ 1`), `long_time_entropy`,
`long_time_mass` (common `κ` by the threshold form) and `long_time_tv`. -/
theorem long_time_attraction (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) :
    ∃ A : ℝ, 0 < A ∧
      (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ ρ : Position g → ℝ,
        Equilibrium g .attract β Cρ ρ → ∀ N : ℕ, N₁ ≤ N → 3 ≤ N →
          ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, (k:ℝ) * Real.sqrt (Real.log N) ≤ η * N →
            ∀ t ∈ Icc 0 (Tlong A N),
              tvDist (marginal g hk (F g .attract β ρ N t)) (Q g β ρ k) / 2 ≤ ε) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ ρ : Position g → ℝ,
        Equilibrium g .attract β Cρ ρ → ∀ N : ℕ, N₁ ≤ N → 3 ≤ N →
          ∃ G : Set (Config g N), MeasurableSet G ∧ SymmetricEvent g G ∧
            (∀ Z ∈ G, ENNReal.ofReal (Tlong A N) < lifetime g .attract Z) ∧
            initialLaw g β ρ N Gᶜ ≤ ENNReal.ofReal ε ∧
            ∀ t ∈ Icc 0 (Tlong A N),
              klDiv (conditionalF g .attract β ρ G t) (Q g β ρ N) ≤
                ENNReal.ofReal (C * Real.sqrt (Real.log N)) := by
  obtain ⟨a₀, ha₀, -, ha⟩ := row_estimate g hg β Cρ hβ hCρ
  have hrow := ha a₀ ha₀ le_rfl
  obtain ⟨A₀, hA₀, hA⟩ := loss_explicit g hg .attract β Cρ a₀ hβ hCρ hrow
  have hA1 : 0 < max A₀ 1 := lt_max_of_lt_right one_pos
  have hlong := hA (max A₀ 1) (le_max_left _ _)
  refine ⟨max A₀ 1, hA1, long_time_tv g hg β Cρ a₀ hβ hCρ hrow _ hA1 hlong, ?_⟩
  obtain ⟨κe, hκe, he⟩ := long_time_entropy g hg β Cρ a₀ hβ hCρ hrow _ hA1 hlong
  obtain ⟨κm, hκm, hm⟩ := long_time_mass g hg β Cρ a₀ hβ hCρ hrow _ hA1 hlong
  obtain ⟨C, hC, N₀, hN₀⟩ := he (min κe κm) (lt_min hκe hκm) (min_le_left _ _)
  refine ⟨C, hC, fun ε hε => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hm (min κe κm) (lt_min hκe hκm) (min_le_right _ _) ε hε
  refine ⟨max N₀ N₁, fun ρ hρ N hN hN3 => ?_⟩
  have h1 := hN₀ ρ hρ N (le_trans (le_max_left _ _) hN) hN3 _ rfl
  have h2 := hN₁ ρ hρ N (le_trans (le_max_right _ _) hN) hN3
  obtain ⟨hmeas, hsym, hlife, -, -, hkl⟩ := h1
  exact ⟨_, hmeas, hsym, hlife, h2, hkl⟩

/-- `paths` (E2b-independent headline of E2a) from `row_estimate`, `loss_explicit`/`loss_of_explicit`,
`paths_probability` (T4c, using T1-T4), `min_distance_probability` (T6) and `tagged_probability` (T7).
The three clauses come with their own `(C, α)`; they are merged by taking `α` the minimum and `C` large
(`pathBad` is monotone in the threshold; `(δ + 1/N)^{α'} ≤ (3/2)^{α'} (δ+1/N)^α` for `α ≤ α'`). -/
theorem paths_of_lemmas (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ ρ,
      Equilibrium g s β Cρ ρ →
      (∀ N ≥ N₀, 2 ≤ N →
        initialLaw g β ρ N {Z | pathBad g s ρ T C Z} ≤
          ENNReal.ofReal (C*(N:ℝ)^(-α))) ∧
      ∀ N : ℕ, 2 ≤ N →
        (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          initialLaw g β ρ N {Z | closeBad g s T (δ/N) Z} ≤
            ENNReal.ofReal (C*(δ+(N:ℝ)⁻¹)^α)) ∧
        (∀ (i : Fin N) (b : ℝ), 0 < b →
          initialLaw g β ρ N {Z | taggedBad g s i T b Z} ≤
            ENNReal.ofReal (C*((N:ℝ)*b^2+(N:ℝ)^(-α)))) := by
  obtain ⟨a₀, ha₀, -, ha⟩ := row_estimate g hg β Cρ hβ hCρ
  have hrow := ha a₀ ha₀ le_rfl
  obtain ⟨A₀, hA₀, hA⟩ := loss_explicit g hg s β Cρ a₀ hβ hCρ hrow
  have hloss := loss_of_explicit g s β Cρ a₀ A₀ (hA A₀ le_rfl)
  obtain ⟨C1, α1, hC1, hα1, N1, h1⟩ :=
    paths_probability g hg s β Cρ a₀ hβ hCρ hrow A₀ hA₀ hloss T hT
  obtain ⟨C2, α2, hC2, hα2, h2⟩ :=
    min_distance_probability g hg s β Cρ a₀ hβ hCρ hrow A₀ hA₀ hloss T hT
  obtain ⟨C3, α3, hC3, hα3, h3⟩ :=
    tagged_probability g hg s β Cρ a₀ hβ hCρ hrow A₀ hA₀ hloss T hT
  set α : ℝ := min α1 (min α2 α3) with hαdef
  have hα : 0 < α := lt_min hα1 (lt_min hα2 hα3)
  have hα1' : α ≤ α1 := min_le_left _ _
  have hα2' : α ≤ α2 := (min_le_right _ _).trans (min_le_left _ _)
  have hα3' : α ≤ α3 := (min_le_right _ _).trans (min_le_right _ _)
  have hk : (0:ℝ) < (3/2 : ℝ) ^ α2 := Real.rpow_pos_of_pos (by norm_num) _
  set C : ℝ := max (max C1 (C2 * (3/2 : ℝ) ^ α2)) C3 with hCdef
  have hC1C : C1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC2C : C2 * (3/2 : ℝ) ^ α2 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC3C : C3 ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le hC1 hC1C
  have hNpow : ∀ (N : ℕ) (α' : ℝ), 2 ≤ N → α ≤ α' → ((N:ℝ))^(-α') ≤ (N:ℝ)^(-α) := by
    intro N α' hN hαα
    have : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    exact Real.rpow_le_rpow_of_exponent_le this (by linarith)
  refine ⟨C, α, hCpos, hα, max N1 2, fun ρ hρ => ⟨fun N hN hN2 => ?_, fun N hN2 => ⟨?_, ?_⟩⟩⟩
  · refine (measure_mono ?_).trans ((h1 ρ hρ N (le_trans (le_max_left _ _) hN) hN2).trans
      (ENNReal.ofReal_le_ofReal ?_))
    · intro Z hZ
      rcases hZ with hZ | hZ
      · exact Or.inl hZ
      · right
        have hn : 0 ≤ (N:ℝ)^(-(1/3 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        nlinarith [mul_le_mul_of_nonneg_right hC1C hn]
    · calc C1 * (N:ℝ)^(-α1) ≤ C * (N:ℝ)^(-α1) :=
            mul_le_mul_of_nonneg_right hC1C (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ ≤ C * (N:ℝ)^(-α) :=
            mul_le_mul_of_nonneg_left (hNpow N α1 hN2 hα1') hCpos.le
  · intro δ hδ hδ1
    refine (h2 ρ hρ N hN2 δ hδ hδ1).trans (ENNReal.ofReal_le_ofReal ?_)
    have hx0 : 0 ≤ δ + (N:ℝ)⁻¹ := by positivity
    have hN' : (N:ℝ)⁻¹ ≤ 1/2 := by
      have : (2:ℝ) ≤ N := by exact_mod_cast hN2
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) this
    have hx1 : δ + (N:ℝ)⁻¹ ≤ 3/2 := by linarith
    have hsplit : (δ + (N:ℝ)⁻¹)^α2 = (δ + (N:ℝ)⁻¹)^α * (δ + (N:ℝ)⁻¹)^(α2 - α) := by
      rw [← Real.rpow_add' hx0 (by linarith)]; congr 1; ring
    have hb : (δ + (N:ℝ)⁻¹)^(α2 - α) ≤ (3/2 : ℝ)^α2 := by
      calc (δ + (N:ℝ)⁻¹)^(α2 - α) ≤ (3/2 : ℝ)^(α2 - α) :=
            Real.rpow_le_rpow hx0 hx1 (by linarith)
        _ ≤ (3/2 : ℝ)^α2 := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hp : 0 ≤ (δ + (N:ℝ)⁻¹)^α := Real.rpow_nonneg hx0 _
    calc C2 * (δ + (N:ℝ)⁻¹)^α2 = C2 * ((δ + (N:ℝ)⁻¹)^α * (δ + (N:ℝ)⁻¹)^(α2 - α)) := by
            rw [hsplit]
      _ ≤ C2 * ((δ + (N:ℝ)⁻¹)^α * (3/2 : ℝ)^α2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hp) hC2.le
      _ = (C2 * (3/2 : ℝ)^α2) * (δ + (N:ℝ)⁻¹)^α := by ring
      _ ≤ C * (δ + (N:ℝ)⁻¹)^α := mul_le_mul_of_nonneg_right hC2C hp
  · intro i b hb
    refine (h3 ρ hρ N hN2 i b hb).trans (ENNReal.ofReal_le_ofReal ?_)
    have h0 : 0 ≤ (N:ℝ) * b^2 := by positivity
    have := hNpow N α3 hN2 hα3'
    calc C3 * ((N:ℝ) * b^2 + (N:ℝ)^(-α3)) ≤ C * ((N:ℝ) * b^2 + (N:ℝ)^(-α3)) :=
          mul_le_mul_of_nonneg_right hC3C (by positivity)
      _ ≤ C * ((N:ℝ) * b^2 + (N:ℝ)^(-α)) :=
          mul_le_mul_of_nonneg_left (by linarith) hCpos.le

end ThermalChaos

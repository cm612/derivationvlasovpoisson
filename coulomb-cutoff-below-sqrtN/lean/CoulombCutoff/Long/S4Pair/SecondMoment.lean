module

public import CoulombCutoff.Long.S4Pair.CommonLabel
public import CoulombCutoff.Long.S4Pair.SecondMomentAux

/-!
# rev3 §4.6: a conditional second moment (`eq:colours`, `eq:a`, node B.4.13)

Realises L1364-1446.  Colour the labels with three colours; with classes `I, J, K'` (restricted to
`𝒢`) put `X_j = ∑_{i∈I} D(z_i, z_j)·a_i`, `a_i = ∑_{k∈K'} B'(z_i, z_k)`, for
`(D, B') = (h^τ, d)` (positions) or `(g^τ, C)` (velocities).  Claims: coefficient bounds
(`eq:a`): positions `max|a_i| ≼ m M_1`, `∑|a_i|² ≤ 1`; velocities `max|a_i| ≼ D_0 A_*`,
`∑|a_i|² ≼ 1/m`; and `|∑_{j∈J} X_j| ≤ p L^{-κ/4}`, for all colourings but a fraction `≤ N^{-20}`,
outside an exception of probability `e^{-Ap}` (this includes the union over the
`exp(O_A(p log N))` prescribed omissions, made inside the proof; the maximal `𝒢` is never
conditioned on).  Averaging over the `1/27` of colourings that give each ordered triple its
prescribed colours then proves `eq:fixed` (done in B.2.1).  (= rev4 A.S4.19-21.)

Lean form: colourings `ξ : Fin N → Fin 3`, classes `colourClass3`; `PairFixedTimeShift` with the
bad fraction counted exactly (`card ≤ 3^N N^{-20}`); `d_{ik} = dPair` and `C_{ik} = Y_{ik} + A_{ik}`
are the §3 objects at the new variables.
Differs from the paper: `D(z_i, z_j)` is the label array `h^τ_{ij}`, `g^τ_{ij}` (first variable
`z_i`); the sums are restricted to `𝒢` instead of "after omission of `𝒢ᶜ`" (same).

Main declarations: `colourClass3`, `colourSumX`, `SecondMomentStatement`,
`conditional_second_moment`.
-/

@[expose] public section

namespace CoulombCutoff

/-- The colour class `c` of a 3-colouring, intersected with `𝒢`. -/
def colourClass3 {N : ℕ} (ξ : Fin N → Fin 3) (𝒢 : Finset (Fin N)) (c : Fin 3) : Finset (Fin N) :=
  𝒢.filter (fun i => ξ i = c)

/-- `a_i = ∑_{k∈K'} B'(z_i, z_k)` (`eq:colours`). -/
noncomputable def colourA {N : ℕ} (B' : Fin N → Fin N → Pos) (K' : Finset (Fin N)) (i : Fin N) :
    Pos :=
  ∑ k ∈ K', B' i k

/-- `∑_{j∈J} X_j`, `X_j = ∑_{i∈I} D(z_i, z_j)·a_i` (`eq:colours`). -/
noncomputable def colourSumX {N : ℕ} (D B' : Fin N → Fin N → Pos) (I J K' : Finset (Fin N)) : ℝ :=
  ∑ j ∈ J, ∑ i ∈ I, inner ℝ (D i j) (colourA B' K' i)

/-- **Conditional second moment** (rev3 L1364-1446; B.4.13); see the module docstring. -/
def SecondMomentStatement : Prop :=
  PairFixedTimeShift fun N σ _ _ _ _ CA e t Zn =>
    ∀ ev : Fin N → Pos, e.ResidualEq N t Zn ev →
    ∀ 𝒢 : Finset (Fin N), IsMaximalRowGood e N t Zn σ 𝒢 →
      (((Finset.univ : Finset (Fin N → Fin 3)).filter (fun ξ =>
        ¬ ((∀ i, ‖colourA (fun i k => e.dik N t (Zn i) (Zn k)) (colourClass3 ξ 𝒢 2) i‖ ≤
              CA * lScale N ^ σ * (mLong e.β e.κ N * M1Long e.β N)) ∧
          ∑ i ∈ colourClass3 ξ 𝒢 0,
              ‖colourA (fun i k => e.dik N t (Zn i) (Zn k)) (colourClass3 ξ 𝒢 2) i‖ ^ 2 ≤ 1 ∧
          (∀ i ∈ colourClass3 ξ 𝒢 0, ‖colourA (fun i k => e.Cik N t Zn i k)
              (colourClass3 ξ 𝒢 2) i‖ ≤
            CA * lScale N ^ σ * (D0Long e.κ N * AStarLong e.β e.κ N)) ∧
          ∑ i ∈ colourClass3 ξ 𝒢 0, ‖colourA (fun i k => e.Cik N t Zn i k)
              (colourClass3 ξ 𝒢 2) i‖ ^ 2 ≤ CA * lScale N ^ σ / mLong e.β e.κ N ∧
          |colourSumX (fun i j => e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j))
              (fun i k => e.dik N t (Zn i) (Zn k)) (colourClass3 ξ 𝒢 0) (colourClass3 ξ 𝒢 1)
              (colourClass3 ξ 𝒢 2)| ≤ pLong e.β e.κ N * lScale N ^ (-(e.κ / 4)) ∧
          |colourSumX (fun i j => e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j))
              (fun i k => e.Cik N t Zn i k) (colourClass3 ξ 𝒢 0) (colourClass3 ξ 𝒢 1)
              (colourClass3 ξ 𝒢 2)| ≤ pLong e.β e.κ N * lScale N ^ (-(e.κ / 4))))).card : ℝ) ≤
        (3 : ℝ) ^ N * (N : ℝ) ^ (-(20 : ℝ))

/-- The coefficient bounds (`eq:a`, `eq:quadrows`) for one colouring `ξ`: classes `I = 0`,
`K' = 2` of `ξ` restricted to `𝒢` (the first four conjuncts of `SecondMomentStatement`). -/
def SecondMomentCoeffGood (e : PairEnv) (N : ℕ) (σ CA t : ℝ) (Zn : Config N)
    (𝒢 : Finset (Fin N)) (ξ : Fin N → Fin 3) : Prop :=
  (∀ i, ‖colourA (fun i k => e.dik N t (Zn i) (Zn k)) (colourClass3 ξ 𝒢 2) i‖ ≤
      CA * lScale N ^ σ * (mLong e.β e.κ N * M1Long e.β N)) ∧
  ∑ i ∈ colourClass3 ξ 𝒢 0,
      ‖colourA (fun i k => e.dik N t (Zn i) (Zn k)) (colourClass3 ξ 𝒢 2) i‖ ^ 2 ≤ 1 ∧
  (∀ i ∈ colourClass3 ξ 𝒢 0, ‖colourA (fun i k => e.Cik N t Zn i k) (colourClass3 ξ 𝒢 2) i‖ ≤
      CA * lScale N ^ σ * (D0Long e.κ N * AStarLong e.β e.κ N)) ∧
  ∑ i ∈ colourClass3 ξ 𝒢 0, ‖colourA (fun i k => e.Cik N t Zn i k) (colourClass3 ξ 𝒢 2) i‖ ^ 2 ≤
      CA * lScale N ^ σ / mLong e.β e.κ N

/-- The two colour-sum bounds (`eq:colours`) for one colouring `ξ` (the last two conjuncts of
`SecondMomentStatement`). -/
def SecondMomentSumGood (e : PairEnv) (N : ℕ) (t : ℝ) (Zn : Config N) (𝒢 : Finset (Fin N))
    (ξ : Fin N → Fin 3) : Prop :=
  |colourSumX (fun i j => e.hP N (tauLong e.β e.κ N) t (Zn i) (Zn j))
      (fun i k => e.dik N t (Zn i) (Zn k)) (colourClass3 ξ 𝒢 0) (colourClass3 ξ 𝒢 1)
      (colourClass3 ξ 𝒢 2)| ≤ pLong e.β e.κ N * lScale N ^ (-(e.κ / 4)) ∧
  |colourSumX (fun i j => e.gP N (tauLong e.β e.κ N) t (Zn i) (Zn j))
      (fun i k => e.Cik N t Zn i k) (colourClass3 ξ 𝒢 0) (colourClass3 ξ 𝒢 1)
      (colourClass3 ξ 𝒢 2)| ≤ pLong e.β e.κ N * lScale N ^ (-(e.κ / 4))

/-- **Coefficient bounds for one colouring** (rev3 L1374-1404, `eq:a`; = rev4 A.S4.19-20), with
parameter `A`, uniformly in the colouring `ξ` (`C_A, N₀` do not depend on `ξ`).
Informal proof (L1378-1404): positions: `|d_{ik}| ≤ B_{ik}` (`shift_domination`), so
`|a_i| ≤ B_i ≼ m M_1` (`eq:bj`, Bernstein rows) and `∑_i |a_i|² ≤ ∑_i B_i² ≤ 1` (`eq:quadrows`,
Lemma `disjoint`).  Velocities: `|a_i| ≤ ∑_{k≠i} |C_{ik}| ≼ D_0 A_*` on retained labels
(`eq:active`); for `∑|a_i|²`, centre `D_1 = N C(z, y)` in `y` (mean `O(m)`), its square kernel
`H_1` is separately centred with bounded row `L¹` and supremum `≼ 1/m`, so
`N ∫ |a|² dμ ≤ C N m² + (2/N) ∑_{k,l∈K'} H_1(z_k, z_l) ≼ 1/m` (`eq:glz` off the diagonal at order
`L^{a+2κ}`), then Bernstein `∑_{i∈I} min(|a(z_i)|², L) ≼ 1/m` given `K'`; both exceptions absorb
the union over the `exp(O_A(p log N))` prescribed omissions `𝒢ᶜ` (`|𝒢ᶜ| ≤ C_A p`, Lemma `delete`).
Risk M (heavy: `eq:quadrows`, `eq:glz`, Bernstein conditional on `K'`, union over omissions). -/
theorem second_moment_coeff_one_colouring :
    ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
    ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
    ∀ σ : ℝ, 0 < σ → ∀ A : ℝ, 1 ≤ A → ∀ C₁ C₂ : ℝ, 0 < C₁ → ∃ CA : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ξ : Fin N → Fin 3,
      ParamExcLong β κ (referenceDensity ϕ Cg W fin φ N) A N t
        {Z | OccupationCondition β C₁ C₂ Z ∧ ∃ ev : Fin N → Pos,
          PairEnv.ResidualEq ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ N t Z ev ∧
          ∃ 𝒢 : Finset (Fin N),
            IsMaximalRowGood ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ N t Z σ 𝒢 ∧
            ¬ SecondMomentCoeffGood ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩
              N σ CA t Z 𝒢 ξ} := by
  sorry

/-- **Colour sums for one colouring** (rev3 L1364-1372, L1405-1440, `eq:colours`; = rev4
A.S4.19-21), with parameter `A`, uniformly in the colouring `ξ`.
Informal proof: given the variables in `I, K'` (classes 0, 2) the `X_j`, `j ∈ J` (class 1), are
independent and centred (`U` doubly centred).  With `H_D(y, y') = N ∫ |D(y,z)||D(y',z)| dμ(z)`,
`eq:cap`-`eq:rowg` give suprema `≼ τM, τ³M` and `N`-row integrals `≼ τ², τ⁴` for `D = h^τ, g^τ`;
Bernstein (positions) resp. the `H_D` row condition of `𝒢` (velocities) bound
`∑_j E_{z_j}|X_j|² ≤ max_i ∑_{i'} H_D(z_i, z_{i'}) ∑_i |a_i|² ≼ pτM` resp. `D_0 τ³ M/m`, both
`≤ p L^{-8κ}`; the suprema of `|X_j|` are `≼ D_0 M m M_1` resp. `D_0² τ M A_*`, `≤ L^{-κ}`.
`eq:mgf` for `± L^{κ/2} X_j` (with the coefficient bounds of
`second_moment_coeff_one_colouring` as the only restriction on `I, K'`, via polynomial majorants)
gives `P(|∑_j X_j| > p L^{-κ/4}) ≤ 2 exp(-c p L^{κ/4})`, which absorbs the union over the
`exp(O_A(p log N))` prescribed omissions (the maximal `𝒢` is never conditioned on).
Risk H (conditional independence given `I, K'` and the prescribed omission; `eq:mgf`). -/
theorem second_moment_sums_one_colouring :
    ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
    ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
    ∀ σ : ℝ, 0 < σ → ∀ A : ℝ, 1 ≤ A → ∀ C₁ C₂ : ℝ, 0 < C₁ → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ξ : Fin N → Fin 3,
      ParamExcLong β κ (referenceDensity ϕ Cg W fin φ N) A N t
        {Z | OccupationCondition β C₁ C₂ Z ∧ ∃ ev : Fin N → Pos,
          PairEnv.ResidualEq ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ N t Z ev ∧
          ∃ 𝒢 : Finset (Fin N),
            IsMaximalRowGood ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ N t Z σ 𝒢 ∧
            ¬ SecondMomentSumGood ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩
              N t Z 𝒢 ξ} := by
  sorry

/-- rev3 L1364-1446 (B.4.13). Route: conditional independence, `eq:mgf`, Fubini and Markov over
colourings (= rev4 A.S4.19-21).  Reduction: the per-colouring estimates
`second_moment_coeff_one_colouring`, `second_moment_sums_one_colouring` at parameter `A + 2`,
the counting Fubini–Markov `measure_card_filter_lt_le` over the `3^N` colourings with threshold
`3^N N^{-20}`, and `2 N^{20} e^{-(A+2)p} ≤ e^{-Ap}` (`second_moment_numerics`). -/
theorem conditional_second_moment : SecondMomentStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  refine ⟨1, one_pos, fun Cb _ σ hσ => ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩⟩
  obtain ⟨CA, N₁, h1⟩ := second_moment_coeff_one_colouring ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
    (A + 2) (by linarith) C₁ C₂ hC₁
  obtain ⟨N₂, h2⟩ := second_moment_sums_one_colouring ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
    (A + 2) (by linarith) C₁ C₂ hC₁
  obtain ⟨N₃, h3⟩ := second_moment_numerics hD.β_mem hD.κ_mem.1 A
  refine ⟨CA, max (max N₁ N₂) (max N₃ 1), ?_⟩
  intro f φ N Kε hS hN t ht
  have hN1' : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2' : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3' : N₃ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set e : PairEnv := ⟨ω, β, κ, χ, f, g, φ, Kε⟩ with he
  set ν := MeasureTheory.Measure.pi (fun _ : Fin N => vlasovMeasure g t) with hν
  set p := pLong β κ N with hp
  set B₁ : (Fin N → Fin 3) → Set (Config N) := fun ξ =>
    {Z | OccupationCondition β C₁ C₂ Z ∧ ∃ ev : Fin N → Pos, e.ResidualEq N t Z ev ∧
      ∃ 𝒢 : Finset (Fin N), IsMaximalRowGood e N t Z σ 𝒢 ∧
        ¬ SecondMomentCoeffGood e N σ CA t Z 𝒢 ξ} with hB₁
  set B₂ : (Fin N → Fin 3) → Set (Config N) := fun ξ =>
    {Z | OccupationCondition β C₁ C₂ Z ∧ ∃ ev : Fin N → Pos, e.ResidualEq N t Z ev ∧
      ∃ 𝒢 : Finset (Fin N), IsMaximalRowGood e N t Z σ 𝒢 ∧
        ¬ SecondMomentSumGood e N t Z 𝒢 ξ} with hB₂
  set δ : ℝ := Real.exp (-((A + 2) * p)) with hδ
  have hB : ∀ ξ, ν (B₁ ξ ∪ B₂ ξ) ≤ ENNReal.ofReal (2 * δ) := by
    intro ξ
    refine (MeasureTheory.measure_union_le _ _).trans ?_
    rw [show 2 * δ = δ + δ by ring, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    exact add_le_add (h1 f φ N Kε hS hN1' t ht ξ) (h2 f φ N Kε hS hN2' t ht ξ)
  set η : ℝ := (3 : ℝ) ^ N * (N : ℝ) ^ (-(20 : ℝ)) with hη
  have hη0 : 0 < η := by positivity
  have hFM := measure_card_filter_lt_le ν (fun ξ => B₁ ξ ∪ B₂ ξ) _ (ENNReal.ofReal η) hB
    (by simpa using hη0) ENNReal.ofReal_ne_top
  -- the bad set is inside the Fubini–Markov set
  unfold ParamExcLong
  refine le_trans (MeasureTheory.measure_mono ?_) (hFM.trans ?_)
  · classical
    intro Z hZ
    obtain ⟨hocc, hbad⟩ := hZ
    simp only [not_forall, not_le] at hbad
    obtain ⟨ev, hev, 𝒢, h𝒢, hlt⟩ := hbad
    simp only [Set.mem_ofPred_eq]
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hη0.le]
    refine lt_of_lt_of_le hlt ?_
    exact_mod_cast Finset.card_le_card fun ξ hξ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ ⊢
      by_cases hc : SecondMomentCoeffGood e N σ CA t Z 𝒢 ξ
      · by_cases hs : SecondMomentSumGood e N t Z 𝒢 ξ
        · exact absurd ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hs.1, hs.2⟩ hξ
        · exact Or.inr ⟨hocc, ev, hev, 𝒢, h𝒢, hs⟩
      · exact Or.inl ⟨hocc, ev, hev, 𝒢, h𝒢, hc⟩
  · -- numerics
    have hcard : (Fintype.card (Fin N → Fin 3) : ENNReal) = ENNReal.ofReal ((3 : ℝ) ^ N) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← ENNReal.ofReal_natCast]
      push_cast
      rfl
    rw [hcard, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos hη0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hN20 : (N : ℝ) ^ (-(20 : ℝ)) = ((N : ℝ) ^ (20 : ℝ))⁻¹ := Real.rpow_neg hNpos.le _
    have h20 : 0 < (N : ℝ) ^ (20 : ℝ) := Real.rpow_pos_of_pos hNpos _
    have e1 : (3 : ℝ) ^ N * (2 * δ) / η = 2 * (N : ℝ) ^ (20 : ℝ) * δ := by
      rw [hη, hN20]
      field_simp
    rw [e1]
    exact h3 N hN3'

end CoulombCutoff

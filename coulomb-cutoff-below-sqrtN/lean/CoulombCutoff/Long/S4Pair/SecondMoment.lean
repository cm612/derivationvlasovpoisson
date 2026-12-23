module

public import CoulombCutoff.Long.S4Pair.CommonLabel
public import CoulombCutoff.Long.S4Pair.SecondMomentAux
public import CoulombCutoff.Long.S4Pair.SecondMomentColAux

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

Proof of the per-colouring estimates (helpers in `SecondMomentColAux`): the coefficient bounds
from `rowsB_bound`, `quadrows_bound` (with `|d_{ik}| ≤ B_{ik}`, `d_{ii} = 0`), `eq:active` at the
subpower `min(σ, κ/16)` and, for `∑|a_i|²` (velocities), the union over the prescribed omissions
`|Gᶜ| ≤ C L^{κ/16} p` of the leaf `secmom_vel_sq_omission`; the colour sums (`σ ≤ κ/8`, the range
of `SecondMomentStatement` after the restatement of DEVLOG 2026-12-18) from the coefficient bounds,
the rows of `H_{h^τ}` (`secmom_HDh_rows`) and the union over prescribed omissions of the leaf
`second_moment_sums_omission`.

Main declarations: `colourClass3`, `colourSumX`, `SecondMomentStatement`,
`conditional_second_moment`, `second_moment_sums_omission`.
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

/-- **Conditional second moment** (rev3 L1364-1446; B.4.13); see the module docstring. 
The subpower is restricted to `σ ≤ c₁` (`c₁ = κ/8` in the proof): `σ` is also the loss `L^σ` of the
`H_D` row condition of the maximal row-good set (`IsRowGoodLong`), and the paper's variance bound
`D_0 L^{2σ} τ³M/m ≤ p L^{-8κ}` needs `σ ≪ κ` (orchestrator restatement, DEVLOG 2026-12-18).-/
def SecondMomentStatement : Prop :=
  PairFixedTimeShift fun N σ c₁ _ _ _ CA e t Zn =>
    σ ≤ c₁ →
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
Lean route: outside the exceptions of `rowsB_bound`, `quadrows_bound` (constant `max(C_d, 1)`,
`3 max(C_d, 1)`), `active_and_omission_long` at `σ₂ = min(σ, κ/16)` and the union over the
prescribed omissions of `secmom_vel_sq_omission` (four sets at `A + 3`, `secmom_exc_combine`);
`|𝒢ᶜ| ≤ |𝒢'ᶜ|` for a maximal row-good `𝒢'` at `σ₂` (`secmom_compl_card_le`), and
`|a_i| ≤ C L^{σ₂} D_0 A_* ≤ L^{1/2}` on `𝒢` (`w_i = 1`), so the truncation does not truncate. -/
theorem second_moment_coeff_one_colouring :
    ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
    ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
    ∀ σ : ℝ, 0 < σ → ∀ A : ℝ, 1 ≤ A → ∀ C₁ C₂ : ℝ, 0 < C₁ → ∃ CA : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
    PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ξ : Fin N → Fin 3,
      ParamExcLong β κ (referenceDensity ϕ Cg W fin φ N) A N t
        {Z | OccupationCondition β C₁ C₂ Z ∧ ∃ ev : Fin N → Pos,
          PairEnv.ResidualEq ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ N t Z ev ∧
          ∃ 𝒢 : Finset (Fin N),
            IsMaximalRowGood ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ N t Z σ 𝒢 ∧
            ¬ SecondMomentCoeffGood ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
              N σ CA t Z 𝒢 ξ} := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ A hA C₁ C₂ hC₁
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  have hκ0 : 0 < κ := hD.κ_mem.1
  have hA3 : (1 : ℝ) ≤ A + 3 := by linarith
  -- the domination constant of `d` by `B`
  obtain ⟨Cd, Nd, Hd⟩ := shift_domination ω T β c κ W n fin ϕ Cg hLD χ hD.profile C₀
  set Cb₀ : ℝ := max Cd 1 with hCb₀d
  have hCb₀ : 0 < Cb₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- `max_i B_i ≼ m M_1` (`eq:rowsB`) and `∑_i (B^{enl}_i)² ≤ 1` (`eq:quadrows`)
  obtain ⟨_c₀, -, HR⟩ := rowsB_bound ω T β c κ W n fin ϕ Cg hLD χ hD.profile Cb₀ hCb₀ C₁ C₂ hC₁
  obtain ⟨Cσ, NR, HR⟩ := HR σ hσ (A + 3) hA3
  obtain ⟨_c₀q, -, HQ⟩ := quadrows_bound ω T β c κ W n fin ϕ Cg hLD χ hD.profile (3 * Cb₀)
    (by positivity) C₁ C₂ hC₁
  obtain ⟨NQ, HQ⟩ := HQ (A + 3) hA3
  -- `eq:active` and the size of the omission, at the subpower `σ₂ = min(σ, κ/16)`
  set σ₂ : ℝ := min σ (κ / 16) with hσ₂d
  have hσ₂0 : 0 < σ₂ := lt_min hσ (by positivity)
  obtain ⟨_c₁, -, HAct⟩ := active_and_omission_long ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨_Cact, HAct⟩ := HAct 1 one_pos σ₂ hσ₂0
  obtain ⟨CA₃, N₃, HAct⟩ := HAct (A + 3) hA3 C₁ C₂ hC₁
  -- the velocity coefficients for each prescribed omission
  obtain ⟨Cv, Nv, HV⟩ := secmom_vel_sq_omission ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ C₁ C₂ hC₁
  -- numerics
  obtain ⟨Nu, HU⟩ := secmom_union_numerics hκ0 (by linarith [hD.κ_mem.2]) |CA₃| A (pLong β κ)
    (fun N => Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) _)
  obtain ⟨Nt, HT⟩ := secmom_trunc_numerics hD.β_mem hD.κ_mem CA₃
  refine ⟨max (max Cσ |CA₃|) Cv, max (max (max Nd NR) (max NQ N₃)) (max (max Nv Nu) (max Nt 1)),
    ?_⟩
  intro f φ N Kε ob hS hN t ht ξ
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNd, hNR⟩, hNQ, hN₃⟩, ⟨hNv, hNu⟩, hNt, hN1⟩ := hN
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set e : PairEnv := ⟨ω, β, κ, χ, f, g, φ, Kε, ob⟩ with he
  set ν := MeasureTheory.Measure.pi (fun _ : Fin N => vlasovMeasure g t) with hν
  set L := lScale N with hLd
  set p := pLong β κ N with hpd
  set m := mLong β κ N with hmd
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hL0 : 0 < L := by linarith
  have hm : 0 < m := mLong_pos' β κ hN1
  have hε : 0 < cutoffScale β N := cutoffScale_pos' β hN1
  have hεm : cutoffScale β N ≤ 16 * m := by
    have := cutoffScale_le_mLong hD.β_mem hD.κ_mem hN1; linarith
  have hp1 : 1 ≤ p := Real.one_le_rpow hL1 (by
    have := (aZero_bounds hD.β_mem).1; unfold aExp; linarith)
  have hD0 : 0 < D0Long κ N := Real.rpow_pos_of_pos hL0 _
  have E1 := HR f φ hLS N hNR t ht
  have E2 := HQ f φ hLS N hNQ t ht
  have E3 := HAct f φ N Kε ob hS hN₃ t ht
  unfold ParamExceptionalAt at E1 E2
  unfold ParamExcLong at E3
  -- the union over prescribed omissions
  set r : ℕ := ⌊CA₃ * L ^ σ₂ * p⌋₊ with hrd
  set Sv : Finset (Fin N) → Set (Config N) := fun G =>
    {Z | OccupationCondition β C₁ C₂ Z ∧
      ¬ ∑ i ∈ colourClass3 ξ G 0, min (‖∑ k ∈ colourClass3 ξ G 2, e.Cik N t Z i k‖ ^ 2) L ≤
        Cv * L ^ σ / m} with hSv
  have hdisj : ∀ G : Finset (Fin N), Disjoint (colourClass3 ξ G 0) (colourClass3 ξ G 2) :=
    fun G => Finset.disjoint_left.2 fun i h0 h2 => by
      simp only [colourClass3, Finset.mem_filter] at h0 h2
      rw [h0.2] at h2
      exact absurd h2.2 (by decide)
  have E4 : ν (⋃ G ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun G => Gᶜ.card ≤ r),
      Sv G) ≤ ENNReal.ofReal (Real.exp (-((A + 3) * p))) := by
    refine (secmom_measure_union_omissions ν r Sv fun G =>
      HV f φ N Kε ob hS hNv t ht _ _ (hdisj G)).trans (ENNReal.ofReal_le_ofReal ?_)
    refine HU N hNu r ?_
    have hp0 : 0 ≤ p := by linarith
    have hx : CA₃ * L ^ σ₂ * p ≤ |CA₃| * L ^ (κ / 16) * p := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _)
        (Real.rpow_le_rpow_of_exponent_le hL1 (min_le_right _ _)) (Real.rpow_nonneg hL0.le _)
        (abs_nonneg _)) hp0
    rcases le_or_gt 0 (CA₃ * L ^ σ₂ * p) with h0 | h0
    · exact (Nat.floor_le h0).trans hx
    · rw [hrd, Nat.floor_of_nonpos h0.le]
      push_cast
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hL0.le _)) hp0
  refine secmom_exc_combine ν hp1 ?_ E1 E2 E3 E4
  -- the inclusion
  classical
  rintro Z ⟨hocc, -, -, 𝒢, h𝒢, hbad⟩
  by_contra hZ
  simp only [Set.mem_union, not_or] at hZ
  obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hZ
  have P1 := not_not.1 (not_and.1 n1 hocc)
  have P2 := not_not.1 (not_and.1 n2 hocc)
  have P3 := not_not.1 (not_and.1 n3 hocc)
  obtain ⟨𝒢', h𝒢'⟩ := secmom_exists_maximalRowGood e hN1 t Z σ₂
  obtain ⟨hcard, -, hrows, -⟩ := P3 𝒢' h𝒢'
  -- `d_{ik}` is dominated by `B_{ik}(C_{b,0})`, `d_{ii} = 0`
  have hdik : ∀ i, ‖∑ k ∈ colourClass3 ξ 𝒢 2, e.dik N t (Z i) (Z k)‖ ≤ e.Bi Cb₀ N t Z i := by
    intro i
    refine (secmom_norm_sum_le_row (fun i k => e.dik N t (Z i) (Z k))
      (fun i => e.secmom_dik_self hS.kernel N t (Z i)) _ i).trans ?_
    exact Finset.sum_le_sum fun k _ => e.secmom_dik_le_Bik hCb₀ (le_max_left _ _) hm.le t _ _
      (Hd f φ hLS N hNd Kε hS.kernel t ht (Z i) (Z k)).1
  have hBi0 : ∀ i, 0 ≤ e.Bi Cb₀ N t Z i := fun i => by
    show 0 ≤ ∑ k ∈ Finset.univ.erase i, e.Bik Cb₀ N t (Z i) (Z k)
    exact Finset.sum_nonneg fun k _ => PairEnv.Bik_nonneg e hCb₀.le (N := N) hm.le t _ _
  -- `C_{ik}` rows on `𝒢`
  have hCrow : ∀ i ∈ 𝒢, ∑ k ∈ Finset.univ.erase i, ‖e.Cik N t Z i k‖ ≤
      CA₃ * L ^ σ₂ * (D0Long κ N * AStarLong β κ N) := by
    intro i hi
    have hw := weight_eq_one_of_rowGood e hD.profile t Z σ h𝒢.1 hD0 hi
    have h := (hrows i (by rw [hw]; exact one_pos)).2.2.1
    have hq : 0 ≤ e.qLab 1 N t Z i := by
      unfold PairEnv.qLab
      have hB1 : 0 ≤ e.Bi 1 N t Z i := by
        show 0 ≤ ∑ k ∈ Finset.univ.erase i, e.Bik 1 N t (Z i) (Z k)
        exact Finset.sum_nonneg fun k _ => PairEnv.Bik_nonneg e zero_le_one (N := N) hm.le t _ _
      have : 0 ≤ e.Bi 1 N t Z i / m := div_nonneg hB1 hm.le
      linarith
    linarith
  have hCI : ∀ i ∈ colourClass3 ξ 𝒢 0,
      ‖∑ k ∈ colourClass3 ξ 𝒢 2, e.Cik N t Z i k‖ ≤
        CA₃ * L ^ σ₂ * (D0Long κ N * AStarLong β κ N) := by
    intro i hi
    have hi' := Finset.mem_filter.1 hi
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg ?_
      fun _ _ _ => norm_nonneg _).trans (hCrow i hi'.1))
    intro k hk
    refine Finset.mem_erase.2 ⟨fun hki => ?_, Finset.mem_univ _⟩
    subst hki
    have := (Finset.mem_filter.1 hk).2
    rw [hi'.2] at this
    exact absurd this (by decide)
  have hDA : 0 ≤ D0Long κ N * AStarLong β κ N := by unfold D0Long AStarLong; positivity
  have hCA₃ : CA₃ * L ^ σ₂ * (D0Long κ N * AStarLong β κ N) ≤
      max (max Cσ |CA₃|) Cv * L ^ σ * (D0Long κ N * AStarLong β κ N) := by
    refine mul_le_mul_of_nonneg_right ?_ hDA
    exact mul_le_mul ((le_abs_self _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      (Real.rpow_le_rpow_of_exponent_le hL1 (min_le_left _ _)) (Real.rpow_nonneg hL0.le _)
      ((abs_nonneg _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  -- the omission is one of the prescribed ones
  have h𝒢r : 𝒢ᶜ.card ≤ r := by
    have h1 := secmom_compl_card_le e t Z σ h𝒢
      (secmom_isRowGoodLong_mono e hN1 t Z (min_le_left _ _) h𝒢'.1)
    refine h1.trans (Nat.le_floor ?_)
    exact hcard
  have hSv : Z ∉ Sv 𝒢 := fun h => n4 (Set.mem_biUnion
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, h𝒢r⟩) h)
  have hsq := not_not.1 (not_and.1 hSv hocc)
  -- no truncation
  have hTr : ∀ i ∈ colourClass3 ξ 𝒢 0,
      min (‖∑ k ∈ colourClass3 ξ 𝒢 2, e.Cik N t Z i k‖ ^ 2) L =
        ‖∑ k ∈ colourClass3 ξ 𝒢 2, e.Cik N t Z i k‖ ^ 2 := by
    intro i hi
    refine min_eq_left ?_
    have h1 := (hCI i hi).trans (by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
        (Real.rpow_nonneg hL0.le _)) hDA)
    have h2 := h1.trans (HT N hNt σ₂ hσ₂0.le (min_le_right _ _))
    have hsq2 : (L ^ (1 / 2 : ℝ)) ^ 2 = L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
    calc ‖∑ k ∈ colourClass3 ξ 𝒢 2, e.Cik N t Z i k‖ ^ 2 ≤ (L ^ (1 / 2 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = L := hsq2
  apply hbad
  refine ⟨fun i => ?_, ?_, fun i hi => ?_, ?_⟩
  · -- `|a_i| ≤ B_i ≼ m M_1`
    refine (hdik i).trans ((P1.1 i).trans ?_)
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (Real.rpow_nonneg hL0.le _))
      (mul_nonneg hm.le (Real.rpow_nonneg hL0.le _))
  · -- `∑ |a_i|² ≤ ∑ (B^{enl}_i)² ≤ 1`
    refine le_trans ?_ P2.2
    refine (Finset.sum_le_sum fun i _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
    have h1 := (hdik i).trans (e.secmom_Bi_le_enl hCb₀.le hm hε hεm t Z
      (fun z z' => shiftCtx_relPos_neg_continuous hS.char χ _ t z z') i)
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  · exact (hCI i hi).trans hCA₃
  · -- `∑ |a_i|² ≼ 1/m`
    show ∑ i ∈ colourClass3 ξ 𝒢 0, ‖∑ k ∈ colourClass3 ξ 𝒢 2, e.Cik N t Z i k‖ ^ 2 ≤ _
    rw [← Finset.sum_congr rfl hTr]
    refine hsq.trans ?_
    refine div_le_div_of_nonneg_right ?_ hm.le
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hL0.le _)

/-- **Colour sums for one prescribed omission** (rev3 L1405-1440; leaf of
`second_moment_sums_one_colouring`), for a subpower `σ ≤ κ/8`: for a fixed colouring `ξ` and a
fixed (prescribed) set `G` of retained labels, the colour sums fail on the event where `G` is
row-good, the coefficient bounds `SecondMomentCoeffGood` hold (any constant `C_A`) and the sampled
rows of `H_{h^τ}` are `≤ C_h L^σ p τ M`, only with probability `≤ e^{-p L^{κ/8}}` (small enough
to absorb the union over the prescribed omissions).
Informal proof: put `I, J, K'` the classes `0, 1, 2` of `ξ` in `G`, `a_i = ∑_{k∈K'} B'(z_i, z_k)`,
`X_j = ∑_{i∈I} D(z_i, z_j)·a_i`.  Given `z_I, z_{K'}`, the `X_j`, `j ∈ J`, are independent and
centred (`∫ D(y, z) dμ(z) = 0`: `U` is doubly centred, so is `P^τ`, differentiate in `y`).  By
Schur, `∑_{j∈J} E_{z_j}|X_j|² ≤ max_{i∈I} ∑_{i'∈I} H_D(z_i, z_{i'}) ∑_{i∈I} |a_i|²`, a function of
`z_I, z_{K'}` only; on the event it is `≼ p τ M` (positions: the `H_{h^τ}` rows, `∑|a_i|² ≤ 1`)
resp. `≼ D_0 L^σ τ³ M · L^σ/m` (velocities: the diagonal by `sup H_{g^τ} ≼ τ³ M`, `eq:cap`, the
off-diagonal by the fourth row condition of `G`), both `≤ p L^{-8κ}` for `σ ≤ κ/8` (margins
`τ M ≤ L^{-9κ}`, `τ³M/m ≤ p L^{-25κ}`).  On the event `|X_j| ≼ D_0 M m M_1` resp.
`D_0² τ M A_*` (the column sums of `|D|` over `G` towards a sampled centre, `eq:active` from the
first three row conditions and the pair bounds `active_pair_long`), `≤ L^{-κ}`.  With
`λ = L^{κ/2}`, `e^{λX} ≤ 1 + λX + 2λ²X²` for `|λX| ≤ 1` and `1 + x + 2x² > 0` (`eq:mgf`):
integrating the positive polynomial majorants over `z_J` (all restrictions on `z_J` dropped),
`P(± ∑_j X_j > p L^{-κ/4}, event) ≤ exp(-λ p L^{-κ/4} + 2λ² p L^{-8κ}) ≤ e^{-p L^{κ/4}/2}`;
`2 e^{-p L^{κ/4}/2} ≤ e^{-p L^{κ/8}}` for `N` large.
Lean route: the event minus the failure is `E`; `smla_tail_pos`, `smla_tail_vel`
(`SecondMomentLeafAux`, conditional `eq:mgf` with the majorant `1 + x + x²`, `λ = L^{κ/2}`,
thresholds `p L^{-κ}`, `L^{-κ/2}`) and `smla_sums_numerics`; the centring is the sorried leaf
`smla_hg_centred`. -/
theorem second_moment_sums_omission :
    ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
    ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
    ∀ σ : ℝ, 0 < σ → σ ≤ κ / 8 → ∀ CA Ch : ℝ, ∀ C₁ C₂ : ℝ, 0 < C₁ → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
    PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ξ : Fin N → Fin 3,
    ∀ G : Finset (Fin N),
      MeasureTheory.Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        {Z | OccupationCondition β C₁ C₂ Z ∧
          IsRowGoodLong ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ N t Z σ G ∧
          SecondMomentCoeffGood ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
            N σ CA t Z G ξ ∧
          (∀ i, ∑ i', PairEnv.HDh ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
              N t (Z i) (Z i') ≤
            ENNReal.ofReal (Ch * lScale N ^ σ * (pLong β κ N * tauLong β κ N * MLong β N))) ∧
          ¬ SecondMomentSumGood ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
            N t Z G ξ} ≤
        ENNReal.ofReal (Real.exp (-(pLong β κ N * lScale N ^ (κ / 8)))) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ hσκ CA Ch C₁ C₂ hC₁
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  have hκ0 : 0 < κ := hD.κ_mem.1
  obtain ⟨_Csup, Nsup, Hsup⟩ := smla_hg_sup ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨_Ccen, Ncen, Hcen⟩ := smla_hg_centred ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨Cdg, Ndg, Hdg⟩ := hDg_sup_long ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨Cah, Nah, Hah⟩ := active_pair_h ω T β c C₀ κ χ W n fin ϕ Cg hD 1 one_pos σ hσ
  obtain ⟨Cag, Nag, Hag⟩ := active_pair_g ω T β c C₀ κ χ W n fin ϕ Cg hD 1 one_pos σ hσ
  set K : ℝ := |CA| + |Ch| + |Cdg| + |Cah| + |Cag| with hKd
  have hK : 0 ≤ K := by positivity
  have hCAK : CA ≤ K := (le_abs_self _).trans (by
    rw [hKd]; linarith [abs_nonneg Ch, abs_nonneg Cdg, abs_nonneg Cah, abs_nonneg Cag])
  have hChK : Ch ≤ K := (le_abs_self _).trans (by
    rw [hKd]; linarith [abs_nonneg CA, abs_nonneg Cdg, abs_nonneg Cah, abs_nonneg Cag])
  have hCdgK : Cdg ≤ K := (le_abs_self _).trans (by
    rw [hKd]; linarith [abs_nonneg CA, abs_nonneg Ch, abs_nonneg Cah, abs_nonneg Cag])
  have hCahK : Cah ≤ K := (le_abs_self _).trans (by
    rw [hKd]; linarith [abs_nonneg CA, abs_nonneg Ch, abs_nonneg Cdg, abs_nonneg Cag])
  have hCagK : Cag ≤ K := (le_abs_self _).trans (by
    rw [hKd]; linarith [abs_nonneg CA, abs_nonneg Ch, abs_nonneg Cdg, abs_nonneg Cah])
  obtain ⟨Nn, Hn⟩ := smla_sums_numerics hD.β_mem hκ0 hσκ hK
  refine ⟨max (max (max Nsup Ncen) (max Ndg Nah)) (max Nag (max Nn 2)), ?_⟩
  intro f φ N Kε ob hS hN t ht ξ G
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNsup, hNcen⟩, hNdg, hNah⟩, hNag, hNn, hN2⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  have hprob := referenceDensity_isProbability hLD hLS hN2 ht
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := Hn N hNn
  have hsup := (Hsup f φ N Kε ob hS hNsup t ht).2
  have hcen := Hcen f φ N Kε ob hS hNcen t ht
  have hdg := Hdg f φ N Kε ob hS hNdg t ht
  have hhm := clr_hP_measurable hD hS ht
  have hgm := clr_gP_measurable hD hS ht
  have hdm := clr_dik_measurable hD hS t
  have hcm := clr_cPair_measurable hD hS t
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hprob' : MeasureTheory.IsProbabilityMeasure (e.mu t) := hprob
  set L := lScale N with hLd
  have hL0 : 0 < L := lScale_pos' hN1
  have hLσ : 0 ≤ L ^ σ := Real.rpow_nonneg hL0.le _
  have hτ0 : 0 < tauLong β κ N := tauLong_pos' β κ hN1
  have hM0 : 0 ≤ MLong β N := smla_MLong_nonneg β N
  have hm0 : 0 < mLong β κ N := mLong_pos' β κ hN1
  have hp0 : 0 ≤ pLong β κ N := Real.rpow_nonneg hL0.le _
  -- the pair bounds with the constant `K`
  have hacth : ∀ y z, ‖e.hP N (tauLong β κ N) t y z‖ ≤
      K * L ^ σ * (MLong β N * e.Hvis N t y z + tauLong β κ N / N) := fun y z =>
    (le_add_of_nonneg_right (norm_nonneg _)).trans (Hah f φ N Kε ob hS hNah t ht y z K hCahK)
  have hactg : ∀ y z, ‖e.gP N (tauLong β κ N) t y z‖ ≤
      K * L ^ σ * (tauLong β κ N * MLong β N * e.Hvis N t y z + tauLong β κ N ^ 2 / N) :=
    fun y z =>
    (le_add_of_nonneg_right (norm_nonneg _)).trans (Hag f φ N Kε ob hS hNag t ht y z K hCagK)
  have hdgK : ∀ y y', e.HDg N t y y' ≤
      ENNReal.ofReal (K * L ^ σ * (tauLong β κ N ^ 3 * MLong β N)) := fun y y' =>
    (hdg y y').trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCdgK hLσ) (by positivity)))
  -- the colour classes
  set I := colourClass3 ξ G 0 with hId
  set J := colourClass3 ξ G 1 with hJd
  set K' := colourClass3 ξ G 2 with hK'd
  have hdisj : ∀ a b : Fin 3, a ≠ b → Disjoint (colourClass3 ξ G a) (colourClass3 ξ G b) :=
    fun a b hab => Finset.disjoint_left.2 fun i ha hb =>
      hab ((Finset.mem_filter.1 ha).2.symm.trans (Finset.mem_filter.1 hb).2)
  have hIJ : Disjoint I J := hdisj 0 1 (by decide)
  have hKJ : Disjoint K' J := hdisj 2 1 (by decide)
  have hIG : I ⊆ G := Finset.filter_subset _ _
  -- the event without the failure of the sums
  set E : Set (Config N) := {Z | OccupationCondition β C₁ C₂ Z ∧ IsRowGoodLong e N t Z σ G ∧
    SecondMomentCoeffGood e N σ CA t Z G ξ ∧
    (∀ i, ∑ i', e.HDh N t (Z i) (Z i') ≤
      ENNReal.ofReal (Ch * L ^ σ * (pLong β κ N * tauLong β κ N * MLong β N)))} with hEd
  have Tp := smla_tail_pos e hN1 t I J K' G hIJ hKJ hIG hhm hdm (fun y z => (hsup y z).1)
    (fun y => (hcen y).1) hK hacth E (fun Z hZ => by
      obtain ⟨-, hRG, hCG, hHD⟩ := hZ
      refine ⟨hRG.2.1, fun i => (hCG.1 i).trans ?_, hCG.2.1, fun i => (hHD i).trans ?_⟩
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCAK hLσ)
          (mul_nonneg hm0.le (Real.rpow_nonneg hL0.le _))
      · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hChK hLσ) (by positivity)))
    (lam := L ^ (κ / 2)) (s := pLong β κ N * L ^ (-(κ / 4))) (v := pLong β κ N * L ^ (-κ))
    (b := L ^ (-(κ / 2))) (Real.rpow_nonneg hL0.le _) n5 n1 n3
  have Tg := smla_tail_vel e hN1 t I J K' G hIJ hKJ hIG hgm hcm (fun y z => (hsup y z).2)
    (fun y => (hcen y).2) hK hactg hdgK E (fun Z hZ => by
      obtain ⟨-, hRG, hCG, -⟩ := hZ
      refine ⟨hRG.2.1, hRG.2.2.2, fun i hi => (hCG.2.2.1 i hi).trans ?_, hCG.2.2.2.trans ?_⟩
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCAK hLσ)
          (mul_nonneg (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _))
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCAK hLσ) hm0.le)
    (lam := L ^ (κ / 2)) (s := pLong β κ N * L ^ (-(κ / 4))) (v := pLong β κ N * L ^ (-κ))
    (b := L ^ (-(κ / 2))) (Real.rpow_nonneg hL0.le _) n5 n2 n4
  -- the inclusion
  have hsub : {Z : Config N | OccupationCondition β C₁ C₂ Z ∧ IsRowGoodLong e N t Z σ G ∧
      SecondMomentCoeffGood e N σ CA t Z G ξ ∧
      (∀ i, ∑ i', e.HDh N t (Z i) (Z i') ≤
        ENNReal.ofReal (Ch * L ^ σ * (pLong β κ N * tauLong β κ N * MLong β N))) ∧
      ¬ SecondMomentSumGood e N t Z G ξ} ⊆
      {Z | Z ∈ E ∧ pLong β κ N * L ^ (-(κ / 4)) ≤
          |∑ j ∈ J, ∑ i ∈ I, inner ℝ (e.hP N (tauLong e.β e.κ N) t (Z i) (Z j))
            (∑ k ∈ K', e.dik N t (Z i) (Z k))|} ∪
        {Z | Z ∈ E ∧ pLong β κ N * L ^ (-(κ / 4)) ≤
          |∑ j ∈ J, ∑ i ∈ I, inner ℝ (e.gP N (tauLong e.β e.κ N) t (Z i) (Z j))
            (∑ k ∈ K', e.cPairLong N t (Z i) (Z k))|} := by
    rintro Z ⟨hocc, hRG, hCG, hHD, hbad⟩
    have hZE : Z ∈ E := ⟨hocc, hRG, hCG, hHD⟩
    unfold SecondMomentSumGood at hbad
    rcases not_and_or.1 hbad with h | h
    · exact Or.inl ⟨hZE, (not_le.1 h).le⟩
    · exact Or.inr ⟨hZE, (not_le.1 h).le⟩
  refine (MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_union_le _ _).trans
    ((add_le_add Tp Tg).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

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
Lean route (`σ ≤ κ/8`): outside the exceptions of `second_moment_coeff_one_colouring`,
`secmom_HDh_rows`, `active_and_omission_long` at `min(σ, κ/16)` (size of the omission) and the
union over the prescribed omissions of `second_moment_sums_omission`. -/
theorem second_moment_sums_one_colouring :
    ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
    ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
    ∀ σ : ℝ, 0 < σ → σ ≤ κ / 8 → ∀ A : ℝ, 1 ≤ A → ∀ C₁ C₂ : ℝ, 0 < C₁ → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos, ∀ ob : PairObs,
    PairSolObs ω T β c C₀ fin f φ N Kε ob → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ξ : Fin N → Fin 3,
      ParamExcLong β κ (referenceDensity ϕ Cg W fin φ N) A N t
        {Z | OccupationCondition β C₁ C₂ Z ∧ ∃ ev : Fin N → Pos,
          PairEnv.ResidualEq ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ N t Z ev ∧
          ∃ 𝒢 : Finset (Fin N),
            IsMaximalRowGood ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ N t Z σ 𝒢 ∧
            ¬ SecondMomentSumGood ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩
              N t Z 𝒢 ξ} := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ hσκ A hA C₁ C₂ hC₁
  have hκ0 : 0 < κ := hD.κ_mem.1
  have hA3 : (1 : ℝ) ≤ A + 3 := by linarith
  -- the coefficient bounds and the rows of `H_{h^τ}`
  obtain ⟨CAc, Nc, HC⟩ := second_moment_coeff_one_colouring ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
    (A + 3) hA3 C₁ C₂ hC₁
  obtain ⟨Ch, Nh, HH⟩ := secmom_HDh_rows ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ (A + 3) hA3 C₁ C₂ hC₁
  -- the size of the omission, at the subpower `σ₂ = min(σ, κ/16)`
  set σ₂ : ℝ := min σ (κ / 16) with hσ₂d
  have hσ₂0 : 0 < σ₂ := lt_min hσ (by positivity)
  obtain ⟨_c₁, -, HAct⟩ := active_and_omission_long ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨_Cact, HAct⟩ := HAct 1 one_pos σ₂ hσ₂0
  obtain ⟨CA₃, N₃, HAct⟩ := HAct (A + 3) hA3 C₁ C₂ hC₁
  -- each prescribed omission
  obtain ⟨Ns, HS⟩ := second_moment_sums_omission ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ hσκ CAc Ch
    C₁ C₂ hC₁
  obtain ⟨Nu, HU⟩ := secmom_union_numerics hκ0 (by linarith [hD.κ_mem.2]) |CA₃| A (pLong β κ)
    (fun N => Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) _)
  refine ⟨max (max (max Nc Nh) (max N₃ Ns)) (max Nu 1), ?_⟩
  intro f φ N Kε ob hS hN t ht ξ
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNc, hNh⟩, hN₃, hNs⟩, hNu, hN1⟩ := hN
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set e : PairEnv := ⟨ω, β, κ, χ, f, g, φ, Kε, ob⟩ with he
  set ν := MeasureTheory.Measure.pi (fun _ : Fin N => vlasovMeasure g t) with hν
  set L := lScale N with hLd
  set p := pLong β κ N with hpd
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hL0 : 0 < L := by linarith
  have hp1 : 1 ≤ p := Real.one_le_rpow hL1 (by
    have := (aZero_bounds hD.β_mem).1; unfold aExp; linarith)
  have E1 := HC f φ N Kε ob hS hNc t ht ξ
  have E2 := HH f φ N Kε ob hS hNh t ht
  have E3 := HAct f φ N Kε ob hS hN₃ t ht
  unfold ParamExcLong at E1 E2 E3
  set r : ℕ := ⌊CA₃ * L ^ σ₂ * p⌋₊ with hrd
  set Ss : Finset (Fin N) → Set (Config N) := fun G =>
    {Z | OccupationCondition β C₁ C₂ Z ∧ IsRowGoodLong e N t Z σ G ∧
      SecondMomentCoeffGood e N σ CAc t Z G ξ ∧
      (∀ i, ∑ i', e.HDh N t (Z i) (Z i') ≤
        ENNReal.ofReal (Ch * L ^ σ * (p * tauLong β κ N * MLong β N))) ∧
      ¬ SecondMomentSumGood e N t Z G ξ} with hSs
  have E4 : ν (⋃ G ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun G => Gᶜ.card ≤ r),
      Ss G) ≤ ENNReal.ofReal (Real.exp (-((A + 3) * p))) := by
    refine (secmom_measure_union_omissions ν r Ss fun G =>
      HS f φ N Kε ob hS hNs t ht ξ G).trans (ENNReal.ofReal_le_ofReal ?_)
    refine HU N hNu r ?_
    have hp0 : 0 ≤ p := by linarith
    have hx : CA₃ * L ^ σ₂ * p ≤ |CA₃| * L ^ (κ / 16) * p := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self _)
        (Real.rpow_le_rpow_of_exponent_le hL1 (min_le_right _ _)) (Real.rpow_nonneg hL0.le _)
        (abs_nonneg _)) hp0
    rcases le_or_gt 0 (CA₃ * L ^ σ₂ * p) with h0 | h0
    · exact (Nat.floor_le h0).trans hx
    · rw [hrd, Nat.floor_of_nonpos h0.le]
      push_cast
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hL0.le _)) hp0
  refine secmom_exc_combine ν hp1 ?_ E1 E2 E3 E4
  -- the inclusion
  classical
  rintro Z ⟨hocc, ev, hev, 𝒢, h𝒢, hbad⟩
  by_contra hZ
  simp only [Set.mem_union, not_or] at hZ
  obtain ⟨⟨⟨n1, n2⟩, n3⟩, n4⟩ := hZ
  have P1 : SecondMomentCoeffGood e N σ CAc t Z 𝒢 ξ := by
    by_contra hc
    exact n1 ⟨hocc, ev, hev, 𝒢, h𝒢, hc⟩
  have P2 := not_not.1 (not_and.1 n2 hocc)
  have P3 := not_not.1 (not_and.1 n3 hocc)
  obtain ⟨𝒢', h𝒢'⟩ := secmom_exists_maximalRowGood e hN1 t Z σ₂
  obtain ⟨hcard, -⟩ := P3 𝒢' h𝒢'
  have h𝒢r : 𝒢ᶜ.card ≤ r := by
    have h1 := secmom_compl_card_le e t Z σ h𝒢
      (secmom_isRowGoodLong_mono e hN1 t Z (min_le_left _ _) h𝒢'.1)
    exact h1.trans (Nat.le_floor hcard)
  exact n4 (Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ _, h𝒢r⟩)
    ⟨hocc, h𝒢.1, P1, P2, hbad⟩)

/-- rev3 L1364-1446 (B.4.13). Route: conditional independence, `eq:mgf`, Fubini and Markov over
colourings (= rev4 A.S4.19-21).  Reduction: the per-colouring estimates
`second_moment_coeff_one_colouring`, `second_moment_sums_one_colouring` at parameter `A + 2`,
the counting Fubini–Markov `measure_card_filter_lt_le` over the `3^N` colourings with threshold
`3^N N^{-20}`, and `2 N^{20} e^{-(A+2)p} ≤ e^{-Ap}` (`second_moment_numerics`). -/
theorem conditional_second_moment : SecondMomentStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  refine ⟨κ / 8, by have := hD.κ_mem.1; positivity, fun Cb _ σ hσ => ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩⟩
  rcases le_or_gt σ (κ / 8) with hσκ | hσκ
  swap
  · refine ⟨0, 0, fun f φ N Kε ob hS hN t ht => ?_⟩
    unfold ParamExcLong
    refine (MeasureTheory.measure_mono_null (fun Z hZ => ?_)
      MeasureTheory.measure_empty).trans_le (by simp)
    exact absurd (not_imp.1 hZ.2).1 (not_le.2 hσκ)
  obtain ⟨CA, N₁, h1⟩ := second_moment_coeff_one_colouring ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
    (A + 2) (by linarith) C₁ C₂ hC₁
  obtain ⟨N₂, h2⟩ := second_moment_sums_one_colouring ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ hσκ
    (A + 2) (by linarith) C₁ C₂ hC₁
  obtain ⟨N₃, h3⟩ := second_moment_numerics hD.β_mem hD.κ_mem.1 A
  refine ⟨CA, max (max N₁ N₂) (max N₃ 1), ?_⟩
  intro f φ N Kε ob hS hN t ht
  have hN1' : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2' : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3' : N₃ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set g := referenceDensity ϕ Cg W fin φ N with hg
  set e : PairEnv := ⟨ω, β, κ, χ, f, g, φ, Kε, ob⟩ with he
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
    exact add_le_add (h1 f φ N Kε ob hS hN1' t ht ξ) (h2 f φ N Kε ob hS hN2' t ht ξ)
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
    obtain ⟨-, hbad⟩ := not_imp.1 hbad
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

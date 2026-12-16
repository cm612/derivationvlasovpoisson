module

public import CoulombCutoff.Short.S4Average.Weights
public import CoulombCutoff.Short.S3Product.Parameter
public import CoulombCutoff.Short.S3Product.Omit
public import CoulombCutoff.Short.S3Product.ForceRows
public import CoulombCutoff.Short.S4Average.Gamma
public import CoulombCutoff.Short.S4Average.Rows
public import CoulombCutoff.Short.S4Average.VisitH
public import CoulombCutoff.Short.S4Average.Exponents
public import CoulombCutoff.Short.S4Average.TimeChange

/-!
# Cancellation in each row: the long sum

Realises rev4 L646-657 (node A.S4.15; R4.4.15): for `w_i > 0` split the force smoothly at
`b = N^{-0.36}` and centre both parts; below `b` use `eq:caps`, `eq:visit`, above `b` use
Bernstein for the centred row, then remove `O(p)` summands of size `O(1/(Nb))` up to logarithms.
Thus for both times
`|∑_{j≠i} w_j P^l_{ij}| ≲ D₀ (1/(Nε) + b/(N r₀²)) + τ b + √(pτ/N) + p/(N b) ≲ N^{-0.485}`.
Lean form: with parameter `A`, for every `i` with `w_i > 0` and `l ∈ {m, τ}`,
`|∑_{j≠i} w_j P^l_{ij}| ≤ C_A (log N)^κ N^{-485/1000}`; the intermediate expression is
bounded termwise by `averaging_exponent_inequalities`.
Differs from the paper: the bound is stated at its final exponent; the product with
`|𝔇_N w_i| ≲ N^{0.474}` tending to zero is `averaging_exponent_inequalities`.

Main declaration: `long_sum_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The split scale `b = N^{-0.36}` (rev4 L647). -/
noncomputable def bScale (N : ℕ) : ℝ := (N : ℝ) ^ (-(36 / 100 : ℝ))

/-- The shells of `K^τ` of radius `≤ b` ("the part of the force below `b`"; the smooth split of
rev4 L647 is realised by the dyadic partition of unity `K^τ = ∑_k S_k` of `eq:caps`). -/
noncomputable def lowShells (N : ℕ) : Finset ℕ :=
  (Finset.range (shellCount N + 1)).filter fun k => shellScale N k ≤ bScale N

/-- The shells of `K^τ` of radius `> b`. -/
noncomputable def highShells (N : ℕ) : Finset ℕ :=
  (Finset.range (shellCount N + 1)).filter fun k => ¬ shellScale N k ≤ bScale N

/-- The part of `P^l` coming from the shells of radius `≤ b`. -/
noncomputable def AvgCtx.primPlow (c : AvgCtx) (N : ℕ) (l t : ℝ) (z z' : Phase) : ℝ :=
  ∑ k ∈ lowShells N, c.primPQ (c.shellKernel N k) N l t z z'

/-- The part of `P^l` coming from the shells of radius `> b`. -/
noncomputable def AvgCtx.primPhigh (c : AvgCtx) (N : ℕ) (l t : ℝ) (z z' : Phase) : ℝ :=
  ∑ k ∈ highShells N, c.primPQ (c.shellKernel N k) N l t z z'

/-- `P^l = P^l_{≤ b} + P^l_{> b}` (`primPB_eq_sum`, split of the shell sum). -/
theorem AvgCtx.primP_eq_low_add_high {c : AvgCtx} {χ : ℝ → ℝ} {ω T c' C Ψ : ℝ}
    (hχ : IsCutoffProfile χ) (hω : ω ∈ ({1, -1} : Set ℝ)) (hc : c.Fits χ ω T c' C Ψ) {N : ℕ}
    (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    (z z' : Phase) : c.primP N l t z z' = c.primPlow N l t z z' + c.primPhigh N l t z z' := by
  rw [(AvgCtx.primPB_eq_sum hχ hω hc hN ht hl0 hl1 z z').1]
  unfold AvgCtx.primPlow AvgCtx.primPhigh lowShells highShells
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- `b > 0`. -/
theorem bScale_pos {N : ℕ} (hN : 1 ≤ N) : 0 < bScale N :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

/-- `b ≤ τ`. -/
theorem bScale_le_tauScale {N : ℕ} (hN : 1 ≤ N) : bScale N ≤ tauScale N :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)

/-- The radii of the low shells sum to at most `2 b` (geometric series). -/
theorem lowShells_sum_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ lowShells N, shellScale N k ≤ 2 * bScale N := by
  have hb := bScale_pos hN
  have hε := shortCutoff_pos hN
  by_cases hne : (lowShells N).Nonempty
  · set m := (lowShells N).max' hne with hm
    have hmem : m ∈ lowShells N := Finset.max'_mem _ _
    have hmb : shellScale N m ≤ bScale N := (Finset.mem_filter.1 hmem).2
    have hsub : lowShells N ⊆ Finset.range (m + 1) := fun k hk =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_max' _ _ hk))
    calc ∑ k ∈ lowShells N, shellScale N k ≤ ∑ k ∈ Finset.range (m + 1), shellScale N k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => (shellScale_pos hN k).le)
      _ = shortCutoff N * ((2 ^ (m + 1) - 1) / (2 - 1)) := by
          rw [← geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1), Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          unfold shellScale; ring
      _ ≤ 2 * shellScale N m := by
          unfold shellScale
          have : (0 : ℝ) < 2 ^ m := by positivity
          have e : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by ring
          rw [e, show (2 : ℝ) - 1 = 1 by norm_num, div_one]
          nlinarith
      _ ≤ 2 * bScale N := by linarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp; positivity

/-- `∑_{k low} r_k⁻¹ ≤ 2 ε⁻¹`. -/
theorem lowShells_sum_inv_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ lowShells N, (shellScale N k)⁻¹ ≤ 2 * (shortCutoff N)⁻¹ :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun k _ _ => (inv_pos.2 (shellScale_pos hN k)).le)).trans (shellScale_inv_sum_le_two_inv hN)

/-- Arithmetic core of the visit bound: from `c₈ min(1, r₀²/r²)/⟨u⟩ ≤ H` we get
`|C|/(N r ⟨u⟩) ≤ (|C|/(c₈ N)) (r⁻¹ + r/r₀²) H`. -/
theorem visit_arith {Cabs c₈ N r r0sq u H : ℝ} (hC : 0 ≤ Cabs) (hc8 : 0 < c₈) (hN : 0 < N)
    (hr : 0 < r) (hr0 : 0 < r0sq) (hu : 1 ≤ u)
    (hH : c₈ * min 1 (r0sq / r ^ 2) / u ≤ H) :
    Cabs / (N * r * u) ≤ Cabs / (c₈ * N) * (r⁻¹ + r / r0sq) * H := by
  set m := min 1 (r0sq / r ^ 2) with hm
  have hm0 : 0 < m := lt_min one_pos (by positivity)
  have hu0 : 0 < u := by linarith
  have hrm : 1 / (r * m) ≤ r⁻¹ + r / r0sq := by
    rcases min_cases (1 : ℝ) (r0sq / r ^ 2) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [hm, h]
      have : (0 : ℝ) ≤ r / r0sq := by positivity
      simp only [mul_one, one_div]; linarith
    · rw [hm, h]
      have : 1 / (r * (r0sq / r ^ 2)) = r / r0sq := by field_simp
      rw [this]
      have : (0 : ℝ) ≤ r⁻¹ := by positivity
      linarith
  have h1 : 1 / u ≤ H / (c₈ * m) := by
    rw [div_le_div_iff₀ hu0 (by positivity)]
    have := hH
    rw [div_le_iff₀ hu0] at this
    linarith
  calc Cabs / (N * r * u) = Cabs / (N * r) * (1 / u) := by field_simp
    _ ≤ Cabs / (N * r) * (H / (c₈ * m)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = Cabs / (c₈ * N) * (1 / (r * m)) * H := by field_simp
    _ ≤ Cabs / (c₈ * N) * (r⁻¹ + r / r0sq) * H := by
        have hH0 : 0 ≤ H := by
          have : 0 ≤ c₈ * m / u := by positivity
          have h2 : c₈ * min 1 (r0sq / r ^ 2) / u = c₈ * m / u := rfl
          linarith [hH, h2]
        gcongr

/-- **Below `b`** (deterministic; rev4 L648-649 "below `b` use `eq:caps`, `eq:visit`"): on
`{∑_{k≠i} H_{ik} ≤ 2 D₀}` (which contains `{w_i > 0}`),
`∑_{j≠i} |P^l_{≤b,ij}| ≲ D₀ (1/(Nε) + b/(N r₀²)) + τ b`.
Hint: `|P_{≤b}| ≤ ∑_{k low} (rowA_k + rowB_k)` (`shell_decomp`-type triangle inequality with
`primPB_eq_sum`, `unc_le_rowAMaj`); `rowB_k ≤ C₄ l r_k / N` (`caps_bound`), `∑_{k low} r_k ≤ 2b`
(geometric), `N - 1` terms, `l ≤ τ`; `rowA_k = 0` unless `visitTime_k(z_i,z_j) > 0`, i.e. some
`s ∈ (0,l]` with `|R_s| ≤ 3 r_k`; then `visit_implies_H` (`Cv = 3`, `r = r_k ∈ [ε, b]`) gives
`c₈ min(1, r₀²/r_k²)/⟨u⟩ ≤ H_{ij}` and `rowA_k ≤ C₄/(N r_k ⟨u⟩)` (`caps_bound`), so
`rowA_k ≤ (C₄/(c₈ N)) (1/r_k + r_k/r₀²) H_{ij}`; sum over `k` low (`∑ r_k⁻¹ ≤ 2/ε`,
`∑ r_k ≤ 2b`) and over `j` using `∑_j H_{ij} ≤ 2 D₀` (`rowH`). -/
theorem long_sum_low :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₁ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N, ∀ i : Fin N, c.rowH N t Z i ≤ 2 * D0Scale N →
    ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
      ∑ j ∈ Finset.univ.erase i, |c.primPlow N l t (Z i) (Z j)| ≤
        C₁ * Real.log N ^ κ * (D0Scale N * (((N : ℝ) * shortCutoff N)⁻¹ +
          bScale N / ((N : ℝ) * r0Scale N ^ 2)) + tauScale N * bScale N) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₄, N₁, h4⟩ := caps_bound χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨c₈, hc₈, N₂, h8⟩ := visit_implies_H χ hχ ω hω T hT c' hc' C Ψ 3 (by norm_num)
  refine ⟨4 * |C₄| / c₈ + 2 * |C₄|, 0, max (max N₁ N₂) 1, ?_⟩
  intro N hN c hc t ht Z i hrow l hl
  have hN1' : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2' : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hl0 : 0 < l := by
    rcases hl with rfl | rfl
    · exact mScale_pos hN1
    · exact tauScale_pos hN1
  have hlτ : l ≤ tauScale N := by
    rcases hl with rfl | rfl
    · exact mScale_le_tauScale hN1
    · exact le_rfl
  have hl1 : l ≤ 1 := hlτ.trans (tauScale_le_one hN1)
  have hε := shortCutoff_pos hN1
  have hr0 := r0Scale_pos hN1
  have hτ := tauScale_pos hN1
  have hb := bScale_pos hN1
  have hbτ := bScale_le_tauScale hN1
  have hH0 : ∀ z z' : Phase, 0 ≤ c.Hvisit N t z z' := fun z z' => by
    have h1 := frac_mem (c.Iint_nonneg N t z z')
    have h2 := Hvisit_second_mem N z z'
    unfold AvgCtx.Hvisit
    linarith [h1.1, h2.1]
  -- pointwise bound of one low shell
  have hshell : ∀ k ∈ lowShells N, ∀ z z' : Phase,
      |c.primPQ (c.shellKernel N k) N l t z z'| ≤
        |C₄| / (c₈ * N) * ((shellScale N k)⁻¹ + shellScale N k / r0Scale N ^ 2) *
            c.Hvisit N t z z' + |C₄| * l * shellScale N k / N := by
    intro k hk z z'
    have hkm := Finset.mem_filter.1 hk
    have hk' : k ≤ shellCount N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hkm.1)
    have hrb : shellScale N k ≤ bScale N := hkm.2
    have hr := shellScale_pos hN1 k
    obtain ⟨c1, -, -, c4, -⟩ := h4 N hN1' c hc t ht l hl k hk' z z'
    have hdiff : |c.primPQ (c.shellKernel N k) N l t z z' -
        c.primPUncQ (c.shellKernel N k) N l t z z'| ≤ |C₄| * l * shellScale N k / N := by
      have h0 : 0 ≤ l * |c.primBQ (c.shellKernel N k) N l t z z' -
          c.primBUncQ (c.shellKernel N k) N l t z z'| := by positivity
      have : C₄ * l * shellScale N k / N ≤ |C₄| * l * shellScale N k / N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) hl0.le) hr.le) hNpos.le
      linarith
    have hMaj := unc_le_rowAMaj hχ hω hc hN1 ht hl0 hl1 hk' (Cs := C₄) z z' c1
    have hunc : |c.primPUncQ (c.shellKernel N k) N l t z z'| ≤
        |C₄| / (c₈ * N) * ((shellScale N k)⁻¹ + shellScale N k / r0Scale N ^ 2) *
          c.Hvisit N t z z' := by
      have hA : |c.primPUncQ (c.shellKernel N k) N l t z z'| ≤
          rowAMaj c Ψ C₄ N k l t z z' := by
        have := mul_nonneg hl0.le (abs_nonneg (c.primBUncQ (c.shellKernel N k) N l t z z'))
        linarith
      have hRHS0 : 0 ≤ |C₄| / (c₈ * N) * ((shellScale N k)⁻¹ + shellScale N k / r0Scale N ^ 2) *
          c.Hvisit N t z z' := by
        have := hH0 z z'; positivity
      by_cases hv : visitTime c N k l t z z' = 0
      · have : rowAMaj c Ψ C₄ N k l t z z' ≤ 0 := by
          unfold rowAMaj
          refine (min_le_left _ _).trans ?_
          rw [hv]; simp
        linarith
      · have hvol : volume ({s : ℝ | ‖c.relPos t s z z'‖ ≤ 3 * shellScale N k} ∩ Set.Ioc 0 l) ≠ 0 := by
          intro h0
          apply hv
          unfold visitTime
          rw [h0]; simp
        obtain ⟨s, hs1, hs2⟩ := nonempty_of_measure_ne_zero hvol
        have hs3 : s ∈ Set.Icc (0 : ℝ) (tauScale N) := ⟨hs2.1.le, hs2.2.trans hlτ⟩
        have hεr : shortCutoff N ≤ shellScale N k := by
          unfold shellScale
          have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
          nlinarith
        have hr2 : shellScale N k ≤ 2 * tauScale N := by linarith
        have hHk := h8 N hN2' c hc t ht (shellScale N k) hεr hr2 z z' ⟨s, hs3, by simpa using hs1⟩
        refine hA.trans ((min_le_right _ _).trans ?_)
        exact visit_arith (abs_nonneg _) hc₈ hNpos hr (by positivity) (one_le_angleBr _) hHk
    calc |c.primPQ (c.shellKernel N k) N l t z z'| =
        |c.primPUncQ (c.shellKernel N k) N l t z z' +
          (c.primPQ (c.shellKernel N k) N l t z z' - c.primPUncQ (c.shellKernel N k) N l t z z')| := by
          congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hunc hdiff)
  -- sum over `j` and `k`
  have hpt : ∀ j ∈ Finset.univ.erase i, |c.primPlow N l t (Z i) (Z j)| ≤
      |C₄| / (c₈ * N) * (∑ k ∈ lowShells N, ((shellScale N k)⁻¹ + shellScale N k / r0Scale N ^ 2)) *
        c.Hvisit N t (Z i) (Z j) + |C₄| * l * (∑ k ∈ lowShells N, shellScale N k) / N := by
    intro j _
    unfold AvgCtx.primPlow
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k hk =>
      hshell k hk (Z i) (Z j)).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div,
      ← Finset.mul_sum]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_erase_of_mem
    (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrowH : ∑ j ∈ Finset.univ.erase i, c.Hvisit N t (Z i) (Z j) = c.rowH N t Z i := rfl
  rw [hrowH]
  have s1 : ∑ k ∈ lowShells N, ((shellScale N k)⁻¹ + shellScale N k / r0Scale N ^ 2) ≤
      2 * (shortCutoff N)⁻¹ + 2 * bScale N / r0Scale N ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div]
    have := lowShells_sum_inv_le hN1
    have h2 := lowShells_sum_le hN1
    have := div_le_div_of_nonneg_right h2 (sq_nonneg (r0Scale N))
    linarith
  have s2 := lowShells_sum_le hN1
  have hCn : 0 ≤ |C₄| / (c₈ * N) := by positivity
  have hrowH0 : 0 ≤ c.rowH N t Z i := Finset.sum_nonneg fun j _ => hH0 _ _
  have t1 : |C₄| / (c₈ * N) * (∑ k ∈ lowShells N,
      ((shellScale N k)⁻¹ + shellScale N k / r0Scale N ^ 2)) * c.rowH N t Z i ≤
      4 * |C₄| / c₈ * (D0Scale N * (((N : ℝ) * shortCutoff N)⁻¹ +
        bScale N / ((N : ℝ) * r0Scale N ^ 2))) := by
    calc _ ≤ |C₄| / (c₈ * N) * (2 * (shortCutoff N)⁻¹ + 2 * bScale N / r0Scale N ^ 2) *
          (2 * D0Scale N) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left s1 hCn) hrow hrowH0 (by positivity)
      _ = _ := by field_simp; ring
  have hcard : (((N - 1 : ℕ) : ℝ)) ≤ N := by exact_mod_cast Nat.sub_le _ _
  have t2 : ((N - 1 : ℕ) : ℝ) * (|C₄| * l * (∑ k ∈ lowShells N, shellScale N k) / N) ≤
      2 * |C₄| * (tauScale N * bScale N) := by
    have h3 : |C₄| * l * (∑ k ∈ lowShells N, shellScale N k) / N ≤
        |C₄| * l * (2 * bScale N) / N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left s2
        (mul_nonneg (abs_nonneg _) hl0.le)) hNpos.le
    calc ((N - 1 : ℕ) : ℝ) * (|C₄| * l * (∑ k ∈ lowShells N, shellScale N k) / N)
        ≤ N * (|C₄| * l * (2 * bScale N) / N) :=
          mul_le_mul hcard h3 (div_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hl0.le)
            (Finset.sum_nonneg fun k _ => (shellScale_pos hN1 k).le)) hNpos.le) hNpos.le
      _ = 2 * |C₄| * (l * bScale N) := by field_simp
      _ ≤ 2 * |C₄| * (tauScale N * bScale N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlτ hb.le) (by positivity)
  have hX1 : 0 ≤ D0Scale N * (((N : ℝ) * shortCutoff N)⁻¹ + bScale N / ((N : ℝ) * r0Scale N ^ 2)) := by
    have : 0 < D0Scale N := by unfold D0Scale; exact Real.rpow_pos_of_pos hNpos _
    positivity
  have hX2 : 0 ≤ tauScale N * bScale N := by positivity
  simp only [Real.rpow_zero, mul_one, one_mul]
  have p1 : 0 ≤ 4 * |C₄| / c₈ * (tauScale N * bScale N) := by positivity
  have p2 : 0 ≤ 2 * |C₄| * (D0Scale N * (((N : ℝ) * shortCutoff N)⁻¹ +
      bScale N / ((N : ℝ) * r0Scale N ^ 2))) := by positivity
  nlinarith

/-- **Above `b`, centred row** (rev4 L649-650 "above `b` use Bernstein for the centred row by
`eq:rows`"): with parameter `A`, for all `i` and both times
`|∑_{j≠i} P^l_{>b,ij}| ≲ √(p τ/N) + p/(N b)`.
Hint: for fixed `z`, `∫ P^l_{>b}(z,z') dμ_t(z') = 0` (each shell primitive is `U^{S_k}`-centred:
`projSecond (U) = 0`, push-forward `AvgCtx.map_pathAt`, Fubini on the window); sup bound
`∑_{k high} C₄/(N r_k) + C₄ l r_k/N ≤ C (1/(N b) + τ/N)` (`caps_bound`, `r_k > b`, geometric);
variance `N² ∫ P_{>b}² ≲ l log^κ` (`rows_core` applied to the shell families with the low shells
set to `0`, as in `rows_bound`); conditional Bernstein for signed scalar rows
(`row_bernstein_signed_vector` applied to `(u, 0, 0)` or a scalar variant) with
`t = (A+2) p + log N` and union over `i` and the two times (as in `time_change_rows`);
`p τ/N ≥ ...`, `√(2 N v t) ≲ √(p l/N)`, `p b'` with `b' = C/(N b)`. -/
theorem long_sum_high_centred :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ A : ℝ, 1 ≤ A → ∃ C₂ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | ¬ ∀ i : Fin N, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
          |∑ j ∈ Finset.univ.erase i, c.primPhigh N l t (Z i) (Z j)| ≤
            C₂ * Real.log N ^ κ * (Real.sqrt (pScale N * tauScale N / N) +
              pScale N / ((N : ℝ) * bScale N))} := by
  sorry

/-- **Above `b`, the omitted labels** (rev4 L650-651 "then remove `O(p)` summands of size
`O(1/(N b))` up to logarithms"): with parameter `A`, the labels `j` with `w_j < 1` are `O(p)`
(Lemma 4 for `H`: `omit_labels_holds` with `C₁ = max(C₇, κ)` from `Hvisit_row_le`; `H` is
measurable since `I` is continuous in `(z, z')` (`continuous_pathAt_joint`, continuity of
parametric interval integrals); `w_j < 1` forces `∑_{k≠j} H_{jk} > D₀`, i.e. `j ∉ 𝒢`, by
`weight_eq_one`), and each `|P^l_{>b,ij}| ≤ ∑_{k high} (C₄/(N r_k) + C₄ l r_k/N) ≲ 1/(N b)`
(`caps_bound`, `r_k > b`; `l r_k ≤ ...` as in `PB_sup_bound`). -/
theorem long_sum_high_omitted :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ A : ℝ, 1 ≤ A → ∃ C₃ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | ¬ ∀ i : Fin N, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
          ∑ j ∈ (Finset.univ.erase i).filter (fun j => c.weight N t Z j < 1),
            |c.primPhigh N l t (Z i) (Z j)| ≤
            C₃ * Real.log N ^ κ * (pScale N / ((N : ℝ) * bScale N))} := by
  sorry

/-- **Row cancellation `≲ N^{-0.485}`** (A.S4.15; R4.4.15): `∑_j w_j P_ij = ∑_j w_j P_{≤b} + ∑_j P_{>b}
- ∑_j (1 - w_j) P_{>b}`, bounded by `long_sum_low` (on `{w_i > 0} ⊆ {∑ H_{ik} ≤ 2 D₀}`),
`long_sum_high_centred`, `long_sum_high_omitted`, and the exponent inequality
`averaging_exponent_inequalities` (sixth conjunct). -/
theorem long_sum_le :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ A : ℝ, 1 ≤ A → ∃ C_A κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | ¬ ∀ i, 0 < c.weight N t Z i → ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
          |∑ j ∈ Finset.univ.erase i,
              c.weight N t Z j * c.primP N l t (Z i) (Z j)| ≤
            C_A * Real.log N ^ κ * (N : ℝ) ^ (-(485 / 1000 : ℝ))} := by
  intro χ hχ ω hω T hT c' hc' C Ψ A hA
  obtain ⟨C₁, κ₁, N₁, h1⟩ := long_sum_low χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₂, κ₂, N₂, h2⟩ := long_sum_high_centred χ hχ ω hω T hT c' hc' C Ψ (A + 1) (by linarith)
  obtain ⟨C₃, κ₃, N₃, h3⟩ := long_sum_high_omitted χ hχ ω hω T hT c' hc' C Ψ (A + 1) (by linarith)
  set κ : ℝ := max κ₁ (max κ₂ (max κ₃ 0)) with hκ
  refine ⟨5 * (|C₁| + |C₂| + |C₃|), κ, max (max N₁ N₂) (max N₃ 3), ?_⟩
  intro N hN c hc t ht
  have hN1' : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2' : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3' : N₃ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN3 : 3 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hp1 : (1 : ℝ) ≤ pScale N := one_le_pScale hN1
  have hL1 : 1 ≤ Real.log N := by
    have h3' : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact h3'.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN3))
  have hLκ : ∀ a : ℝ, a ≤ κ → Real.log N ^ a ≤ Real.log N ^ κ := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hL1 ha
  have hLκ0 : 0 ≤ Real.log N ^ κ := Real.rpow_nonneg (by linarith) _
  have hexp := (averaging_exponent_inequalities.2.2.2.2.2.1) N hN1
  -- the exceptional events
  have hS2 := h2 N hN2' c hc t ht
  have hS3 := h3 N hN3' c hc t ht
  have htwo : ENNReal.ofReal (Real.exp (-((A + 1) * pScale N))) +
      ENNReal.ofReal (Real.exp (-((A + 1) * pScale N))) ≤
      ENNReal.ofReal (Real.exp (-(A * pScale N))) := by
    have h0 := (Real.exp_pos (-((A + 1) * pScale N))).le
    rw [← ENNReal.ofReal_add h0 h0]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Real.exp (-((A + 1) * pScale N)) =
        Real.exp (-(A * pScale N)) * Real.exp (-pScale N) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hp : Real.exp (-pScale N) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h3'' : Real.exp (-1 : ℝ) * 2 ≤ 1 := by
      rw [Real.exp_neg]; rw [inv_mul_le_iff₀ (Real.exp_pos 1)]; linarith
    rw [e]
    nlinarith [Real.exp_pos (-(A * pScale N)), Real.exp_pos (-pScale N)]
  unfold ParamExceptional at hS2 hS3 ⊢
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans ((add_le_add hS2 hS3).trans htwo))
  intro Z hZ
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
  obtain ⟨hZ2, hZ3⟩ := hcon
  apply hZ
  intro i hi l hl
  have hl0 : 0 < l := by
    rcases hl with rfl | rfl
    · exact mScale_pos hN1
    · exact tauScale_pos hN1
  have hl1 : l ≤ 1 := by
    rcases hl with rfl | rfl
    · exact (mScale_le_tauScale hN1).trans (tauScale_le_one hN1)
    · exact tauScale_le_one hN1
  have hD0 : 0 < D0Scale N := by
    unfold D0Scale; exact Real.rpow_pos_of_pos hNpos _
  have hrow : c.rowH N t Z i ≤ 2 * D0Scale N := by
    by_contra hcon'
    push Not at hcon'
    have : c.weight N t Z i = 0 := by
      unfold AvgCtx.weight
      rw [hc.1]
      apply hχ.eq_zero
      rw [← div_eq_inv_mul, le_div_iff₀ hD0]
      linarith
    linarith
  have hw01 : ∀ j, 0 ≤ c.weight N t Z j ∧ c.weight N t Z j ≤ 1 := fun j =>
    weight_mem_Icc (c := c) (hc.1 ▸ hχ) N t Z j
  have hlow := h1 N hN1' c hc t ht Z i hrow l hl
  have hcen := hZ2 i l hl
  have hom := hZ3 i l hl
  -- decomposition
  set E := Finset.univ.erase i with hE
  have hdec : ∑ j ∈ E, c.weight N t Z j * c.primP N l t (Z i) (Z j) =
      ∑ j ∈ E, c.weight N t Z j * c.primPlow N l t (Z i) (Z j) +
      ∑ j ∈ E, c.primPhigh N l t (Z i) (Z j) -
      ∑ j ∈ E, (1 - c.weight N t Z j) * c.primPhigh N l t (Z i) (Z j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [AvgCtx.primP_eq_low_add_high hχ hω hc hN1 ht hl0 hl1]
    ring
  have b1 : |∑ j ∈ E, c.weight N t Z j * c.primPlow N l t (Z i) (Z j)| ≤
      ∑ j ∈ E, |c.primPlow N l t (Z i) (Z j)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw01 j).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw01 j).2
  have b3 : |∑ j ∈ E, (1 - c.weight N t Z j) * c.primPhigh N l t (Z i) (Z j)| ≤
      ∑ j ∈ E.filter (fun j => c.weight N t Z j < 1), |c.primPhigh N l t (Z i) (Z j)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_filter_of_ne (p := fun j => c.weight N t Z j < 1)
      (fun j _ hj => by
        by_contra hnot
        have : c.weight N t Z j = 1 := le_antisymm (hw01 j).2 (not_lt.1 hnot)
        apply hj; rw [this]; simp)]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [abs_mul, abs_of_nonneg (by linarith [(hw01 j).2])]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [(hw01 j).1])
  rw [hdec]
  have hb : bScale N = (N : ℝ) ^ (-(36 / 100 : ℝ)) := rfl
  have hX1 : 0 ≤ D0Scale N * (((N : ℝ) * shortCutoff N)⁻¹ +
      bScale N / ((N : ℝ) * r0Scale N ^ 2)) + tauScale N * bScale N := by
    have := tauScale_pos hN1; have := shortCutoff_pos hN1; have := r0Scale_pos hN1
    have hb0 : 0 < bScale N := Real.rpow_pos_of_pos hNpos _
    positivity
  have hX3 : 0 ≤ Real.sqrt (pScale N * tauScale N / N) := Real.sqrt_nonneg _
  have hX4 : 0 ≤ pScale N / ((N : ℝ) * bScale N) := by
    have hb0 : 0 < bScale N := Real.rpow_pos_of_pos hNpos _
    positivity
  rw [hb] at hX1 hX4 hlow hcen hom
  have hLa : ∀ (C a : ℝ), a ≤ κ → C * Real.log N ^ a ≤ |C| * Real.log N ^ κ := fun C a ha =>
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (by linarith) _)).trans
      (mul_le_mul_of_nonneg_left (hLκ a ha) (abs_nonneg _))
  have e1 := mul_le_mul_of_nonneg_right (hLa C₁ κ₁ (le_max_left _ _)) hX1
  have e2 := mul_le_mul_of_nonneg_right (hLa C₂ κ₂ ((le_max_left _ _).trans (le_max_right _ _)))
    (add_nonneg hX3 hX4)
  have e3 := mul_le_mul_of_nonneg_right (hLa C₃ κ₃
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) hX4
  have hsum5 : (|C₁| + |C₂| + |C₃|) * Real.log N ^ κ *
      (D0Scale N * (((N : ℝ) * shortCutoff N)⁻¹ + (N : ℝ) ^ (-(36 / 100 : ℝ)) /
          ((N : ℝ) * r0Scale N ^ 2)) + tauScale N * (N : ℝ) ^ (-(36 / 100 : ℝ)) +
        Real.sqrt (pScale N * tauScale N / N) + pScale N / ((N : ℝ) * (N : ℝ) ^ (-(36 / 100 : ℝ)))) ≤
      (|C₁| + |C₂| + |C₃|) * Real.log N ^ κ * (5 * (N : ℝ) ^ (-(485 / 1000 : ℝ))) :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  have q1 := mul_nonneg (abs_nonneg C₁) hLκ0
  have q2 := mul_nonneg (abs_nonneg C₂) hLκ0
  have q3 := mul_nonneg (abs_nonneg C₃) hLκ0
  have := abs_sub (∑ j ∈ E, c.weight N t Z j * c.primPlow N l t (Z i) (Z j) +
      ∑ j ∈ E, c.primPhigh N l t (Z i) (Z j))
      (∑ j ∈ E, (1 - c.weight N t Z j) * c.primPhigh N l t (Z i) (Z j))
  have := abs_add_le (∑ j ∈ E, c.weight N t Z j * c.primPlow N l t (Z i) (Z j))
      (∑ j ∈ E, c.primPhigh N l t (Z i) (Z j))
  nlinarith [mul_nonneg q1 hX4, mul_nonneg q2 hX4, mul_nonneg q3 hX4, mul_nonneg q1 hX3,
    mul_nonneg q2 hX3, mul_nonneg q3 hX3, mul_nonneg q1 hX1, mul_nonneg q2 hX1, mul_nonneg q3 hX1]

end CoulombCutoff

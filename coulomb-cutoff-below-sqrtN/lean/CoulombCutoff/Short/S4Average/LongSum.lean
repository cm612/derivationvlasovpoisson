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
public import CoulombCutoff.Short.S4Average.Pairs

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

/-- `H` is jointly continuous in `(z, z')` (continuity of `I` as a parametric interval integral of
a jointly continuous integrand, `continuous_pathAt_joint`), hence measurable. -/
theorem Hvisit_continuous {χ : ℝ → ℝ} {ω T c' C Ψ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    Continuous (fun p : Phase × Phase => c.Hvisit N t p.1 p.2) := by
  obtain ⟨hc1, hc2, adm⟩ := hc
  have hr0 := r0Scale_pos hN
  have hI : Continuous (fun x : Phase × Phase => c.Iint N t x.1 x.2) := by
    unfold AvgCtx.Iint
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (x : Phase × Phase) (s : ℝ) => Real.exp (-|s| / tauScale N) * r0Scale N ^ 2 /
        (r0Scale N ^ 2 + ‖c.relPos t s x.1 x.2‖ ^ 2) ^ (3 / 2 : ℝ)) ?_ _ _
    have hj := AvgCtx.continuous_pathAt_joint hω hc2 adm t
    have hp1 : Continuous (fun q : (Phase × Phase) × ℝ => c.pathAt t q.2 q.1.1) :=
      hj.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
    have hp2 : Continuous (fun q : (Phase × Phase) × ℝ => c.pathAt t q.2 q.1.2) :=
      hj.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    have h1 : Continuous (fun q : (Phase × Phase) × ℝ =>
        ‖c.relPos t q.2 q.1.1 q.1.2‖) :=
      ((continuous_fst.comp hp1).sub (continuous_fst.comp hp2)).norm
    have h2 : Continuous (fun q : (Phase × Phase) × ℝ =>
        (r0Scale N ^ 2 + ‖c.relPos t q.2 q.1.1 q.1.2‖ ^ 2) ^ (3 / 2 : ℝ)) :=
      (continuous_const.add (h1.pow 2)).rpow_const (fun q => Or.inr (by norm_num))
    have h3 : Continuous (fun q : (Phase × Phase) × ℝ =>
        Real.exp (-|q.2| / tauScale N) * r0Scale N ^ 2) :=
      (Real.continuous_exp.comp ((continuous_snd.abs.neg).div_const _)).mul continuous_const
    exact h3.div h2 (fun q => by beta_reduce; positivity)
  unfold AvgCtx.Hvisit
  have h3 : Continuous (fun p : Phase × Phase => c.Iint N t p.1 p.2 / (1 + c.Iint N t p.1 p.2)) :=
    hI.div (continuous_const.add hI) (fun p => by
      have := c.Iint_nonneg N t p.1 p.2; beta_reduce; positivity)
  have hm := mScale_pos hN
  refine h3.add ?_
  refine (continuous_const.add (((continuous_fst.comp continuous_fst).sub
    (continuous_fst.comp continuous_snd)).norm.pow 2 |>.div_const _)).rpow_const
    (fun p => Or.inl (by show (1:ℝ) + ‖p.1.1 - p.2.1‖ ^ 2 / mScale N ^ 2 ≠ 0; positivity))

/-- `∑_{k high} r_k⁻¹ ≤ 2 b⁻¹` (geometric series from the smallest high shell, of radius `> b`). -/
theorem highShells_sum_inv_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ highShells N, (shellScale N k)⁻¹ ≤ 2 * (bScale N)⁻¹ := by
  have hb := bScale_pos hN
  have hε := shortCutoff_pos hN
  by_cases hne : (highShells N).Nonempty
  · set m := (highShells N).min' hne with hm
    have hmem : m ∈ highShells N := Finset.min'_mem _ _
    have hmb : bScale N < shellScale N m := not_le.1 (Finset.mem_filter.1 hmem).2
    have hsub : highShells N ⊆ Finset.Ico m (shellCount N + 1) := fun k hk =>
      Finset.mem_Ico.2 ⟨Finset.min'_le _ _ hk, Finset.mem_range.1 (Finset.mem_filter.1 hk).1⟩
    have e : ∀ k, (shellScale N k)⁻¹ = (shortCutoff N)⁻¹ * (1 / 2 : ℝ) ^ k := fun k => by
      unfold shellScale; rw [mul_inv, mul_comm]; congr 1; simp
    calc ∑ k ∈ highShells N, (shellScale N k)⁻¹
        ≤ ∑ k ∈ Finset.Ico m (shellCount N + 1), (shellScale N k)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun k _ _ => (inv_pos.2 (shellScale_pos hN k)).le)
      _ = (shortCutoff N)⁻¹ * (1 / 2 : ℝ) ^ m *
            ∑ i ∈ Finset.range (shellCount N + 1 - m), (1 / 2 : ℝ) ^ i := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [e, pow_add]; ring
      _ ≤ (shortCutoff N)⁻¹ * (1 / 2 : ℝ) ^ m * 2 :=
          mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
      _ = 2 * (shellScale N m)⁻¹ := by rw [e m]; ring
      _ ≤ 2 * (bScale N)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hb hmb.le) (by norm_num)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp; positivity

/-- Sup bound of the high part: `|P^l_{>b}| ≤ C / (N b)` (`caps_bound`, `∑_{k high} r_k⁻¹ ≤ 2/b`,
`∑ r_k ≤ 8τ`, `l τ ≤ 1 ≤ b⁻¹`). -/
theorem primPhigh_sup_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₆ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) → ∀ z z' : Phase,
      |c.primPhigh N l t z z'| ≤ C₆ / ((N : ℝ) * bScale N) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₄, N₁, h4⟩ := caps_bound χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨10 * |C₄|, max N₁ 1, ?_⟩
  intro N hN c hc t ht l hl z z'
  have hN1' : N₁ ≤ N := (le_max_left _ _).trans hN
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
  have hb := bScale_pos hN1
  have hb1 : bScale N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) (by norm_num)
  have hτ1 := tauScale_le_one hN1
  have hshell : ∀ k ∈ highShells N,
      |c.primPQ (c.shellKernel N k) N l t z z'| ≤
        |C₄| * (N : ℝ)⁻¹ * (shellScale N k)⁻¹ + |C₄| * l * shellScale N k / N := by
    intro k hk
    have hk' : k ≤ shellCount N :=
      Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hk).1)
    obtain ⟨c1, -, -, c4, -⟩ := h4 N hN1' c hc t ht l hl k hk' z z'
    have hr := shellScale_pos hN1 k
    have hu := one_le_angleBr (z.2 - z'.2)
    have e1 : |c.primPUncQ (c.shellKernel N k) N l t z z'| ≤
        |C₄| * (N : ℝ)⁻¹ * (shellScale N k)⁻¹ := by
      have h0 := mul_nonneg hl0.le (abs_nonneg (c.primBUncQ (c.shellKernel N k) N l t z z'))
      calc |c.primPUncQ (c.shellKernel N k) N l t z z'| ≤ C₄ / (N * shellScale N k * angleBr (z.2 - z'.2)) := by linarith
        _ ≤ |C₄| / (N * shellScale N k * angleBr (z.2 - z'.2)) :=
            div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C₄| / (N * shellScale N k) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith [mul_pos hNpos hr])
        _ = _ := by rw [div_eq_mul_inv, mul_inv]; ring
    have e2 : |c.primPQ (c.shellKernel N k) N l t z z' - c.primPUncQ (c.shellKernel N k) N l t z z'| ≤
        |C₄| * l * shellScale N k / N := by
      have h0 := mul_nonneg hl0.le (abs_nonneg (c.primBQ (c.shellKernel N k) N l t z z' -
        c.primBUncQ (c.shellKernel N k) N l t z z'))
      have : C₄ * l * shellScale N k / N ≤ |C₄| * l * shellScale N k / N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) hl0.le) hr.le) hNpos.le
      linarith
    calc |c.primPQ (c.shellKernel N k) N l t z z'| =
        |c.primPUncQ (c.shellKernel N k) N l t z z' +
          (c.primPQ (c.shellKernel N k) N l t z z' - c.primPUncQ (c.shellKernel N k) N l t z z')| := by
          congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add e1 e2)
  unfold AvgCtx.primPhigh
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hshell).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
  have s1 := highShells_sum_inv_le hN1
  have s2 : ∑ k ∈ highShells N, shellScale N k ≤ 8 * tauScale N :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun k _ _ => (shellScale_pos hN1 k).le)).trans (shellScale_sum_le hN1)
  have t1 : |C₄| * (N : ℝ)⁻¹ * ∑ k ∈ highShells N, (shellScale N k)⁻¹ ≤
      |C₄| * (N : ℝ)⁻¹ * (2 * (bScale N)⁻¹) :=
    mul_le_mul_of_nonneg_left s1 (by positivity)
  have t2 : |C₄| * l * (∑ k ∈ highShells N, shellScale N k) / N ≤
      |C₄| * l * (8 * tauScale N) / N :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left s2
      (mul_nonneg (abs_nonneg _) hl0.le)) hNpos.le
  have hlt : l * tauScale N ≤ (bScale N)⁻¹ := by
    have : l * tauScale N ≤ 1 := by
      have := tauScale_pos hN1; nlinarith
    exact this.trans (one_le_inv₀ hb |>.2 hb1)
  have e3 : |C₄| * l * (8 * tauScale N) / N = 8 * |C₄| * (N : ℝ)⁻¹ * (l * tauScale N) := by
    field_simp
  have e4 : 10 * |C₄| / ((N : ℝ) * bScale N) = 10 * |C₄| * (N : ℝ)⁻¹ * (bScale N)⁻¹ := by
    rw [div_eq_mul_inv, mul_inv]; ring
  have hq : 0 ≤ |C₄| * (N : ℝ)⁻¹ := by positivity
  rw [e3] at t2
  rw [e4]
  nlinarith [mul_le_mul_of_nonneg_left hlt (show 0 ≤ 8 * |C₄| * (N : ℝ)⁻¹ by positivity)]

/-- Union bound over the rows for the conditional Bernstein bound for signed scalar rows
(`row_bernstein_signed_vector` applied to `(u, 0, 0)`, `t = a + log N`). -/
theorem pi_row_union_signed {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) (u : α → α → ℝ)
    (hu : Measurable (Function.uncurry u)) (b v : ℝ) (hb : 0 < b) (hv : 0 ≤ v)
    (hcent : ∀ z, ∫ z', u z z' ∂μ = 0) (hbd : ∀ z z', |u z z'| ≤ b)
    (hvar : ∀ z, ∫ z', u z z' ^ 2 ∂μ ≤ v) (a : ℝ) (ha : 0 ≤ a) :
    Measure.pi (fun _ : Fin N => μ)
      {Z | ∃ i : Fin N, Real.sqrt 3 * (Real.sqrt (2 * (N * v) * (a + Real.log N)) +
          2 / 3 * b * (a + Real.log N)) ≤ |∑ k ∈ Finset.univ.erase i, u (Z i) (Z k)|} ≤
      ENNReal.ofReal (6 * Real.exp (-a)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  set Y : α → α → Pos := fun z z' => EuclideanSpace.single (0 : Fin 3) (u z z') with hY
  have hYm : Measurable (Function.uncurry Y) := by
    have hc : Continuous (fun x : ℝ => (EuclideanSpace.single (0 : Fin 3) x : Pos)) := by
      have : (fun x : ℝ => (EuclideanSpace.single (0 : Fin 3) x : Pos)) =
          fun x => x • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Pos) := by
        funext x; ext j; simp [PiLp.single_apply]
      rw [this]; exact continuous_id.smul continuous_const
    exact hc.measurable.comp hu
  have hrow : ∀ i : Fin N, Measure.pi (fun _ : Fin N => μ)
      {Z | Real.sqrt 3 * (Real.sqrt (2 * (N * v) * (a + Real.log N)) +
          2 / 3 * b * (a + Real.log N)) ≤ |∑ k ∈ Finset.univ.erase i, u (Z i) (Z k)|} ≤
      ENNReal.ofReal (6 * Real.exp (-(a + Real.log N))) := by
    intro i
    have h := row_bernstein_signed_vector μ i (Finset.univ.erase i) (Finset.notMem_erase i _)
      Y hYm b v hb hv (fun z j => by
        simp only [hY, PiLp.single_apply]
        split_ifs
        · exact hcent z
        · simp)
      (fun z z' j => by
        simp only [hY, PiLp.single_apply]
        split_ifs
        · exact hbd z z'
        · simpa using hb.le)
      (fun z => by simpa [hY, PiLp.norm_single, sq_abs] using hvar z)
      (a + Real.log N) (by positivity)
    refine le_trans (measure_mono ?_) h
    intro Z hZ
    simp only [Set.mem_ofPred_eq] at hZ ⊢
    have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.sub_le _ _
    have hnorm : ‖∑ k ∈ Finset.univ.erase i, Y (Z i) (Z k)‖ =
        |∑ k ∈ Finset.univ.erase i, u (Z i) (Z k)| := by
      have : ∑ k ∈ Finset.univ.erase i, Y (Z i) (Z k) =
          EuclideanSpace.single (0 : Fin 3) (∑ k ∈ Finset.univ.erase i, u (Z i) (Z k)) := by
        ext j
        by_cases hj : j = 0
        · subst hj; simp [hY, WithLp.ofLp_sum, Finset.sum_apply]
        · simp [hY, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply, hj]
      rw [this, PiLp.norm_single, Real.norm_eq_abs]
    rw [hnorm]
    refine le_trans ?_ hZ
    have : Real.sqrt (2 * ((Finset.univ.erase i).card * v) * (a + Real.log N)) ≤
        Real.sqrt (2 * (N * v) * (a + Real.log N)) :=
      Real.sqrt_le_sqrt (by
        have := mul_le_mul_of_nonneg_right hcard hv
        have h2 : 0 ≤ a + Real.log N := by positivity
        nlinarith)
    exact le_of_eq_of_le rfl (mul_le_mul_of_nonneg_left (add_le_add this le_rfl) (by positivity))
  have hset : {Z : Fin N → α | ∃ i : Fin N, Real.sqrt 3 * (Real.sqrt (2 * (N * v) * (a + Real.log N)) +
          2 / 3 * b * (a + Real.log N)) ≤ |∑ k ∈ Finset.univ.erase i, u (Z i) (Z k)|} =
      ⋃ i : Fin N, {Z | Real.sqrt 3 * (Real.sqrt (2 * (N * v) * (a + Real.log N)) +
          2 / 3 * b * (a + Real.log N)) ≤ |∑ k ∈ Finset.univ.erase i, u (Z i) (Z k)|} := by
    ext Z; simp
  rw [hset]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => hrow i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : Real.exp (-(a + Real.log N)) = Real.exp (-a) / N := by
    have e : Real.exp (-Real.log N) = (N : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hN0]
    rw [neg_add, Real.exp_add, e, div_eq_mul_inv]
  rw [this, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN0.le]
  apply le_of_eq
  congr 1
  field_simp

/-- `P^l_{>b}` is jointly continuous in `(z, z')` (`continuous_weighted_Ukernel` for each shell). -/
theorem primPhigh_continuous {χ : ℝ → ℝ} {ω T c' C Ψ : ℝ} (hχ : IsCutoffProfile χ)
    (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    Continuous (fun p : Phase × Phase => c.primPhigh N l t p.1 p.2) := by
  unfold AvgCtx.primPhigh
  refine continuous_multiset_sum _ fun k hk => ?_
  have hk' : k ≤ shellCount N :=
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hk).1)
  have := AvgCtx.continuous_weighted_Ukernel hω hc.2.1 hc.2.2 ht hl0 hl1
    (shellKernel_continuous hχ hc.1 hω hc.2.1 hN hk')
    (shellKernel_norm_le hχ hc.1 hω hc.2.1 hN k) (fun s => 1 - s / l) (by fun_prop)
  exact this.const_mul (N : ℝ)⁻¹

/-- **Exact centring of the high part** (rev4: `P^l` is built from the doubly centred `U`).
Hint: for each shell, `∫ U^{S_k}_{t+s}(a, φ_{t+s,t} z') dμ_t(z') = ∫ U^{S_k}_{t+s}(a, w) dμ_{t+s}(w)
= projSecond (U) a = 0` (push-forward `AvgCtx.map_pathAt`; `UQ` is centred: expand
`UQ = h - Π₁ h - Π₂ h + Π₁Π₂ h`, `∫ projSecond = Π₁Π₂ h`), then Fubini on `s ∈ [0, l]`
(the integrand is bounded and jointly continuous: `continuous_weighted_Ukernel`). -/
theorem primPhigh_centred :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) → ∀ z : Phase,
      ∫ z', c.primPhigh N l t z z' ∂(vlasovMeasure c.f t) = 0 := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨1, ?_⟩
  intro N hN c hc t ht l hl z
  have hl0 : 0 < l := by
    rcases hl with rfl | rfl
    · exact mScale_pos hN
    · exact tauScale_pos hN
  have hl1 : l ≤ 1 := by
    rcases hl with rfl | rfl
    · exact (mScale_le_tauScale hN).trans (tauScale_le_one hN)
    · exact tauScale_le_one hN
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  haveI := vlasovMeasure_isProbability (hc.2.2.bounds t hmem)
  have hw1 : Continuous fun s : ℝ => 1 - s / l := by fun_prop
  have hk : ∀ k ∈ highShells N, k ≤ shellCount N := fun k hk =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hk).1)
  unfold AvgCtx.primPhigh
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun k hk' => ?_
    have hq : ∀ z', c.primPQ (c.shellKernel N k) N l t z z' =
        (N : ℝ)⁻¹ * c.weighted (c.shellKernel N k) (fun s => 1 - s / l) l t z z' := fun _ => rfl
    simp_rw [hq]
    rw [integral_const_mul, weighted_centred hω hc.2.1 hc.2.2 ht hl0 hl1
      (shellKernel_continuous hχ hc.1 hω hc.2.1 hN (hk k hk'))
      (shellKernel_norm_le hχ hc.1 hω hc.2.1 hN k) hw1 z, mul_zero]
  · intro k hk'
    have hcont : Continuous (fun z' => c.primPQ (c.shellKernel N k) N l t z z') := by
      have := AvgCtx.continuous_weighted_Ukernel hω hc.2.1 hc.2.2 ht hl0 hl1
        (shellKernel_continuous hχ hc.1 hω hc.2.1 hN (hk k hk'))
        (shellKernel_norm_le hχ hc.1 hω hc.2.1 hN k) (fun s => 1 - s / l) hw1
      exact (this.comp (continuous_const.prodMk continuous_id)).const_mul (N : ℝ)⁻¹
    refine Integrable.of_bound (C := |(N : ℝ)⁻¹| * (8 * Ψ * (4 / shellScale N k ^ 2) * l))
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z' => ?_)
    show ‖(N : ℝ)⁻¹ * c.weighted (c.shellKernel N k) (fun s => 1 - s / l) l t z z'‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left (weighted_abs_le hc.2.2 ht hl0.le hl1
      (shellKernel_norm_le hχ hc.1 hω hc.2.1 hN k) (fun s hs => ?_) z z') (abs_nonneg _)
    rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2, div_nonneg hs.1 hl0.le, div_le_one_of_le₀ hs.2 hl0.le]

/-- **Variance of the high part**: `N² ∫ (P^l_{>b})² dμ_t ≲ l (log N)^κ`.
Hint: `|P_{>b}| ≤ ∑_{k high}(rowA_k + rowB_k) ≤ ∑_k (rowAMaj_k + rowB_k)`; apply `rows_core`
with `a_k := rowAMaj_k` for `k` high and `0` for `k` low (likewise `gu`, `b`, `gc`), exactly as in
`rows_bound`, to get `N² ∫ Q² ≲ l log² N`. -/
theorem primPhigh_variance :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ Cv κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) → ∀ z : Phase,
      (N : ℝ) ^ 2 * ∫ z', (c.primPhigh N l t z z') ^ 2 ∂(vlasovMeasure c.f t) ≤
        Cv * Real.log N ^ κ * l := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₄, N₄, h4⟩ := caps_bound χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨CA, N₆, hCA⟩ := caps_P χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₇, N₇, h7⟩ := shell_L1_PB χ hχ ω hω T hT c' hc' C Ψ CA
  set M₄ := |C₄| + |CA| with hM₄
  have hC₄M : C₄ ≤ M₄ := by rw [hM₄]; linarith [abs_nonneg CA, le_abs_self C₄]
  have hCAM : |CA| ≤ M₄ := by rw [hM₄]; linarith [abs_nonneg C₄]
  set M₇ := |C₇| with hM₇
  refine ⟨50 * (M₄ * M₇ + 16 * M₄ ^ 2), 2, max 3 (max N₄ (max N₆ N₇)), ?_⟩
  intro N hN c hc t ht l hl z
  simp only [max_le_iff] at hN
  obtain ⟨hN3, hN4, hN6, hN7⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprob : IsProbabilityMeasure (vlasovMeasure c.f t) :=
    vlasovMeasure_isProbability (hc.2.2.bounds t hmem)
  have hl0 : 0 < l := by
    rcases hl with rfl | rfl
    · exact mScale_pos hN1
    · exact tauScale_pos hN1
  have hlτ : l ≤ tauScale N := by
    rcases hl with rfl | rfl
    · exact mScale_le_tauScale hN1
    · exact le_rfl
  have hτ1 := tauScale_le_one hN1
  have hlog1 : 1 ≤ Real.log N := by
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact h3.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN3))
  have hK : ((shellCount N + 1 : ℕ) : ℝ) ≤ 5 * Real.log N := by
    have := shellCount_add_one_le hN3
    push_cast; exact this
  have hrs := shellScale_sum_le hN1
  have hcaps := h4 N hN4 c hc t ht l hl
  have hP7 := h7 N hN7 c hc t ht l hl
  have hM40 : 0 ≤ M₄ := by positivity
  have hM70 : 0 ≤ M₇ := abs_nonneg _
  have hQ : ∀ x, |c.primPhigh N l t z x| ≤ ∑ k ∈ Finset.range (shellCount N + 1),
      ((if k ∈ highShells N then rowAMaj c Ψ CA N k l t z x else 0) +
        (if k ∈ highShells N then rowB c N k l t z x else 0)) := by
    intro x
    have hsub : highShells N ⊆ Finset.range (shellCount N + 1) := Finset.filter_subset _ _
    have e : ∑ k ∈ Finset.range (shellCount N + 1),
        ((if k ∈ highShells N then rowAMaj c Ψ CA N k l t z x else 0) +
          (if k ∈ highShells N then rowB c N k l t z x else 0)) =
        ∑ k ∈ highShells N, (rowAMaj c Ψ CA N k l t z x + rowB c N k l t z x) := by
      rw [← Finset.sum_subset hsub (fun k _ hk => by simp [hk])]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [hk]
    rw [e]
    unfold AvgCtx.primPhigh
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 (hsub hk))
    have hu := unc_le_rowAMaj hχ hω hc hN1 ht hl0 (hlτ.trans hτ1) hk' z x
      (hCA N hN6 c hc t ht l hl k hk' _ _)
    have hB : |c.primPQ (c.shellKernel N k) N l t z x -
        c.primPUncQ (c.shellKernel N k) N l t z x| ≤ rowB c N k l t z x := by
      unfold rowB
      have : 0 ≤ l * |c.primBQ (c.shellKernel N k) N l t z x -
        c.primBUncQ (c.shellKernel N k) N l t z x| := by positivity
      linarith
    have h1 : |c.primPUncQ (c.shellKernel N k) N l t z x| ≤
        |c.primPUncQ (c.shellKernel N k) N l t z x| +
          l * |c.primBUncQ (c.shellKernel N k) N l t z x| := by
      have : 0 ≤ l * |c.primBUncQ (c.shellKernel N k) N l t z x| := by positivity
      linarith
    have h3 := abs_add_le (c.primPUncQ (c.shellKernel N k) N l t z x)
      (c.primPQ (c.shellKernel N k) N l t z x - c.primPUncQ (c.shellKernel N k) N l t z x)
    rw [add_sub_cancel] at h3
    linarith
  have core := rows_core (vlasovMeasure c.f t) (shellCount N + 1) N l (tauScale N) (Real.log N)
    M₄ M₇ 0 (fun k => shellScale N k)
    (fun k x => if k ∈ highShells N then rowAMaj c Ψ CA N k l t z x else 0)
    (fun _ _ => 0)
    (fun k x => if k ∈ highShells N then rowB c N k l t z x else 0)
    (fun _ _ => 0)
    (fun x => |c.primPhigh N l t z x|) (fun _ => 0)
    hNpos hl0 hlτ hτ1 hK hlog1
    (fun k _ => shellScale_pos hN1 k)
    (fun k hk => shellScale_le_four_tau hN1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
    hrs hM40 hM70 le_rfl
    (fun k x => by
      by_cases h : k ∈ highShells N
      · simp only [h, if_true]; exact rowAMaj_nonneg c Ψ CA hN1 k l t _ _
      · simp [h])
    (fun k hk => by
      by_cases h : k ∈ highShells N
      · simp only [h, if_true]
        exact ((hP7 k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).1 z).1
      · simp [h])
    (fun k hk => by
      by_cases h : k ∈ highShells N
      · simp only [h, if_true]
        refine ((hP7 k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).1 z).2.trans ?_
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (by
          have := shellScale_pos hN1 k; positivity)
      · simp only [h, if_false, integral_zero, mul_zero]
        have := shellScale_pos hN1 k; positivity)
    (fun k hk x => by
      have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hr := shellScale_pos hN1 k
      by_cases h : k ∈ highShells N
      · simp only [h, if_true]
        have hu := one_le_angleBr (z.2 - x.2)
        refine (min_le_right _ _).trans ?_
        have hNr : 0 < (N : ℝ) * shellScale N k := by positivity
        calc |CA| / (N * shellScale N k * angleBr (z.2 - x.2))
            ≤ |CA| / (N * shellScale N k) :=
              div_le_div_of_nonneg_left (abs_nonneg _) hNr (by nlinarith)
          _ ≤ M₄ / (N * shellScale N k) := div_le_div_of_nonneg_right hCAM hNr.le
      · simp only [h, if_false]; positivity)
    (fun _ _ => le_rfl)
    (fun _ _ => integrable_zero _ _ _)
    (fun k _ => by simp)
    (fun k x => by
      by_cases h : k ∈ highShells N
      · simp only [h, if_true]; unfold rowB; positivity
      · simp [h])
    (fun k hk x => by
      have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hr := shellScale_pos hN1 k
      have h0 : 0 ≤ l * shellScale N k / N := by positivity
      have e : M₄ * l * shellScale N k / N = M₄ * (l * shellScale N k / N) := by ring
      by_cases h : k ∈ highShells N
      · simp only [h, if_true]
        refine ((hcaps k hk' z x).2.2.2.1).trans ?_
        have e2 : C₄ * l * shellScale N k / N = C₄ * (l * shellScale N k / N) := by ring
        rw [e2, e]
        exact mul_le_mul_of_nonneg_right hC₄M h0
      · simp only [h, if_false]; rw [e]; positivity)
    (fun _ _ => le_rfl)
    (fun k _ _ => by have := shellScale_pos hN1 k; show (0:ℝ) ≤ M₄ * l * shellScale N k / N; positivity)
    (fun x => abs_nonneg _)
    (fun x => hQ x)
    (fun _ => le_rfl)
    (fun _ => by simp)
  have h2 := core.2
  simp only [sq_abs] at h2
  rw [Real.rpow_two]
  exact h2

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
  intro χ hχ ω hω T hT c' hc' C Ψ A hA
  obtain ⟨Nc, hcen⟩ := primPhigh_centred χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨Cv, κv, Nv, hvar⟩ := primPhigh_variance χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₆, N₆, h6⟩ := primPhigh_sup_bound χ hχ ω hω T hT c' hc' C Ψ
  set κ : ℝ := max κv 0 with hκ
  set K : ℝ := Real.sqrt 3 * Real.sqrt (2 * |Cv| * (A + 11)) +
    2 / 3 * Real.sqrt 3 * (A + 11) * (|C₆| + 1) with hK
  refine ⟨K, κ, max (max Nc Nv) (max N₆ 3), ?_⟩
  intro N hN c hc t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNc, hNv⟩, hN6, hN3⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprob := vlasovMeasure_isProbability (hc.2.2.bounds t hmem)
  set μ := vlasovMeasure c.f t with hμ
  have hp1 := one_le_pScale hN1
  have hlogp := log_le_eight_mul_pScale hN1
  have hL1 : 1 ≤ Real.log N := by
    have h3' : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact h3'.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN3))
  have hLκ1 : 1 ≤ Real.log N ^ κ := Real.one_le_rpow hL1 (le_max_right _ _)
  have hLκ : Real.log N ^ κv ≤ Real.log N ^ κ :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hb := bScale_pos hN1
  set a : ℝ := (A + 3) * pScale N with ha
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hta : a + Real.log N ≤ (A + 11) * pScale N := by rw [ha]; nlinarith
  have hta0 : 0 ≤ a + Real.log N := by positivity
  have hev : ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
      Measure.pi (fun _ : Fin N => μ)
        {Z | ∃ i : Fin N, Real.sqrt 3 * (Real.sqrt (2 * (N * (|Cv| * Real.log N ^ κ * l / N ^ 2)) *
            (a + Real.log N)) + 2 / 3 * ((|C₆| + 1) / ((N : ℝ) * bScale N)) * (a + Real.log N)) ≤
          |∑ k ∈ Finset.univ.erase i, c.primPhigh N l t (Z i) (Z k)|} ≤
        ENNReal.ofReal (6 * Real.exp (-a)) := by
    intro l hl
    have hl0 : 0 < l := by
      rcases hl with rfl | rfl
      · exact mScale_pos hN1
      · exact tauScale_pos hN1
    have hl1 : l ≤ 1 := by
      rcases hl with rfl | rfl
      · exact (mScale_le_tauScale hN1).trans (tauScale_le_one hN1)
      · exact tauScale_le_one hN1
    refine pi_row_union_signed μ hN1 (fun z z' => c.primPhigh N l t z z')
      (primPhigh_continuous hχ hω hc hN1 ht hl0 hl1).measurable _ _ (by positivity) (by positivity)
      (fun z => hcen N hNc c hc t ht l hl z)
      (fun z z' => (h6 N hN6 c hc t ht l hl z z').trans
        (div_le_div_of_nonneg_right (by linarith [le_abs_self C₆]) (by positivity)))
      (fun z => ?_) a ha0
    · have := hvar N hNv c hc t ht l hl z
      have h2 : ∫ z', (c.primPhigh N l t z z') ^ 2 ∂μ ≤ Cv * Real.log N ^ κv * l / N ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      refine h2.trans ?_
      have : Cv * Real.log N ^ κv * l ≤ |Cv| * Real.log N ^ κ * l :=
        mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _)).trans
            (mul_le_mul_of_nonneg_left hLκ (abs_nonneg _))) hl0.le
      exact div_le_div_of_nonneg_right this (by positivity)
  have hU := (measure_union_le _ _).trans (add_le_add (hev _ (Or.inl rfl)) (hev _ (Or.inr rfl)))
  have h12 : ENNReal.ofReal (6 * Real.exp (-a)) + ENNReal.ofReal (6 * Real.exp (-a)) ≤
      ENNReal.ofReal (Real.exp (-(A * pScale N))) := by
    have h0 : 0 ≤ 6 * Real.exp (-a) := by positivity
    rw [← ENNReal.ofReal_add h0 h0]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Real.exp (-a) = Real.exp (-(A * pScale N)) * Real.exp (-(3 * pScale N)) := by
      rw [ha, ← Real.exp_add]; congr 1; ring
    have h3 : (12 : ℝ) ≤ Real.exp 3 := by
      have := Real.exp_one_gt_d9
      have e3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      rw [e3]; nlinarith [Real.exp_pos 1]
    have h4 : Real.exp (-(3 * pScale N)) ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith)
    have h5 : Real.exp (-3 : ℝ) * 12 ≤ 1 := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos 3)]; linarith
    rw [e]
    nlinarith [Real.exp_pos (-(A * pScale N)), Real.exp_pos (-(3 * pScale N))]
  unfold ParamExceptional
  refine le_trans (measure_mono ?_) (hU.trans h12)
  intro Z hZ
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hcon
  obtain ⟨h1, h2⟩ := hcon
  apply hZ
  intro i l hl
  have hbound : ∀ l', (l' = mScale N ∨ l' = tauScale N) → l' ≤ tauScale N := by
    intro l' hl'
    rcases hl' with rfl | rfl
    · exact mScale_le_tauScale hN1
    · exact le_rfl
  have hstrict : |∑ k ∈ Finset.univ.erase i, c.primPhigh N l t (Z i) (Z k)| < Real.sqrt 3 *
      (Real.sqrt (2 * (N * (|Cv| * Real.log N ^ κ * l / N ^ 2)) * (a + Real.log N)) +
        2 / 3 * ((|C₆| + 1) / ((N : ℝ) * bScale N)) * (a + Real.log N)) := by
    rcases hl with rfl | rfl
    · exact h1 i
    · exact h2 i
  refine hstrict.le.trans ?_
  have hlτ := hbound l hl
  have hτ := tauScale_pos hN1
  have hl0 : 0 < l := by
    rcases hl with rfl | rfl
    · exact mScale_pos hN1
    · exact tauScale_pos hN1
  set X := pScale N * tauScale N / N with hX
  have hX0 : 0 ≤ X := by positivity
  have hinner : 2 * (N * (|Cv| * Real.log N ^ κ * l / N ^ 2)) * (a + Real.log N) ≤
      (2 * |Cv| * (A + 11)) * Real.log N ^ κ * X := by
    have e1 : 2 * (N * (|Cv| * Real.log N ^ κ * l / N ^ 2)) * (a + Real.log N) =
        2 * |Cv| * Real.log N ^ κ * (l / N) * (a + Real.log N) := by field_simp
    rw [e1]
    have h1' : l / N ≤ tauScale N / N := div_le_div_of_nonneg_right hlτ hNpos.le
    calc 2 * |Cv| * Real.log N ^ κ * (l / N) * (a + Real.log N) ≤
        2 * |Cv| * Real.log N ^ κ * (tauScale N / N) * ((A + 11) * pScale N) := by
          gcongr
      _ = _ := by rw [hX]; ring
  have hsq : Real.sqrt (2 * (N * (|Cv| * Real.log N ^ κ * l / N ^ 2)) * (a + Real.log N)) ≤
      Real.sqrt (2 * |Cv| * (A + 11)) * Real.log N ^ κ * Real.sqrt X := by
    refine (Real.sqrt_le_sqrt hinner).trans ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have : Real.sqrt (Real.log N ^ κ) ≤ Real.log N ^ κ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)) le_rfl
      (Real.sqrt_nonneg _) (by positivity)
  have hbt : 2 / 3 * ((|C₆| + 1) / ((N : ℝ) * bScale N)) * (a + Real.log N) ≤
      2 / 3 * (A + 11) * (|C₆| + 1) * (pScale N / ((N : ℝ) * bScale N)) := by
    have : ((|C₆| + 1) / ((N : ℝ) * bScale N)) * (a + Real.log N) ≤
        ((|C₆| + 1) / ((N : ℝ) * bScale N)) * ((A + 11) * pScale N) :=
      mul_le_mul_of_nonneg_left hta (by positivity)
    calc 2 / 3 * ((|C₆| + 1) / ((N : ℝ) * bScale N)) * (a + Real.log N) =
        2 / 3 * (((|C₆| + 1) / ((N : ℝ) * bScale N)) * (a + Real.log N)) := by ring
      _ ≤ 2 / 3 * (((|C₆| + 1) / ((N : ℝ) * bScale N)) * ((A + 11) * pScale N)) := by gcongr
      _ = _ := by ring
  have hs3 := Real.sqrt_nonneg 3
  have hX' : Real.sqrt X = Real.sqrt (pScale N * tauScale N / N) := rfl
  have hY0 : 0 ≤ pScale N / ((N : ℝ) * bScale N) := by positivity
  calc Real.sqrt 3 * (Real.sqrt (2 * (N * (|Cv| * Real.log N ^ κ * l / N ^ 2)) * (a + Real.log N)) +
        2 / 3 * ((|C₆| + 1) / ((N : ℝ) * bScale N)) * (a + Real.log N)) ≤
      Real.sqrt 3 * (Real.sqrt (2 * |Cv| * (A + 11)) * Real.log N ^ κ * Real.sqrt X +
        2 / 3 * (A + 11) * (|C₆| + 1) * (pScale N / ((N : ℝ) * bScale N))) :=
        mul_le_mul_of_nonneg_left (add_le_add hsq hbt) hs3
    _ ≤ K * Real.log N ^ κ * (Real.sqrt (pScale N * tauScale N / N) +
        pScale N / ((N : ℝ) * bScale N)) := by
        rw [hK, hX']
        have q1 : 0 ≤ Real.sqrt (pScale N * tauScale N / N) := Real.sqrt_nonneg _
        have q2 := mul_nonneg (show 0 ≤ 2 / 3 * Real.sqrt 3 * (A + 11) * (|C₆| + 1) by positivity) hY0
        have q3 : Real.sqrt 3 * (2 / 3 * (A + 11) * (|C₆| + 1) * (pScale N / ((N : ℝ) * bScale N))) ≤
            2 / 3 * Real.sqrt 3 * (A + 11) * (|C₆| + 1) * (pScale N / ((N : ℝ) * bScale N)) * Real.log N ^ κ := by
          nlinarith
        have q4 := mul_nonneg (show 0 ≤ Real.sqrt 3 * Real.sqrt (2 * |Cv| * (A + 11)) by positivity)
          (mul_nonneg q1 (by linarith : (0:ℝ) ≤ Real.log N ^ κ))
        nlinarith [q4, mul_nonneg (mul_nonneg (show 0 ≤ Real.sqrt 3 * Real.sqrt (2 * |Cv| * (A + 11)) by positivity) (by linarith : (0:ℝ) ≤ Real.log N ^ κ)) hY0, mul_nonneg (mul_nonneg (show 0 ≤ 2 / 3 * Real.sqrt 3 * (A + 11) * (|C₆| + 1) by positivity) (by linarith : (0:ℝ) ≤ Real.log N ^ κ)) q1, q3]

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
  intro χ hχ ω hω T hT c' hc' C Ψ A hA
  obtain ⟨C₇, κ₇, N₇, h7⟩ := Hvisit_row_le χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₆, N₆, h6⟩ := primPhigh_sup_bound χ hχ ω hω T hT c' hc' C Ψ
  set C₁ : ℝ := max (max |C₇| κ₇) 1 with hC₁
  obtain ⟨Com, hCom⟩ := omit_labels_holds C₁
  obtain ⟨N₀, hN₀⟩ := hCom A hA
  refine ⟨|Com| * |C₆|, 0, max (max N₀ (max N₇ N₆)) 3, ?_⟩
  intro N hN c hc t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN0, hN7, hN6⟩, hN3⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprob := vlasovMeasure_isProbability (hc.2.2.bounds t hmem)
  have hL1 : 1 ≤ Real.log N := by
    have h3' : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact h3'.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN3))
  obtain ⟨hHr, hHs, hHrow⟩ := h7 N hN7 c hc t ht
  have hrowH : ∀ z, (N : ℝ) * ∫ z', c.Hvisit N t z z' ∂(vlasovMeasure c.f t) ≤
      C₁ * Real.log N ^ C₁ := by
    intro z
    refine (hHrow z).trans ?_
    have h1 : C₇ * Real.log N ^ κ₇ ≤ |C₇| * Real.log N ^ κ₇ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _)
    have h2 : Real.log N ^ κ₇ ≤ Real.log N ^ C₁ :=
      Real.rpow_le_rpow_of_exponent_le hL1 ((le_max_right _ _).trans (le_max_left _ _))
    have h3 : |C₇| ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
    have h4 : 0 ≤ Real.log N ^ C₁ := Real.rpow_nonneg (by linarith) _
    nlinarith [abs_nonneg C₇, Real.rpow_nonneg (show (0:ℝ) ≤ Real.log N by linarith) κ₇]
  have hS := hN₀ N hN0 (vlasovMeasure c.f t) hprob (c.Hvisit N t)
    (Hvisit_continuous hω hc hN1 t).measurable hHs hHr hrowH
  refine le_trans (measure_mono ?_) hS
  intro Z hZ
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_not] at hcon
  obtain ⟨hcard, -, hrows⟩ := hcon
  apply hZ
  intro i l hl
  set G := omitGood (c.Hvisit N t) (D0Scale N) Z with hG
  have hsub : (Finset.univ.erase i).filter (fun j => c.weight N t Z j < 1) ⊆ Gᶜ := by
    intro j hj
    have hj' := Finset.mem_filter.1 hj
    rw [Finset.mem_compl]
    intro hjG
    have := weight_eq_one (c := c) (hc.1 ▸ hχ) hN1 t Z j (hrows j hjG)
    linarith [hj'.2]
  have hsup := h6 N hN6 c hc t ht l hl
  have hb := bScale_pos hN1
  calc ∑ j ∈ (Finset.univ.erase i).filter (fun j => c.weight N t Z j < 1),
        |c.primPhigh N l t (Z i) (Z j)| ≤
      (((Finset.univ.erase i).filter (fun j => c.weight N t Z j < 1)).card : ℝ) *
        (C₆ / ((N : ℝ) * bScale N)) := by
        refine (Finset.sum_le_sum fun j _ => hsup (Z i) (Z j)).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Com * pScale N) * (|C₆| / ((N : ℝ) * bScale N)) := by
        have hc1 : (((Finset.univ.erase i).filter (fun j => c.weight N t Z j < 1)).card : ℝ) ≤
            Com * pScale N :=
          (Nat.cast_le.2 (Finset.card_le_card hsub)).trans hcard
        have hc0 : (0 : ℝ) ≤ ((Finset.univ.erase i).filter (fun j => c.weight N t Z j < 1)).card :=
          Nat.cast_nonneg _
        have hC6 : C₆ / ((N : ℝ) * bScale N) ≤ |C₆| / ((N : ℝ) * bScale N) :=
          div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        have hC60 : 0 ≤ |C₆| / ((N : ℝ) * bScale N) := by positivity
        exact mul_le_mul hc1 hC6 (by
          by_contra hneg; push Not at hneg
          have : (C₆ / ((N : ℝ) * bScale N)) < 0 := hneg
          have := (abs_nonneg (Z i).1.1).trans_eq rfl
          -- the sup bound is nonnegative
          have h0 := (abs_nonneg (c.primPhigh N l t (Z i) (Z i))).trans (hsup (Z i) (Z i))
          linarith) (hc0.trans hc1)
    _ ≤ _ := by
        simp only [Real.rpow_zero, mul_one]
        have h1 : Com * pScale N * (|C₆| / ((N : ℝ) * bScale N)) ≤
            |Com| * |C₆| * (pScale N / ((N : ℝ) * bScale N)) := by
          have : 0 ≤ pScale N / ((N : ℝ) * bScale N) := by
            have := one_le_pScale hN1; positivity
          calc Com * pScale N * (|C₆| / ((N : ℝ) * bScale N)) =
              Com * |C₆| * (pScale N / ((N : ℝ) * bScale N)) := by ring
            _ ≤ |Com| * |C₆| * (pScale N / ((N : ℝ) * bScale N)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
                (abs_nonneg _)) this
        exact h1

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

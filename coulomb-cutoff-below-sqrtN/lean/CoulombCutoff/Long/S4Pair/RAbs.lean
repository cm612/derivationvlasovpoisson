module

public import CoulombCutoff.Long.S4Pair.Active
public import CoulombCutoff.Short.S4Average.TimeChange

/-!
# rev3 §4.3: absolute row Bernstein for `P^l`, `B^τ` and the change from the full long sum (B.4.10)

Auxiliary to `rows_abs_bound` and `P0_sub_long_le` (`R.lean`; rev3 L1256-1262); no numbered
statement is realised here.  Route (as rev4 `time_change_rows`, A.S4.13):
* `rabs_sup_bound`: `|P^l| + l |B^l| ≼ 1/(N ε) + l τ/N` (sum over the shells of the per-shell bound
  `rowg_shell_facts`, `∑_k r_k⁻¹ ≤ 2/ε`, `∑_k r_k ≤ 8τ`);
* `rabs_row_mean`: `N ∫ |P^l(z, ·)| dμ_t ≼ l τ`, `N ∫ l |B^l(z, ·)| dμ_t ≼ l τ` in both orientations
  (`eq:rowg`, `rowg_rows`);
* `rabs_event`: absolute row Bernstein (`pi_row_union_nonneg`) for `|F(z, z')| + |F(z', z)|`;
* `rabs_rows_abs_bound`: the three row bounds at `a = (A + 2) p`, union of three events;
* `rabs_P0_sub_long_le`: `P_0 - ∑_{i<j} P^τ_{ij} = ∑_{i<j} (1 - w_i w_j)(P^m - P^τ)_{ij}` vanishes
  on pairs inside the row-good set `𝒢₀` of `rowGood_exists_long` (`w = 1` there), and the pairs
  with an end outside `𝒢₀` cost `#𝒢₀ᶜ · 4 max_i (row sums) ≼ p (τ² + p/(Nε)) ≪ p`.

Differs from the paper: `≪ p` is realised with the exponent `c₁ = 1` (`τ² + p/(Nε) ≤ L^{-3}`);
the omitted labels are those of `rowGood_exists_long` (not of the maximal `𝒢`).

Main declarations: `rabs_sup_bound`, `rabs_row_mean`, `rabs_event`, `rabs_scales`,
`rabs_rows_abs_bound`, `rabs_P0_sub_long_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-! ### Deterministic inputs -/

/-- `∑_{k ≤ K} r_k⁻¹ ≤ 2/ε` (`r_k = 2^k ε`). -/
theorem rabs_shell_inv_sum_le (β : ℝ) {N : ℕ} (hN : 1 ≤ N) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (shellScaleLong β N k)⁻¹ ≤ 2 * (cutoffScale β N)⁻¹ := by
  have hε := capAux_cutoffScale_pos β hN
  have e : ∀ k, (shellScaleLong β N k)⁻¹ = (cutoffScale β N)⁻¹ * (1 / 2 : ℝ) ^ k := fun k => by
    unfold shellScaleLong
    rw [mul_inv, one_div, inv_pow]
    ring
  simp_rw [e]
  rw [← Finset.mul_sum]
  calc (cutoffScale β N)⁻¹ * ∑ k ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ k
      ≤ (cutoffScale β N)⁻¹ * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = _ := by ring

/-- **Sup bound of the primitives**: `|P^l| + l |B^l| ≤ C L^σ (1/(N ε) + l τ/N)` for `l ∈ {m, τ}`
(rev3 `eq:cap` summed over the shells: `rowg_shell_facts`, `∑_k r_k⁻¹ ≤ 2/ε`, `∑_k r_k ≤ 8τ`). -/
theorem rabs_sup_bound : PairDet fun N σ C e t => 0 ≤ C ∧
    ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) → ∀ z z' : Phase,
      |e.primP N l t z z'| + l * |e.primB N l t z z'| ≤
        C * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale e.β N)⁻¹ + l * tauLong e.β e.κ N / N) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₁, N₁, h₁⟩ := rowg_shell_facts ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  refine ⟨8 * |C₁|, max N₁ 1, ?_⟩
  intro f φ N Kε ob hS hN t ht
  have hN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨hC₁, hsh⟩ := h₁ f φ N Kε ob hS hN₁ t ht
  refine ⟨by positivity, fun l hl z z' => ?_⟩
  obtain ⟨hl0, hlτ, hτ1⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  obtain ⟨hP, hB, hks⟩ := hsh l hl z z'
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hε := capAux_cutoffScale_pos β hN1
  have hLσ := capAux_lScale_rpow_nonneg N σ
  set Λ : ℝ := C₁ * lScale N ^ σ with hΛ
  have hΛ0 : 0 ≤ Λ := mul_nonneg hC₁ hLσ
  have hterm : ∀ k ∈ Finset.range (shellCountLong β κ N + 1),
      |e.ctx.primPQ (e.shellKernelLong N k) N l t z z'| +
          l * |e.ctx.primBQ (e.shellKernelLong N k) N l t z z'| ≤
        Λ * (N : ℝ)⁻¹ * (shellScaleLong β N k)⁻¹ + Λ * l * shellScaleLong β N k / N := by
    intro k hk
    have hk' : k ≤ shellCountLong β κ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h := (hks k hk').1
    have hr := shellScaleLong_pos β hN1 k
    refine h.trans (add_le_add ((min_le_right _ _).trans (le_of_eq ?_)) le_rfl)
    rw [hΛ]
    show C₁ * lScale N ^ σ / ((N : ℝ) * shellScaleLong β N k) =
      C₁ * lScale N ^ σ * (N : ℝ)⁻¹ * (shellScaleLong β N k)⁻¹
    rw [div_eq_mul_inv, mul_inv]
    ring
  have hsum1 := rabs_shell_inv_sum_le β hN1 (shellCountLong β κ N)
  have hsum2 := shellScaleLong_sum_le hD.β_mem hD.κ_mem hN1
  calc |e.primP N l t z z'| + l * |e.primB N l t z z'|
      ≤ ∑ k ∈ Finset.range (shellCountLong β κ N + 1),
          (|e.ctx.primPQ (e.shellKernelLong N k) N l t z z'| +
            l * |e.ctx.primBQ (e.shellKernelLong N k) N l t z z'|) := by
        rw [hP, hB, Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add (Finset.abs_sum_le_sum_abs _ _)
          (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hl0.le)
    _ ≤ ∑ k ∈ Finset.range (shellCountLong β κ N + 1),
          (Λ * (N : ℝ)⁻¹ * (shellScaleLong β N k)⁻¹ + Λ * l * shellScaleLong β N k / N) :=
        Finset.sum_le_sum hterm
    _ = Λ * (N : ℝ)⁻¹ * ∑ k ∈ Finset.range (shellCountLong β κ N + 1), (shellScaleLong β N k)⁻¹ +
          Λ * l * (∑ k ∈ Finset.range (shellCountLong β κ N + 1), shellScaleLong β N k) / N := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
    _ ≤ Λ * (N : ℝ)⁻¹ * (2 * (cutoffScale β N)⁻¹) + Λ * l * (8 * tauLong β κ N) / N := by
        gcongr
    _ ≤ 8 * |C₁| * lScale N ^ σ *
          ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹ + l * tauLong β κ N / N) := by
        rw [abs_of_nonneg hC₁, hΛ]
        have h1 : 0 ≤ C₁ * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹) :=
          mul_nonneg (mul_nonneg hC₁ hLσ) (by positivity)
        have h2 : 0 ≤ C₁ * lScale N ^ σ * (l * tauLong β κ N / N) :=
          mul_nonneg (mul_nonneg hC₁ hLσ) (by have := capAux_tauLong_pos β κ hN1; positivity)
        have e1 : C₁ * lScale N ^ σ * (N : ℝ)⁻¹ * (2 * (cutoffScale β N)⁻¹) =
            2 * (C₁ * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹)) := by ring
        have e2 : C₁ * lScale N ^ σ * l * (8 * tauLong β κ N) / N =
            8 * (C₁ * lScale N ^ σ * (l * tauLong β κ N / N)) := by ring
        have e3 : 8 * C₁ * lScale N ^ σ *
            ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹ + l * tauLong β κ N / N) =
            8 * (C₁ * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹)) +
              8 * (C₁ * lScale N ^ σ * (l * tauLong β κ N / N)) := by ring
        rw [e1, e2, e3]
        linarith

/-- `N ∫ g ≤ max B 0` from `N ‖f‖_{L¹} ≤ B` for `0 ≤ g ≤ f`. -/
theorem rabs_integral_le_of_eLpNorm {μ : Measure Phase} {g f : Phase → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hgf : ∀ x, g x ≤ f x) {N B : ℝ} (hN : 0 < N)
    (h : ENNReal.ofReal N * eLpNorm f 1 μ ≤ ENNReal.ofReal B) :
    N * ∫ x, g x ∂μ ≤ max B 0 := by
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  by_cases hi : Integrable g μ
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg0)
      hi.aestronglyMeasurable]
    have hle : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ eLpNorm f 1 μ := by
      refine le_trans (lintegral_mono fun x => ?_) (lintegral_enorm_le_eLpNorm_one μ f)
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((hgf x).trans (le_abs_self _))
    have h2 : ENNReal.ofReal N * ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal B :=
      (mul_le_mul_of_nonneg_left hle zero_le).trans h
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hN.le, ENNReal.toReal_ofReal'] at h3
    exact h3
  · rw [integral_undef hi, mul_zero]
    exact hB0

/-- **Row means of the primitives** (`eq:rowg`, `rowg_rows`): for `l ∈ {m, τ}`, in both
orientations, `N ∫ |P^l| dμ_t ≤ C L^σ l τ` and `N ∫ l |B^l| dμ_t ≤ C L^σ l τ`. -/
theorem rabs_row_mean : PairDet fun N σ C e t => 0 ≤ C ∧
    ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) → ∀ z : Phase,
      ((N : ℝ) * ∫ z', |e.primP N l t z z'| ∂(e.mu t) ≤
          C * lScale N ^ σ * (l * tauLong e.β e.κ N) ∧
        (N : ℝ) * ∫ z', |e.primP N l t z' z| ∂(e.mu t) ≤
          C * lScale N ^ σ * (l * tauLong e.β e.κ N)) ∧
      ((N : ℝ) * ∫ z', l * |e.primB N l t z z'| ∂(e.mu t) ≤
          C * lScale N ^ σ * (l * tauLong e.β e.κ N) ∧
        (N : ℝ) * ∫ z', l * |e.primB N l t z' z| ∂(e.mu t) ≤
          C * lScale N ^ σ * (l * tauLong e.β e.κ N)) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₁, N₁, h₁⟩ := rowg_rows ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  refine ⟨|C₁|, max N₁ 1, ?_⟩
  intro f φ N Kε ob hS hN t ht
  have hN₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  refine ⟨abs_nonneg _, fun l hl z => ?_⟩
  obtain ⟨hl0, hlτ, hτ1⟩ := capAux_l_facts hD.β_mem hD.κ_mem.1 hN1 hl
  have h := (h₁ f φ N Kε ob hS hN₁ t ht l hl).1
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  set F : Phase → Phase → ℝ := fun z z' =>
    |e.primP N l t z z'| + l * |e.primB N l t z z'| + ‖e.gP N l t z z'‖ with hF
  have hrow : ENNReal.ofReal N * eLpNorm (fun z' => F z z') 1 (e.mu t) ≤
      ENNReal.ofReal (C₁ * lScale N ^ σ * (l * tauLong β κ N)) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ zero_le) h
    exact (le_iSup (fun z => eLpNorm (fun z' => F z z') 1 (e.mu t)) z).trans (le_max_left _ _)
  have hcol : ENNReal.ofReal N * eLpNorm (fun z' => F z' z) 1 (e.mu t) ≤
      ENNReal.ofReal (C₁ * lScale N ^ σ * (l * tauLong β κ N)) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ zero_le) h
    exact (le_iSup (fun z' => eLpNorm (fun z => F z z') 1 (e.mu t)) z).trans (le_max_right _ _)
  have hmax : max (C₁ * lScale N ^ σ * (l * tauLong β κ N)) 0 ≤
      |C₁| * lScale N ^ σ * (l * tauLong β κ N) := by
    have hL := capAux_lScale_rpow_nonneg N σ
    have hlτ0 : 0 ≤ l * tauLong β κ N := mul_nonneg hl0.le (hl0.le.trans hlτ)
    refine max_le ?_ (mul_nonneg (mul_nonneg (abs_nonneg _) hL) hlτ0)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hL) hlτ0
  have hP1 : ∀ a b : Phase, |e.primP N l t a b| ≤ F a b := fun a b => by
    have := mul_nonneg hl0.le (abs_nonneg (e.primB N l t a b))
    have := norm_nonneg (e.gP N l t a b)
    simp only [hF]; linarith
  have hB1 : ∀ a b : Phase, l * |e.primB N l t a b| ≤ F a b := fun a b => by
    have := abs_nonneg (e.primP N l t a b)
    have := norm_nonneg (e.gP N l t a b)
    simp only [hF]; linarith
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact (rabs_integral_le_of_eLpNorm (fun _ => abs_nonneg _) (fun z' => hP1 z z') hNpos
      hrow).trans hmax
  · exact (rabs_integral_le_of_eLpNorm (fun _ => abs_nonneg _) (fun z' => hP1 z' z) hNpos
      hcol).trans hmax
  · exact (rabs_integral_le_of_eLpNorm (fun _ => mul_nonneg hl0.le (abs_nonneg _))
      (fun z' => hB1 z z') hNpos hrow).trans hmax
  · exact (rabs_integral_le_of_eLpNorm (fun _ => mul_nonneg hl0.le (abs_nonneg _))
      (fun z' => hB1 z' z) hNpos hcol).trans hmax

/-! ### Absolute row Bernstein -/

/-- **Absolute row Bernstein** (`pi_row_union_nonneg` for `|F(z, z')| + |F(z', z)|`): if
`|F| ≤ b`, `N ∫ |F(z, ·)| dμ ≤ m` and `N ∫ |F(·, z)| dμ ≤ m` for every `z`, then outside an event
of probability `≤ e^{-a}` every row satisfies `∑_{k≠i} (|F_{ik}| + |F_{ki}|) < 2 (2m + (a + log N) 2b)`. -/
theorem rabs_event {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N)
    (F : Phase → Phase → ℝ) (hF : Continuous (fun p : Phase × Phase => F p.1 p.2))
    {b m : ℝ} (hb : 0 < b) (hsup : ∀ z z', |F z z'| ≤ b)
    (hrow : ∀ z, (N : ℝ) * ∫ z', |F z z'| ∂μ ≤ m) (hcol : ∀ z, (N : ℝ) * ∫ z', |F z' z| ∂μ ≤ m)
    (a : ℝ) (ha : 0 ≤ a) :
    Measure.pi (fun _ : Fin N => μ) {Z | ∃ i : Fin N, 2 * (2 * m + (a + Real.log N) * (2 * b)) ≤
        ∑ k ∈ Finset.univ.erase i, (|F (Z i) (Z k)| + |F (Z k) (Z i)|)} ≤
      ENNReal.ofReal (Real.exp (-a)) := by
  have hFs : Continuous (fun p : Phase × Phase => F p.2 p.1) := hF.comp continuous_swap
  have hint : ∀ z, Integrable (fun z' => |F z z'|) μ ∧ Integrable (fun z' => |F z' z|) μ := by
    intro z
    have c1 : Continuous fun z' => F z z' :=
      hF.comp (by fun_prop : Continuous fun z' : Phase => (z, z'))
    have c2 : Continuous fun z' => F z' z :=
      hF.comp (by fun_prop : Continuous fun z' : Phase => (z', z))
    refine ⟨Integrable.of_bound c1.abs.aestronglyMeasurable b
      (Filter.Eventually.of_forall fun z' => ?_), Integrable.of_bound c2.abs.aestronglyMeasurable b
      (Filter.Eventually.of_forall fun z' => ?_)⟩
    · rw [Real.norm_eq_abs, abs_abs]; exact hsup z z'
    · rw [Real.norm_eq_abs, abs_abs]; exact hsup z' z
  refine pi_row_union_nonneg μ hN (fun z z' => |F z z'| + |F z' z|)
    ((hF.abs.add hFs.abs).measurable) (2 * b) (by positivity)
    (fun z z' => ⟨by positivity, by linarith [hsup z z', hsup z' z]⟩) (2 * m) (fun z => ?_) a ha
  rw [integral_add (hint z).1 (hint z).2, mul_add]
  linarith [hrow z, hcol z]

/-! ### Scales -/

/-- `2 L^x ≤ L^y` for `L ≥ 2`, `x + 1 ≤ y`. -/
theorem rabs_two_mul_rpow_le {L x y : ℝ} (hL : 2 ≤ L) (hxy : x + 1 ≤ y) :
    2 * L ^ x ≤ L ^ y := by
  have hL0 : 0 < L := by linarith
  calc 2 * L ^ x ≤ L * L ^ x := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le _)
    _ = L ^ (x + 1) := by rw [Real.rpow_add hL0, Real.rpow_one, mul_comm]
    _ ≤ L ^ y := Real.rpow_le_rpow_of_exponent_le (by linarith) hxy

/-- **The scales** (rev3 L598-607, `y ∈ [0, 2.52]`): for `N ≥ N₀`, `τ + p/(N τ ε) ≤ L^{-1}`
(`= L^{-γ} + L^{a + γ - 42 + 42β}`, exponents `≤ -3`), `τ² + p/(N ε) ≤ L^{-3}` (exponents `≤ -4`),
`log N ≤ p ≤ N`, `1 ≤ p`, `3 ≤ N`. -/
theorem rabs_scales {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 3 ≤ N ∧
      tauLong β κ N + pLong β κ N / ((N : ℝ) * tauLong β κ N * cutoffScale β N) ≤
        lScale N ^ (-1 : ℝ) ∧
      tauLong β κ N ^ 2 + pLong β κ N / ((N : ℝ) * cutoffScale β N) ≤ lScale N ^ (-3 : ℝ) ∧
      Real.log N ≤ pLong β κ N ∧ pLong β κ N ≤ N ∧ 1 ≤ pLong β κ N := by
  obtain ⟨Cl, hCl, hlog⟩ := pg_log_le_lScale (σ := 1) one_pos
  obtain ⟨N₁, h2⟩ := eventually_le_lScale_rpow (max 2 Cl) one_pos
  obtain ⟨ha0, ha1⟩ := aZero_bounds hβ
  obtain ⟨hβ1, hβ2⟩ := hβ
  obtain ⟨hκ0, hκ1⟩ := hκ
  refine ⟨max N₁ 3, fun N hN => ?_⟩
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ N := by omega
  have hL1 : 1 ≤ lScale N := lScale_one_le hN1
  have hL0 : 0 < lScale N := lt_of_lt_of_le one_pos hL1
  have hLm : max 2 Cl ≤ lScale N := by
    have := h2 N (le_trans (le_max_left _ _) hN); rwa [Real.rpow_one] at this
  have hL2 : 2 ≤ lScale N := (le_max_left _ _).trans hLm
  obtain ⟨-, -, hNL, hεL⟩ := pairtotal_scales β κ hN1
  have hpτ := (pairtotal_scales β κ hN1).2.1
  have hτ0 := capAux_tauLong_pos β κ hN1
  have hε0 := capAux_cutoffScale_pos β hN1
  have hmono : ∀ x y : ℝ, x ≤ y → lScale N ^ x ≤ lScale N ^ y := fun x y h =>
    Real.rpow_le_rpow_of_exponent_le hL1 h
  -- `τ ≤ L^{-3}`, `τ² ≤ L^{-4}`
  have hτ3 : tauLong β κ N ≤ lScale N ^ (-3 : ℝ) := by
    unfold tauLong gammaExp; exact hmono _ _ (by linarith)
  have hτ2 : tauLong β κ N ^ 2 ≤ lScale N ^ (-4 : ℝ) := by
    have h : tauLong β κ N ≤ lScale N ^ (-2 : ℝ) := hτ3.trans (hmono _ _ (by norm_num))
    calc tauLong β κ N ^ 2 = tauLong β κ N * tauLong β κ N := sq _
      _ ≤ lScale N ^ (-2 : ℝ) * lScale N ^ (-2 : ℝ) := mul_le_mul h h hτ0.le
          (Real.rpow_nonneg hL0.le _)
      _ = lScale N ^ (-4 : ℝ) := by rw [← Real.rpow_add hL0]; norm_num
  -- `N ε = L^{42 - 42β}`
  have hNε : (N : ℝ) * cutoffScale β N = lScale N ^ (42 - 42 * β) := by
    rw [hNL, hεL, ← Real.rpow_add hL0]; ring_nf
  -- `p/(N τ ε) ≤ L^{-3}`
  have hq1 : pLong β κ N / ((N : ℝ) * tauLong β κ N * cutoffScale β N) ≤ lScale N ^ (-3 : ℝ) := by
    have e : pLong β κ N / ((N : ℝ) * tauLong β κ N * cutoffScale β N) =
        (pLong β κ N / tauLong β κ N) / ((N : ℝ) * cutoffScale β N) := by
      field_simp
    rw [e, hpτ, hNε, ← Real.rpow_sub hL0]
    refine hmono _ _ ?_
    unfold aExp gammaExp
    nlinarith
  -- `p/(N ε) ≤ L^{-4}`
  have hq2 : pLong β κ N / ((N : ℝ) * cutoffScale β N) ≤ lScale N ^ (-4 : ℝ) := by
    rw [hNε]
    unfold pLong
    rw [← Real.rpow_sub hL0]
    refine hmono _ _ ?_
    unfold aExp
    nlinarith
  refine ⟨hN3, ?_, ?_, ?_, ?_, ?_⟩
  · calc tauLong β κ N + pLong β κ N / ((N : ℝ) * tauLong β κ N * cutoffScale β N)
        ≤ 2 * lScale N ^ (-3 : ℝ) := by linarith
      _ ≤ lScale N ^ (-1 : ℝ) := rabs_two_mul_rpow_le hL2 (by norm_num)
  · calc tauLong β κ N ^ 2 + pLong β κ N / ((N : ℝ) * cutoffScale β N)
        ≤ 2 * lScale N ^ (-4 : ℝ) := by linarith
      _ ≤ lScale N ^ (-3 : ℝ) := rabs_two_mul_rpow_le hL2 (by norm_num)
  · have h1 := hlog N hN3
    rw [Real.rpow_one] at h1
    have hCl' : Cl ≤ lScale N := (le_max_right _ _).trans hLm
    calc Real.log N ≤ Cl * lScale N := h1
      _ ≤ lScale N * lScale N := mul_le_mul_of_nonneg_right hCl' hL0.le
      _ = lScale N ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.rpow_add hL0, Real.rpow_one]
      _ ≤ pLong β κ N := by unfold pLong aExp; exact hmono _ _ (by linarith)
  · rw [hNL]; unfold pLong aExp; exact hmono _ _ (by linarith)
  · unfold pLong; exact Real.one_le_rpow hL1 (by unfold aExp; linarith)

/-- Arithmetic of the row thresholds: with `Q = K L^σ`, `u ≤ v`, `p X ≤ w`, `p Y ≤ v`,
`log N ≤ p`: `2 (2 Q u + ((A + 2) p + log N) 2 Q (X + Y)) ≤ 4 K (A + 4) L^σ (v + w)`. -/
theorem rabs_arith {K Lσ A p lg u v w X Y : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ Lσ) (hA : 1 ≤ A)
    (hlg : lg ≤ p) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hw : 0 ≤ w) (huv : u ≤ v)
    (hpX : p * X ≤ w) (hpY : p * Y ≤ v) :
    2 * (2 * (K * Lσ * u) + ((A + 2) * p + lg) * (2 * (K * Lσ * (X + Y)))) ≤
      4 * K * (A + 4) * Lσ * (v + w) := by
  have hQ : 0 ≤ K * Lσ := mul_nonneg hK hL
  have hXY : 0 ≤ X + Y := add_nonneg hX hY
  calc 2 * (2 * (K * Lσ * u) + ((A + 2) * p + lg) * (2 * (K * Lσ * (X + Y))))
      = 4 * (K * Lσ) * (u + ((A + 2) * p + lg) * (X + Y)) := by ring
    _ ≤ 4 * (K * Lσ) * (v + ((A + 3) * p) * (X + Y)) := by
        gcongr
        linarith
    _ = 4 * (K * Lσ) * (v + (A + 3) * (p * X) + (A + 3) * (p * Y)) := by ring
    _ ≤ 4 * (K * Lσ) * (v + (A + 3) * w + (A + 3) * v) := by
        have hA3 : 0 ≤ A + 3 := by linarith
        gcongr
    _ ≤ 4 * K * (A + 4) * Lσ * (v + w) := by
        have e : 4 * K * (A + 4) * Lσ * (v + w) =
            4 * (K * Lσ) * (v + (A + 3) * w + (A + 3) * v) + 4 * (K * Lσ) * w := by ring
        rw [e]
        have : 0 ≤ 4 * (K * Lσ) * w := by positivity
        linarith

/-! ### The absolute rows (`rows_abs_bound`) -/

/-- **Absolute rows** (rev3 L1259-1262; B.4.10): the statement `RowsAbsStatement` of `R.lean`,
unfolded.  Absolute row Bernstein (`rabs_event`) for `P^m`, `P^τ`, `B^τ` at `a = (A + 2) p`, with
suprema from `rabs_sup_bound` and row means from `rabs_row_mean`; union of three events
(`four_events_le`); `c₁ = 1` (`rabs_scales`). -/
theorem rabs_rows_abs_bound :
    PairFixedTime fun N σ c₁ _ _ CA e t Z =>
    ∀ i, (∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
        ∑ j ∈ Finset.univ.erase i, (|e.primP N l t (Z i) (Z j)| + |e.primP N l t (Z j) (Z i)|) ≤
          CA * lScale N ^ σ * (tauLong e.β e.κ N ^ 2 +
            pLong e.β e.κ N / ((N : ℝ) * cutoffScale e.β N))) ∧
      ∑ j ∈ Finset.univ.erase i,
          (|e.primB N (tauLong e.β e.κ N) t (Z i) (Z j)| +
            |e.primB N (tauLong e.β e.κ N) t (Z j) (Z i)|) ≤
        CA * lScale N ^ σ * (tauLong e.β e.κ N +
          pLong e.β e.κ N / ((N : ℝ) * tauLong e.β e.κ N * cutoffScale e.β N)) ∧
      tauLong e.β e.κ N + pLong e.β e.κ N / ((N : ℝ) * tauLong e.β e.κ N * cutoffScale e.β N) ≤
        lScale N ^ (-c₁) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  have hβ := hD.β_mem
  have hκ := hD.κ_mem
  refine ⟨1, one_pos, fun σ hσ => ?_⟩
  obtain ⟨Cs, Ns, hs⟩ := rabs_sup_bound ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨Cm, Nm, hm⟩ := rabs_row_mean ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨Nsc, hsc⟩ := rabs_scales hβ hκ
  obtain ⟨_, _, _, _, _, hfacts⟩ := capEnv_facts hD
  refine ⟨0, fun A hA C₁ C₂ _ => ?_⟩
  set K : ℝ := |Cs| + |Cm| + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨4 * K * (A + 4), max (max Ns Nm) Nsc, ?_⟩
  intro f φ N Kε ob hS hN t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNs, hNm⟩, hNsc⟩ := hN
  obtain ⟨hN3, hsm1, -, hlogp, hpN, hp1⟩ := hsc N hNsc
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨-, -, -, -, -, hprob, -, -, -⟩ := hfacts f φ N Kε ob hS
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hμ : IsProbabilityMeasure (e.mu t) := hprob t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hCs, hsup⟩ := hs f φ N Kε ob hS hNs t ht
  obtain ⟨hCm, hmean⟩ := hm f φ N Kε ob hS hNm t ht
  have hε := capAux_cutoffScale_pos β hN1
  have hτ0 := capAux_tauLong_pos β κ hN1
  have hLσ : 0 < lScale N ^ σ := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (lScale_one_le hN1)) _
  have hτlt : tauLong β κ N < 1 := by
    have hN1' : (1 : ℝ) < N := by
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      linarith
    have hL : 1 < lScale N := Real.one_lt_rpow hN1' (by norm_num)
    exact Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith [gammaExp_pos hβ.1 hκ.1])
  have hCsK : Cs ≤ K := by rw [hK]; linarith [le_abs_self Cs, abs_nonneg Cm]
  have hCmK : Cm ≤ K := by rw [hK]; linarith [le_abs_self Cm, abs_nonneg Cs]
  set a : ℝ := (A + 2) * pLong β κ N with ha
  have ha0 : 0 ≤ a := by rw [ha]; have := hp1; positivity
  -- the event for `P^l`
  have EP : ∀ l : ℝ, (l = mLong β κ N ∨ l = tauLong β κ N) →
      Measure.pi (fun _ : Fin N => e.mu t) {Z | ∃ i : Fin N,
        2 * (2 * (K * lScale N ^ σ * (l * tauLong β κ N)) + (a + Real.log N) *
          (2 * (K * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹ +
            l * tauLong β κ N / N)))) ≤
        ∑ k ∈ Finset.univ.erase i, (|e.primP N l t (Z i) (Z k)| + |e.primP N l t (Z k) (Z i)|)} ≤
        ENNReal.ofReal (Real.exp (-a)) := by
    intro l hl
    obtain ⟨hl0, hlτ, -⟩ := capAux_l_facts hβ hκ.1 hN1 hl
    have hPc := (rowg_continuous hD hS hl0.le (hlτ.trans_lt hτlt) ht).1
    have hX0 : 0 ≤ (N : ℝ)⁻¹ * (cutoffScale β N)⁻¹ + l * tauLong β κ N / N := by positivity
    refine rabs_event hN1 (e.primP N l t) hPc (by positivity) (fun z z' => ?_)
      (fun z => ?_) (fun z => ?_) a ha0
    · have h := hsup l hl z z'
      have := mul_nonneg hl0.le (abs_nonneg (e.primB N l t z z'))
      calc |e.primP N l t z z'| ≤ Cs * lScale N ^ σ *
            ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹ + l * tauLong β κ N / N) := by linarith
        _ ≤ K * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹ + l * tauLong β κ N / N) := by
          gcongr
    · exact ((hmean l hl z).1.1).trans (by gcongr)
    · exact ((hmean l hl z).1.2).trans (by gcongr)
  -- the event for `B^τ`
  have hlτ' : tauLong β κ N = mLong β κ N ∨ tauLong β κ N = tauLong β κ N := Or.inr rfl
  have EB : Measure.pi (fun _ : Fin N => e.mu t) {Z | ∃ i : Fin N,
        2 * (2 * (K * lScale N ^ σ * tauLong β κ N) + (a + Real.log N) *
          (2 * (K * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹ / tauLong β κ N +
            tauLong β κ N / N)))) ≤
        ∑ k ∈ Finset.univ.erase i, (|e.primB N (tauLong β κ N) t (Z i) (Z k)| +
          |e.primB N (tauLong β κ N) t (Z k) (Z i)|)} ≤
        ENNReal.ofReal (Real.exp (-a)) := by
    have hBc := (rowg_continuous hD hS hτ0.le hτlt ht).2.1
    have hX0 : 0 ≤ (N : ℝ)⁻¹ * (cutoffScale β N)⁻¹ / tauLong β κ N + tauLong β κ N / N := by
      positivity
    refine rabs_event hN1 (e.primB N (tauLong β κ N) t) hBc (by positivity) (fun z z' => ?_)
      (fun z => ?_) (fun z => ?_) a ha0
    · have h := hsup _ hlτ' z z'
      have := abs_nonneg (e.primP N (tauLong β κ N) t z z')
      have h2 : tauLong β κ N * |e.primB N (tauLong β κ N) t z z'| ≤
          tauLong β κ N * (K * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹ / tauLong β κ N +
            tauLong β κ N / N)) := by
        have e1 : tauLong β κ N * (K * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹ /
            tauLong β κ N + tauLong β κ N / N)) = K * lScale N ^ σ *
            ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹ + tauLong β κ N * tauLong β κ N / N) := by
          field_simp
        rw [e1]
        have h3 : Cs * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹ +
            tauLong β κ N * tauLong β κ N / N) ≤ K * lScale N ^ σ *
            ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹ + tauLong β κ N * tauLong β κ N / N) := by
          gcongr
        linarith
      exact le_of_mul_le_mul_left h2 hτ0
    · have h := (hmean _ hlτ' z).2.1
      rw [integral_const_mul] at h
      have h2 : tauLong β κ N * ((N : ℝ) * ∫ z', |e.primB N (tauLong β κ N) t z z'| ∂(e.mu t)) ≤
          tauLong β κ N * (K * lScale N ^ σ * tauLong β κ N) := by
        have h3 : Cm * lScale N ^ σ * (tauLong β κ N * tauLong β κ N) ≤
            K * lScale N ^ σ * (tauLong β κ N * tauLong β κ N) := by gcongr
        nlinarith
      exact le_of_mul_le_mul_left h2 hτ0
    · have h := (hmean _ hlτ' z).2.2
      rw [integral_const_mul] at h
      have h2 : tauLong β κ N * ((N : ℝ) * ∫ z', |e.primB N (tauLong β κ N) t z' z| ∂(e.mu t)) ≤
          tauLong β κ N * (K * lScale N ^ σ * tauLong β κ N) := by
        have h3 : Cm * lScale N ^ σ * (tauLong β κ N * tauLong β κ N) ≤
            K * lScale N ^ σ * (tauLong β κ N * tauLong β κ N) := by gcongr
        nlinarith
      exact le_of_mul_le_mul_left h2 hτ0
  have hlm : mLong β κ N = mLong β κ N ∨ mLong β κ N = tauLong β κ N := Or.inl rfl
  have E1 := EP _ hlm
  have E2 := EP _ hlτ'
  have hE4 : Measure.pi (fun _ : Fin N => e.mu t) (∅ : Set (Config N)) ≤
      ENNReal.ofReal (Real.exp (-((A + 2) * pLong β κ N))) := by simp
  unfold ParamExcLong
  refine le_trans (measure_mono ?_) (four_events_le hp1 E1 E2 EB hE4)
  -- the thresholds
  have hthrP : ∀ l : ℝ, (l = mLong β κ N ∨ l = tauLong β κ N) →
      2 * (2 * (K * lScale N ^ σ * (l * tauLong β κ N)) + (a + Real.log N) *
          (2 * (K * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹ +
            l * tauLong β κ N / N)))) ≤
        4 * K * (A + 4) * lScale N ^ σ * (tauLong β κ N ^ 2 +
          pLong β κ N / ((N : ℝ) * cutoffScale β N)) := by
    intro l hl
    obtain ⟨hl0, hlτ, -⟩ := capAux_l_facts hβ hκ.1 hN1 hl
    refine rabs_arith hK0.le hLσ.le hA hlogp (by positivity) (by positivity) (by positivity)
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hlτ hτ0.le) (le_of_eq ?_) ?_
    · field_simp
    · calc pLong β κ N * (l * tauLong β κ N / N) = pLong β κ N / N * (l * tauLong β κ N) := by
            ring
        _ ≤ 1 * (tauLong β κ N * tauLong β κ N) := by
            refine mul_le_mul ((div_le_one hNpos).2 hpN)
              (mul_le_mul_of_nonneg_right hlτ hτ0.le) (by positivity) zero_le_one
        _ = tauLong β κ N ^ 2 := by ring
  have hthrB : 2 * (2 * (K * lScale N ^ σ * tauLong β κ N) + (a + Real.log N) *
          (2 * (K * lScale N ^ σ * ((N : ℝ)⁻¹ * (cutoffScale β N)⁻¹ / tauLong β κ N +
            tauLong β κ N / N)))) ≤
        4 * K * (A + 4) * lScale N ^ σ * (tauLong β κ N +
          pLong β κ N / ((N : ℝ) * tauLong β κ N * cutoffScale β N)) := by
    refine rabs_arith hK0.le hLσ.le hA hlogp (by positivity) (by positivity) (by positivity)
      le_rfl (le_of_eq ?_) ?_
    · field_simp
    · calc pLong β κ N * (tauLong β κ N / N) = pLong β κ N / N * tauLong β κ N := by ring
        _ ≤ 1 * tauLong β κ N :=
            mul_le_mul_of_nonneg_right ((div_le_one hNpos).2 hpN) hτ0.le
        _ = tauLong β κ N := one_mul _
  intro Z ⟨_, hZ⟩
  by_contra hZE
  apply hZ
  simp only [Set.union_empty, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le]
    at hZE
  obtain ⟨⟨h1, h2⟩, h3⟩ := hZE
  intro i
  refine ⟨fun l hl => ?_, (h3 i).le.trans hthrB, hsm1⟩
  rcases hl with rfl | rfl
  · exact (h1 i).le.trans (hthrP _ hlm)
  · exact (h2 i).le.trans (hthrP _ hlτ')

/-! ### The change from the full long sum (`P0_sub_long_le`) -/

/-- `∑_i (if i ∈ 𝒢 then 0 else c) = #𝒢ᶜ c`. -/
theorem rabs_sum_ite_compl {N : ℕ} (𝒢 : Finset (Fin N)) (c : ℝ) :
    ∑ i, (if i ∈ 𝒢 then (0 : ℝ) else c) = (𝒢ᶜ.card : ℝ) * c := by
  rw [← Finset.sum_compl_add_sum 𝒢,
    Finset.sum_congr rfl (fun i hi => by simp [Finset.mem_compl.1 hi] : ∀ i ∈ 𝒢ᶜ,
      (if i ∈ 𝒢 then (0 : ℝ) else c) = c),
    Finset.sum_congr rfl (fun i hi => by simp [hi] : ∀ i ∈ 𝒢,
      (if i ∈ 𝒢 then (0 : ℝ) else c) = 0),
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- **Deterministic core of `P0_sub_long_le`**: if `𝒢` is row-good (so `w = 1` on `𝒢`,
`weight_eq_one_of_rowGood`) and every absolute row and column of `P^m`, `P^τ` is `≤ R`, then
`|P_0 - ∑_{i<j} P^τ_{ij}| ≤ 4 #𝒢ᶜ R`: `P_0 - ∑_{i<j} P^τ_{ij} = ∑_{i<j} (1 - w_i w_j)(P^m - P^τ)_{ij}`,
the terms with both ends in `𝒢` vanish, `|1 - w_i w_j| ≤ 1`, and a pair with an end `k ∉ 𝒢` is
counted in the row or the column of `k`. -/
theorem rabs_P0_core (e : PairEnv) (hχ : IsCutoffProfile e.χ) {N : ℕ} (t : ℝ) (Z : Config N)
    (σ : ℝ) {𝒢 : Finset (Fin N)} (h𝒢 : IsRowGoodLong e N t Z σ 𝒢) (hD : 0 < D0Long e.κ N)
    {R : ℝ} (hR : ∀ i, ∀ l : ℝ, (l = mLong e.β e.κ N ∨ l = tauLong e.β e.κ N) →
      ∑ j ∈ Finset.univ.erase i, (|e.primP N l t (Z i) (Z j)| + |e.primP N l t (Z j) (Z i)|) ≤
        R) :
    |e.P0 N t Z - pairwiseSum (e.primP N (tauLong e.β e.κ N) t) Z| ≤ 4 * (𝒢ᶜ.card : ℝ) * R := by
  classical
  set m := mLong e.β e.κ N with hm
  set τ := tauLong e.β e.κ N with hτ
  set w : Fin N → ℝ := fun i => e.weight N t Z i with hw
  set a : Fin N → Fin N → ℝ := fun i j =>
    |e.primP N m t (Z i) (Z j)| + |e.primP N τ t (Z i) (Z j)| with ha
  have ha0 : ∀ i j, 0 ≤ a i j := fun i j => by simp only [ha]; positivity
  have hw1 : ∀ i ∈ 𝒢, w i = 1 := fun i hi => weight_eq_one_of_rowGood e hχ t Z σ h𝒢 hD hi
  have hwI : ∀ i, 0 ≤ w i ∧ w i ≤ 1 := fun i => hχ.mem_Icc_fixedCore _
  -- rows and columns of `a`
  have hrowa : ∀ i, ∑ j ∈ Finset.univ.erase i, a i j ≤ 2 * R := by
    intro i
    have h1 := hR i m (Or.inl rfl)
    have h2 := hR i τ (Or.inr rfl)
    have : ∑ j ∈ Finset.univ.erase i, a i j ≤
        ∑ j ∈ Finset.univ.erase i, (|e.primP N m t (Z i) (Z j)| + |e.primP N m t (Z j) (Z i)|) +
        ∑ j ∈ Finset.univ.erase i, (|e.primP N τ t (Z i) (Z j)| + |e.primP N τ t (Z j) (Z i)|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [ha]
      have := abs_nonneg (e.primP N m t (Z j) (Z i))
      have := abs_nonneg (e.primP N τ t (Z j) (Z i))
      linarith
    linarith
  have hcola : ∀ j, ∑ i ∈ Finset.univ.erase j, a i j ≤ 2 * R := by
    intro j
    have h1 := hR j m (Or.inl rfl)
    have h2 := hR j τ (Or.inr rfl)
    have : ∑ i ∈ Finset.univ.erase j, a i j ≤
        ∑ i ∈ Finset.univ.erase j, (|e.primP N m t (Z j) (Z i)| + |e.primP N m t (Z i) (Z j)|) +
        ∑ i ∈ Finset.univ.erase j, (|e.primP N τ t (Z j) (Z i)| + |e.primP N τ t (Z i) (Z j)|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [ha]
      have := abs_nonneg (e.primP N m t (Z j) (Z i))
      have := abs_nonneg (e.primP N τ t (Z j) (Z i))
      linarith
    linarith
  -- the difference
  have hdiff : e.P0 N t Z - pairwiseSum (e.primP N τ t) Z = ∑ i, ∑ j ∈ Finset.Ioi i,
      (1 - w i * w j) * (e.primP N m t (Z i) (Z j) - e.primP N τ t (Z i) (Z j)) := by
    unfold PairEnv.P0 pairwiseSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hw]
    ring
  have hterm : ∀ i j, |(1 - w i * w j) * (e.primP N m t (Z i) (Z j) -
      e.primP N τ t (Z i) (Z j))| ≤ (if i ∈ 𝒢 then 0 else a i j) + (if j ∈ 𝒢 then 0 else a i j) := by
    intro i j
    have hb : |e.primP N m t (Z i) (Z j) - e.primP N τ t (Z i) (Z j)| ≤ a i j := abs_sub _ _
    have h1 : |1 - w i * w j| ≤ 1 := by
      obtain ⟨hi0, hi1⟩ := hwI i
      obtain ⟨hj0, hj1⟩ := hwI j
      have : 0 ≤ w i * w j := mul_nonneg hi0 hj0
      have : w i * w j ≤ 1 := by nlinarith
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul]
    by_cases hi : i ∈ 𝒢
    · by_cases hj : j ∈ 𝒢
      · rw [hw1 i hi, hw1 j hj]; simp [hi, hj]
      · simp only [hi, hj, ↓reduceIte, zero_add]
        exact (mul_le_mul h1 hb (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    · simp only [hi, ↓reduceIte]
      have := ha0 i j
      have h2 : 0 ≤ (if j ∈ 𝒢 then 0 else a i j) := by split_ifs <;> simp [this]
      have h3 := (mul_le_mul h1 hb (abs_nonneg _) zero_le_one)
      linarith
  have hS1 : ∑ i, ∑ j ∈ Finset.Ioi i, (if i ∈ 𝒢 then (0 : ℝ) else a i j) ≤
      ∑ i, (if i ∈ 𝒢 then (0 : ℝ) else 2 * R) := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ 𝒢
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => ha0 i j) (hrowa i)
      intro j hj
      exact Finset.mem_erase.2 ⟨(Finset.mem_Ioi.1 hj).ne', Finset.mem_univ _⟩
  have hS2 : ∑ i, ∑ j ∈ Finset.Ioi i, (if j ∈ 𝒢 then (0 : ℝ) else a i j) ≤
      ∑ j, (if j ∈ 𝒢 then (0 : ℝ) else 2 * R) := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.Iio j)
      (fun i j => by simp [Finset.mem_Ioi, Finset.mem_Iio])]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ 𝒢
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => ha0 i j) (hcola j)
      intro i hi
      exact Finset.mem_erase.2 ⟨(Finset.mem_Iio.1 hi).ne, Finset.mem_univ _⟩
  rw [hdiff]
  calc |∑ i, ∑ j ∈ Finset.Ioi i,
        (1 - w i * w j) * (e.primP N m t (Z i) (Z j) - e.primP N τ t (Z i) (Z j))|
      ≤ ∑ i, ∑ j ∈ Finset.Ioi i,
        |(1 - w i * w j) * (e.primP N m t (Z i) (Z j) - e.primP N τ t (Z i) (Z j))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j ∈ Finset.Ioi i,
        ((if i ∈ 𝒢 then 0 else a i j) + (if j ∈ 𝒢 then 0 else a i j)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = ∑ i, ∑ j ∈ Finset.Ioi i, (if i ∈ 𝒢 then (0 : ℝ) else a i j) +
        ∑ i, ∑ j ∈ Finset.Ioi i, (if j ∈ 𝒢 then (0 : ℝ) else a i j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
    _ ≤ ∑ i, (if i ∈ 𝒢 then (0 : ℝ) else 2 * R) + ∑ j, (if j ∈ 𝒢 then (0 : ℝ) else 2 * R) :=
        add_le_add hS1 hS2
    _ = 4 * (𝒢ᶜ.card : ℝ) * R := by rw [rabs_sum_ite_compl]; ring

/-- `2 e^{-(A+1)p} ≤ e^{-Ap}` for `p ≥ 1`. -/
theorem rabs_two_exp_le {A p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal (Real.exp (-((A + 1) * p))) + ENNReal.ofReal (Real.exp (-((A + 1) * p))) ≤
      ENNReal.ofReal (Real.exp (-(A * p))) := by
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : Real.exp (-((A + 1) * p)) = Real.exp (-(A * p)) * Real.exp (-p) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : Real.exp (-p) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-1 : ℝ) < 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.exp_one_gt_d9])
  rw [e]
  have := Real.exp_pos (-(A * p))
  nlinarith

/-- **`|P_0 - ∑_{i<j} P^τ_{ij}| ≪ p`** (rev3 L1256-1259; B.4.10): the statement
`P0SubLongStatement` of `R.lean`, unfolded.  `rabs_P0_core` on the intersection of the events of
`rowGood_exists_long` (`#𝒢₀ᶜ ≤ C_A L p`) and `rabs_rows_abs_bound` (rows `≤ C_A L (τ² + p/(Nε))`),
both at `σ = 1` and parameter `A + 1`; `L² (τ² + p/(Nε)) ≤ L^{-1}` (`rabs_scales`), `c₁ = 1`. -/
theorem rabs_P0_sub_long_le :
    PairFixedTime fun N _ c₁ _ _ CA e t Z =>
      |e.P0 N t Z - pairwiseSum (e.primP N (tauLong e.β e.κ N) t) Z| ≤
        CA * lScale N ^ (-c₁) * pLong e.β e.κ N := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨_, _, HR⟩ := rabs_rows_abs_bound ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨_, _, HG⟩ := rowGood_exists_long ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨Nsc, hsc⟩ := rabs_scales hD.β_mem hD.κ_mem
  refine ⟨1, one_pos, fun σ _ => ?_⟩
  obtain ⟨CR, HR'⟩ := HR 1 one_pos
  obtain ⟨CG, HG'⟩ := HG 1 one_pos 1 one_pos
  refine ⟨0, fun A hA C₁ C₂ hC₁ => ?_⟩
  obtain ⟨CAr, Nr, hr⟩ := HR' (A + 1) (by linarith) C₁ C₂ hC₁
  obtain ⟨CAg, Ng, hg⟩ := HG' (A + 1) (by linarith) C₁ C₂ hC₁
  refine ⟨4 * |CAg| * |CAr|, max (max Nr Ng) Nsc, ?_⟩
  intro f φ N Kε ob hS hN t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNr, hNg⟩, hNsc⟩ := hN
  obtain ⟨hN3, -, hsm3, -, -, hp1⟩ := hsc N hNsc
  have hN1 : 1 ≤ N := by omega
  have Er := hr f φ N Kε ob hS hNr t ht
  have Eg := hg f φ N Kε ob hS hNg t ht
  unfold ParamExcLong at Er Eg ⊢
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add Er Eg).trans (rabs_two_exp_le hp1)))
  intro Z ⟨hocc, hne⟩
  by_contra hZ
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_not] at hZ
  obtain ⟨h1, h2⟩ := hZ
  have hrows := h1 hocc
  obtain ⟨𝒢₀, hgood, hcard⟩ := h2 hocc
  apply hne
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ with he
  have hL1 : 1 ≤ lScale N := lScale_one_le hN1
  have hL0 : 0 < lScale N := lt_of_lt_of_le one_pos hL1
  have hD0 : 0 < D0Long κ N := Real.rpow_pos_of_pos hL0 _
  set Q : ℝ := tauLong β κ N ^ 2 + pLong β κ N / ((N : ℝ) * cutoffScale β N) with hQ
  have hQ0 : 0 ≤ Q := by
    have := capAux_cutoffScale_pos β hN1
    have : 0 ≤ pLong β κ N := le_trans zero_le_one hp1
    positivity
  have hR : ∀ i, ∀ l : ℝ, (l = mLong β κ N ∨ l = tauLong β κ N) →
      ∑ j ∈ Finset.univ.erase i, (|e.primP N l t (Z i) (Z j)| + |e.primP N l t (Z j) (Z i)|) ≤
        |CAr| * lScale N ^ (1 : ℝ) * Q := fun i l hl =>
    ((hrows i).1 l hl).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_abs_self _) (Real.rpow_nonneg hL0.le _)) hQ0)
  have hcore := rabs_P0_core e hD.profile t Z 1 hgood hD0 hR
  have hc : ((𝒢₀ᶜ.card : ℕ) : ℝ) ≤ |CAg| * lScale N ^ (1 : ℝ) * pLong β κ N :=
    hcard.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.rpow_nonneg hL0.le _)) (le_trans zero_le_one hp1))
  have hRQ : 0 ≤ |CAr| * lScale N ^ (1 : ℝ) * Q := by
    have := Real.rpow_nonneg hL0.le (1 : ℝ); positivity
  refine hcore.trans ?_
  calc 4 * ((𝒢₀ᶜ.card : ℕ) : ℝ) * (|CAr| * lScale N ^ (1 : ℝ) * Q)
      ≤ 4 * (|CAg| * lScale N ^ (1 : ℝ) * pLong β κ N) * (|CAr| * lScale N ^ (1 : ℝ) * Q) := by
        gcongr
    _ = 4 * |CAg| * |CAr| * (lScale N ^ (1 : ℝ) * lScale N ^ (1 : ℝ) * Q) * pLong β κ N := by
        ring
    _ ≤ 4 * |CAg| * |CAr| * (lScale N ^ (1 : ℝ) * lScale N ^ (1 : ℝ) * lScale N ^ (-3 : ℝ)) *
          pLong β κ N := by
        have := le_trans zero_le_one hp1
        gcongr
    _ = 4 * |CAg| * |CAr| * lScale N ^ (-(1 : ℝ)) * pLong β κ N := by
        rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; norm_num

end CoulombCutoff

module

public import CoulombCutoff.Long.S5Paths.VisitAux

/-!
# rev3 §5.7: the mesh cover of the two visit times (node B.5.11, tools for `ProofPaths`)

Tools for `visit_mesh_cover` of `Long/S5Paths/ProofPaths.lean` (rev3 L1985-2004): the triangle
inequality for `phaseDist` (`leafAux_phaseDist_triangle`), the relative reference position of two
marks moves at most at `K_Φ d(z, z')` (`leafAux_relpos_lip`), the number of naturals in a window
(`leafAux_card_window`), and the deterministic mesh cover with explicit hypotheses
(`leafAux_mesh_cover`): grid `h_1 = ρ/U` for the visit time of the tube of `i`, grid
`h_2 = ρ'/max(U, D_1)` for the visit time of the translated tube of `k`, dyadic level of the time
separation, and the count of the cells of `h_2` by the close-approach time (`hclose`).

Differs from the paper: the cells of `h_2` are selected by the reference positions of `i, k` at
the grid point (`|x_{n h_2}(z_i) - x_{n h_2}(z_k)| ≤ 2^ℓ R_0 ρ`) instead of "the cell meets the
sublevel set"; the level is the least `ℓ` with `|t - t'| ≤ 2^{ℓ+2} ρ/U`.  The constants are
explicit (`meshR0`, `meshK0`).

Main declarations: `leafAux_relpos_lip`, `leafAux_card_window`, `leafAux_mesh_cover`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Triangle inequality for `phaseDist`. -/
theorem leafAux_phaseDist_triangle (z z' z'' : Phase) :
    phaseDist z z'' ≤ phaseDist z z' + phaseDist z' z'' := by
  unfold phaseDist
  have h1 := norm_sub_le_norm_sub_add_norm_sub z.1 z'.1 z''.1
  have h2 := norm_sub_le_norm_sub_add_norm_sub z.2 z'.2 z''.2
  linarith

/-- `phaseDist` is nonnegative. -/
theorem leafAux_phaseDist_nonneg (z z' : Phase) : 0 ≤ phaseDist z z' :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

/-- `phaseDist` is symmetric. -/
theorem leafAux_phaseDist_comm (z z' : Phase) : phaseDist z z' = phaseDist z' z := by
  unfold phaseDist; rw [norm_sub_rev z.1, norm_sub_rev z.2]

/-- `‖A‖ ≤ ‖B‖ + ‖A - B‖`. -/
theorem leafAux_norm_le_add_sub {E : Type*} [SeminormedAddCommGroup E] (A B : E) :
    ‖A‖ ≤ ‖B‖ + ‖A - B‖ := by
  calc ‖A‖ = ‖B + (A - B)‖ := by congr 1; abel
    _ ≤ ‖B‖ + ‖A - B‖ := norm_add_le _ _

/-- **The relative reference position moves at the relative speed** (rev3 L1985-1990): if
`φ_{a+s,a}` is `K`-Lipschitz for `s ∈ [0, L_J]` and `x_s(z)` has derivative `v_s(z)`, then for
`s, s' ∈ [0, L_J]`, `|(x_s(z) - x_s(z')) - (x_{s'}(z) - x_{s'}(z'))| ≤ K d(z, z') |s - s'|`. -/
theorem leafAux_relpos_lip {φ : ℝ → ℝ → Phase → Phase} {a LJ K : ℝ}
    (hder : ∀ z : Phase, ∀ s : ℝ, HasDerivAt (fun s => refPos φ a s z) (refVel φ a s z) s)
    (hlip : ∀ s ∈ Set.Icc (0 : ℝ) LJ, ∀ z z' : Phase,
      ‖φ (a + s) a z - φ (a + s) a z'‖ ≤ K * ‖z - z'‖) (hK : 0 ≤ K)
    (z z' : Phase) {s s' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) LJ) (hs' : s' ∈ Set.Icc (0 : ℝ) LJ) :
    ‖(refPos φ a s z - refPos φ a s z') - (refPos φ a s' z - refPos φ a s' z')‖ ≤
      K * phaseDist z z' * |s - s'| := by
  have hb : ∀ r ∈ Set.Icc (0 : ℝ) LJ, ‖refVel φ a r z - refVel φ a r z'‖ ≤ K * phaseDist z z' := by
    intro r hr
    calc ‖refVel φ a r z - refVel φ a r z'‖ ≤ ‖φ (a + r) a z - φ (a + r) a z'‖ := by
          have := norm_snd_le (φ (a + r) a z - φ (a + r) a z')
          simpa [refVel] using this
      _ ≤ K * ‖z - z'‖ := hlip r hr z z'
      _ ≤ K * phaseDist z z' := mul_le_mul_of_nonneg_left (vacuum_norm_sub_le_phaseDist z z') hK
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fun s => refPos φ a s z - refPos φ a s z')
    (f' := fun s => refVel φ a s z - refVel φ a s z') (s := Set.Icc (0 : ℝ) LJ)
    (fun r _ => ((hder z r).sub (hder z' r)).hasDerivWithinAt) hb (convex_Icc 0 LJ) hs' hs
  simpa [Real.norm_eq_abs] using h

/-- **Naturals in a window**: a finite set of naturals within `w` of a real `c` has at most
`2w + 1` elements. -/
theorem leafAux_card_window (S : Finset ℕ) (c w : ℝ) (hw : 0 ≤ w)
    (h : ∀ m ∈ S, |(m : ℝ) - c| ≤ w) : (S.card : ℝ) ≤ 2 * w + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp; linarith
  · set m0 := S.min' hS with hm0
    have hsub : S ⊆ Finset.Icc m0 (m0 + ⌊2 * w⌋₊) := by
      intro m hm
      have h0 : m0 ≤ m := Finset.min'_le S m hm
      refine Finset.mem_Icc.2 ⟨h0, ?_⟩
      have hm' := h m hm
      have hm0' := h m0 (Finset.min'_mem S hS)
      have hle : ((m - m0 : ℕ) : ℝ) ≤ 2 * w := by
        rw [Nat.cast_sub h0]
        have a1 := le_abs_self ((m : ℝ) - c)
        have a2 := neg_abs_le ((m0 : ℝ) - c)
        linarith
      have := Nat.le_floor hle
      omega
    have hc : (Finset.Icc m0 (m0 + ⌊2 * w⌋₊)).card = ⌊2 * w⌋₊ + 1 := by
      rw [Nat.card_Icc]; omega
    have h1 : S.card ≤ ⌊2 * w⌋₊ + 1 := hc ▸ Finset.card_le_card hsub
    have h2 : ((⌊2 * w⌋₊ : ℕ) : ℝ) ≤ 2 * w := Nat.floor_le (by linarith)
    have h3 : (S.card : ℝ) ≤ ((⌊2 * w⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith

/-- The radius factor `R_0` of the selected cells of the mesh cover. -/
noncomputable def meshR0 (KΦ Cc : ℝ) : ℝ := (2 * Cc + KΦ * (Cc + 1)) + 2 * Cc + 5 * (KΦ * Cc)

/-- The constant of the mesh cover: the two radius factors `C_c + K_Φ C_c`, `2C_c + K_Φ(C_c+1)`
and the count factor `13 (K_c (R_0 + K_Φ) + 1)`. -/
noncomputable def meshK0 (KΦ Kc Cc : ℝ) : ℝ :=
  max (max (Cc + KΦ * Cc) (2 * Cc + KΦ * (Cc + 1))) (13 * (Kc * (meshR0 KΦ Cc + KΦ) + 1))

/-- **Count of the selected cells of `h_2`** (rev3 L1985-2004): the grid points `n h_2 ≤ L_J`
at which the reference positions of `i, k` are within `r₀` number at most
`K_c (r₀ + K_Φ D_1 h_2)/(D_1 h_2) + 1`: the cells `[n h_2, (n+1) h_2) ⊂ [0, L_J]` are disjoint and
lie in the sublevel set of radius `r₀ + K_Φ D_1 h_2`, of measure `≤ K_c (·)/D_1` (`hclose`); at most
one cell is not inside `[0, L_J]`. -/
theorem leafAux_cell_count {φ : ℝ → ℝ → Phase → Phase} {a LJ KΦ Kc h2 r₀ : ℝ} (zi zk : Phase)
    (hKΦ : 0 ≤ KΦ) (hKc : 0 ≤ Kc) (hh2 : 0 < h2) (hr₀ : 0 ≤ r₀) (hD1 : 0 < phaseDist zi zk)
    (hrel : ∀ s ∈ Set.Icc (0 : ℝ) LJ, ∀ s' ∈ Set.Icc (0 : ℝ) LJ,
      ‖(refPos φ a s zi - refPos φ a s zk) - (refPos φ a s' zi - refPos φ a s' zk)‖ ≤
        KΦ * phaseDist zi zk * |s - s'|)
    (hclose : ∀ r : ℝ, 0 ≤ r → volume {s ∈ Set.Icc (0 : ℝ) LJ |
        ‖refPos φ a s zi - refPos φ a s zk‖ ≤ r} ≤ ENNReal.ofReal (Kc * r / phaseDist zi zk))
    (Nn : ℕ) (hNn : ∀ n : ℕ, n ≤ Nn → (n : ℝ) * h2 ≤ LJ)
    (hNn' : ∀ n : ℕ, n < Nn → ((n : ℝ) + 1) * h2 ≤ LJ) :
    ((((Finset.range (Nn + 1)).filter fun n : ℕ =>
        ‖refPos φ a (n * h2) zi - refPos φ a (n * h2) zk‖ ≤ r₀).card : ℕ) : ℝ) * h2 ≤
      Kc * (r₀ + KΦ * phaseDist zi zk * h2) / phaseDist zi zk + h2 := by
  classical
  set D1 := phaseDist zi zk with hD1def
  set S := (Finset.range (Nn + 1)).filter fun n : ℕ =>
    ‖refPos φ a (n * h2) zi - refPos φ a (n * h2) zk‖ ≤ r₀ with hS
  set S' := S.filter fun n : ℕ => n < Nn with hS'
  have hsub : S ⊆ insert Nn S' := by
    intro n hn
    have hn' := Finset.mem_range.1 (Finset.mem_filter.1 hn).1
    rcases Nat.lt_or_ge n Nn with h | h
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hn, h⟩)
    · have : n = Nn := by omega
      rw [this]; exact Finset.mem_insert_self _ _
  have hcard : (S.card : ℝ) ≤ S'.card + 1 := by
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    exact_mod_cast this
  set r := r₀ + KΦ * D1 * h2 with hr
  have hr0 : 0 ≤ r := by positivity
  -- the cells of `S'` are disjoint and inside the sublevel set
  have hdisj : (↑S' : Set ℕ).PairwiseDisjoint
      (fun n : ℕ => Set.Ico ((n : ℝ) * h2) (((n : ℝ) + 1) * h2)) := by
    intro n _ n' _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro s hs hs'
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : ((n : ℝ) + 1) ≤ n' := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_right this hh2.le
      linarith [hs.2, hs'.1]
    · have : ((n' : ℝ) + 1) ≤ n := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_right this hh2.le
      linarith [hs'.2, hs.1]
  have hin : (⋃ n ∈ S', Set.Ico ((n : ℝ) * h2) (((n : ℝ) + 1) * h2)) ⊆
      {s ∈ Set.Icc (0 : ℝ) LJ | ‖refPos φ a s zi - refPos φ a s zk‖ ≤ r} := by
    intro s hs
    simp only [Set.mem_iUnion] at hs
    obtain ⟨n, hn, hsn⟩ := hs
    obtain ⟨hnS, hnN⟩ := Finset.mem_filter.1 hn
    have hn0 := (Finset.mem_filter.1 hnS).2
    have hnLJ := hNn n hnN.le
    have hn1 := hNn' n hnN
    have hs0 : s ∈ Set.Icc (0 : ℝ) LJ := ⟨le_trans (by positivity) hsn.1, by linarith [hsn.2]⟩
    have hn0' : (n : ℝ) * h2 ∈ Set.Icc (0 : ℝ) LJ := ⟨by positivity, hnLJ⟩
    refine ⟨hs0, ?_⟩
    have h1 := hrel s hs0 _ hn0'
    have habs : |s - n * h2| ≤ h2 := by
      rw [abs_le]; constructor <;> nlinarith [hsn.1, hsn.2]
    have h2' : KΦ * D1 * |s - n * h2| ≤ KΦ * D1 * h2 :=
      mul_le_mul_of_nonneg_left habs (by positivity)
    have := leafAux_norm_le_add_sub (refPos φ a s zi - refPos φ a s zk)
      (refPos φ a (n * h2) zi - refPos φ a (n * h2) zk)
    linarith
  have hvol := (measure_mono hin).trans (hclose r hr0)
  rw [measure_biUnion_finset hdisj (fun n _ => measurableSet_Ico)] at hvol
  have hsum : ∑ n ∈ S', volume (Set.Ico ((n : ℝ) * h2) (((n : ℝ) + 1) * h2)) =
      ENNReal.ofReal ((S'.card : ℝ) * h2) := by
    rw [Finset.sum_congr rfl (fun n _ => by
        rw [Real.volume_Ico, show ((n : ℝ) + 1) * h2 - n * h2 = h2 by ring]),
      Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  rw [hsum, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol
  nlinarith [hcard]

/-- The selection predicate of the mesh at level `ℓ` (rev3 L1985-2004): the grid pair `(m, n)`
(times `m h_1`, `n h_2`) has `|m h_1 - n h_2| ≤ (2^{ℓ+2} + 2) h_1`, for `ℓ ≥ 1` also
`|m h_1 - n h_2| ≥ 2^{ℓ-1} h_1`, and the reference positions of `i, k` at `n h_2` are within
`2^ℓ R_0 ρ`. -/
def meshSel (φ : ℝ → ℝ → Phase → Phase) (a : ℝ) (zi zk : Phase) (h1 h2 R0 ρ : ℝ) (ℓ : ℕ)
    (mn : ℕ × ℕ) : Prop :=
  |(mn.1 : ℝ) * h1 - mn.2 * h2| ≤ (2 ^ (ℓ + 2) + 2) * h1 ∧
  (1 ≤ ℓ → 2 ^ (ℓ - 1) * h1 ≤ |(mn.1 : ℝ) * h1 - mn.2 * h2|) ∧
  ‖refPos φ a (mn.2 * h2) zi - refPos φ a (mn.2 * h2) zk‖ ≤ 2 ^ ℓ * R0 * ρ

open Classical in
/-- The grid pairs `(m, n)`, `m ≤ M`, `n ≤ N'`, selected at level `ℓ`. -/
noncomputable def meshF (φ : ℝ → ℝ → Phase → Phase) (a : ℝ) (zi zk : Phase) (h1 h2 R0 ρ : ℝ)
    (Mm Nn ℓ : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (Mm + 1) ×ˢ Finset.range (Nn + 1)).filter (meshSel φ a zi zk h1 h2 R0 ρ ℓ)

/-- Membership in `meshF`. -/
theorem meshF_mem {φ : ℝ → ℝ → Phase → Phase} {a : ℝ} {zi zk : Phase} {h1 h2 R0 ρ : ℝ}
    {Mm Nn ℓ : ℕ} {mn : ℕ × ℕ} :
    mn ∈ meshF φ a zi zk h1 h2 R0 ρ Mm Nn ℓ ↔
      mn.1 ≤ Mm ∧ mn.2 ≤ Nn ∧ meshSel φ a zi zk h1 h2 R0 ρ ℓ mn := by
  classical
  simp only [meshF, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff,
    and_assoc]

/-- Grid points below `L_J`: `n ≤ ⌊L_J/h⌋` gives `n h ≤ L_J`. -/
theorem leafAux_grid {LJ h : ℝ} (hLJ : 0 ≤ LJ) (hh : 0 < h) (n : ℕ) (hn : n ≤ ⌊LJ / h⌋₊) :
    (n : ℝ) * h ≤ LJ := by
  have : (n : ℝ) ≤ LJ / h := le_trans (by exact_mod_cast hn) (Nat.floor_le (div_nonneg hLJ hh.le))
  rwa [le_div_iff₀ hh] at this

/-- **Count of the mesh at level `ℓ`** (rev3 L1985-2004): `#F_ℓ ≤ K 4^ℓ (ρ/ρ') M`.  The `n` are
counted by `leafAux_cell_count`, the `m` per `n` by `leafAux_card_window`. -/
theorem leafAux_mesh_card {φ : ℝ → ℝ → Phase → Phase} {a LJ KΦ Kc U ρ ρ' K R0 h1 h2 : ℝ}
    (zi zk : Phase)
    (hKΦ : 0 ≤ KΦ) (hKc : 0 ≤ Kc) (hU : 0 < U) (hρ' : 0 < ρ') (hρρ' : ρ' ≤ ρ)
    (hD1 : 0 < phaseDist zi zk) (hLJ : 0 ≤ LJ) (hR00 : 0 ≤ R0)
    (hK3 : 13 * (Kc * (R0 + KΦ) + 1) ≤ K)
    (hh1def : h1 = ρ / U) (hh2def : h2 = ρ' / max U (phaseDist zi zk))
    (hrel : ∀ s ∈ Set.Icc (0 : ℝ) LJ, ∀ s' ∈ Set.Icc (0 : ℝ) LJ,
      ‖(refPos φ a s zi - refPos φ a s zk) - (refPos φ a s' zi - refPos φ a s' zk)‖ ≤
        KΦ * phaseDist zi zk * |s - s'|)
    (hclose : ∀ r : ℝ, 0 ≤ r → volume {s ∈ Set.Icc (0 : ℝ) LJ |
        ‖refPos φ a s zi - refPos φ a s zk‖ ≤ r} ≤ ENNReal.ofReal (Kc * r / phaseDist zi zk))
    (ℓ : ℕ) :
    ((meshF φ a zi zk h1 h2 R0 ρ ⌊LJ / h1⌋₊ ⌊LJ / h2⌋₊ ℓ).card : ℝ) ≤
      K * 4 ^ ℓ * (ρ / ρ') * max 1 (U / phaseDist zi zk) := by
  classical
  set D1 := phaseDist zi zk with hD1def
  set Mx := max U D1 with hMx
  have hMx0 : 0 < Mx := lt_of_lt_of_le hU (le_max_left _ _)
  have hρ0 : 0 < ρ := lt_of_lt_of_le hρ' hρρ'
  have hh1 : 0 < h1 := by rw [hh1def]; exact div_pos hρ0 hU
  have hh2 : 0 < h2 := by rw [hh2def]; exact div_pos hρ' hMx0
  have hMh2 : Mx * h2 = ρ' := by rw [hh2def]; field_simp
  set Nn := ⌊LJ / h2⌋₊
  set F := meshF φ a zi zk h1 h2 R0 ρ ⌊LJ / h1⌋₊ Nn ℓ with hFdef
  set Nset := (Finset.range (Nn + 1)).filter fun n : ℕ =>
      ‖refPos φ a (n * h2) zi - refPos φ a (n * h2) zk‖ ≤ 2 ^ ℓ * R0 * ρ with hNsetdef
  have h2l : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
  -- the count of `n`
  have hN : (Nset.card : ℝ) ≤ Kc * (R0 + KΦ) * 2 ^ ℓ * ((ρ / ρ') * max 1 (U / D1)) + 1 := by
    have hc := leafAux_cell_count (φ := φ) (a := a) (LJ := LJ) zi zk hKΦ hKc hh2
      (r₀ := 2 ^ ℓ * R0 * ρ) (by positivity) hD1 hrel hclose Nn (leafAux_grid hLJ hh2)
      (fun n hn => by
        have := leafAux_grid hLJ hh2 (n + 1) hn
        push_cast at this; exact this)
    set c := (Nset.card : ℝ)
    have hM : max 1 (U / D1) = Mx / D1 := by
      rw [hMx, ← max_div_div_right hD1.le, div_self hD1.ne', max_comm]
    have hr : 2 ^ ℓ * R0 * ρ + KΦ * D1 * h2 ≤ (R0 + KΦ) * 2 ^ ℓ * ρ := by
      have hD1h2 : D1 * h2 ≤ ρ' := by
        rw [← hMh2]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hh2.le
      have : KΦ * D1 * h2 ≤ KΦ * (2 ^ ℓ * ρ) := by
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hKΦ
        nlinarith
      nlinarith
    have hkey : (c - 1) * ρ' ≤ Kc * ((R0 + KΦ) * 2 ^ ℓ * ρ) * (Mx / D1) := by
      have e1 : (c - 1) * ρ' = (c * h2 - h2) * D1 * (Mx / D1) := by
        rw [← hMh2]; field_simp
      rw [e1]
      have h3 : c * h2 - h2 ≤ Kc * ((R0 + KΦ) * 2 ^ ℓ * ρ) / D1 := by
        have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr hKc) hD1.le
        linarith
      have h4 : 0 ≤ Mx / D1 := by positivity
      calc (c * h2 - h2) * D1 * (Mx / D1) ≤ Kc * ((R0 + KΦ) * 2 ^ ℓ * ρ) / D1 * D1 * (Mx / D1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hD1.le) h4
        _ = Kc * ((R0 + KΦ) * 2 ^ ℓ * ρ) * (Mx / D1) := by field_simp
    rw [hM]
    have e2 : Kc * (R0 + KΦ) * 2 ^ ℓ * (ρ / ρ' * (Mx / D1)) =
        Kc * ((R0 + KΦ) * 2 ^ ℓ * ρ) * (Mx / D1) / ρ' := by field_simp
    rw [e2, ← sub_le_iff_le_add, le_div_iff₀ hρ']
    exact hkey
  -- the count of `m` per `n`
  have himg : F.image Prod.snd ⊆ Nset := by
    intro n hn
    obtain ⟨mn, hmn, rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨-, h2', hA⟩ := meshF_mem.1 hmn
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le h2'), hA.2.2⟩
  have hfib : ∀ n ∈ F.image Prod.snd,
      (((F.filter fun mn => mn.2 = n).card : ℕ) : ℝ) ≤ 13 * 2 ^ ℓ := by
    intro n _
    set Fn := F.filter fun mn => mn.2 = n
    have hinj : Set.InjOn Prod.fst (↑Fn : Set (ℕ × ℕ)) := by
      intro x hx y hy hxy
      have hx2 := (Finset.mem_filter.1 hx).2
      have hy2 := (Finset.mem_filter.1 hy).2
      exact Prod.ext hxy (hx2.trans hy2.symm)
    rw [← Finset.card_image_of_injOn hinj]
    have hw := leafAux_card_window (Fn.image Prod.fst) (n * h2 / h1) (2 ^ (ℓ + 2) + 2)
      (by positivity) (by
        intro m hm
        obtain ⟨mn, hmn, rfl⟩ := Finset.mem_image.1 hm
        obtain ⟨hmnF, hmn2⟩ := Finset.mem_filter.1 hmn
        obtain ⟨-, -, hA⟩ := meshF_mem.1 hmnF
        have hA1 := hA.1
        rw [hmn2] at hA1
        have e : (mn.1 : ℝ) - n * h2 / h1 = ((mn.1 : ℝ) * h1 - n * h2) / h1 := by
          field_simp
        rw [e, abs_div, abs_of_pos hh1, div_le_iff₀ hh1]
        exact hA1)
    have : (2 : ℝ) ^ (ℓ + 2) = 4 * 2 ^ ℓ := by rw [pow_add]; norm_num; ring
    rw [this] at hw
    linarith
  have hF1 : (F.card : ℝ) ≤ ((F.image Prod.snd).card : ℝ) * (13 * 2 ^ ℓ) := by
    rw [Finset.card_eq_sum_card_image Prod.snd F]
    push_cast
    have := Finset.sum_le_card_nsmul (F.image Prod.snd)
      (fun n => (((F.filter fun mn => mn.2 = n).card : ℕ) : ℝ)) (13 * 2 ^ ℓ) hfib
    rw [nsmul_eq_mul] at this
    exact this
  have hF2 : ((F.image Prod.snd).card : ℝ) ≤ (Nset.card : ℝ) := by
    exact_mod_cast Finset.card_le_card himg
  have hQ : 1 ≤ (ρ / ρ') * max 1 (U / D1) :=
    one_le_mul_of_one_le_of_one_le ((one_le_div hρ').2 hρρ') (le_max_left _ _)
  have h4 : (4 : ℝ) ^ ℓ = 2 ^ ℓ * 2 ^ ℓ := by rw [← mul_pow]; norm_num
  set Q := (ρ / ρ') * max 1 (U / D1)
  have hX : 0 ≤ Kc * (R0 + KΦ) := by positivity
  calc (F.card : ℝ) ≤ (Nset.card : ℝ) * (13 * 2 ^ ℓ) :=
        hF1.trans (mul_le_mul_of_nonneg_right hF2 (by positivity))
    _ ≤ (Kc * (R0 + KΦ) * 2 ^ ℓ * Q + 1) * (13 * 2 ^ ℓ) :=
        mul_le_mul_of_nonneg_right hN (by positivity)
    _ ≤ (13 * (Kc * (R0 + KΦ) + 1)) * 4 ^ ℓ * Q := by
        rw [h4]
        have : 1 ≤ 2 ^ ℓ * Q := one_le_mul_of_one_le_of_one_le h2l hQ
        nlinarith [mul_nonneg hX (by positivity : (0 : ℝ) ≤ 2 ^ ℓ * Q)]
    _ ≤ K * 4 ^ ℓ * Q := by
        have : 0 ≤ 4 ^ ℓ * Q := by positivity
        nlinarith
    _ = K * 4 ^ ℓ * (ρ / ρ') * max 1 (U / D1) := by ring

/-- **The level of a visit pair** (rev3 L1985-2004): for `t, t' ∈ [0, L_J]` and grid points
`m h_1 ≤ t < (m+1) h_1`, `n h_2 ≤ t' < (n+1) h_2` (`h_2 ≤ h_1`), the least `ℓ` with
`|t - t'| ≤ 2^{ℓ+2} h_1` is `≤ ⌈L_J/h_1⌉` and satisfies the first two clauses of `meshSel`. -/
theorem leafAux_mesh_level {LJ h1 h2 t t' : ℝ} {m n : ℕ} (hh1 : 0 < h1) (hh21 : h2 ≤ h1)
    (ht : t ∈ Set.Icc (0 : ℝ) LJ) (ht' : t' ∈ Set.Icc (0 : ℝ) LJ)
    (hm1 : (m : ℝ) * h1 ≤ t) (hm2 : t < ((m : ℝ) + 1) * h1)
    (hn1 : (n : ℝ) * h2 ≤ t') (hn2 : t' < ((n : ℝ) + 1) * h2) :
    ∃ ℓ : ℕ, ℓ ≤ ⌈LJ / h1⌉₊ ∧ |t - t'| ≤ 4 * 2 ^ ℓ * h1 ∧
      |(m : ℝ) * h1 - n * h2| ≤ (2 ^ (ℓ + 2) + 2) * h1 ∧
      (1 ≤ ℓ → 2 ^ (ℓ - 1) * h1 ≤ |(m : ℝ) * h1 - n * h2|) := by
  classical
  have hk : ((⌈LJ / h1⌉₊ : ℕ) : ℝ) ≤ 2 ^ (⌈LJ / h1⌉₊ + 2) := by
    have h1' : ((⌈LJ / h1⌉₊ : ℕ) : ℝ) < 2 ^ ⌈LJ / h1⌉₊ := by exact_mod_cast Nat.lt_two_pow_self
    have h2' : (2 : ℝ) ^ ⌈LJ / h1⌉₊ ≤ 2 ^ (⌈LJ / h1⌉₊ + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hLJ' : LJ ≤ (⌈LJ / h1⌉₊ : ℝ) * h1 := by
    rw [← div_le_iff₀ hh1]; exact Nat.le_ceil _
  have habs : |t - t'| ≤ LJ :=
    abs_sub_le_iff.2 ⟨by linarith [ht.2, ht'.1], by linarith [ht.1, ht'.2]⟩
  have hbig : |t - t'| ≤ 2 ^ (⌈LJ / h1⌉₊ + 2) * h1 := by nlinarith
  have hex : ∃ ℓ : ℕ, |t - t'| ≤ 2 ^ (ℓ + 2) * h1 := ⟨_, hbig⟩
  set ℓ := Nat.find hex with hℓ
  have hℓspec : |t - t'| ≤ 2 ^ (ℓ + 2) * h1 := Nat.find_spec hex
  have h4l : (2 : ℝ) ^ (ℓ + 2) = 4 * 2 ^ ℓ := by rw [pow_add]; norm_num; ring
  refine ⟨ℓ, Nat.find_min' hex hbig, by rw [← h4l]; exact hℓspec, ?_, ?_⟩
  · rw [abs_le] at hℓspec ⊢; constructor <;> linarith
  · intro hℓ1
    have hprev := Nat.find_min hex (show ℓ - 1 < ℓ by omega)
    have hpow : (2 : ℝ) ^ (ℓ - 1 + 2) = 4 * 2 ^ (ℓ - 1) := by rw [pow_add]; norm_num; ring
    rw [hpow, not_le] at hprev
    have h1l : (1 : ℝ) ≤ 2 ^ (ℓ - 1) := one_le_pow₀ (by norm_num)
    have hl1 : h1 ≤ 2 ^ (ℓ - 1) * h1 := le_mul_of_one_le_left hh1.le h1l
    rcases abs_cases (t - t') with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      rcases abs_cases ((m : ℝ) * h1 - n * h2) with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
      rw [ha] at hprev <;> rw [hb] <;> linarith

/-- **The radius at the tube of `i`** (rev3 L1985-1990): `|x_{m h_1}(z_j) - x_{m h_1}(z_i)| ≤
(C_c + K_Φ C_c) ρ` when `|x_t(z_j) - x_t(z_i)| ≤ C_c ρ`, `|t - m h_1| ≤ h_1 = ρ/U`,
`d(z_j, z_i) ≤ C_c U`. -/
theorem leafAux_mesh_radius_i {φ : ℝ → ℝ → Phase → Phase} {a LJ KΦ Cc U ρ h1 t s : ℝ}
    {zi zj : Phase} (hKΦ : 0 ≤ KΦ) (hUh1 : U * h1 = ρ)
    (hrel : ∀ s ∈ Set.Icc (0 : ℝ) LJ, ∀ s' ∈ Set.Icc (0 : ℝ) LJ,
      ‖(refPos φ a s zj - refPos φ a s zi) - (refPos φ a s' zj - refPos φ a s' zi)‖ ≤
        KΦ * phaseDist zj zi * |s - s'|)
    (hdji : phaseDist zj zi ≤ Cc * U) (hs : s ∈ Set.Icc (0 : ℝ) LJ) (ht : t ∈ Set.Icc (0 : ℝ) LJ)
    (hti : ‖refPos φ a t zj - refPos φ a t zi‖ ≤ Cc * ρ) (habs : |s - t| ≤ h1) :
    ‖refPos φ a s zj - refPos φ a s zi‖ ≤ (Cc + KΦ * Cc) * ρ := by
  have h1' := hrel s hs t ht
  have h3 : KΦ * phaseDist zj zi * |s - t| ≤ KΦ * Cc * ρ := by
    rw [← hUh1]
    calc KΦ * phaseDist zj zi * |s - t| ≤ KΦ * (Cc * U) * h1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdji hKΦ) habs (abs_nonneg _)
            (mul_nonneg hKΦ (le_trans (leafAux_phaseDist_nonneg zj zi) hdji))
      _ = KΦ * Cc * (U * h1) := by ring
  have := leafAux_norm_le_add_sub (refPos φ a s zj - refPos φ a s zi)
    (refPos φ a t zj - refPos φ a t zi)
  linarith

/-- **The radius at the translated tube of `k`** (rev3 L1985-1990): with `h_2 = ρ'/M_x`,
`M_x = max(U, D_1)`, `d(z_j, z_k) ≤ (C_c + 1) M_x`, `η h_2 ≤ ρ'`: from
`|x_{t'}(z_j) - x_{t'}(z_k) - e(t')| ≤ C_c ρ'` and `|s - t'| ≤ h_2`,
`|x_s(z_j) - x_s(z_k) - e(s)| ≤ (2 C_c + K_Φ (C_c + 1)) ρ'`. -/
theorem leafAux_mesh_radius_k {φ : ℝ → ℝ → Phase → Phase} {a LJ KΦ Cc Mx ρ' η h2 t s : ℝ}
    {zj zk : Phase} {ep : ℝ → Pos} (hKΦ : 0 ≤ KΦ) (hCc : 1 ≤ Cc) (hη : 0 ≤ η) (hMh2 : Mx * h2 = ρ')
    (hηh2 : η * h2 ≤ ρ')
    (hrel : ∀ s ∈ Set.Icc (0 : ℝ) LJ, ∀ s' ∈ Set.Icc (0 : ℝ) LJ,
      ‖(refPos φ a s zj - refPos φ a s zk) - (refPos φ a s' zj - refPos φ a s' zk)‖ ≤
        KΦ * phaseDist zj zk * |s - s'|)
    (hLip : ∀ s s', ‖ep s - ep s'‖ ≤ Cc * η * |s - s'|)
    (hdjk : phaseDist zj zk ≤ (Cc + 1) * Mx) (hs : s ∈ Set.Icc (0 : ℝ) LJ)
    (ht : t ∈ Set.Icc (0 : ℝ) LJ)
    (htk : ‖refPos φ a t zj - refPos φ a t zk - ep t‖ ≤ Cc * ρ') (habs : |s - t| ≤ h2) :
    ‖refPos φ a s zj - refPos φ a s zk - ep s‖ ≤ (2 * Cc + KΦ * (Cc + 1)) * ρ' := by
  have h1' := hrel s hs t ht
  have h3 : KΦ * phaseDist zj zk * |s - t| ≤ KΦ * (Cc + 1) * ρ' := by
    rw [← hMh2]
    calc KΦ * phaseDist zj zk * |s - t| ≤ KΦ * ((Cc + 1) * Mx) * h2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdjk hKΦ) habs (abs_nonneg _)
            (mul_nonneg hKΦ (le_trans (leafAux_phaseDist_nonneg zj zk) hdjk))
      _ = KΦ * (Cc + 1) * (Mx * h2) := by ring
  have h4 : ‖ep s - ep t‖ ≤ Cc * ρ' := by
    calc ‖ep s - ep t‖ ≤ Cc * η * |s - t| := hLip _ _
      _ ≤ Cc * η * h2 := mul_le_mul_of_nonneg_left habs (by positivity)
      _ ≤ Cc * ρ' := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hηh2 (by linarith)
  have e : refPos φ a s zj - refPos φ a s zk - ep s =
      (refPos φ a t zj - refPos φ a t zk - ep t) +
      ((refPos φ a s zj - refPos φ a s zk) - (refPos φ a t zj - refPos φ a t zk))
      - (ep s - ep t) := by abel
  rw [e]
  have := norm_sub_le ((refPos φ a t zj - refPos φ a t zk - ep t) +
      ((refPos φ a s zj - refPos φ a s zk) - (refPos φ a t zj - refPos φ a t zk))) (ep s - ep t)
  have := norm_add_le (refPos φ a t zj - refPos φ a t zk - ep t)
      ((refPos φ a s zj - refPos φ a s zk) - (refPos φ a t zj - refPos φ a t zk))
  linarith

/-- **The selection test at the grid point of `k`** (rev3 L1985-2004): if `z_j` is within
`(C_c + K_Φ C_c(4·2^ℓ + 1)) ρ` of `z_i` and within `(2C_c + K_Φ(C_c+1)) ρ'` of the translated `z_k`
at time `s`, and `|e(s)| ≤ C_c ρ`, `ρ' ≤ ρ`, then `|x_s(z_i) - x_s(z_k)| ≤ 2^ℓ R_0 ρ`. -/
theorem leafAux_mesh_sel {KΦ Cc ρ ρ' : ℝ} {ℓ : ℕ} {xi xj xk e : Pos} (hKΦ : 0 ≤ KΦ)
    (hCc : 1 ≤ Cc) (hρ0 : 0 < ρ) (hρρ' : ρ' ≤ ρ)
    (hA : ‖xj - xi‖ ≤ Cc * ρ + KΦ * Cc * (4 * 2 ^ ℓ + 1) * ρ)
    (hq : ‖xj - xk - e‖ ≤ (2 * Cc + KΦ * (Cc + 1)) * ρ') (hB : ‖e‖ ≤ Cc * ρ) :
    ‖xi - xk‖ ≤ 2 ^ ℓ * meshR0 KΦ Cc * ρ := by
  have h2l : (1 : ℝ) ≤ 2 ^ ℓ := one_le_pow₀ (by norm_num)
  have he : xi - xk = -(xj - xi) + (xj - xk - e) + e := by abel
  rw [he]
  have t1 := norm_add_le (-(xj - xi) + (xj - xk - e)) e
  have t2 := norm_add_le (-(xj - xi)) (xj - xk - e)
  rw [norm_neg] at t2
  have hρ'ρ : (2 * Cc + KΦ * (Cc + 1)) * ρ' ≤ (2 * Cc + KΦ * (Cc + 1)) * ρ :=
    mul_le_mul_of_nonneg_left hρρ' (by positivity)
  have hfin : Cc * ρ + KΦ * Cc * (4 * 2 ^ ℓ + 1) * ρ + (2 * Cc + KΦ * (Cc + 1)) * ρ + Cc * ρ ≤
      2 ^ ℓ * meshR0 KΦ Cc * ρ := by
    rw [meshR0]
    have : 0 ≤ (2 ^ ℓ - 1) * ρ := mul_nonneg (by linarith) hρ0.le
    nlinarith [mul_nonneg (mul_nonneg hKΦ (by linarith : (0 : ℝ) ≤ Cc)) this,
      mul_nonneg (by linarith : (0 : ℝ) ≤ Cc) this,
      mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Cc + KΦ * (Cc + 1)) this]
  linarith

/-- **The mesh cover of the two visit times, deterministic core** (rev3 L1985-2004; B.5.11):
the content of `VisitMeshCoverStatement` with the flow inputs as hypotheses (`hrel`: relative
positions move at `K_Φ d`; `hclose`: `visit_close_time`) and `ρ' ≤ ρ`, `η ≤ D_1`.  Informal
proof: `h_1 = ρ/U`, `h_2 = ρ'/max(U, D_1) ≤ h_1`; a visit pair `(t, t')` of `z_j` is covered by the
grid pair `(m, n) = (⌊t/h_1⌋, ⌊t'/h_2⌋)` at the least level `ℓ` with `|t - t'| ≤ 2^{ℓ+2} h_1`
(`leafAux_mesh_level`; radii `(C_c + K_Φ C_c) ρ` and `(2C_c + K_Φ(C_c+1)) ρ'`); the grid point
`n h_2` has `|x(z_i) - x(z_k)| ≤ 2^ℓ R_0 ρ` (`leafAux_mesh_sel`), and the mesh at level `ℓ` has
`≤ K 4^ℓ (ρ/ρ') M` points (`leafAux_mesh_card`). -/
theorem leafAux_mesh_cover {φ : ℝ → ℝ → Phase → Phase} {a LJ KΦ Kc Cc U ρ ρ' η K : ℝ}
    (zi zk : Phase) (ep : ℝ → Pos)
    (hKΦ : 0 ≤ KΦ) (hKc : 0 ≤ Kc) (hCc : 1 ≤ Cc) (hU : 0 < U) (hρ' : 0 < ρ') (hρρ' : ρ' ≤ ρ)
    (hη : 0 ≤ η) (hD1 : 0 < phaseDist zi zk) (hηD : η ≤ phaseDist zi zk) (hLJ : 0 ≤ LJ)
    (hK : meshK0 KΦ Kc Cc ≤ K)
    (hrel : ∀ z z' : Phase, ∀ s ∈ Set.Icc (0 : ℝ) LJ, ∀ s' ∈ Set.Icc (0 : ℝ) LJ,
      ‖(refPos φ a s z - refPos φ a s z') - (refPos φ a s' z - refPos φ a s' z')‖ ≤
        KΦ * phaseDist z z' * |s - s'|)
    (hclose : ∀ r : ℝ, 0 ≤ r → volume {s ∈ Set.Icc (0 : ℝ) LJ |
        ‖refPos φ a s zi - refPos φ a s zk‖ ≤ r} ≤ ENNReal.ofReal (Kc * r / phaseDist zi zk))
    (hep : ∀ s ∈ Set.Icc (0 : ℝ) LJ, ‖ep s‖ ≤ Cc * ρ)
    (hLip : ∀ s s', ‖ep s - ep s'‖ ≤ Cc * η * |s - s'|) :
    ∃ Lmax : ℕ, ∃ P : ℕ → Finset (ℝ × ℝ × Pos × Pos),
      (∀ ℓ : ℕ, ((P ℓ).card : ℝ) ≤ K * 4 ^ ℓ * (ρ / ρ') * max 1 (U / phaseDist zi zk)) ∧
      (∀ ℓ : ℕ, ∀ x ∈ P ℓ, x.1 ∈ Set.Icc (0 : ℝ) LJ ∧ x.2.1 ∈ Set.Icc (0 : ℝ) LJ ∧
        (1 ≤ ℓ → 2 ^ (ℓ - 1) * (ρ / U) ≤ |x.1 - x.2.1|)) ∧
      {zj | phaseDist zj zi ≤ Cc * U ∧
        (∃ s ∈ Set.Icc (0 : ℝ) LJ, ‖refPos φ a s zj - refPos φ a s zi‖ ≤ Cc * ρ) ∧
        ∃ s ∈ Set.Icc (0 : ℝ) LJ, ‖refPos φ a s zj - refPos φ a s zk - ep s‖ ≤ Cc * ρ'} ⊆
        ⋃ ℓ ∈ Finset.range Lmax, ⋃ x ∈ P ℓ,
          {z | phaseDist z zi ≤ Cc * U ∧ ‖refPos φ a x.1 z - x.2.2.1‖ ≤ K * ρ ∧
            ‖refPos φ a x.2.1 z - x.2.2.2‖ ≤ K * ρ'} := by
  classical
  set D1 := phaseDist zi zk with hD1def
  set Mx := max U D1 with hMx
  have hMx0 : 0 < Mx := lt_of_lt_of_le hU (le_max_left _ _)
  have hρ0 : 0 < ρ := lt_of_lt_of_le hρ' hρρ'
  set h1 := ρ / U with hh1def
  set h2 := ρ' / Mx with hh2def
  have hh1 : 0 < h1 := div_pos hρ0 hU
  have hh2 : 0 < h2 := div_pos hρ' hMx0
  have hh21 : h2 ≤ h1 := div_le_div₀ hρ0.le hρρ' hU (le_max_left _ _)
  have hUh1 : U * h1 = ρ := by rw [hh1def]; field_simp
  have hMh2 : Mx * h2 = ρ' := by rw [hh2def]; field_simp
  have hηh2 : η * h2 ≤ ρ' := by
    rw [← hMh2]; exact mul_le_mul_of_nonneg_right (hηD.trans (le_max_right _ _)) hh2.le
  set R0 := meshR0 KΦ Cc with hR0
  have hR00 : 0 ≤ R0 := by rw [hR0, meshR0]; positivity
  have hK1 : Cc + KΦ * Cc ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hK2 : 2 * Cc + KΦ * (Cc + 1) ≤ K :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hK3 : 13 * (Kc * (R0 + KΦ) + 1) ≤ K := le_trans (le_max_right _ _) hK
  let F : ℕ → Finset (ℕ × ℕ) := fun ℓ => meshF φ a zi zk h1 h2 R0 ρ ⌊LJ / h1⌋₊ ⌊LJ / h2⌋₊ ℓ
  let g : ℕ × ℕ → ℝ × ℝ × Pos × Pos := fun mn =>
    ((mn.1 : ℝ) * h1, (mn.2 : ℝ) * h2, refPos φ a (mn.1 * h1) zi,
      refPos φ a (mn.2 * h2) zk + ep (mn.2 * h2))
  refine ⟨⌈LJ / h1⌉₊ + 1, fun ℓ => (F ℓ).image g, fun ℓ => ?_, ?_, ?_⟩
  · have : (((F ℓ).image g).card : ℝ) ≤ (F ℓ).card := by exact_mod_cast Finset.card_image_le
    exact this.trans (leafAux_mesh_card zi zk hKΦ hKc hU hρ' hρρ' hD1 hLJ hR00 hK3 rfl rfl
      (fun s hs s' hs' => hrel zi zk s hs s' hs') hclose ℓ)
  · intro ℓ x hx
    obtain ⟨mn, hmn, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨hm, hn, hA⟩ := meshF_mem.1 hmn
    exact ⟨⟨by positivity, leafAux_grid hLJ hh1 _ hm⟩, ⟨by positivity, leafAux_grid hLJ hh2 _ hn⟩,
      hA.2.1⟩
  · rintro zj ⟨hzi, ⟨t, ht, hti⟩, ⟨t', ht', htk⟩⟩
    set m := ⌊t / h1⌋₊ with hm
    set n := ⌊t' / h2⌋₊ with hn
    have hm1 : (m : ℝ) * h1 ≤ t := by
      have := Nat.floor_le (div_nonneg ht.1 hh1.le); rwa [le_div_iff₀ hh1] at this
    have hm2 : t < ((m : ℝ) + 1) * h1 := by
      have := Nat.lt_floor_add_one (t / h1); rwa [div_lt_iff₀ hh1] at this
    have hn1 : (n : ℝ) * h2 ≤ t' := by
      have := Nat.floor_le (div_nonneg ht'.1 hh2.le); rwa [le_div_iff₀ hh2] at this
    have hn2 : t' < ((n : ℝ) + 1) * h2 := by
      have := Nat.lt_floor_add_one (t' / h2); rwa [div_lt_iff₀ hh2] at this
    have hmM : m ≤ ⌊LJ / h1⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_right ht.2 hh1.le)
    have hnN : n ≤ ⌊LJ / h2⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_right ht'.2 hh2.le)
    have hm0 : (m : ℝ) * h1 ∈ Set.Icc (0 : ℝ) LJ := ⟨by positivity, hm1.trans ht.2⟩
    have hn0 : (n : ℝ) * h2 ∈ Set.Icc (0 : ℝ) LJ := ⟨by positivity, hn1.trans ht'.2⟩
    obtain ⟨ℓ, hℓle, hℓt, hA1, hA2⟩ := leafAux_mesh_level hh1 hh21 ht ht' hm1 hm2 hn1 hn2
    have hdjk : phaseDist zj zk ≤ (Cc + 1) * Mx := by
      have := leafAux_phaseDist_triangle zj zi zk
      have a1 : Cc * U ≤ Cc * Mx := mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      have a2 : D1 ≤ Mx := le_max_right _ _
      nlinarith
    have hp := leafAux_mesh_radius_i hKΦ hUh1 (fun s hs s' hs' => hrel zj zi s hs s' hs') hzi hm0
      ht hti (by rw [abs_le]; constructor <;> linarith)
    have hq := leafAux_mesh_radius_k hKΦ hCc hη hMh2 hηh2
      (fun s hs s' hs' => hrel zj zk s hs s' hs') hLip hdjk hn0 ht' htk
      (by rw [abs_le]; constructor <;> linarith)
    have hsel : ‖refPos φ a (n * h2) zi - refPos φ a (n * h2) zk‖ ≤ 2 ^ ℓ * R0 * ρ := by
      have habs : |(n : ℝ) * h2 - t| ≤ (4 * 2 ^ ℓ + 1) * h1 := by
        rw [abs_le] at hℓt ⊢; constructor <;> linarith
      have hA : ‖refPos φ a (n * h2) zj - refPos φ a (n * h2) zi‖ ≤
          Cc * ρ + KΦ * Cc * (4 * 2 ^ ℓ + 1) * ρ := by
        have h1' := hrel zj zi _ hn0 t ht
        have h3 : KΦ * phaseDist zj zi * |(n : ℝ) * h2 - t| ≤ KΦ * Cc * (4 * 2 ^ ℓ + 1) * ρ := by
          rw [← hUh1]
          calc KΦ * phaseDist zj zi * |(n : ℝ) * h2 - t| ≤
                KΦ * (Cc * U) * ((4 * 2 ^ ℓ + 1) * h1) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hzi hKΦ) habs (abs_nonneg _) (by positivity)
            _ = KΦ * Cc * (4 * 2 ^ ℓ + 1) * (U * h1) := by ring
        have := leafAux_norm_le_add_sub (refPos φ a (n * h2) zj - refPos φ a (n * h2) zi)
          (refPos φ a t zj - refPos φ a t zi)
        linarith
      exact leafAux_mesh_sel hKΦ hCc hρ0 hρρ' hA hq (hep _ hn0)
    have hmem : (m, n) ∈ F ℓ := meshF_mem.2 ⟨hmM, hnN, hA1, hA2, hsel⟩
    simp only [Set.mem_iUnion]
    refine ⟨ℓ, Finset.mem_range.2 (by omega), g (m, n), Finset.mem_image_of_mem g hmem, hzi, ?_, ?_⟩
    · exact hp.trans (mul_le_mul_of_nonneg_right hK1 hρ0.le)
    · show ‖refPos φ a (n * h2) zj - (refPos φ a (n * h2) zk + ep (n * h2))‖ ≤ K * ρ'
      rw [← sub_sub]
      exact hq.trans (mul_le_mul_of_nonneg_right hK2 hρ'.le)

end CoulombCutoff

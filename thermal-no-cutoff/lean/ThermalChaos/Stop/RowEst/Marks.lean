module
public import ThermalChaos.Partition.Split
public import ThermalChaos.Stop.Defs
public import ThermalChaos.Setting.Equilibrium

/-! Gate E2b, block A, row estimate part (1), marks (RW1, RW2).  Proof file for the plan lemmas
`row1_marks_bound` and `row1_restriction_void` of `harness/blueprint/lean/StopProofs.lean`.
Generic lemmas below are stated for an arbitrary probability measure and a `KernelData` kernel. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set Finset
open scoped ENNReal

/-- Pointwise bounds of the double-centred kernel under `KernelData`: `-2b ≤ centered ≤ h + b`. -/
theorem centered_bounds_row {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v) (x y : α) :
    -2 * b ≤ centered ν h x y ∧ centered ν h x y ≤ h x y + b := by
  have hm0 : ∀ z, 0 ≤ rowMean ν h z := fun z => integral_nonneg (fun w => hh.nonneg z w)
  have hM0 : 0 ≤ ∫ z, rowMean ν h z ∂ν := integral_nonneg hm0
  have hM1 : ∫ z, rowMean ν h z ∂ν ≤ b := by
    have := integral_mono_of_nonneg (Filter.Eventually.of_forall hm0) (integrable_const (μ := ν) b)
      (Filter.Eventually.of_forall hh.rowBound)
    simpa using this
  have hx := hm0 x
  have hy := hm0 y
  have hx1 := hh.rowBound x
  have hy1 := hh.rowBound y
  have hn := hh.nonneg x y
  unfold centered
  constructor <;> linarith

/-- `centered` is symmetric under `KernelData` (`h` symmetric). -/
theorem centered_comm_row {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v) (x y : α) :
    centered ν h x y = centered ν h y x := by
  unfold centered
  rw [hh.symmetric x y]
  ring

/-- Upper bound of a partial row sum of centred values. -/
theorem sum_centered_le_row {α ι : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v)
    (x : α) (s : Finset ι) (ys : ι → α) :
    ∑ j ∈ s, centered ν h x (ys j) ≤ ∑ j ∈ s, h x (ys j) + (s.card : ℝ) * b := by
  have := Finset.sum_le_sum (fun j (_ : j ∈ s) => (centered_bounds_row ν h b v hh x (ys j)).2)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at this
  exact this

/-- Lower bound of a partial row sum of centred values. -/
theorem sum_centered_ge_row {α ι : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v)
    (x : α) (s : Finset ι) (ys : ι → α) :
    -2 * b * (s.card : ℝ) ≤ ∑ j ∈ s, centered ν h x (ys j) := by
  have := Finset.sum_le_sum (fun j (_ : j ∈ s) => (centered_bounds_row ν h b v hh x (ys j)).1)
  rw [Finset.sum_const, nsmul_eq_mul] at this
  linarith

/-- Counting: `#{i < k} ≤ k` as a real sum of indicators. -/
theorem sum_indicator_lt_le (N k : ℕ) :
    ∑ i : Fin N, (if (i : ℕ) < k then (1 : ℝ) else 0) ≤ k := by
  rw [Finset.sum_boole]
  have h1 : (Finset.univ.filter fun i : Fin N => (i : ℕ) < k).card ≤ k := by
    have := Finset.card_le_card_of_injOn (fun i : Fin N => (i : ℕ))
      (s := Finset.univ.filter fun i : Fin N => (i : ℕ) < k) (t := Finset.range k)
      (by
        intro i hi
        simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and, Set.mem_setOf_eq] at hi
        simp [hi])
      (fun i _ j _ hij => Fin.ext hij)
    simpa using this
  exact_mod_cast h1

/-- Core bound for `row1_marks_bound`: with all row sums at most `100` and `b ≤ 1`, the marked
sum is at most `110 k` in absolute value. -/
theorem marks_row_bound {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v) (hb : b ≤ 1) {N : ℕ} (hN : 1 ≤ N)
    (X : Fin N → α) (k : ℕ)
    (hrow : ∀ i : Fin N, q N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), h (X i) (X j) ≤ 100) :
    |q N * ∑ i : Fin N, if (i : ℕ) < k then ∑ j ∈ Finset.Ioi i, centered ν h (X i) (X j) else 0|
      ≤ 110 * k := by
  have hqN : 0 ≤ q N := by unfold q; positivity
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hqcard : q N * (N : ℝ) = 1 := by
    unfold q
    field_simp
  have hloc : ∀ i : Fin N,
      q N * (if (i : ℕ) < k then ∑ j ∈ Finset.Ioi i, centered ν h (X i) (X j) else 0)
        ≤ (100 + b) * (if (i : ℕ) < k then (1 : ℝ) else 0) ∧
      -2 * b * (if (i : ℕ) < k then (1 : ℝ) else 0)
        ≤ q N * (if (i : ℕ) < k then ∑ j ∈ Finset.Ioi i, centered ν h (X i) (X j) else 0) := by
    intro i
    by_cases hi : (i : ℕ) < k
    · simp only [hi, if_true, mul_one]
      have hU := sum_centered_le_row ν h b v hh (X i) (Finset.Ioi i) X
      have hL := sum_centered_ge_row ν h b v hh (X i) (Finset.Ioi i) X
      have hsub : ∑ j ∈ Finset.Ioi i, h (X i) (X j)
          ≤ ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), h (X i) (X j) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          simp only [Finset.mem_Ioi] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hj.ne'
        · intro j _ _
          exact hh.nonneg _ _
      have hcard : ((Finset.Ioi i).card : ℝ) ≤ N := by
        have := Finset.card_le_univ (Finset.Ioi i)
        simp only [Fintype.card_fin] at this
        exact_mod_cast this
      have hqc : q N * ((Finset.Ioi i).card : ℝ) ≤ 1 := by
        calc q N * ((Finset.Ioi i).card : ℝ) ≤ q N * N := mul_le_mul_of_nonneg_left hcard hqN
          _ = 1 := hqcard
      have hb0 := hh.b_nonneg
      have e1 : q N * ∑ j ∈ Finset.Ioi i, h (X i) (X j) ≤ 100 :=
        le_trans (mul_le_mul_of_nonneg_left hsub hqN) (hrow i)
      have e2 : (q N * ((Finset.Ioi i).card : ℝ)) * b ≤ b := mul_le_of_le_one_left hb0 hqc
      have hUq := mul_le_mul_of_nonneg_left hU hqN
      have hLq := mul_le_mul_of_nonneg_left hL hqN
      constructor
      · have hUp : q N * ∑ j ∈ Finset.Ioi i, centered ν h (X i) (X j) ≤ 100 + b := by
          have hexp : q N * (∑ j ∈ Finset.Ioi i, h (X i) (X j) + ((Finset.Ioi i).card : ℝ) * b)
              = q N * ∑ j ∈ Finset.Ioi i, h (X i) (X j) + (q N * ((Finset.Ioi i).card : ℝ)) * b := by
            ring
          linarith
        linarith
      · have hx : -2 * b ≤ q N * (-2 * b * ((Finset.Ioi i).card : ℝ)) := by
          nlinarith [mul_nonneg hb0 (sub_nonneg.2 hqc)]
        linarith
    · simp only [hi, if_false, mul_zero]
      simp
  have hsumU := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => (hloc i).1)
  have hsumL := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => (hloc i).2)
  simp only [← Finset.mul_sum] at hsumU hsumL
  have hK := sum_indicator_lt_le N k
  have hK0 : 0 ≤ ∑ i : Fin N, (if (i : ℕ) < k then (1 : ℝ) else 0) :=
    Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hb0 := hh.b_nonneg
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hb) hK0]
  · nlinarith [mul_le_mul_of_nonneg_right (show 100 + b ≤ 101 by linarith) hK0]

/-- RW1 (Correction, haikuC68 2026-12-24: the constant 110 needs `b ≤ 1`, i.e. `a ≤ a₁(g, Cρ)`;
the statement is quantified accordingly, as in the corrected plan). Marked row sums: deleting the
first `k` positions costs at most `110 k` on `{R ≤ 100}`. -/
theorem row1_marks_bound (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ a₁ : ℝ, 0 < a₁ ∧ a₁ < 1/16 ∧ ∀ a : ℝ, 0 < a → a ≤ a₁ → ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ,
      probabilityDensity g Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (k : ℕ) (X : Fin N → Position g), Rval g a X ≤ 100 →
        |q N * ∑ i : Fin N, if (i : ℕ) < k then ∑ j ∈ Finset.Ioi i,
            centered (mu g ρ) (fun x y : Position g => hKernel g a N (x.val - y.val)) (X i) (X j)
          else 0| ≤ 110 * k := by
  obtain ⟨C, hC, hdat⟩ := hKernel_data g hg Cρ hCρ
  refine ⟨min (1/32) (1/(C+1)), lt_min (by norm_num) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun a ha ha₁ => ?_⟩
  have ha' : a < 1/16 := lt_of_le_of_lt (ha₁.trans (min_le_left _ _)) (by norm_num)
  have ha₂ : a ≤ 1/(C+1) := ha₁.trans (min_le_right _ _)
  obtain ⟨N₀, hN₀⟩ := hdat a ha ha'
  refine ⟨N₀, fun ρ hρ N hN hN2 k X hR => ?_⟩
  have := mu_probability g Cρ ρ hρ
  have hKD := hN₀ N hN hN2 ρ hρ
  have hb : C * a^2 ≤ 1 := by
    have h1 : a * (C+1) ≤ 1 := (le_div_iff₀ (by positivity)).1 ha₂
    have h2 : a^2 ≤ a := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hC.le]
  have hrow : ∀ i : Fin N, q N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
      (fun x y : Position g => hKernel g a N (x.val - y.val)) (X i) (X j) ≤ 100 :=
    fun i => (le_ciSup (Set.finite_range (rowSum g a X)).bddAbove i).trans hR
  exact marks_row_bound (mu g ρ) _ (C * a^2) (C * a) hKD hb (by omega) X k hrow
/-- Tail restriction, generic form: for a tail array `Y` whose row sums (among the tail) are
at most `100`, `b ≤ 1` and `|lam| ≤ 8β`, every `z_m = 2 lam q N Σ_{i<m} centred` is at most
`1 + 1616 β`. -/
theorem restriction_tail_row {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v) (hb : b ≤ 1)
    {N n : ℕ} (hn : n ≤ N) (lam β : ℝ) (hβ : 0 < β) (hlam : |lam| ≤ 8 * β) (Y : Fin n → α)
    (hYrow : ∀ m : Fin n, q N * ∑ i ∈ Finset.Iio m, h (Y m) (Y i) ≤ 100) (m : Fin n) :
    2 * lam * q N * ∑ i ∈ Finset.Iio m, centered ν h (Y i) (Y m) ≤ 1 + 1616 * β := by
  have hqN : 0 ≤ q N := by unfold q; positivity
  have hb0 := hh.b_nonneg
  have hc : ∑ i ∈ Finset.Iio m, centered ν h (Y i) (Y m)
      = ∑ i ∈ Finset.Iio m, centered ν h (Y m) (Y i) :=
    Finset.sum_congr rfl (fun i _ => centered_comm_row ν h b v hh _ _)
  rw [hc]
  have hU := sum_centered_le_row ν h b v hh (Y m) (Finset.Iio m) Y
  have hL := sum_centered_ge_row ν h b v hh (Y m) (Finset.Iio m) Y
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (Fin.pos m).trans_le hn
  have hcard : ((Finset.Iio m).card : ℝ) ≤ N := by
    have hc1 : (Finset.Iio m).card ≤ n := by
      have := Finset.card_le_univ (Finset.Iio m)
      simpa using this
    have hn' : ((Finset.Iio m).card : ℝ) ≤ n := by exact_mod_cast hc1
    have hn'' : (n : ℝ) ≤ N := by exact_mod_cast hn
    linarith
  have hqc : q N * ((Finset.Iio m).card : ℝ) ≤ 1 := by
    have hqcard : q N * (N : ℝ) = 1 := by
      unfold q
      exact inv_mul_cancel₀ hNpos.ne'
    calc q N * ((Finset.Iio m).card : ℝ) ≤ q N * N := mul_le_mul_of_nonneg_left hcard hqN
      _ = 1 := hqcard
  have hTU : q N * ∑ i ∈ Finset.Iio m, centered ν h (Y m) (Y i) ≤ 100 + b := by
    have hexp : q N * (∑ i ∈ Finset.Iio m, h (Y m) (Y i) + ((Finset.Iio m).card : ℝ) * b)
        = q N * ∑ i ∈ Finset.Iio m, h (Y m) (Y i) + (q N * ((Finset.Iio m).card : ℝ)) * b := by ring
    have e2 : (q N * ((Finset.Iio m).card : ℝ)) * b ≤ b := mul_le_of_le_one_left hb0 hqc
    have := mul_le_mul_of_nonneg_left hU hqN
    linarith [hYrow m]
  have hTL : -2 * b ≤ q N * ∑ i ∈ Finset.Iio m, centered ν h (Y m) (Y i) := by
    have := mul_le_mul_of_nonneg_left hL hqN
    nlinarith [mul_nonneg hb0 (sub_nonneg.2 hqc)]
  have hz : 2 * lam * q N * ∑ i ∈ Finset.Iio m, centered ν h (Y m) (Y i)
      = 2 * lam * (q N * ∑ i ∈ Finset.Iio m, centered ν h (Y m) (Y i)) := by ring
  rw [hz]
  have hlam' := abs_le.1 hlam
  rcases le_total 0 lam with hl | hl
  · have h2 : 2 * lam ≤ 16 * β := by linarith [hlam'.2]
    have h3 := mul_le_mul_of_nonneg_left hTU (by linarith : (0:ℝ) ≤ 2 * lam)
    have h4 := mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ 100 + b)
    have h5 := mul_le_mul_of_nonneg_left hb (by linarith : (0:ℝ) ≤ 16 * β)
    nlinarith
  · have h2 : 2 * lam ≤ 0 := by linarith
    have h3 := mul_le_mul_of_nonpos_left hTL h2
    have h6 : (-lam) * b ≤ 8 * β * 1 := mul_le_mul (by linarith) hb hb0 (by linarith)
    nlinarith

/-- Sum over an injective image of indices is at most the sum over the complement of one index. -/
theorem sum_comp_le_filter {N n : ℕ} (f : Fin N → ℝ) (hnn : ∀ j, 0 ≤ f j) (e : Fin n → Fin N)
    (he : Function.Injective e) (s : Finset (Fin n)) (m : Fin n) (hmem : ∀ i ∈ s, e i ≠ e m) :
    ∑ i ∈ s, f (e i) ≤ ∑ j ∈ Finset.univ.filter (fun j => j ≠ e m), f j := by
  have himg : ∑ j ∈ s.image e, f j = ∑ i ∈ s, f (e i) :=
    Finset.sum_image (fun x _ y _ hxy => he hxy)
  rw [← himg]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmem i hi
  · intro j _ _
    exact hnn j

/-- RW2 (Correction, haikuC68 2026-12-24, as the corrected plan: `b ≤ 1` needs `a ≤ a₁(g, Cρ)`).
On `{R ≤ 100}` and `|lam| ≤ 8β` the tail array lies in the restricted event with `Λ = 1 + 1616 β`. -/
theorem row1_restriction_void (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ)
    (β : ℝ) (hβ : 0 < β) :
    ∃ a₁ : ℝ, 0 < a₁ ∧ a₁ < 1/16 ∧ ∀ a : ℝ, 0 < a → a ≤ a₁ → ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (k : ℕ) (hk : k ≤ N) (X : Fin N → Position g), Rval g a X ≤ 100 → ∀ lam : ℝ, |lam| ≤ 8 * β →
        (fun i : Fin (N - k) => X ⟨k + i.1, by have := i.2; omega⟩) ∈
          restrictedEvent (mu g ρ) (fun x y : Position g => hKernel g a N (x.val - y.val)) N lam
            (1 + 1616 * β) (N - k) := by
  obtain ⟨C, hC, hdat⟩ := hKernel_data g hg Cρ hCρ
  refine ⟨min (1/32) (1/(C+1)), lt_min (by norm_num) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun a ha ha₁ => ?_⟩
  have ha' : a < 1/16 := lt_of_le_of_lt (ha₁.trans (min_le_left _ _)) (by norm_num)
  have ha₂ : a ≤ 1/(C+1) := ha₁.trans (min_le_right _ _)
  obtain ⟨N₀, hN₀⟩ := hdat a ha ha'
  refine ⟨N₀, fun ρ hρ N hN hN2 k hk X hR lam hlam => ?_⟩
  have := mu_probability g Cρ ρ hρ
  have hKD := hN₀ N hN hN2 ρ hρ
  have hb : C * a^2 ≤ 1 := by
    have h1 : a * (C+1) ≤ 1 := (le_div_iff₀ (by positivity)).1 ha₂
    have h2 : a^2 ≤ a := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hC.le]
  have hqN : 0 ≤ q N := by unfold q; positivity
  have hrowX : ∀ i : Fin N, q N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
      (fun x y : Position g => hKernel g a N (x.val - y.val)) (X i) (X j) ≤ 100 :=
    fun i => (le_ciSup (Set.finite_range (rowSum g a X)).bddAbove i).trans hR
  have hnn := hKD.nonneg
  simp only [restrictedEvent, Set.mem_setOf_eq, zStep]
  intro m
  refine restriction_tail_row (mu g ρ) _ (C * a^2) (C * a) hKD hb (by omega) lam β hβ hlam
    (fun i : Fin (N - k) => X ⟨k + i.1, by have := i.2; omega⟩) ?_ m
  intro m'
  have hinj : Function.Injective (fun i : Fin (N - k) => (⟨k + i.1, by have := i.2; omega⟩ : Fin N)) := by
    intro x y hxy
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hxy))
  have hmem : ∀ i ∈ Finset.Iio m', (fun i : Fin (N - k) => (⟨k + i.1, by have := i.2; omega⟩ : Fin N)) i ≠
      (fun i : Fin (N - k) => (⟨k + i.1, by have := i.2; omega⟩ : Fin N)) m' := by
    intro i hi heq
    have h1' : i < m' := Finset.mem_Iio.1 hi
    have h1 : (i : ℕ) < (m' : ℕ) := h1'
    have h2 := congrArg Fin.val heq
    dsimp only at h2
    omega
  have hsub := sum_comp_le_filter (fun j => (fun x y : Position g => hKernel g a N (x.val - y.val))
      (X ⟨k + m'.1, by have := m'.2; omega⟩) (X j)) (fun j => hnn _ _)
    (fun i : Fin (N - k) => (⟨k + i.1, by have := i.2; omega⟩ : Fin N)) hinj (Finset.Iio m') m' hmem
  calc q N * ∑ i ∈ Finset.Iio m', (fun x y : Position g => hKernel g a N (x.val - y.val))
          (X ⟨k + m'.1, by have := m'.2; omega⟩) (X ⟨k + i.1, by have := i.2; omega⟩)
      ≤ q N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ (⟨k + m'.1, by have := m'.2; omega⟩ : Fin N)),
        (fun x y : Position g => hKernel g a N (x.val - y.val))
          (X ⟨k + m'.1, by have := m'.2; omega⟩) (X j) :=
        mul_le_mul_of_nonneg_left hsub hqN
    _ ≤ 100 := hrowX (⟨k + m'.1, by have := m'.2; omega⟩ : Fin N)

end ThermalChaos.StopProofs

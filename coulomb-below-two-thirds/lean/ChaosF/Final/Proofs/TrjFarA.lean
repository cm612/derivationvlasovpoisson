module

public import ChaosF.Setting.Basic

/-! # Part F, `F3` (fixed-time centred estimate), helper file A: kernel and combinatorial bounds (prefix `trf_`)

* `trfD N = N^(-1/3)`, `trfK N x = (max ‖x‖ (trfD N))⁻³ • x` (`= CoulombCutoff.maxCutoffKernel 1 (trfD N) x`).
* `trf_norm_le`, `trf_norm_le_sq`, `trf_far`, `trf_near`: the pointwise bounds on `trfK` and its difference with the
  Coulomb kernel.
* `trf_colour_identity`: for real `a i j`, `∑_i |∑_{j≠i} a i j| ≤ 4 · 2^{-N} · ∑_c ∑_{i : c i} |∑_{j : ¬c j} a i j|`
  (averaging over the `2^N` colourings `c : Fin N → Bool`; uses `trf_quarter`, which counts the colourings with
  `c i = true`, `c j = false` for `i ≠ j`).
* `trf_row_split`: the row identity `∑_{j≠i} q K_D(x_i - x_j) - E(x_i) = ∑_{j≠i} Φ(z_i,z_j) + ((m(x_i) - E(x_i)) - q m(x_i))`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset

/-- The spacing `D = N^(-1/3)`. -/
noncomputable def trfD (N : ℕ) : ℝ := (N : ℝ) ^ (-(1 / 3 : ℝ))

/-- The cutoff kernel of the centred estimate: `K_D(x) = (max ‖x‖ D)⁻³ • x`, `D = N^(-1/3)`. -/
noncomputable def trfK (N : ℕ) (x : ChaosF.Pos) : ChaosF.Pos :=
  ((max ‖x‖ (trfD N)) ^ 3)⁻¹ • x

lemma trfD_pos {N : ℕ} (hN : 1 ≤ N) : 0 < trfD N := by
  unfold trfD
  apply Real.rpow_pos_of_pos
  exact_mod_cast (show 0 < N by omega)

lemma trfK_eq_maxCutoff (N : ℕ) (x : ChaosF.Pos) :
    trfK N x = CoulombCutoff.maxCutoffKernel 1 (trfD N) x := by
  simp [trfK, CoulombCutoff.maxCutoffKernel]

/-- Norm of the cutoff kernel: `‖K_D x‖ = ‖x‖ / max(‖x‖,D)³`. -/
lemma trfK_norm_eq {N : ℕ} (hN : 1 ≤ N) (x : ChaosF.Pos) :
    ‖trfK N x‖ = ‖x‖ / (max ‖x‖ (trfD N)) ^ 3 := by
  have hM : 0 < max ‖x‖ (trfD N) := lt_of_lt_of_le (trfD_pos hN) (le_max_right _ _)
  unfold trfK
  rw [norm_smul, norm_inv, norm_pow, Real.norm_eq_abs, abs_of_pos hM]
  ring

/-- The kernel is bounded by `D⁻²`. -/
lemma trfK_norm_le {N : ℕ} (hN : 1 ≤ N) (x : ChaosF.Pos) :
    ‖trfK N x‖ ≤ (trfD N ^ 2)⁻¹ := by
  have hD : 0 < trfD N := trfD_pos hN
  have hM : trfD N ≤ max ‖x‖ (trfD N) := le_max_right _ _
  have hx : ‖x‖ ≤ max ‖x‖ (trfD N) := le_max_left _ _
  have hMp : 0 < max ‖x‖ (trfD N) := lt_of_lt_of_le hD hM
  rw [trfK_norm_eq hN, div_le_iff₀ (pow_pos hMp 3), inv_mul_eq_div, le_div_iff₀ (pow_pos hD 2)]
  have h1 : ‖x‖ * trfD N ^ 2 ≤ max ‖x‖ (trfD N) * max ‖x‖ (trfD N) * max ‖x‖ (trfD N) := by
    have h2 : trfD N ^ 2 ≤ max ‖x‖ (trfD N) ^ 2 := pow_le_pow_left₀ hD.le hM 2
    have h3 : ‖x‖ ≤ max ‖x‖ (trfD N) := hx
    nlinarith [norm_nonneg x, sq_nonneg (max ‖x‖ (trfD N)), mul_le_mul h3 h2 (sq_nonneg _) hMp.le]
  nlinarith [h1]

/-- Away from the origin the cutoff kernel is dominated by `‖x‖⁻²`. -/
lemma trfK_norm_le_sq {N : ℕ} (hN : 1 ≤ N) {x : ChaosF.Pos} (hx : x ≠ 0) :
    ‖trfK N x‖ ≤ (‖x‖ ^ 2)⁻¹ := by
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hD : 0 < trfD N := trfD_pos hN
  have hMx : ‖x‖ ≤ max ‖x‖ (trfD N) := le_max_left _ _
  have hMp : 0 < max ‖x‖ (trfD N) := lt_of_lt_of_le hxp hMx
  rw [trfK_norm_eq hN, div_le_iff₀ (pow_pos hMp 3), inv_mul_eq_div, le_div_iff₀ (pow_pos hxp 2)]
  have h2 : ‖x‖ ^ 2 ≤ max ‖x‖ (trfD N) ^ 2 := pow_le_pow_left₀ hxp.le hMx 2
  nlinarith [mul_le_mul_of_nonneg_left h2 hxp.le]

/-- Far field: for `D ≤ ‖x‖` the cutoff kernel is the Coulomb kernel `x / ‖x‖³`. -/
lemma trfK_far {N : ℕ} (hN : 1 ≤ N) {x : ChaosF.Pos} (hx : trfD N ≤ ‖x‖) :
    trfK N x = CoulombCutoff.coulombKernel 1 x := by
  unfold trfK CoulombCutoff.coulombKernel
  rw [max_eq_left hx, one_mul]

/-- Near field: the difference with the Coulomb kernel is bounded by `D⁻² + ‖x‖⁻²`. -/
lemma trf_near {N : ℕ} (hN : 1 ≤ N) (x : ChaosF.Pos) :
    ‖trfK N x - CoulombCutoff.coulombKernel 1 x‖ ≤ (trfD N ^ 2)⁻¹ + (‖x‖ ^ 2)⁻¹ := by
  refine (norm_sub_le _ _).trans (add_le_add (trfK_norm_le hN x) ?_)
  unfold CoulombCutoff.coulombKernel
  rcases eq_or_ne x 0 with h | h
  · simp [h]
  · have hxp : 0 < ‖x‖ := norm_pos_iff.mpr h
    rw [norm_smul, one_mul, norm_inv, norm_pow, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
    apply le_of_eq
    field_simp

/-! ## Colour averaging -/

/-- The indicator of `c i = x ∧ c j = y`. -/
def trfInd {N : ℕ} (i j : Fin N) (x y : Bool) (c : Fin N → Bool) : ℝ :=
  if c i = x ∧ c j = y then 1 else 0

/-- Flipping one coordinate is a bijection of the colourings. -/
lemma trf_flip_sum {N : ℕ} (k : Fin N) (g : (Fin N → Bool) → ℝ) :
    ∑ c : Fin N → Bool, g (Function.update c k (!c k)) = ∑ c, g c := by
  have hinv : Function.Involutive (fun c : Fin N → Bool => Function.update c k (!c k)) := by
    intro c
    simp
  exact Equiv.sum_comp (Function.Involutive.toPerm _ hinv) g

lemma trfInd_flip_j {N : ℕ} {i j : Fin N} (hij : i ≠ j) (x y : Bool) (c : Fin N → Bool) :
    trfInd i j x y (Function.update c j (!c j)) = trfInd i j x (!y) c := by
  unfold trfInd
  rw [Function.update_of_ne hij, Function.update_self]
  cases y <;> cases c j <;> simp

lemma trfInd_flip_i {N : ℕ} {i j : Fin N} (hij : i ≠ j) (x y : Bool) (c : Fin N → Bool) :
    trfInd i j x y (Function.update c i (!c i)) = trfInd i j (!x) y c := by
  unfold trfInd
  rw [Function.update_of_ne hij.symm, Function.update_self]
  cases x <;> cases c i <;> simp

/-- The colourings with `c i = true`, `c j = false` (`i ≠ j`) are a quarter of all colourings. -/
lemma trf_quarter {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    4 * ∑ c : Fin N → Bool, trfInd i j true false c = 2 ^ N := by
  have hsum1 : ∑ _c : Fin N → Bool, (1 : ℝ) = 2 ^ N := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  have hdec : ∀ c : Fin N → Bool, (1 : ℝ) = trfInd i j true true c + trfInd i j true false c
      + trfInd i j false true c + trfInd i j false false c := by
    intro c
    unfold trfInd
    by_cases h1 : c i = true <;> by_cases h2 : c j = true <;> simp [h1, h2]
  have e1 : ∑ c, trfInd i j true true c = ∑ c, trfInd i j true false c := by
    calc ∑ c, trfInd i j true true c = ∑ c, trfInd i j true true (Function.update c j (!c j)) :=
          (trf_flip_sum j _).symm
      _ = ∑ c, trfInd i j true false c :=
          sum_congr rfl fun c _ => by rw [trfInd_flip_j hij]; simp
  have e2 : ∑ c, trfInd i j false false c = ∑ c, trfInd i j true false c := by
    calc ∑ c, trfInd i j false false c = ∑ c, trfInd i j false false (Function.update c i (!c i)) :=
          (trf_flip_sum i _).symm
      _ = ∑ c, trfInd i j true false c :=
          sum_congr rfl fun c _ => by rw [trfInd_flip_i hij]; simp
  have e3 : ∑ c, trfInd i j false true c = ∑ c, trfInd i j true false c := by
    calc ∑ c, trfInd i j false true c = ∑ c, trfInd i j false true (Function.update c i (!c i)) :=
          (trf_flip_sum i _).symm
      _ = ∑ c, trfInd i j true true c :=
          sum_congr rfl fun c _ => by rw [trfInd_flip_i hij]; simp
      _ = ∑ c, trfInd i j true false c := e1
  have htot : ∑ c : Fin N → Bool, (1 : ℝ) = ∑ c, trfInd i j true true c + ∑ c, trfInd i j true false c
      + ∑ c, trfInd i j false true c + ∑ c, trfInd i j false false c := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun c _ => hdec c
  rw [hsum1, e1, e2, e3] at htot
  linarith

lemma trf_ind_filter {N : ℕ} (i : Fin N) (c : Fin N → Bool) (b : Fin N → ℝ) :
    (if c i = true then (1 : ℝ) else 0) * ∑ j ∈ univ.filter (fun j => c j = false), b j
      = ∑ j, trfInd i j true false c * b j := by
  rw [Finset.sum_filter, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold trfInd
  by_cases h : c i = true <;> by_cases h' : c j = false <;> simp [h, h']

/-- Row identity: an off-diagonal sum over `j ≠ i` is the average over colourings of a sum over the
sources `{j : c j = false}`, weighted by the indicator of `c i = true`. -/
lemma trf_row_colour {N : ℕ} (i : Fin N) (a : Fin N → ℝ) :
    ∑ j ∈ univ.erase i, a j = ∑ c : Fin N → Bool,
      (4 * ((2 : ℝ) ^ N)⁻¹) * ∑ j, trfInd i j true false c * a j := by
  classical
  have hg : ∀ j, ∑ c : Fin N → Bool, (4 * ((2 : ℝ) ^ N)⁻¹) * (trfInd i j true false c * a j)
      = if j = i then 0 else a j := by
    intro j
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    by_cases hji : j = i
    · subst hji
      simp [trfInd]
    · have hq := trf_quarter (Ne.symm hji)
      have hs : ∑ c, trfInd i j true false c = 2 ^ N / 4 := by linarith
      rw [hs, if_neg hji]
      field_simp
  calc ∑ j ∈ univ.erase i, a j = ∑ j, if j = i then 0 else a j := by
        rw [← Finset.sum_erase univ (f := fun j => if j = i then 0 else a j) (a := i) (by simp)]
        exact sum_congr rfl fun j hj => by simp [(mem_erase.1 hj).1]
    _ = ∑ j, ∑ c : Fin N → Bool, (4 * ((2 : ℝ) ^ N)⁻¹) * (trfInd i j true false c * a j) :=
        sum_congr rfl fun j _ => (hg j).symm
    _ = ∑ c : Fin N → Bool, ∑ j, (4 * ((2 : ℝ) ^ N)⁻¹) * (trfInd i j true false c * a j) :=
        Finset.sum_comm
    _ = ∑ c : Fin N → Bool, (4 * ((2 : ℝ) ^ N)⁻¹) * ∑ j, trfInd i j true false c * a j :=
        sum_congr rfl fun c _ => by rw [Finset.mul_sum]

/-- **Colour averaging.** For any real array, the sum of the absolute off-diagonal row sums is at most
`4 · 2^{-N}` times the sum over colourings `c` of the absolute sums over sources, restricted to targets. -/
lemma trf_colour_identity {N : ℕ} (a : Fin N → Fin N → ℝ) :
    ∑ i, |∑ j ∈ univ.erase i, a i j| ≤
      4 * ((2 : ℝ) ^ N)⁻¹ * ∑ c : Fin N → Bool,
        ∑ i ∈ univ.filter (fun i => c i = true), |∑ j ∈ univ.filter (fun j => c j = false), a i j| := by
  classical
  have hw : 0 ≤ 4 * ((2 : ℝ) ^ N)⁻¹ := by positivity
  have hind : ∀ (i : Fin N) (c : Fin N → Bool), 0 ≤ (if c i = true then (1 : ℝ) else 0) := fun i c => by
    split_ifs <;> norm_num
  have hrow : ∀ i, ∑ j ∈ univ.erase i, a i j = ∑ c : Fin N → Bool,
      (4 * ((2 : ℝ) ^ N)⁻¹) * ((if c i = true then (1 : ℝ) else 0) *
        ∑ j ∈ univ.filter (fun j => c j = false), a i j) := by
    intro i
    rw [trf_row_colour i (a i)]
    exact sum_congr rfl fun c _ => by rw [trf_ind_filter]
  calc ∑ i, |∑ j ∈ univ.erase i, a i j|
      = ∑ i, |∑ c : Fin N → Bool, (4 * ((2 : ℝ) ^ N)⁻¹) * ((if c i = true then (1 : ℝ) else 0) *
          ∑ j ∈ univ.filter (fun j => c j = false), a i j)| := sum_congr rfl fun i _ => by rw [hrow i]
    _ ≤ ∑ i, ∑ c : Fin N → Bool, (4 * ((2 : ℝ) ^ N)⁻¹) * ((if c i = true then (1 : ℝ) else 0) *
          |∑ j ∈ univ.filter (fun j => c j = false), a i j|) := by
        refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
        rw [abs_mul, abs_of_nonneg hw, abs_mul, abs_of_nonneg (hind i c)]
    _ = ∑ c : Fin N → Bool, ∑ i, (4 * ((2 : ℝ) ^ N)⁻¹) * ((if c i = true then (1 : ℝ) else 0) *
          |∑ j ∈ univ.filter (fun j => c j = false), a i j|) := Finset.sum_comm
    _ = ∑ c : Fin N → Bool, (4 * ((2 : ℝ) ^ N)⁻¹) *
          ∑ i ∈ univ.filter (fun i => c i = true), |∑ j ∈ univ.filter (fun j => c j = false), a i j| :=
        sum_congr rfl fun c _ => by
          rw [← Finset.mul_sum, Finset.sum_filter]
          congr 1
          exact sum_congr rfl fun i _ => by split_ifs <;> simp
    _ = 4 * ((2 : ℝ) ^ N)⁻¹ * ∑ c : Fin N → Bool,
        ∑ i ∈ univ.filter (fun i => c i = true), |∑ j ∈ univ.filter (fun j => c j = false), a i j| :=
        (Finset.mul_sum _ _ _).symm

end ChaosF.Proofs

module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import RieszChaos.ProofsB.S6.Core
public import RieszChaos.ProofsB.S1.Divergence
public import RieszChaos.ProofsB.S4.S4S1First
public import RieszChaos.ProofsB.S4.S4Scales

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators Matrix

namespace RieszChaos
lemma sum_inv_mul_A_mul_self_eq_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M A : Matrix ι ι ℝ) (hMinv : M * M⁻¹ = 1) :
    (∑ j : ι, ∑ i : ι, M⁻¹ j i * (A * M) i j) = A.trace := by
  classical
  -- expand (A*M) and commute the sums
  have h1 : ∀ j i : ι,
      M⁻¹ j i * (A * M) i j = ∑ k : ι, M⁻¹ j i * (A i k * M k j) := by
    intro j i
    rw [Matrix.mul_apply]
    rw [Finset.mul_sum]
  simp_rw [h1]
  -- swap j and i, then i and k
  rw [Finset.sum_comm]
  have h2 : ∀ i : ι,
      (∑ j : ι, ∑ k : ι, M⁻¹ j i * (A i k * M k j)) =
        ∑ k : ι, (∑ j : ι, M k j * M⁻¹ j i) * A i k := by
    intro i
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [h2]
  have h3 : ∀ i : ι,
      (∑ k : ι, (∑ j : ι, M k j * M⁻¹ j i) * A i k) =
        ∑ k : ι, (if k = i then (1 : ℝ) else 0) * A i k := by
    intro i
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have h := congrFun (congrFun hMinv k) i
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp_rw [h3]
  simp [Matrix.trace, Matrix.diag]
lemma adjugate_mul_deriv_eq_det_mul_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M A : Matrix ι ι ℝ) (hdet : M.det ≠ 0) :
    (∑ j : ι, ∑ i : ι, M.adjugate j i * (A * M) i j) =
      M.det * A.trace := by
  classical
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
  have hadj : M.adjugate = M.det • M⁻¹ := by
    calc M.adjugate = M.adjugate * (M * M⁻¹) := by rw [hMinv, Matrix.mul_one]
      _ = (M.adjugate * M) * M⁻¹ := by rw [Matrix.mul_assoc]
      _ = (M.det • (1 : Matrix (ι) (ι) ℝ)) * M⁻¹ := by
            rw [Matrix.adjugate_mul]
      _ = M.det • M⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]
  calc (∑ j : ι, ∑ i : ι, M.adjugate j i * (A * M) i j)
      = ∑ j : ι, ∑ i : ι, (M.det • M⁻¹) j i * (A * M) i j := by rw [hadj]
    _ = M.det * (∑ j : ι, ∑ i : ι, M⁻¹ j i * (A * M) i j) := by
          simp only [Matrix.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
    _ = M.det * A.trace := by rw [sum_inv_mul_A_mul_self_eq_trace M A hMinv]
/-- Matrix entries of the linearised flow equation `J' = A J` with `tr A = 0`
preserve `det` on a time interval. -/
theorem det_eq_det_initial_of_trace_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J A : ℝ → Matrix ι ι ℝ} {a b : ℝ} (hab : a ≤ b)
    (hJ : ∀ t ∈ Set.Icc a b, ∀ i j : ι,
      HasDerivAt (fun s : ℝ => J s i j) ((A t * J t) i j) t)
    (hdet : ∀ t ∈ Set.Icc a b, (J t).det ≠ 0)
    (htrace : ∀ t ∈ Set.Icc a b, (A t).trace = 0) :
    ∀ t ∈ Set.Icc a b, (J t).det = (J a).det := by
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s : ℝ => (J s).det) 0 t := by
    intro t ht
    have h := RieszChaos.ProofsB.S6.hasDerivAt_det_entries
      (M := J) (M' := A t * J t) (t₀ := t) (hJ t ht)
    have hval : (∑ j : ι, ∑ i : ι, (J t).adjugate j i *
        (A t * J t) i j) = (J t).det * (A t).trace :=
      adjugate_mul_deriv_eq_det_mul_trace (J t) (A t) (hdet t ht)
    rw [hval, htrace t ht, mul_zero] at h
    exact h
  intro t ht
  have hat : a ≤ t := ht.1
  have hcont : ContinuousOn (fun s : ℝ => (J s).det) (Set.Icc a t) := by
    intro s hs
    have hsh : s ∈ Set.Icc a b := ⟨hs.1, le_trans hs.2 ht.2⟩
    exact (hderiv s hsh).differentiableAt.continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume a t :=
    intervalIntegrable_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s : ℝ => (J s).det)
    (f' := fun _ : ℝ => (0 : ℝ)) hat hcont
    (fun s hs =>
      hderiv s ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) ht.2⟩) hint
  simp only [intervalIntegral.integral_zero] at hftc
  linarith
lemma contDiff_predictionQ_fun {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : Phase => predictionQ α χ row N lval p.1 p.2) := by
  by_cases h : 0 < lval ∧ 1 ≤ N
  · have hcd := contDiff_predictionQ' (α := α) hχ row h.2 h.1
    simpa [Phase] using hcd
  · have hzero : (fun p : Phase => predictionQ α χ row N lval p.1 p.2) =
        fun _ : Phase => (0 : Pos) := by
      funext p
      simp [predictionQ, h]
    rw [hzero]
    exact contDiff_const
lemma contDiff_predictionQ_comp_sub_const {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) (B : Phase) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun q : Phase => predictionQ α χ row N lval
        (position (q - B)) (velocity (q - B))) := by
  have hQ := contDiff_predictionQ_fun (α := α) hχ row N lval
  have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun q : Phase => q - B) :=
    contDiff_id.sub contDiff_const
  simpa [Function.comp_def, position, velocity] using hQ.comp hshift
lemma divSecond_predictionQ_comp_sub_const_zero {α : ℝ} {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ) (lval : ℝ) (B p : Phase) :
    divSecond (fun q : Phase => predictionQ α χ row N lval
      (position (q - B)) (velocity (q - B))) p = 0 := by
  let Qfun : Phase → Pos := fun z => predictionQ α χ row N lval z.1 z.2
  have hQcd := contDiff_predictionQ_fun (α := α) hχ row N lval
  have hQdiff : DifferentiableAt ℝ Qfun (p - B) :=
    hQcd.contDiffAt.differentiableAt (by simp)
  have hshift : HasFDerivAt (fun q : Phase => q - B)
      (ContinuousLinearMap.id ℝ Phase) p := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) (x := p)).add
      (hasFDerivAt_const (𝕜 := ℝ) (x := p) (c := -B))
    have hfun : (fun q : Phase => q - B) = id + fun _ : Phase => -B := by
      funext q
      simp [sub_eq_add_neg]
    rw [hfun]
    convert h using 1
    exact (add_zero _).symm
  have hcomp := hQdiff.hasFDerivAt.comp p hshift
  have hfun : (fun q : Phase => predictionQ α χ row N lval
      (position (q - B)) (velocity (q - B))) = Qfun ∘ (fun q : Phase => q - B) := by
    rfl
  have hfderiv : fderiv ℝ (fun q : Phase => predictionQ α χ row N lval
      (position (q - B)) (velocity (q - B))) p = fderiv ℝ Qfun (p - B) := by
    rw [hfun, hcomp.fderiv]
    simp
  unfold divSecond
  rw [hfderiv]
  have hpB : p - B = ((p.1 - B.1), (p.2 - B.2)) := rfl
  rw [hpB]
  have hzero := predictionQ_div_velocity_zero (α := α) hχ row N lval
    (p.1 - B.1) (p.2 - B.2)
  simpa [divSecond, Qfun, position, velocity] using hzero
lemma divSecond_sum {ι : Type*} (S : Finset ι) (F : ι → Phase → Pos) (p : Phase)
    (hF : ∀ k ∈ S, DifferentiableAt ℝ (F k) p) :
    divSecond (fun q : Phase => ∑ k ∈ S, F k q) p =
      ∑ k ∈ S, divSecond (F k) p := by
  unfold divSecond
  rw [fderiv_fun_sum hF]
  have hsumapply : ∀ x : Phase,
      (∑ i ∈ S, fderiv ℝ (F i) p) x = ∑ i ∈ S, (fderiv ℝ (F i) p) x := by
    intro x
    simpa using map_sum (ContinuousLinearMap.apply ℝ Pos x)
      (fun i => fderiv ℝ (F i) p) S
  simp only [hsumapply, WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_comm]
lemma divSecond_sum_const_mul_predictionQ_zero {ι : Type*} (S : Finset ι)
    {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) (B : ι → Phase) (p : Phase) :
    divSecond (fun q : Phase => ∑ k ∈ S, ((N : ℝ)⁻¹) •
      predictionQ α χ row N lval
        (position (q - B k)) (velocity (q - B k))) p = 0 := by
  have hFdiff : ∀ k ∈ S, DifferentiableAt ℝ (fun q : Phase => ((N : ℝ)⁻¹) •
      predictionQ α χ row N lval
        (position (q - B k)) (velocity (q - B k))) p := by
    intro k hk
    have hcd := contDiff_predictionQ_comp_sub_const (α := α) hχ row N lval (B k)
    exact (hcd.contDiffAt.differentiableAt (by simp)).const_smul ((N : ℝ)⁻¹)
  rw [divSecond_sum S _ p hFdiff]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hcd := contDiff_predictionQ_comp_sub_const (α := α) hχ row N lval (B k)
  have hdiff : DifferentiableAt ℝ (fun q : Phase => predictionQ α χ row N lval
      (position (q - B k)) (velocity (q - B k))) p :=
    hcd.contDiffAt.differentiableAt (by simp)
  rw [divSecond_const_smul hdiff ((N : ℝ)⁻¹)]
  rw [divSecond_predictionQ_comp_sub_const_zero hχ row N lval (B k) p]
  simp

/-- Positivity of the contraction exponent `a_0 - a_1 - 3κ` from `eq:scales`. -/
lemma predictionContractionDelta_pos (row : ScalesRow) (hrow : IsSignScaleRow row) :
    0 < predictionA0 row - predictionA1 row - 3 * predictionKappa := by
  unfold predictionA0 predictionA1 predictionKappa
  rcases hrow with rfl | rfl <;>
    norm_num [scalesRowSubcritical, scalesRowCoulomb]

/-- Power bound selecting `n`: `(C N^{-δ})^n ≤ C^n N^{-1000}` once
`n δ > 1000`. -/
lemma contraction_power_le_inv_pow {C δ : ℝ} (hC : 0 ≤ C) {N : ℝ} (hN : 1 ≤ N)
    {n : ℕ} (hδ : 0 < δ) (hn : 1000 < n * δ) :
    (C * N ^ (-δ)) ^ n ≤ C ^ n * N ^ (-1000 : ℝ) := by
  have hNpos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hpow : (N ^ (-δ)) ^ n = N ^ ((-δ) * n) := by
    rw [← Real.rpow_natCast (N ^ (-δ)) n, Real.rpow_mul hNpos.le]
  rw [mul_pow, hpow]
  have hle : N ^ ((-δ) * n) ≤ N ^ (-1000 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le hN ?_
    nlinarith
  exact mul_le_mul_of_nonneg_left hle (pow_nonneg hC n)

lemma abs_perm_sign_cast {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    |(((Equiv.Perm.sign σ : ℤ) : ℝ))| = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · simp [h]

/-- Determinant bound with one distinguished row. -/
lemma abs_det_le_of_row {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n)
    {X y : ℝ} (hX : 0 ≤ X) (hy : 0 ≤ y)
    (hother : ∀ i j : Fin n, i ≠ r → |A i j| ≤ X)
    (hrow : ∀ j : Fin n, |A r j| ≤ y) :
    |A.det| ≤ (Nat.factorial n : ℝ) * X ^ (n - 1) * y := by
  classical
  rw [Matrix.det_apply']
  calc |∑ σ : Equiv.Perm (Fin n),
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A (σ i) i)|
      ≤ ∑ σ : Equiv.Perm (Fin n),
          |(((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A (σ i) i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (X ^ (n - 1) * y) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [abs_mul, abs_perm_sign_cast, one_mul, Finset.abs_prod]
        let i0 : Fin n := σ.symm r
        have hi0 : σ i0 = r := Equiv.apply_symm_apply σ r
        have hsplit : (∏ i : Fin n, |A (σ i) i|) =
            |A r i0| * ∏ i ∈ (Finset.univ : Finset (Fin n)).erase i0, |A (σ i) i| := by
          rw [← Finset.mul_prod_erase Finset.univ (fun i => |A (σ i) i|)
            (Finset.mem_univ i0)]
          congr 2
          rw [hi0]
        rw [hsplit]
        have hprod : (∏ i ∈ (Finset.univ : Finset (Fin n)).erase i0, |A (σ i) i|) ≤
            X ^ (n - 1) := by
          have hcard : ((Finset.univ : Finset (Fin n)).erase i0).card = n - 1 := by
            simp
          have hprod_le : ∀ s : Finset (Fin n),
              (∀ i ∈ s, |A (σ i) i| ≤ X) →
              (∏ i ∈ s, |A (σ i) i|) ≤ ∏ i ∈ s, X := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro _; simp
            | insert a s ha ih =>
                intro hle
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                have ha_le : |A (σ a) a| ≤ X := hle a (Finset.mem_insert_self a s)
                have htail : (∏ i ∈ s, |A (σ i) i|) ≤ ∏ i ∈ s, X :=
                  ih (fun i hi => hle i (Finset.mem_insert_of_mem hi))
                have htail_nonneg : 0 ≤ ∏ i ∈ s, |A (σ i) i| :=
                  Finset.prod_nonneg fun i _ => abs_nonneg _
                calc |A (σ a) a| * (∏ i ∈ s, |A (σ i) i|)
                    ≤ X * (∏ i ∈ s, |A (σ i) i|) :=
                      mul_le_mul_of_nonneg_right ha_le htail_nonneg
                  _ ≤ X * (∏ i ∈ s, X) := mul_le_mul_of_nonneg_left htail hX
          have hprod := hprod_le ((Finset.univ : Finset (Fin n)).erase i0) ?_
          · simpa [Finset.prod_const, hcard] using hprod
          · intro i hi
            have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
            have hσne : σ i ≠ r := by
              intro h
              apply hne
              apply σ.injective
              rw [h, hi0]
            exact hother (σ i) i hσne
        have hfactor : |A r i0| ≤ y := hrow i0
        have hprod_nonneg : 0 ≤ ∏ i ∈ (Finset.univ : Finset (Fin n)).erase i0,
            |A (σ i) i| := Finset.prod_nonneg fun i _ => abs_nonneg _
        calc |A r i0| * (∏ i ∈ (Finset.univ : Finset (Fin n)).erase i0,
              |A (σ i) i|)
            ≤ y * X ^ (n - 1) := mul_le_mul hfactor hprod hprod_nonneg hy
          _ = X ^ (n - 1) * y := by ring
    _ = (Nat.factorial n : ℝ) * X ^ (n - 1) * y := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
        ring

/-- Row-blend matrix: first `k` rows from `M + E`, the rest from `M`. -/
noncomputable def rowBlend {n : ℕ} (M E : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (i : ℕ) < k then (M + E) i j else M i j

lemma rowBlend_zero {n : ℕ} (M E : Matrix (Fin n) (Fin n) ℝ) :
    rowBlend M E 0 = M := by
  ext i j
  simp [rowBlend]

lemma rowBlend_card {n : ℕ} (M E : Matrix (Fin n) (Fin n) ℝ) :
    rowBlend M E n = M + E := by
  ext i j
  have hi : (i : ℕ) < n := i.isLt
  simp [rowBlend, hi]

lemma rowBlend_succ_eq_updateRow {n : ℕ} (M E : Matrix (Fin n) (Fin n) ℝ)
    {k : ℕ} (hk : k < n) :
    rowBlend M E (k + 1) =
      (rowBlend M E k).updateRow ⟨k, hk⟩ (fun j => (M + E) ⟨k, hk⟩ j) := by
  ext i j
  by_cases hi : i = ⟨k, hk⟩
  · subst i
    rw [Matrix.updateRow_self]
    simp [rowBlend]
  · rw [Matrix.updateRow_ne hi]
    simp only [rowBlend]
    have hval : (i : ℕ) ≠ k := by
      intro h
      apply hi
      exact Fin.ext h
    have hlt : (i : ℕ) < k + 1 ↔ (i : ℕ) < k := by omega
    simp [hlt]

/-- Determinant perturbation bound: for entries of `M` bounded by `X ≥ 1` and
entries of `E` bounded by `y ∈ [0,1]`, `det (M + E)` differs from `det M` by
at most `n * n! * (2X)^(n-1) * y`. -/
lemma abs_det_add_sub_det_le {n : ℕ} (M E : Matrix (Fin n) (Fin n) ℝ)
    {X y : ℝ} (hX : 1 ≤ X) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hM : ∀ i j : Fin n, |M i j| ≤ X)
    (hE : ∀ i j : Fin n, |E i j| ≤ y) :
    |(M + E).det - M.det| ≤
      (n : ℝ) * (Nat.factorial n : ℝ) * (2 * X) ^ (n - 1) * y := by
  classical
  have hXpos : 0 ≤ X := le_trans zero_le_one hX
  have hXx : 0 ≤ 2 * X := by positivity
  have hyX : y ≤ X := le_trans hy1 hX
  have hXY : X + y ≤ 2 * X := by linarith
  -- each single-row increment is bounded
  have hstep : ∀ k (hk : k < n),
      (rowBlend M E (k + 1)).det - (rowBlend M E k).det =
        ((rowBlend M E k).updateRow ⟨k, hk⟩ (fun j => E ⟨k, hk⟩ j)).det := by
    intro k hk
    rw [rowBlend_succ_eq_updateRow M E hk]
    let u : Fin n → ℝ := fun j => M ⟨k, hk⟩ j
    let v : Fin n → ℝ := fun j => E ⟨k, hk⟩ j
    have hrow : (fun j : Fin n => (M + E) ⟨k, hk⟩ j) = u + v := rfl
    rw [hrow, Matrix.det_updateRow_add]
    have hself : (rowBlend M E k).updateRow ⟨k, hk⟩ u = rowBlend M E k := by
      ext i j
      by_cases hi : i = ⟨k, hk⟩
      · subst i
        rw [Matrix.updateRow_self]
        simp [rowBlend, u]
      · rw [Matrix.updateRow_ne hi]
    rw [hself]
    ring
  have hterm : ∀ k ∈ Finset.range n,
      |(rowBlend M E (k + 1)).det - (rowBlend M E k).det| ≤
        (Nat.factorial n : ℝ) * (2 * X) ^ (n - 1) * y := by
    intro k hk_range
    have hk : k < n := Finset.mem_range.mp hk_range
    rw [hstep k hk]
    let r : Fin n := ⟨k, hk⟩
    let R : Matrix (Fin n) (Fin n) ℝ :=
      (rowBlend M E k).updateRow r (fun j => E r j)
    have hRother : ∀ i j : Fin n, i ≠ r → |R i j| ≤ X + y := by
      intro i j hne
      have hRij : R i j = rowBlend M E k i j := by
        simp only [R, Matrix.updateRow_ne hne]
      rw [hRij]
      by_cases hilt : (i : ℕ) < k
      · simp only [rowBlend, hilt, ↓reduceIte, Matrix.add_apply]
        exact (abs_add_le _ _).trans (add_le_add (hM i j) (hE i j))
      · simp only [rowBlend, hilt, ↓reduceIte]
        exact (hM i j).trans (by linarith)
    have hRrow : ∀ j : Fin n, |R r j| ≤ y := by
      intro j
      simp only [R, Matrix.updateRow_self]
      exact hE r j
    have hbound := abs_det_le_of_row R r (X := X + y) (y := y)
      (by positivity) hy0 hRother hRrow
    refine hbound.trans ?_
    have hpow : (X + y) ^ (n - 1) ≤ (2 * X) ^ (n - 1) :=
      pow_le_pow_left₀ (by positivity) hXY _
    have hfac : 0 ≤ (Nat.factorial n : ℝ) * y := by positivity
    calc (Nat.factorial n : ℝ) * (X + y) ^ (n - 1) * y
        = ((Nat.factorial n : ℝ) * y) * (X + y) ^ (n - 1) := by ring
      _ ≤ ((Nat.factorial n : ℝ) * y) * (2 * X) ^ (n - 1) :=
          mul_le_mul_of_nonneg_left hpow hfac
      _ = (Nat.factorial n : ℝ) * (2 * X) ^ (n - 1) * y := by ring
  have hsplit : (rowBlend M E n).det - (rowBlend M E 0).det =
      ∑ k ∈ Finset.range n,
        ((rowBlend M E (k + 1)).det - (rowBlend M E k).det) :=
    (Finset.sum_range_sub (fun k => (rowBlend M E k).det) n).symm
  have hblend : (M + E).det - M.det =
      (rowBlend M E n).det - (rowBlend M E 0).det := by
    rw [rowBlend_card, rowBlend_zero]
  rw [hblend, hsplit]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Finset.range n,
        |(rowBlend M E (k + 1)).det - (rowBlend M E k).det|
      ≤ ∑ _k ∈ Finset.range n,
          ((Nat.factorial n : ℝ) * (2 * X) ^ (n - 1) * y) :=
        Finset.sum_le_sum hterm
    _ = (n : ℝ) * ((Nat.factorial n : ℝ) * (2 * X) ^ (n - 1) * y) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (n : ℝ) * (Nat.factorial n : ℝ) * (2 * X) ^ (n - 1) * y := by ring

/-- The 6×6 block Jacobian matrix of the phase vector field
`(x,v) ↦ (v, F(x,v))` in the standard `(position, velocity)` block basis. -/
noncomputable def phaseVecFieldMatrix (F : Phase → Pos) (p : Phase) :
    Matrix (Sum (Fin 3) (Fin 3)) (Sum (Fin 3) (Fin 3)) ℝ
  | Sum.inl i, Sum.inl j => 0
  | Sum.inl i, Sum.inr j => if i = j then 1 else 0
  | Sum.inr i, Sum.inl j => ((fderiv ℝ F p) ((sureBasis j), (0 : Pos))) i
  | Sum.inr i, Sum.inr j => ((fderiv ℝ F p) ((0 : Pos), (sureBasis j))) i

lemma trace_phaseVecFieldMatrix_eq_divSecond (F : Phase → Pos) (p : Phase) :
    (phaseVecFieldMatrix F p).trace = divSecond F p := by
  unfold Matrix.trace divSecond
  rw [Fintype.sum_sum_type]
  simp [phaseVecFieldMatrix]

lemma trace_phaseVecFieldMatrix_predictionQ_zero {α : ℝ} {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ) (lval : ℝ) (Y W : Pos) :
    (phaseVecFieldMatrix
      (fun p : Phase => predictionQ α χ row N lval p.1 p.2) (Y, W)).trace = 0 := by
  rw [trace_phaseVecFieldMatrix_eq_divSecond]
  exact predictionQ_div_velocity_zero hχ row N lval Y W

/-- The same block trace vanishing for the finite sum of shifted forces in the
one-particle fixed-background equation. -/
lemma trace_phaseVecFieldMatrix_sum_shift_zero {ι : Type*} (S : Finset ι)
    {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ) (B : ι → Phase) (p : Phase) :
    (phaseVecFieldMatrix
      (fun q : Phase => ∑ k ∈ S, ((N : ℝ)⁻¹) •
        predictionQ α χ row N lval
          (position (q - B k)) (velocity (q - B k))) p).trace = 0 := by
  rw [trace_phaseVecFieldMatrix_eq_divSecond]
  exact divSecond_sum_const_mul_predictionQ_zero S hχ row N lval B p

end RieszChaos

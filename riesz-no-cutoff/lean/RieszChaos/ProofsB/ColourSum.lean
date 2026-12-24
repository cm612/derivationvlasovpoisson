module

public import RieszChaos.ProofsB.BlockTransfer
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

open MeasureTheory Set Finset

namespace RieszChaos.ProofsB

section ColourSum

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {p : ℝ}
variable {h : Ω → Ω → ℝ}

/-- The full ordered off-diagonal pair sum over `Fin N`. -/
noncomputable def pairSumFin {N : ℕ} (h : Ω → Ω → ℝ) (Z : Fin N → Ω) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else h (Z i) (Z j)

/-- The colour-block sum associated to a fixed set of `true`/`false` coordinates. -/
noncomputable def colourBlockFin {N : ℕ} (h : Ω → Ω → ℝ) (χ : Fin N → Bool)
    (Z : Fin N → Ω) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N => χ i = true),
    ∑ j ∈ Finset.univ.filter (fun j : Fin N => χ j = false),
      h (Z i) (Z j)

lemma card_colour_fixed_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    Finset.card (Finset.univ.filter (fun χ : Fin N → Bool =>
      χ i = true ∧ χ j = false)) = 2 ^ (N - 2) := by
  let allowed : Fin N → Finset Bool := fun k =>
    if k = i then {true} else if k = j then {false} else Finset.univ
  have hfilter : Finset.univ.filter (fun χ : Fin N → Bool =>
      χ i = true ∧ χ j = false) = Fintype.piFinset allowed := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      allowed]
    constructor
    · intro h k
      by_cases hki : k = i
      · subst k; simp [h.1]
      · by_cases hkj : k = j
        · subst k; simp [h.2, hij.symm]
        · simp [hki, hkj]
    · intro h
      have hi := h i
      have hj := h j
      simp only [if_pos rfl] at hi
      simp only [if_neg hij.symm, if_pos rfl] at hj
      exact ⟨by simpa using hi, by simpa using hj⟩
  rw [hfilter, Fintype.card_piFinset]
  have hi : Finset.card (allowed i) = 1 := by simp [allowed]
  have hj : Finset.card (allowed j) = 1 := by simp [allowed, hij.symm]
  have hmemj : j ∈ (Finset.univ.erase i : Finset (Fin N)) := by
    simp [hij.symm]
  calc (∏ k : Fin N, Finset.card (allowed k))
      = Finset.card (allowed i) *
          ∏ k ∈ (Finset.univ.erase i : Finset (Fin N)), Finset.card (allowed k) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun k : Fin N => Finset.card (allowed k)) (Finset.mem_univ i)]
    _ = ∏ k ∈ (Finset.univ.erase i : Finset (Fin N)), Finset.card (allowed k) := by
        rw [hi, one_mul]
    _ = Finset.card (allowed j) *
          ∏ k ∈ ((Finset.univ.erase i : Finset (Fin N)).erase j),
            Finset.card (allowed k) := by
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun k : Fin N => Finset.card (allowed k)) hmemj]
    _ = ∏ k ∈ ((Finset.univ.erase i : Finset (Fin N)).erase j),
          Finset.card (allowed k) := by rw [hj, one_mul]
    _ = (2 : ℕ) ^ (((Finset.univ.erase i : Finset (Fin N)).erase j).card) := by
        apply Finset.prod_eq_pow_card
        intro k hk
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        have hki : k ≠ i := hk.2
        have hkj : k ≠ j := hk.1
        simp [allowed, hki, hkj]
    _ = 2 ^ (N - 2) := by
        congr 1
        rw [Finset.card_erase_of_mem hmemj,
          Finset.card_erase_of_mem (Finset.mem_univ i)]
        simp
        omega

lemma colour_identity {N : ℕ} (hN : 2 ≤ N) (h : Ω → Ω → ℝ) (Z : Fin N → Ω) :
    pairSumFin h Z = 4 * ((2 : ℝ) ^ N)⁻¹ *
      ∑ χ : Fin N → Bool, colourBlockFin h χ Z := by
  classical
  let k : ℕ := 2 ^ N
  have hkpos : (0 : ℝ) < k := by positivity
  -- rewrite block sum as full double sum with indicators
  have hblock : ∀ χ : Fin N → Bool,
      colourBlockFin h χ Z =
        ∑ i : Fin N, ∑ j : Fin N,
          if χ i = true ∧ χ j = false then h (Z i) (Z j) else 0 := by
    intro χ
    simp only [colourBlockFin]
    have hinner : ∀ i : Fin N,
        (∑ j ∈ Finset.univ.filter (fun j : Fin N => χ j = false), h (Z i) (Z j)) =
          ∑ j : Fin N, if χ j = false then h (Z i) (Z j) else 0 := by
      intro i
      rw [Finset.sum_filter]
    simp_rw [hinner]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hi' : χ i = true
    · simp [hi']
    · simp [hi']
  -- swap sums
  have hswap : (∑ χ : Fin N → Bool, colourBlockFin h χ Z) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ χ : Fin N → Bool,
        if χ i = true ∧ χ j = false then h (Z i) (Z j) else 0 := by
    simp_rw [hblock]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
  have hinner : ∀ i j : Fin N,
      (∑ χ : Fin N → Bool,
        if χ i = true ∧ χ j = false then h (Z i) (Z j) else 0) =
      (if i = j then 0 else (2 ^ (N - 2) : ℝ) * h (Z i) (Z j)) := by
    intro i j
    by_cases hij : i = j
    · subst j
      have hempty : (Finset.univ.filter (fun χ : Fin N → Bool =>
            χ i = true ∧ χ i = false)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro χ hχ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
        rw [hχ.1] at hχ; simp at hχ
      calc (∑ χ : Fin N → Bool,
            if χ i = true ∧ χ i = false then h (Z i) (Z i) else 0)
          = ∑ χ ∈ Finset.univ.filter (fun χ : Fin N → Bool =>
              χ i = true ∧ χ i = false), h (Z i) (Z i) := by
              rw [Finset.sum_filter]
        _ = 0 := by rw [hempty]; simp
        _ = if i = i then (0 : ℝ) else _ := by simp
    · have hcard := card_colour_fixed_ne (N := N) (i := i) (j := j) hij
      calc (∑ χ : Fin N → Bool,
            if χ i = true ∧ χ j = false then h (Z i) (Z j) else 0)
          = ∑ χ ∈ Finset.univ.filter (fun χ : Fin N → Bool =>
              χ i = true ∧ χ j = false), h (Z i) (Z j) := by
              rw [Finset.sum_filter]
        _ = (Finset.card (Finset.univ.filter (fun χ : Fin N → Bool =>
              χ i = true ∧ χ j = false)) : ℝ) * h (Z i) (Z j) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = (2 ^ (N - 2) : ℝ) * h (Z i) (Z j) := by
              rw [hcard]
              norm_num
        _ = if i = j then 0 else (2 ^ (N - 2) : ℝ) * h (Z i) (Z j) := by
              simp [hij]
  rw [hswap]
  simp_rw [hinner]
  have hsum : (∑ i : Fin N, ∑ j : Fin N,
        (if i = j then 0 else (2 ^ (N - 2) : ℝ) * h (Z i) (Z j))) =
      (2 ^ (N - 2) : ℝ) * pairSumFin h Z := by
    simp only [pairSumFin, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i = j <;> simp [hij]
  rw [hsum]
  -- arithmetic: 4 * (2^N)⁻¹ * 2^(N-2) = 1
  have hcoef : (4 : ℝ) * ((2 : ℝ) ^ N)⁻¹ * (2 ^ (N - 2) : ℝ) = 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hpow1 : (2 : ℝ) ^ (2 + m) = 4 * (2 : ℝ) ^ m := by
      rw [pow_add]; norm_num
    have hpow2 : (2 : ℝ) ^ (2 + m - 2) = (2 : ℝ) ^ m := by
      congr 1; omega
    rw [hpow1, hpow2]
    have hm : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hm]
  rw [← mul_assoc, hcoef, one_mul]


/-- Bound on the full ordered off-diagonal pair sum on `Fin N` by the colouring
average and the block estimate. -/
theorem pair_sum_bound_fin
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (h_meas : Measurable (Function.uncurry h))
    (h_cent_first : ∀ z', ∫ z, h z z' ∂μ = 0)
    (h_cent_second : ∀ z, ∫ z', h z z' ∂μ = 0)
    (h_slice_first : ∀ z', Integrable (fun z => |h z z'| ^ p) μ)
    (h_slice_second : ∀ z, Integrable (fun z' => |h z z'| ^ p) μ)
    (h_prod_int : Integrable (fun q : Ω × Ω => |h q.1 q.2| ^ p) (μ.prod μ))
    (N : ℕ) :
    Integrable (fun Z : Fin N → Ω => |pairSumFin h Z| ^ p)
      (Measure.pi fun _ : Fin N => μ) ∧
    (∫ Z : Fin N → Ω, |pairSumFin h Z| ^ p
        ∂(Measure.pi fun _ : Fin N => μ))
      ≤ (4 : ℝ) ^ (p + 1) * (N : ℝ) ^ 2 *
          (∫ q : Ω × Ω, |h q.1 q.2| ^ p ∂(μ.prod μ)) := by
  classical
  let νN : Measure (Fin N → Ω) := Measure.pi fun _ : Fin N => μ
  let I : ℝ := ∫ q : Ω × Ω, |h q.1 q.2| ^ p ∂(μ.prod μ)
  have hI_nonneg : 0 ≤ I := integral_nonneg fun q => Real.rpow_nonneg (abs_nonneg _) _
  have hF_meas : Measurable (fun Z : Fin N → Ω => pairSumFin h Z) := by
    apply Finset.measurable_fun_sum
    intro i hi
    apply Finset.measurable_fun_sum
    intro j hj
    by_cases hij : i = j
    · subst j; simp only [if_pos rfl]; exact measurable_const
    · simp only [if_neg hij]
      have hpair : Measurable (fun Z : Fin N → Ω => (Z i, Z j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact h_meas.comp hpair
  have hFpow_meas : Measurable (fun Z : Fin N → Ω => |pairSumFin h Z| ^ p) :=
    (continuous_abs.measurable.comp hF_meas).pow_const p
  -- block estimates for every colouring
  have hblock_all : ∀ χ : Fin N → Bool,
      Integrable (fun Z : Fin N → Ω => |colourBlockFin h χ Z| ^ p) νN ∧
      (∫ Z : Fin N → Ω, |colourBlockFin h χ Z| ^ p ∂νN)
        ≤ 4 * (N : ℝ) ^ 2 * I := by
    intro χ
    let A : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => χ i = true)
    let B : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => χ i = false)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
      rw [hxA] at hxB
      simp at hxB
    have hunion : A ∪ B = Finset.univ := by
      ext x
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases χ x <;> simp
    have hbl := block_integral_le (μ := μ) (p := p) hp1 hp2
      (h := h) h_meas h_cent_first h_cent_second h_slice_first h_slice_second h_prod_int
      A B hdisj hunion
    have hfun : (fun Z : Fin N → Ω => |∑ i ∈ A, ∑ j ∈ B, h (Z i) (Z j)| ^ p)
        = fun Z : Fin N → Ω => |colourBlockFin h χ Z| ^ p := by
      funext Z
      simp only [colourBlockFin, A, B]
    have hInt : Integrable (fun Z : Fin N → Ω => |colourBlockFin h χ Z| ^ p) νN := by
      simpa [hfun] using hbl.1
    have hb := hbl.2
    have hAle : (A.card : ℝ) ≤ (N : ℝ) := by
      have := Finset.card_le_card (Finset.subset_univ A)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have hBle : (B.card : ℝ) ≤ (N : ℝ) := by
      have := Finset.card_le_card (Finset.subset_univ B)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have hcard_nonneg : (0 : ℝ) ≤ A.card := by positivity
    have hcardB_nonneg : (0 : ℝ) ≤ B.card := by positivity
    have hprod_le : (A.card : ℝ) * (B.card : ℝ) ≤ (N : ℝ) * (N : ℝ) := by
      exact mul_le_mul hAle hBle hcardB_nonneg (by positivity)
    have hbound : (∫ Z : Fin N → Ω, |colourBlockFin h χ Z| ^ p ∂νN)
        ≤ 4 * (A.card : ℝ) * (B.card : ℝ) * I := by
      simpa [hfun] using hb
    have hbound2 : 4 * (A.card : ℝ) * (B.card : ℝ) * I ≤ 4 * (N : ℝ) ^ 2 * I := by
      have h1 : 4 * (A.card : ℝ) * (B.card : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hprod_le (by norm_num : (0 : ℝ) ≤ 4)
        nlinarith [this]
      have := mul_le_mul_of_nonneg_right h1 hI_nonneg
      nlinarith [this]
    exact ⟨hInt, le_trans hbound hbound2⟩
  -- N = 0 or 1: pairSumFin vanishes
  by_cases hN2 : N < 2
  · have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
    have hzero : ∀ Z : Fin N → Ω, pairSumFin h Z = 0 := by
      intro Z
      have hN01 : N = 0 ∨ N = 1 := by omega
      rcases hN01 with rfl | rfl
      · simp [pairSumFin]
      · rw [pairSumFin]
        apply Finset.sum_eq_zero
        intro i hi
        apply Finset.sum_eq_zero
        intro j hj
        simp only [Finset.mem_univ] at hi hj
        have : i = j := Subsingleton.elim i j
        simp [this]
    constructor
    · have hfun : (fun Z : Fin N → Ω => |pairSumFin h Z| ^ p) = fun _ => 0 := by
        funext Z
        simp [hzero Z, Real.zero_rpow hp0.ne']
      rw [hfun]; exact integrable_const 0
    · have hfun : (fun Z : Fin N → Ω => |pairSumFin h Z| ^ p) = fun _ => 0 := by
        funext Z
        simp [hzero Z, Real.zero_rpow hp0.ne']
      rw [hfun]
      simp only [integral_zero]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (sq_nonneg _)) hI_nonneg
  · have hNge : 2 ≤ N := le_of_not_gt hN2
    -- pointwise majorant from the colouring identity and convexity
    let k : ℝ := (2 : ℝ) ^ N
    have hkpos : 0 < k := by positivity
    have hcard_col : ((Fintype.card (Fin N → Bool) : ℕ) : ℝ) = k := by
      rw [Fintype.card_fun]
      simp [k]
    have hpoint : ∀ Z : Fin N → Ω,
        |pairSumFin h Z| ^ p ≤
          (4 : ℝ) ^ p * k ^ (-p) * (∑ χ : Fin N → Bool, |colourBlockFin h χ Z| ^ p) * k ^ (p - 1) := by
      intro Z
      have hid := colour_identity (Ω := Ω) hNge h Z
      have hsum_bound := abs_finset_sum_pow_le
        (s := (Finset.univ : Finset (Fin N → Bool)))
        (f := fun χ => colourBlockFin h χ Z) (p := p) hp1
      have hcard' : ((Finset.univ : Finset (Fin N → Bool)).card : ℝ) = k := by
        simpa using hcard_col
      rw [hcard'] at hsum_bound
      have hsum_nonneg : 0 ≤ ∑ χ : Fin N → Bool, |colourBlockFin h χ Z| ^ p :=
        Finset.sum_nonneg fun χ _ => Real.rpow_nonneg (abs_nonneg _) _
      calc |pairSumFin h Z| ^ p
          = |4 * k⁻¹ * (∑ χ : Fin N → Bool, colourBlockFin h χ Z)| ^ p := by rw [hid]
        _ = (4 * k⁻¹) ^ p * |∑ χ : Fin N → Bool, colourBlockFin h χ Z| ^ p := by
              rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * k⁻¹),
                Real.mul_rpow (by positivity : 0 ≤ 4 * k⁻¹) (abs_nonneg _)]
        _ ≤ (4 * k⁻¹) ^ p *
              (k ^ (p - 1) * ∑ χ : Fin N → Bool, |colourBlockFin h χ Z| ^ p) := by
              exact mul_le_mul_of_nonneg_left hsum_bound (by positivity)
        _ = (4 : ℝ) ^ p * k ^ (-p) *
              (∑ χ : Fin N → Bool, |colourBlockFin h χ Z| ^ p) * k ^ (p - 1) := by
              have h1 : (4 * k⁻¹) ^ p = (4 : ℝ) ^ p * k ^ (-p) := by
                rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity : 0 ≤ k⁻¹)]
                congr 1
                calc k⁻¹ ^ p = (k ^ p)⁻¹ := Real.inv_rpow (le_of_lt hkpos) p
                  _ = k ^ (-p) := (Real.rpow_neg (le_of_lt hkpos) p).symm
              rw [h1]; ring
    -- integrability of the finite sum of block powers
    have hsum_int : Integrable (fun Z : Fin N → Ω =>
        ∑ χ : Fin N → Bool, |colourBlockFin h χ Z| ^ p) νN :=
      integrable_finsetSum Finset.univ (fun χ _ => (hblock_all χ).1)
    have hmajor_int : Integrable (fun Z : Fin N → Ω =>
        (4 : ℝ) ^ p * k ^ (-p) *
          (∑ χ : Fin N → Bool, |colourBlockFin h χ Z| ^ p) * k ^ (p - 1)) νN := by
      have hstep : Integrable (fun Z : Fin N → Ω =>
          (4 : ℝ) ^ p * k ^ (-p) *
            (∑ χ : Fin N → Bool, |colourBlockFin h χ Z| ^ p)) νN :=
        hsum_int.const_mul ((4 : ℝ) ^ p * k ^ (-p))
      have hstep2 : Integrable (fun Z : Fin N → Ω =>
          (k : ℝ) ^ (p - 1) * ((4 : ℝ) ^ p * k ^ (-p) *
            (∑ χ : Fin N → Bool, |colourBlockFin h χ Z| ^ p))) νN :=
        hstep.const_mul (k ^ (p - 1))
      convert hstep2 using 1
      funext Z
      ring
    have hF_int : Integrable (fun Z : Fin N → Ω => |pairSumFin h Z| ^ p) νN := by
      refine Integrable.mono' hmajor_int hFpow_meas.aestronglyMeasurable ?_
      filter_upwards with Z
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      exact hpoint Z
    constructor
    · exact hF_int
    · have hmono := integral_mono hF_int hmajor_int (fun Z => hpoint Z)
      -- integral of majorant
      have hsum_bounds : (∑ χ : Fin N → Bool,
            ∫ Z : Fin N → Ω, |colourBlockFin h χ Z| ^ p ∂νN)
          ≤ ∑ χ : Fin N → Bool, 4 * (N : ℝ) ^ 2 * I :=
        Finset.sum_le_sum (fun χ _ => (hblock_all χ).2)
      have hsum_eval : (∫ Z : Fin N → Ω,
            ∑ χ : Fin N → Bool, |colourBlockFin h χ Z| ^ p ∂νN)
          = ∑ χ : Fin N → Bool, ∫ Z : Fin N → Ω, |colourBlockFin h χ Z| ^ p ∂νN :=
        integral_finsetSum Finset.univ (fun χ _ => (hblock_all χ).1)
      have hmajor_eval : (∫ Z : Fin N → Ω,
            (4 : ℝ) ^ p * k ^ (-p) *
              (∑ χ : Fin N → Bool, |colourBlockFin h χ Z| ^ p) * k ^ (p - 1) ∂νN)
          = (4 : ℝ) ^ p * k ^ (-p) * k ^ (p - 1) *
            (∫ Z : Fin N → Ω,
              ∑ χ : Fin N → Bool, |colourBlockFin h χ Z| ^ p ∂νN) := by
        have hfun : (fun Z : Fin N → Ω =>
            (4 : ℝ) ^ p * k ^ (-p) *
              (∑ χ : Fin N → Bool, |colourBlockFin h χ Z| ^ p) * k ^ (p - 1))
            = fun Z : Fin N → Ω =>
              ((4 : ℝ) ^ p * k ^ (-p)) * k ^ (p - 1) *
                (∑ χ : Fin N → Bool, |colourBlockFin h χ Z| ^ p) := by
          funext Z; ring
        rw [hfun, integral_const_mul]
      have hsum_const : (∑ χ : Fin N → Bool, 4 * (N : ℝ) ^ 2 * I)
          = ((Fintype.card (Fin N → Bool) : ℕ) : ℝ) * (4 * (N : ℝ) ^ 2 * I) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hsum_le : (∫ Z : Fin N → Ω,
            ∑ χ : Fin N → Bool, |colourBlockFin h χ Z| ^ p ∂νN)
          ≤ k * (4 * (N : ℝ) ^ 2 * I) := by
        rw [hsum_eval]
        calc (∑ χ : Fin N → Bool,
              ∫ Z : Fin N → Ω, |colourBlockFin h χ Z| ^ p ∂νN)
            ≤ ∑ χ : Fin N → Bool, 4 * (N : ℝ) ^ 2 * I := hsum_bounds
          _ = k * (4 * (N : ℝ) ^ 2 * I) := by
              rw [hsum_const, hcard_col]
      have hcoef_nonneg : 0 ≤ (4 : ℝ) ^ p * k ^ (-p) * k ^ (p - 1) := by positivity
      have hfinal_le : (∫ Z : Fin N → Ω,
            (4 : ℝ) ^ p * k ^ (-p) *
              (∑ χ : Fin N → Bool, |colourBlockFin h χ Z| ^ p) * k ^ (p - 1) ∂νN)
          ≤ (4 : ℝ) ^ (p + 1) * (N : ℝ) ^ 2 * I := by
        rw [hmajor_eval]
        have hcoef_mul : (4 : ℝ) ^ p * k ^ (-p) * k ^ (p - 1) * k = (4 : ℝ) ^ p := by
          have hkpow : k ^ (-p) * k ^ (p - 1) * k = 1 := by
            have h1 : k ^ (-p) * k ^ (p - 1) = k ^ (-1 : ℝ) := by
              rw [← Real.rpow_add hkpos]
              congr 1
              ring
            have h2 : k ^ (-1 : ℝ) * k = 1 := by
              rw [Real.rpow_neg_one, inv_mul_cancel₀ hkpos.ne']
            calc k ^ (-p) * k ^ (p - 1) * k
                = (k ^ (-p) * k ^ (p - 1)) * k := by ring
              _ = k ^ (-1 : ℝ) * k := by rw [h1]
              _ = 1 := h2
          calc (4 : ℝ) ^ p * k ^ (-p) * k ^ (p - 1) * k
              = (4 : ℝ) ^ p * (k ^ (-p) * k ^ (p - 1) * k) := by ring
            _ = (4 : ℝ) ^ p := by rw [hkpow, mul_one]
        calc (4 : ℝ) ^ p * k ^ (-p) * k ^ (p - 1) *
              (∫ Z : Fin N → Ω,
                ∑ χ : Fin N → Bool, |colourBlockFin h χ Z| ^ p ∂νN)
            ≤ (4 : ℝ) ^ p * k ^ (-p) * k ^ (p - 1) * (k * (4 * (N : ℝ) ^ 2 * I)) :=
              mul_le_mul_of_nonneg_left hsum_le hcoef_nonneg
          _ = ((4 : ℝ) ^ p * k ^ (-p) * k ^ (p - 1) * k) * (4 * (N : ℝ) ^ 2 * I) := by ring
          _ = (4 : ℝ) ^ p * (4 * (N : ℝ) ^ 2 * I) := by rw [hcoef_mul]
          _ = (4 : ℝ) ^ (p + 1) * (N : ℝ) ^ 2 * I := by
              rw [Real.rpow_add (by norm_num : (0:ℝ) < 4), Real.rpow_one]
              ring
      exact le_trans hmono hfinal_le

end ColourSum

end RieszChaos.ProofsB

module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpDatum
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Derivative decay and static profile bounds for the non-Gaussian datum

All positive-order phase derivatives of `spExpDatum = Z⁻¹ exp(-⟨z⟩)`
decay like `exp(-⟨z⟩)`; consequently `spExpDatum` is uniformly Schwartz,
its logarithmic derivatives of every positive order are bounded, and its
velocity score `-v/⟨z⟩` is bounded and Lipschitz.
-/

@[expose] public section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

namespace RieszChaos.I1

open RieszChaos

/-! ## Derivative bounds of the non-Gaussian datum -/

lemma pow_mul_exp_neg_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ^ k * Real.exp (-t) ≤ C := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_le_one, fun t ht => ?_⟩
    simp only [pow_zero, one_mul]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · refine ⟨(k : ℝ) ^ k, by positivity, fun t ht => ?_⟩
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have h := Real.add_one_le_exp (t / (k : ℝ))
    have hge : t / (k : ℝ) ≤ Real.exp (t / (k : ℝ)) := by linarith
    have hpow : (t / (k : ℝ)) ^ k ≤ (Real.exp (t / (k : ℝ))) ^ k :=
      pow_le_pow_left₀ (div_nonneg ht hkpos.le) hge k
    have hexp : (Real.exp (t / (k : ℝ))) ^ k = Real.exp t := by
      rw [← Real.exp_natCast_mul]
      congr 1
      field_simp [hkpos.ne']
    rw [hexp] at hpow
    have htpow : t ^ k = (t / (k : ℝ)) ^ k * (k : ℝ) ^ k := by
      rw [div_pow]
      field_simp [hkpos.ne']
    rw [htpow]
    have h1 : (t / (k : ℝ)) ^ k * Real.exp (-t) ≤ 1 := by
      calc (t / (k : ℝ)) ^ k * Real.exp (-t)
          ≤ Real.exp t * Real.exp (-t) := by
            exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hkpow : 0 ≤ (k : ℝ) ^ k := by positivity
    calc (t / (k : ℝ)) ^ k * (k : ℝ) ^ k * Real.exp (-t)
        = (k : ℝ) ^ k * ((t / (k : ℝ)) ^ k * Real.exp (-t)) := by ring
      _ ≤ (k : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left h1 hkpow
      _ = (k : ℝ) ^ k := mul_one _

/-- `‖D^j exp(-⟨z⟩)‖ ≤ j! e^{-⟨z⟩} D^j` with a constant `D ≥ 1` dominating the
derivatives of `⟨·⟩` of orders `1, …, j`. -/
lemma spExpRaw_iteratedFDeriv_comp_bound (j : ℕ) (hj : 0 ≤ j) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ j spExpRaw z‖ ≤
        (j.factorial : ℝ) * Real.exp (-japaneseBracket z) * D ^ j := by
  let C : ℕ → ℝ := fun i =>
    if h : 1 ≤ i then Classical.choose (japaneseBracket_iteratedFDeriv_bound i h) else 0
  have hC : ∀ i, 1 ≤ i → ∀ z : Phase,
      ‖iteratedFDeriv ℝ i (fun z : Phase => -japaneseBracket z) z‖ ≤ max (C i) 0 := by
    intro i hi z
    have hspec := Classical.choose_spec (japaneseBracket_iteratedFDeriv_bound i hi)
    have hneg : ‖iteratedFDeriv ℝ i (fun z : Phase => -japaneseBracket z) z‖ =
        ‖iteratedFDeriv ℝ i japaneseBracket z‖ := by
      have e : (fun z : Phase => -japaneseBracket z) = -japaneseBracket := rfl
      rw [e, iteratedFDeriv_neg_apply, norm_neg]
    have hCi : C i = Classical.choose (japaneseBracket_iteratedFDeriv_bound i hi) := by
      simp [C, dif_pos hi]
    rw [hneg, hCi]
    exact (hspec z).trans (le_max_left _ _)
  let D : ℝ := 1 + ∑ i ∈ Finset.range (j + 1), max (C i) 0
  have hD1 : 1 ≤ D := by
    simp only [D]
    have hsum : 0 ≤ ∑ i ∈ Finset.range (j + 1), max (C i) 0 :=
      Finset.sum_nonneg fun i _ => le_max_right _ _
    linarith
  refine ⟨D, hD1, fun z => ?_⟩
  by_cases hcase : j = 0
  · subst j
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one]
    rw [norm_iteratedFDeriv_zero]
    simp [spExpRaw]
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hcase
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => -japaneseBracket z) :=
      japaneseBracket_contDiff.neg
    have hDbound : ∀ i, 1 ≤ i → i ≤ j → ∀ z : Phase,
        ‖iteratedFDeriv ℝ i (fun z : Phase => -japaneseBracket z) z‖ ≤ D ^ i := by
      intro i hi hij z
      have h1 := hC i hi z
      have hleD : max (C i) 0 ≤ D := by
        have hmem : i ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hij)
        calc max (C i) 0 ≤ ∑ k ∈ Finset.range (j + 1), max (C k) 0 :=
              Finset.single_le_sum (f := fun k => max (C k) 0)
                (fun k _ => le_max_right _ _) hmem
          _ ≤ D := by simp only [D]; linarith
      have hDpow : D ≤ D ^ i := le_self_pow₀ hD1 (by omega)
      exact h1.trans (hleD.trans hDpow)
    have key := norm_iteratedFDeriv_comp_le' (𝕜 := ℝ) (g := Real.exp)
      (f := fun z : Phase => -japaneseBracket z) (n := j) (N := ∞) (t := Set.univ)
      (subset_univ _) uniqueDiffOn_univ Real.contDiff_exp.contDiffOn hsm
      (by exact_mod_cast le_top) z
      (C := Real.exp (-japaneseBracket z)) (D := D)
      (by
        intro i _
        rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
          iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le])
      (by
        intro i hi1 hij
        exact hDbound i hi1 hij z)
    have hfun : spExpRaw = Real.exp ∘ fun z : Phase => -japaneseBracket z := rfl
    rw [hfun]
    simpa [mul_assoc, mul_comm, mul_left_comm] using key

lemma spExpRaw_iteratedFDeriv_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ j spExpRaw z‖ ≤ C * Real.exp (-japaneseBracket z) := by
  obtain ⟨D, hD1, hD⟩ := spExpRaw_iteratedFDeriv_comp_bound j (Nat.zero_le j)
  refine ⟨(j.factorial : ℝ) * D ^ j, by positivity, fun z => ?_⟩
  calc ‖iteratedFDeriv ℝ j spExpRaw z‖
      ≤ (j.factorial : ℝ) * Real.exp (-japaneseBracket z) * D ^ j := hD z
    _ = (j.factorial : ℝ) * D ^ j * Real.exp (-japaneseBracket z) := by ring

lemma spExpDatum_iteratedFDeriv_bound (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ j spExpDatum z‖ ≤ C * Real.exp (-japaneseBracket z) := by
  obtain ⟨C0, hC0, hC⟩ := spExpRaw_iteratedFDeriv_bound j
  let Zinv : ℝ := (∫ w : Phase, spExpRaw w)⁻¹
  have hZinv : 0 ≤ Zinv := (inv_pos.mpr spExpRaw_integral_pos).le
  have hfun : spExpDatum = Zinv • spExpRaw := by
    funext z
    simp [spExpDatum, Zinv, Pi.smul_apply, smul_eq_mul]
  refine ⟨|Zinv| * C0, mul_nonneg (abs_nonneg _) hC0, fun z => ?_⟩
  rw [hfun, iteratedFDeriv_const_smul_apply (spExpRaw_contDiff.contDiffAt.of_le
    (by exact_mod_cast le_top)), norm_smul, Real.norm_eq_abs]
  calc |Zinv| * ‖iteratedFDeriv ℝ j spExpRaw z‖
      ≤ |Zinv| * (C0 * Real.exp (-japaneseBracket z)) :=
        mul_le_mul_of_nonneg_left (hC z) (abs_nonneg _)
    _ = |Zinv| * C0 * Real.exp (-japaneseBracket z) := by ring

end RieszChaos.I1

namespace RieszChaos.I1

open RieszChaos

/-! ## Polynomial-weighted decay of the datum -/

lemma japaneseBracket_pow_mul_exp_neg_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      japaneseBracket z ^ k * Real.exp (-japaneseBracket z) ≤ C := by
  obtain ⟨C, hC0, hC⟩ := pow_mul_exp_neg_le k
  refine ⟨C, hC0, fun z => ?_⟩
  exact hC (japaneseBracket z) (by linarith [one_le_japaneseBracket z])

theorem spExpDatum_uniformSchwartz (T : ℝ) :
    UniformSchwartz T (fun _ : ℝ => spExpDatum) := by
  refine ⟨fun _ _ => spExpDatum_contDiff, fun n k => ?_⟩
  obtain ⟨C0, hC00, hC0⟩ := spExpDatum_iteratedFDeriv_bound n
  obtain ⟨Ck, hCk0, hCk⟩ := japaneseBracket_pow_mul_exp_neg_le k
  refine ⟨C0 * Ck, mul_nonneg hC00 hCk0, fun t _ z => ?_⟩
  have hjb0 : 0 ≤ japaneseBracket z ^ k := pow_nonneg (japaneseBracket_pos z).le k
  calc japaneseBracket z ^ k * ‖iteratedFDeriv ℝ n spExpDatum z‖
      ≤ japaneseBracket z ^ k * (C0 * Real.exp (-japaneseBracket z)) :=
        mul_le_mul_of_nonneg_left (hC0 z) hjb0
    _ = C0 * (japaneseBracket z ^ k * Real.exp (-japaneseBracket z)) := by ring
    _ ≤ C0 * Ck := mul_le_mul_of_nonneg_left (hCk z) hC00

/-! ## Logarithmic derivatives of the datum -/

lemma log_spExpDatum_eq (z : Phase) :
    Real.log (spExpDatum z) =
      -japaneseBracket z - Real.log (∫ w : Phase, spExpRaw w) := by
  have hZpos : 0 < ∫ w : Phase, spExpRaw w := spExpRaw_integral_pos
  have h1 : spExpDatum z = (∫ w : Phase, spExpRaw w)⁻¹ * Real.exp (-japaneseBracket z) := rfl
  rw [h1, Real.log_mul (inv_ne_zero hZpos.ne') (Real.exp_pos _).ne', Real.log_inv,
    Real.log_exp]
  ring

theorem spExpDatum_uniformLogDerivativeBounds (T : ℝ) :
    UniformLogDerivativeBounds T (fun _ : ℝ => spExpDatum) := by
  refine ⟨fun n hn => ?_⟩
  obtain ⟨C, hC⟩ := japaneseBracket_iteratedFDeriv_bound n hn
  refine ⟨|C|, abs_nonneg C, fun t _ z => ?_⟩
  have hfun : (fun z' : Phase => Real.log (spExpDatum z')) =
      fun z' => -japaneseBracket z' + (-Real.log (∫ w : Phase, spExpRaw w)) := by
    funext z'; rw [log_spExpDatum_eq]; ring
  rw [hfun, iteratedFDeriv_add_const_apply (f := fun z' : Phase => -japaneseBracket z') hn]
  have hneg : ‖iteratedFDeriv ℝ n (fun z' : Phase => -japaneseBracket z') z‖ =
      ‖iteratedFDeriv ℝ n japaneseBracket z‖ := by
    have e : (fun z' : Phase => -japaneseBracket z') = -japaneseBracket := rfl
    rw [e, iteratedFDeriv_neg_apply, norm_neg]
  rw [hneg]
  exact (hC z).trans (le_abs_self C)

/-! ## Velocity score of the datum -/

/-- The derivative of `Q(z) = |z|²` used in the phase calculus. -/
noncomputable def spExpDQ (z : Phase) : Phase →L[ℝ] ℝ :=
  (2 : ℕ) • ((innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos)) +
    (2 : ℕ) • ((innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ Pos Pos))

lemma hasFDerivAt_phaseNormSq' (z : Phase) :
    HasFDerivAt phaseNormSq (spExpDQ z) z := by
  have h1 : HasFDerivAt (fun w : Phase => ‖w.1‖ ^ 2)
      ((2 : ℕ) • ((innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos))) z :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := Pos) (F := Pos) (p := z)).norm_sq
  have h2 : HasFDerivAt (fun w : Phase => ‖w.2‖ ^ 2)
      ((2 : ℕ) • ((innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ Pos Pos))) z :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := Pos) (F := Pos) (p := z)).norm_sq
  change HasFDerivAt (fun w : Phase => ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) (spExpDQ z) z
  exact h1.add h2

lemma japaneseBracket_hasFDerivAt (z : Phase) :
    HasFDerivAt japaneseBracket ((1 / (2 * japaneseBracket z)) • spExpDQ z) z := by
  have hQ : HasFDerivAt (fun w : Phase => 1 + phaseNormSq w) (spExpDQ z) z :=
    (hasFDerivAt_phaseNormSq' z).const_add 1
  have hpos : (1 : ℝ) + phaseNormSq z ≠ 0 := by linarith [phaseNormSq_nonneg z]
  have hs := hQ.sqrt hpos
  have hfun : japaneseBracket = fun w => Real.sqrt (1 + phaseNormSq w) := rfl
  rw [hfun]
  exact hs

lemma prod_norm_le_phaseDist (z z' : Phase) : ‖z - z'‖ ≤ phaseDist z z' := by
  rw [Prod.norm_def, phaseDist, phaseNorm, phaseNormSq]
  simp only [Prod.fst_sub, Prod.snd_sub]
  refine max_le ?_ ?_
  · have h : ‖z.1 - z'.1‖ ^ 2 ≤ ‖z.1 - z'.1‖ ^ 2 + ‖z.2 - z'.2‖ ^ 2 := by
      nlinarith [sq_nonneg ‖z.2 - z'.2‖]
    calc ‖z.1 - z'.1‖ = Real.sqrt (‖z.1 - z'.1‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖z.1 - z'.1‖ ^ 2 + ‖z.2 - z'.2‖ ^ 2) := Real.sqrt_le_sqrt h
  · have h : ‖z.2 - z'.2‖ ^ 2 ≤ ‖z.1 - z'.1‖ ^ 2 + ‖z.2 - z'.2‖ ^ 2 := by
      nlinarith [sq_nonneg ‖z.1 - z'.1‖]
    calc ‖z.2 - z'.2‖ = Real.sqrt (‖z.2 - z'.2‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖z.1 - z'.1‖ ^ 2 + ‖z.2 - z'.2‖ ^ 2) := Real.sqrt_le_sqrt h

lemma japaneseBracket_fderiv_norm_le (z : Phase) :
    ‖fderiv ℝ japaneseBracket z‖ ≤ 2 := by
  rw [(japaneseBracket_hasFDerivAt z).fderiv]
  have hjbpos : 0 < japaneseBracket z := japaneseBracket_pos z
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
  change ‖(1 / (2 * japaneseBracket z)) • spExpDQ z w‖ ≤ 2 * ‖w‖
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 / (2 * japaneseBracket z)), Real.norm_eq_abs]
  have hDQ : spExpDQ z w = 2 * inner ℝ z.1 w.1 + 2 * inner ℝ z.2 w.2 := by
    simp [spExpDQ, innerSL_apply_apply]
  have h1 : ‖w.1‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h2 : ‖w.2‖ ≤ ‖w‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hcs1 : |inner ℝ z.1 w.1| ≤ ‖z.1‖ * ‖w.1‖ := abs_real_inner_le_norm _ _
  have hcs2 : |inner ℝ z.2 w.2| ≤ ‖z.2‖ * ‖w.2‖ := abs_real_inner_le_norm _ _
  have hx : ‖z.1‖ ≤ japaneseBracket z := le_japaneseBracket_fst z
  have hv : ‖z.2‖ ≤ japaneseBracket z := le_japaneseBracket_snd z
  have hxb : |2 * inner ℝ z.1 w.1| ≤ 2 * japaneseBracket z * ‖w‖ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |inner ℝ z.1 w.1| ≤ 2 * (‖z.1‖ * ‖w.1‖) := by gcongr
      _ ≤ 2 * (japaneseBracket z * ‖w‖) := by gcongr
      _ = 2 * japaneseBracket z * ‖w‖ := by ring
  have hvb : |2 * inner ℝ z.2 w.2| ≤ 2 * japaneseBracket z * ‖w‖ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |inner ℝ z.2 w.2| ≤ 2 * (‖z.2‖ * ‖w.2‖) := by gcongr
      _ ≤ 2 * (japaneseBracket z * ‖w‖) := by gcongr
      _ = 2 * japaneseBracket z * ‖w‖ := by ring
  have hDQb : ‖spExpDQ z w‖ ≤ 4 * japaneseBracket z * ‖w‖ := by
    rw [Real.norm_eq_abs, hDQ]
    calc |2 * inner ℝ z.1 w.1 + 2 * inner ℝ z.2 w.2|
        ≤ |2 * inner ℝ z.1 w.1| + |2 * inner ℝ z.2 w.2| := abs_add_le _ _
      _ ≤ 2 * japaneseBracket z * ‖w‖ + 2 * japaneseBracket z * ‖w‖ := add_le_add hxb hvb
      _ = 4 * japaneseBracket z * ‖w‖ := by ring
  have hDQb' : |spExpDQ z w| ≤ 4 * japaneseBracket z * ‖w‖ := by
    simpa [Real.norm_eq_abs] using hDQb
  calc 1 / (2 * japaneseBracket z) * |spExpDQ z w|
      ≤ (1 / (2 * japaneseBracket z)) * (4 * japaneseBracket z * ‖w‖) := by
        exact mul_le_mul_of_nonneg_left hDQb' (by positivity)
    _ = 2 * ‖w‖ := by field_simp [hjbpos.ne']; ring

lemma japaneseBracket_lipschitz_phaseDist (z z' : Phase) :
    |japaneseBracket z - japaneseBracket z'| ≤ 2 * phaseDist z z' := by
  have hconv : Convex ℝ (Set.univ : Set Phase) := convex_univ
  have hderiv : ∀ w ∈ (Set.univ : Set Phase),
      DifferentiableAt ℝ japaneseBracket w := fun w _ =>
    japaneseBracket_contDiff.differentiable (by simp) w
  have hbd : ∀ w ∈ (Set.univ : Set Phase), ‖fderiv ℝ japaneseBracket w‖ ≤ 2 :=
    fun w _ => japaneseBracket_fderiv_norm_le w
  have h := hconv.norm_image_sub_le_of_norm_fderiv_le (f := japaneseBracket)
    (s := Set.univ) (C := 2) hderiv hbd (Set.mem_univ z') (Set.mem_univ z)
  have hle : ‖z - z'‖ ≤ phaseDist z z' := prod_norm_le_phaseDist z z'
  calc |japaneseBracket z - japaneseBracket z'|
      = ‖japaneseBracket z - japaneseBracket z'‖ := (Real.norm_eq_abs _).symm
    _ ≤ 2 * ‖z - z'‖ := by simpa using h
    _ ≤ 2 * phaseDist z z' := mul_le_mul_of_nonneg_left hle (by norm_num)

lemma hasFDerivAt_japaneseBracket_slice (x v : Pos) :
    HasFDerivAt (fun w : Pos => japaneseBracket (x, w))
      (toDual ℝ Pos ((japaneseBracket (x, v))⁻¹ • v)) v := by
  have hnorm : HasFDerivAt (fun w : Pos => ‖w‖ ^ 2) ((2 : ℕ) • innerSL ℝ v) v :=
    (hasFDerivAt_id (𝕜 := ℝ) (E := Pos) v).norm_sq
  have hQ : HasFDerivAt (fun w : Pos => ‖w‖ ^ 2 + (1 + ‖x‖ ^ 2))
      ((2 : ℕ) • innerSL ℝ v) v := hnorm.add_const (1 + ‖x‖ ^ 2)
  have hs := hQ.sqrt (by positivity : ‖v‖ ^ 2 + (1 + ‖x‖ ^ 2) ≠ 0)
  have hfun : (fun w : Pos => japaneseBracket (x, w)) =
      fun w : Pos => Real.sqrt (‖w‖ ^ 2 + (1 + ‖x‖ ^ 2)) := by
    funext w
    simp [japaneseBracket, phaseNormSq, add_comm, add_left_comm, add_assoc]
  rw [hfun]
  convert hs using 1
  ext w
  simp [innerSL_apply_apply, toDual_apply_apply]
  have hjb : japaneseBracket (x, v) = Real.sqrt (‖v‖ ^ 2 + (1 + ‖x‖ ^ 2)) := by
    simp [japaneseBracket, phaseNormSq, add_comm, add_left_comm, add_assoc]
  rw [hjb]
  field_simp [Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < ‖v‖ ^ 2 + (1 + ‖x‖ ^ 2)) |>.ne']

lemma hasFDerivAt_log_spExpDatum_slice (x v : Pos) :
    HasFDerivAt (fun w : Pos => Real.log (spExpDatum (x, w)))
      (toDual ℝ Pos ((-(japaneseBracket (x, v))⁻¹) • v)) v := by
  have hjb := hasFDerivAt_japaneseBracket_slice x v
  have hneg := hjb.neg.add_const (-Real.log (∫ y : Phase, spExpRaw y))
  have hfun : (fun w : Pos => Real.log (spExpDatum (x, w))) =
      fun w : Pos => -japaneseBracket (x, w) + -Real.log (∫ y : Phase, spExpRaw y) := by
    funext w
    rw [log_spExpDatum_eq]
    ring
  rw [hfun]
  convert hneg using 1
  ext w
  simp [toDual_apply_apply]

lemma velocityScore_spExpDatum_const (t : ℝ) (z : Phase) :
    velocityScore (fun _ : ℝ => spExpDatum) t z =
      (-(japaneseBracket z)⁻¹) • z.2 := by
  rw [velocityScore_of_pos _ _ _ (spExpDatum_pos z)]
  have hg : HasGradientAt (fun w : Pos => Real.log (spExpDatum (z.1, w)))
      ((-(japaneseBracket z)⁻¹) • z.2) z.2 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hasFDerivAt_log_spExpDatum_slice z.1 z.2
  exact hg.gradient

lemma spExp_velocityScore_norm_le (z : Phase) :
    ‖velocityScore (fun _ : ℝ => spExpDatum) 0 z‖ ≤ 1 := by
  rw [velocityScore_spExpDatum_const, norm_smul, Real.norm_eq_abs,
    abs_neg, abs_of_pos (inv_pos.mpr (japaneseBracket_pos z))]
  have hv : ‖z.2‖ ≤ japaneseBracket z := le_japaneseBracket_snd z
  have hjbpos : 0 < japaneseBracket z := japaneseBracket_pos z
  rw [inv_mul_eq_div, div_le_one hjbpos]
  exact hv

lemma spExp_velocityScore_lipschitz (z z' : Phase) :
    ‖velocityScore (fun _ : ℝ => spExpDatum) 0 z -
        velocityScore (fun _ : ℝ => spExpDatum) 0 z'‖ ≤ 3 * phaseDist z z' := by
  rw [velocityScore_spExpDatum_const, velocityScore_spExpDatum_const]
  let jb := japaneseBracket
  have hjbpos : 0 < jb z := japaneseBracket_pos z
  have hjbpos' : 0 < jb z' := japaneseBracket_pos z'
  have hsub : (-(jb z)⁻¹) • z.2 - (-(jb z')⁻¹) • z'.2 =
      (-(jb z)⁻¹) • (z.2 - z'.2) + ((jb z')⁻¹ - (jb z)⁻¹) • z'.2 := by
    rw [smul_sub]
    simp only [sub_smul, neg_smul]
    abel
  rw [hsub]
  have hdist0 : 0 ≤ phaseDist z z' := phaseDist_nonneg z z'
  have hvsub : ‖z.2 - z'.2‖ ≤ phaseDist z z' := by
    have h := prod_norm_le_phaseDist z z'
    have h2 : ‖z.2 - z'.2‖ ≤ ‖z - z'‖ := by
      rw [Prod.norm_def]; exact le_max_right _ _
    exact h2.trans h
  have h1 : ‖(-(jb z)⁻¹) • (z.2 - z'.2)‖ ≤ phaseDist z z' := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hjbpos)]
    calc (jb z)⁻¹ * ‖z.2 - z'.2‖ ≤ 1 * ‖z.2 - z'.2‖ := by
          gcongr
          rw [inv_le_one₀ hjbpos]
          exact one_le_japaneseBracket z
      _ = ‖z.2 - z'.2‖ := one_mul _
      _ ≤ phaseDist z z' := hvsub
  let jbdiff : ℝ := jb z - jb z'
  have hjb_diff : |jb z - jb z'| ≤ 2 * phaseDist z z' :=
    japaneseBracket_lipschitz_phaseDist z z'
  have h2 : ‖((jb z')⁻¹ - (jb z)⁻¹) • z'.2‖ ≤ 2 * phaseDist z z' := by
    rw [norm_smul, Real.norm_eq_abs]
    have hdiff : (jb z')⁻¹ - (jb z)⁻¹ = (jb z - jb z') / (jb z * jb z') := by
      field_simp [hjbpos.ne', hjbpos'.ne']
    rw [hdiff, abs_div, abs_of_pos (mul_pos hjbpos hjbpos')]
    have hv' : ‖z'.2‖ ≤ jb z' := le_japaneseBracket_snd z'
    have hjbge1 : 1 ≤ jb z := one_le_japaneseBracket z
    have hfac : |jb z - jb z'| / (jb z * jb z') * ‖z'.2‖ ≤ |jb z - jb z'| := by
      rw [div_mul_eq_mul_div]
      have hnum : |jb z - jb z'| * ‖z'.2‖ ≤ |jb z - jb z'| * jb z' := by
        exact mul_le_mul_of_nonneg_left hv' (abs_nonneg _)
      calc |jb z - jb z'| * ‖z'.2‖ / (jb z * jb z')
          ≤ |jb z - jb z'| * jb z' / (jb z * jb z') := by
            exact div_le_div_of_nonneg_right hnum (by positivity)
        _ = |jb z - jb z'| / jb z := by
            field_simp [hjbpos.ne', hjbpos'.ne']
        _ ≤ |jb z - jb z'| := by
            rw [div_le_iff₀ hjbpos]
            nlinarith [abs_nonneg (jb z - jb z')]
    calc |jb z - jb z'| / (jb z * jb z') * ‖z'.2‖
        ≤ |jb z - jb z'| := hfac
      _ = |jb z - jb z'| * 1 := (mul_one _).symm
      _ ≤ (2 * phaseDist z z') * 1 := by gcongr
      _ = 2 * phaseDist z z' := mul_one _
  calc ‖(-(jb z)⁻¹) • (z.2 - z'.2) + ((jb z')⁻¹ - (jb z)⁻¹) • z'.2‖
      ≤ ‖(-(jb z)⁻¹) • (z.2 - z'.2)‖ + ‖((jb z')⁻¹ - (jb z)⁻¹) • z'.2‖ := norm_add_le _ _
    _ ≤ phaseDist z z' + 2 * phaseDist z z' := add_le_add h1 h2
    _ = 3 * phaseDist z z' := by ring

theorem spExpDatum_uniformBoundedLipschitzScore (T : ℝ) :
    UniformBoundedLipschitzScore T (fun _ : ℝ => spExpDatum) := by
  constructor
  · refine ⟨1, zero_le_one, fun t _ z => ?_⟩
    have e : velocityScore (fun _ : ℝ => spExpDatum) t z =
        velocityScore (fun _ : ℝ => spExpDatum) 0 z := rfl
    rw [e]
    exact spExp_velocityScore_norm_le z
  · refine ⟨3, by norm_num, fun t _ z z' => ?_⟩
    have e1 : velocityScore (fun _ : ℝ => spExpDatum) t z =
        velocityScore (fun _ : ℝ => spExpDatum) 0 z := rfl
    have e2 : velocityScore (fun _ : ℝ => spExpDatum) t z' =
        velocityScore (fun _ : ℝ => spExpDatum) 0 z' := rfl
    rw [e1, e2]
    exact spExp_velocityScore_lipschitz z z'

end RieszChaos.I1

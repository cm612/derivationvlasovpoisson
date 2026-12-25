module

public import ChaosF.Setting.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.TangentCone.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import ChaosF.Section3.Proofs.MxJ
public import ChaosF.Section3.Proofs.MxBeta

/-! # Part F, Section 3: iterated bounds of homogeneous functions (FILE MxSymb, prefix `mx_`)

A function `F` on a finite-dimensional space which is smooth off the origin and homogeneous of
degree `k` satisfies `‖D^m F x‖ ≤ C ‖x‖^(k-m)`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

section Hom

open scoped Pointwise

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- Scaling identity for the iterated derivative off the origin. -/
lemma mx_scale_le (F : E → G) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F {0}ᶜ) (k : ℤ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ z : E, z ≠ 0 → F (r • z) = r ^ k • F z)
    {r : ℝ} (hr : 0 < r) (m : ℕ) {x : E} (hx : x ≠ 0) :
    r ^ k * ‖iteratedFDerivWithin ℝ m F {0}ᶜ x‖ ≤
      r ^ m * ‖iteratedFDerivWithin ℝ m F {0}ᶜ (r • x)‖ := by
  have hU : UniqueDiffOn ℝ ({0}ᶜ : Set E) := isOpen_compl_singleton.uniqueDiffOn
  set L : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ E with hL
  have hLx : ∀ z, L z = r • z := fun z => by simp [hL]
  have hLnorm : ‖L‖ ≤ r := by
    refine ContinuousLinearMap.opNorm_le_bound _ hr.le (fun z => ?_)
    rw [hLx, norm_smul, Real.norm_of_nonneg hr.le]
  have hpre : L ⁻¹' ({0}ᶜ : Set E) = {0}ᶜ := by
    ext z
    simp [hLx, hr.ne']
  have hxs : x ∈ ({0}ᶜ : Set E) := hx
  have hrx : r • x ∈ ({0}ᶜ : Set E) := by
    simp [hr.ne', hx]
  have hcomp := L.iteratedFDerivWithin_comp_right hF hU
    (by rw [hpre]; exact hU) (x := x) (by rw [hLx]; exact hrx) (i := m) (by simp)
  rw [hpre, hLx] at hcomp
  have hEq : EqOn (F ∘ L) (fun z => r ^ k • F z) ({0}ᶜ : Set E) := by
    intro z hz
    simp only [Function.comp_apply, hLx]
    exact hhom r hr z hz
  have hsmul : iteratedFDerivWithin ℝ m (fun z => r ^ k • F z) {0}ᶜ x
      = r ^ k • iteratedFDerivWithin ℝ m F {0}ᶜ x :=
    iteratedFDerivWithin_const_smul_apply ((hF.of_le (by simp)).contDiffWithinAt hxs) hU hxs
  have hcongr := iteratedFDerivWithin_congr (𝕜 := ℝ) hEq hxs m
  rw [hsmul] at hcongr
  have hnorm : ‖iteratedFDerivWithin ℝ m (F ∘ L) {0}ᶜ x‖
      ≤ ‖iteratedFDerivWithin ℝ m F {0}ᶜ (r • x)‖ * r ^ m := by
    rw [hcomp]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    gcongr
  rw [hcongr, norm_smul, Real.norm_of_nonneg (zpow_nonneg hr.le k)] at hnorm
  nlinarith [hnorm]

/-- Iterated bounds of a function homogeneous of degree `k`, off the origin. -/
lemma mx_hom_bound [FiniteDimensional ℝ E] (F : E → G) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F {0}ᶜ)
    (k : ℤ) (hhom : ∀ r : ℝ, 0 < r → ∀ z : E, z ≠ 0 → F (r • z) = r ^ k • F z) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, x ≠ 0 → ‖iteratedFDeriv ℝ m F x‖ ≤ C * ‖x‖ ^ (k - m) := by
  have hU : UniqueDiffOn ℝ ({0}ᶜ : Set E) := isOpen_compl_singleton.uniqueDiffOn
  have hcont : ContinuousOn (fun z => ‖iteratedFDerivWithin ℝ m F {0}ᶜ z‖) {0}ᶜ :=
    (hF.continuousOn_iteratedFDerivWithin (m := m) (by exact_mod_cast le_top) hU).norm
  have hsub : Metric.sphere (0 : E) 1 ⊆ ({0}ᶜ : Set E) := by
    intro z hz h
    rw [mem_sphere_zero_iff_norm, h, norm_zero] at hz
    exact zero_ne_one hz
  obtain ⟨C₀, hC₀⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
    (hcont.mono hsub)
  refine ⟨max C₀ 0, le_max_right _ _, fun x hx => ?_⟩
  have hρ : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hr : 0 < ‖x‖⁻¹ := inv_pos.2 hρ
  have hy : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hρ.ne']
  have hbound : ‖iteratedFDerivWithin ℝ m F {0}ᶜ (‖x‖⁻¹ • x)‖ ≤ max C₀ 0 := by
    have h := hC₀ _ hy
    simp only [norm_norm] at h
    exact h.trans (le_max_left _ _)
  have hsc := mx_scale_le F hF k hhom hr m hx
  have hxs : x ∈ ({0}ᶜ : Set E) := hx
  rw [← iteratedFDerivWithin_of_isOpen m isOpen_compl_singleton hxs]
  set ρ := ‖x‖ with hρdef
  set a := ‖iteratedFDerivWithin ℝ m F {0}ᶜ x‖ with ha
  set N := ‖iteratedFDerivWithin ℝ m F {0}ᶜ (ρ⁻¹ • x)‖ with hN
  set M := max C₀ 0 with hMdef
  have hk : (0 : ℝ) < ρ ^ k := zpow_pos hρ k
  have hm' : (0 : ℝ) < ρ ^ m := pow_pos hρ m
  have e1 : (ρ⁻¹) ^ k = (ρ ^ k)⁻¹ := inv_zpow ρ k
  have e2 : (ρ⁻¹) ^ m = (ρ ^ m)⁻¹ := inv_pow ρ m
  have hsc' : (ρ ^ k)⁻¹ * a ≤ (ρ ^ m)⁻¹ * N := by
    have h := hsc
    rw [e1, e2] at h
    exact h
  have h3 : a ≤ ρ ^ k * (ρ ^ m)⁻¹ * N := by
    calc a = ρ ^ k * ((ρ ^ k)⁻¹ * a) := by field_simp
      _ ≤ ρ ^ k * ((ρ ^ m)⁻¹ * N) := by gcongr
      _ = ρ ^ k * (ρ ^ m)⁻¹ * N := by ring
  have h4 : ρ ^ k * (ρ ^ m)⁻¹ = ρ ^ (k - m) := by
    rw [zpow_sub₀ hρ.ne', zpow_natCast, div_eq_mul_inv]
  calc a ≤ ρ ^ k * (ρ ^ m)⁻¹ * N := h3
    _ ≤ ρ ^ k * (ρ ^ m)⁻¹ * M := by gcongr
    _ = M * ρ ^ (k - m) := by rw [h4]; ring

/-- Slices `w ↦ F(a,w)` with `a ≠ 0` of a function smooth off the origin. -/
lemma mx_slice_le {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (F : ℝ × E' → G) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F {0}ᶜ) {a : ℝ} (ha : a ≠ 0) (m : ℕ)
    (v : E') :
    ‖iteratedFDeriv ℝ m (fun w : E' => F (a, w)) v‖ ≤ ‖iteratedFDeriv ℝ m F (a, v)‖ := by
  set c : ℝ × E' := (a, 0) with hc
  set J : E' →L[ℝ] ℝ × E' := ContinuousLinearMap.inr ℝ ℝ E' with hJdef
  set T : Set (ℝ × E') := (fun z => c + z) ⁻¹' {0}ᶜ with hT
  have hH : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => F (c + z)) T :=
    hF.comp (contDiff_const.add contDiff_id).contDiffOn (fun z hz => hz)
  have hTU : UniqueDiffOn ℝ T :=
    (isOpen_compl_singleton.preimage (continuous_const.add continuous_id)).uniqueDiffOn
  have hJT : J ⁻¹' T = univ := by
    ext w
    simp [hT, hc, hJdef, ha]
  have hJv : J v ∈ T := by
    rw [← mem_preimage, hJT]; trivial
  have hcomp := J.iteratedFDerivWithin_comp_right hH hTU
    (by rw [hJT]; exact uniqueDiffOn_univ) hJv (i := m) (by simp)
  rw [hJT] at hcomp
  have hset : c +ᵥ T = ({0}ᶜ : Set (ℝ × E')) := by
    ext z
    rw [Set.mem_vadd_set]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hz
      exact ⟨z - c, by rw [hT, mem_preimage]; simpa using hz, by simp [vadd_eq_add]⟩
  have hTrans := iteratedFDerivWithin_comp_add_left (𝕜 := ℝ) (f := F) (s := T) m c (J v)
  rw [hset] at hTrans
  have hfun : (fun w : E' => F (a, w)) = (fun z => F (c + z)) ∘ J := by
    funext w; simp [hc, hJdef]
  have hJv' : c + J v = (a, v) := by simp [hc, hJdef]
  rw [← iteratedFDerivWithin_univ, hfun, hcomp, hTrans, hJv']
  have hxs : (a, v) ∈ ({0}ᶜ : Set (ℝ × E')) := by
    simp [ha]
  rw [← iteratedFDerivWithin_of_isOpen m isOpen_compl_singleton hxs]
  have hJn : ‖J‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w => ?_)
    simp [hJdef, Prod.norm_def]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hJn)

end Hom

section Concrete

open scoped Pointwise

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Equivalence of the powers of `‖(a,v)‖` and of `√(a²+|v|²)` up to a constant. -/
lemma mx_zpow_equiv {x S : ℝ} (hx : 0 < x) (hS : x ≤ S) (hS2 : S ≤ 2 * x) (p : ℤ) :
    x ^ p ≤ (2 : ℝ) ^ p.natAbs * S ^ p := by
  have hS0 : 0 < S := lt_of_lt_of_le hx hS
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg p
  · simp only [zpow_natCast, Int.natAbs_natCast]
    calc x ^ n ≤ S ^ n := pow_le_pow_left₀ hx.le hS _
      _ ≤ 2 ^ n * S ^ n := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  · simp only [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    have hxn : 0 < x ^ n := pow_pos hx n
    have hSn : 0 < S ^ n := pow_pos hS0 n
    have h1 : S ^ n ≤ 2 ^ n * x ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hS0.le (by linarith) n
    rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hxn hSn, one_mul]
    exact h1

/-- Uniform bound of the slices `w ↦ F(a,w)` of a homogeneous function, with the square root. -/
lemma mx_slice_sqrt (F : ℝ × Pos → G) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F {0}ᶜ) (k : ℤ)
    (hhom : ∀ r : ℝ, 0 < r → ∀ z : ℝ × Pos, z ≠ 0 → F (r • z) = r ^ k • F z) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a : ℝ, a ≠ 0 → ∀ v : Pos, ∀ m ≤ N,
      ‖iteratedFDeriv ℝ m (fun w : Pos => F (a, w)) v‖ ≤
        K * (√(a ^ 2 + ‖v‖ ^ 2)) ^ (k - m) := by
  choose C hC0 hC using fun m : ℕ => mx_hom_bound F hF k hhom m
  refine ⟨∑ m ∈ Finset.range (N + 1), C m * (2 : ℝ) ^ (k - (m : ℤ)).natAbs,
    Finset.sum_nonneg (fun m _ => mul_nonneg (hC0 m) (by positivity)), ?_⟩
  intro a ha v m hm
  set x := ‖((a, v) : ℝ × Pos)‖ with hxdef
  set S := √(a ^ 2 + ‖v‖ ^ 2) with hSdef
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hxpos : 0 < x := norm_pos_iff.2 (fun h => ha (congrArg Prod.fst h))
  have hxS : x ≤ S := by
    have h1 : ‖a‖ ≤ S := by
      rw [Real.norm_eq_abs]
      exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg ‖v‖])
    have h2 : ‖v‖ ≤ S := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg a])
    rw [hxdef, Prod.norm_def]
    exact max_le h1 h2
  have hS2x : S ≤ 2 * x := by
    have hax : ‖a‖ ≤ x := by
      rw [hxdef, Prod.norm_def]; exact le_max_left _ _
    have hvx : ‖v‖ ≤ x := by
      rw [hxdef, Prod.norm_def]; exact le_max_right _ _
    rw [Real.norm_eq_abs] at hax
    rw [hSdef, show 2 * x = √((2 * x) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [sq_abs a, abs_nonneg a, norm_nonneg v]
  have hne : ((a, v) : ℝ × Pos) ≠ 0 := fun h => ha (congrArg Prod.fst h)
  have hsl := mx_slice_le F hF ha m v
  have hD := hC m (a, v) hne
  have hzp := mx_zpow_equiv hxpos hxS hS2x (k - m)
  have hterm : C m * (2 : ℝ) ^ (k - (m : ℤ)).natAbs ≤
      ∑ m ∈ Finset.range (N + 1), C m * (2 : ℝ) ^ (k - (m : ℤ)).natAbs :=
    Finset.single_le_sum (f := fun m : ℕ => C m * (2 : ℝ) ^ (k - (m : ℤ)).natAbs)
      (fun m _ => mul_nonneg (hC0 m) (by positivity)) (Finset.mem_range.2 (by omega))
  calc ‖iteratedFDeriv ℝ m (fun w : Pos => F (a, w)) v‖ ≤ ‖iteratedFDeriv ℝ m F (a, v)‖ := hsl
    _ ≤ C m * x ^ (k - m) := hD
    _ ≤ C m * ((2 : ℝ) ^ (k - (m : ℤ)).natAbs * S ^ (k - m)) :=
        mul_le_mul_of_nonneg_left hzp (hC0 m)
    _ = (C m * (2 : ℝ) ^ (k - (m : ℤ)).natAbs) * S ^ (k - m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hterm (zpow_nonneg hS0 _)

/-- The numerator-denominator pair `(a²+|v|²)⁻¹ v` on `ℝ × Pos`, homogeneous of degree `-1`. -/
noncomputable def mx_F1 (p : ℝ × Pos) : Pos := ((p.1 ^ 2 + ‖p.2‖ ^ 2)⁻¹) • p.2

/-- The scalar `(a²+|v|²)⁻¹` on `ℝ × Pos`, homogeneous of degree `-2`. -/
noncomputable def mx_F2 (p : ℝ × Pos) : ℝ := (p.1 ^ 2 + ‖p.2‖ ^ 2)⁻¹

lemma mx_Q_ne {p : ℝ × Pos} (hp : p ≠ 0) : p.1 ^ 2 + ‖p.2‖ ^ 2 ≠ 0 := by
  intro h
  have a1 : p.1 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖p.2‖]) (sq_nonneg _)
  have a2 : ‖p.2‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg p.1]) (sq_nonneg _)
  have h1 : p.1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 a1
  have h2 : p.2 = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 a2)
  exact hp (Prod.ext h1 h2)

lemma mx_F1_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) mx_F1 {0}ᶜ := by
  intro p hp
  have hQ : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × Pos => q.1 ^ 2 + ‖q.2‖ ^ 2) p :=
    ((contDiff_fst.pow 2).add ((contDiff_norm_sq ℝ).comp contDiff_snd)).contDiffAt
  exact ((hQ.inv (mx_Q_ne hp)).smul contDiffAt_snd).contDiffWithinAt

lemma mx_F2_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) mx_F2 {0}ᶜ := by
  intro p hp
  have hQ : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × Pos => q.1 ^ 2 + ‖q.2‖ ^ 2) p :=
    ((contDiff_fst.pow 2).add ((contDiff_norm_sq ℝ).comp contDiff_snd)).contDiffAt
  exact (hQ.inv (mx_Q_ne hp)).contDiffWithinAt

lemma mx_F1_hom (r : ℝ) (hr : 0 < r) (z : ℝ × Pos) :
    mx_F1 (r • z) = r ^ (-1 : ℤ) • mx_F1 z := by
  simp only [mx_F1, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg hr.le]
  have e : (r * z.1) ^ 2 + (r * ‖z.2‖) ^ 2 = r ^ 2 * (z.1 ^ 2 + ‖z.2‖ ^ 2) := by ring
  rw [e, mul_inv, smul_smul, smul_smul]
  congr 1
  rw [zpow_neg_one]
  field_simp

lemma mx_F2_hom (r : ℝ) (hr : 0 < r) (z : ℝ × Pos) :
    mx_F2 (r • z) = r ^ (-2 : ℤ) • mx_F2 z := by
  simp only [mx_F2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg hr.le]
  have e : (r * z.1) ^ 2 + (r * ‖z.2‖) ^ 2 = r ^ 2 * (z.1 ^ 2 + ‖z.2‖ ^ 2) := by ring
  rw [e, mul_inv, zpow_neg, zpow_two]
  ring

/-- Iterated bounds of `mx_J a` (all `m ≤ 4`), with the homogeneous symbol `⟨a,v⟩^{-(m+1)}`. -/
theorem mx_J_iter : ∃ C : ℝ, ∀ a : ℝ, 0 < a → ∀ v : Pos, ∀ m : ℕ, m ≤ 4 →
    ‖iteratedFDeriv ℝ m (mx_J a) v‖ ≤ C * (√(a ^ 2 + ‖v‖ ^ 2)) ^ (-((m : ℤ) + 1)) := by
  obtain ⟨K, -, hK⟩ := mx_slice_sqrt mx_F1 mx_F1_contDiffOn (-1)
    (fun r hr z _ => mx_F1_hom r hr z) 4
  refine ⟨K, fun a ha v m hm => ?_⟩
  have hfun : mx_J a = fun w : Pos => mx_F1 (a, w) := by
    funext w; simp [mx_J, mx_c, mx_F1]
  have h := hK a ha.ne' v m hm
  rw [hfun]
  have e : (-1 - (m : ℤ)) = -((m : ℤ) + 1) := by ring
  rwa [e] at h

/-- Iterated bounds of `mx_c a` (all `m ≤ 4`), with the symbol `⟨a,v⟩^{-(m+2)}`. -/
theorem mx_c_iter : ∃ C : ℝ, ∀ a : ℝ, 0 < a → ∀ v : Pos, ∀ m : ℕ, m ≤ 4 →
    ‖iteratedFDeriv ℝ m (mx_c a) v‖ ≤ C * (√(a ^ 2 + ‖v‖ ^ 2)) ^ (-((m : ℤ) + 2)) := by
  obtain ⟨K, -, hK⟩ := mx_slice_sqrt mx_F2 mx_F2_contDiffOn (-2)
    (fun r hr z _ => mx_F2_hom r hr z) 4
  refine ⟨K, fun a ha v m hm => ?_⟩
  have hfun : mx_c a = fun w : Pos => mx_F2 (a, w) := by
    funext w; simp [mx_c, mx_F2]
  have h := hK a ha.ne' v m hm
  rw [hfun]
  have e : (-2 - (m : ℤ)) = -((m : ℤ) + 2) := by ring
  rwa [e] at h

/-- The square root of `1+|p₁|²+|p₂|²`, with its homogeneous extension of degree one. -/
noncomputable def mx_rhoF (p : ℝ × Phase) : ℝ := √(p.1 ^ 2 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2)

lemma mx_Q2_ne {p : ℝ × Phase} (hp : p ≠ 0) : p.1 ^ 2 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 ≠ 0 := by
  intro h
  have a1 : p.1 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖p.2.1‖, sq_nonneg ‖p.2.2‖])
    (sq_nonneg _)
  have a2 : ‖p.2.1‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg p.1, sq_nonneg ‖p.2.2‖])
    (sq_nonneg _)
  have a3 : ‖p.2.2‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg p.1, sq_nonneg ‖p.2.1‖])
    (sq_nonneg _)
  have h1 : p.1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 a1
  have h2 : p.2.1 = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 a2)
  have h3 : p.2.2 = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 a3)
  exact hp (Prod.ext h1 (Prod.ext h2 h3))

lemma mx_rhoF_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) mx_rhoF {0}ᶜ := by
  intro p hp
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Phase => q.1 ^ 2) := contDiff_fst.pow 2
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Phase => ‖q.2.1‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_snd)
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × Phase => ‖q.2.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd)
  have hQ : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × Phase => q.1 ^ 2 + ‖q.2.1‖ ^ 2 + ‖q.2.2‖ ^ 2) p :=
    ((h1.add h2).add h3).contDiffAt
  exact (hQ.sqrt (mx_Q2_ne hp)).contDiffWithinAt

lemma mx_rhoF_hom (r : ℝ) (hr : 0 < r) (z : ℝ × Phase) :
    mx_rhoF (r • z) = r ^ (1 : ℤ) • mx_rhoF z := by
  simp only [mx_rhoF, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg hr.le, zpow_one]
  have e : (r * z.1) ^ 2 + (r * ‖z.2.1‖) ^ 2 + (r * ‖z.2.2‖) ^ 2
      = r ^ 2 * (z.1 ^ 2 + ‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2) := by ring
  rw [e, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]

/-- Iterated bounds of `ρ(p) = √(1+|p₁|²+|p₂|²)` for `1 ≤ m ≤ 4`. -/
theorem mx_rho_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ q : Phase, ∀ m : ℕ, 1 ≤ m → m ≤ 4 →
    ‖iteratedFDeriv ℝ m (fun q : Phase => √(1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) q‖ ≤ K := by
  choose C hC0 hC using fun m : ℕ => mx_hom_bound mx_rhoF mx_rhoF_contDiffOn 1
    (fun r hr z _ => mx_rhoF_hom r hr z) m
  refine ⟨∑ m ∈ Finset.range 5, C m, Finset.sum_nonneg (fun m _ => hC0 m), ?_⟩
  intro q m hm1 hm4
  have hfun : (fun q : Phase => √(1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) = fun q => mx_rhoF (1, q) := by
    funext q; simp [mx_rhoF]
  rw [hfun]
  have hsl := mx_slice_le mx_rhoF mx_rhoF_contDiffOn one_ne_zero m q
  have hne : ((1 : ℝ), q) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have hD := hC m (1, q) hne
  have hge : 1 ≤ ‖((1 : ℝ), q)‖ := by
    rw [Prod.norm_def]
    exact le_max_of_le_left (by simp)
  have hzp : ‖((1 : ℝ), q)‖ ^ (1 - (m : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ hge (by omega)
  have hle : C m ≤ ∑ m ∈ Finset.range 5, C m :=
    Finset.single_le_sum (f := C) (fun m _ => hC0 m) (Finset.mem_range.2 (by omega))
  calc ‖iteratedFDeriv ℝ m (fun w : Phase => mx_rhoF (1, w)) q‖
      ≤ ‖iteratedFDeriv ℝ m mx_rhoF (1, q)‖ := hsl
    _ ≤ C m * ‖((1 : ℝ), q)‖ ^ (1 - (m : ℤ)) := hD
    _ ≤ C m * 1 := mul_le_mul_of_nonneg_left hzp (hC0 m)
    _ ≤ _ := by rw [mul_one]; exact hle

/-- Iterated bounds of the exponential weight: `‖D^m mx_be p‖ ≤ C mx_be p` for `m ≤ 4`. -/
theorem mx_be_iter : ∃ C : ℝ, ∀ p : Phase, ∀ m : ℕ, m ≤ 4 →
    ‖iteratedFDeriv ℝ m mx_be p‖ ≤ C * mx_be p := by
  obtain ⟨K, hK0, hK⟩ := mx_rho_bound
  set D : ℝ := max K 1 with hDdef
  have hD1 : 1 ≤ D := le_max_right _ _
  have hKD : K ≤ D := le_max_left _ _
  refine ⟨24 * D ^ 4 + 1, fun p m hm => ?_⟩
  have hbe : mx_be = Real.exp ∘ (-(fun q : Phase => √(1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) := rfl
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (mx_be_pos p).le]
    have : 1 ≤ 24 * D ^ 4 + 1 := by
      have : 1 ≤ D ^ 4 := one_le_pow₀ hD1
      linarith
    exact le_mul_of_one_le_left (mx_be_pos p).le this
  · have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun q : Phase => √(1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) := by
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : Phase => 1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) :=
        (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_fst)).add
          ((contDiff_norm_sq ℝ).comp contDiff_snd)
      exact h1.sqrt (fun q => by positivity)
    have hf : ContDiff ℝ (⊤ : ℕ∞) (-(fun q : Phase => √(1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) :=
      hsq.neg
    have hg : ContDiff ℝ (⊤ : ℕ∞) Real.exp := Real.contDiff_exp
    have hC : ∀ i, i ≤ m → ‖iteratedFDeriv ℝ i Real.exp
        ((-(fun q : Phase => √(1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) p)‖ ≤
          Real.exp ((-(fun q : Phase => √(1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) p) := by
      intro i _
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    have hD : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i
        (-(fun q : Phase => √(1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) p‖ ≤ D ^ i := by
      intro i hi1 hi2
      rw [iteratedFDeriv_neg_apply, norm_neg]
      have h := hK p i hi1 (by omega)
      calc ‖iteratedFDeriv ℝ i (fun q : Phase => √(1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)) p‖ ≤ K := h
        _ ≤ D := hKD
        _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)
    have key := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := m) hg hf
      (by exact_mod_cast le_top) p hC hD
    rw [hbe]
    have hfac : ((m.factorial : ℕ) : ℝ) ≤ 24 := by
      exact_mod_cast (Nat.factorial_le hm).trans (by decide)
    have hpow : D ^ m ≤ D ^ 4 := pow_le_pow_right₀ hD1 hm
    have hE : 0 ≤ Real.exp ((-(fun q : Phase => √(1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) p) :=
      (Real.exp_pos _).le
    calc ‖iteratedFDeriv ℝ m (Real.exp ∘ (-(fun q : Phase => √(1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2)))) p‖
        ≤ (m.factorial : ℝ) * Real.exp ((-(fun q : Phase => √(1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) p) *
            D ^ m := key
      _ ≤ 24 * Real.exp ((-(fun q : Phase => √(1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) p) * D ^ 4 := by
          gcongr
      _ ≤ (24 * D ^ 4 + 1) * Real.exp ((-(fun q : Phase => √(1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2))) p) := by
          nlinarith [hE]

end Concrete

end ChaosF.Proofs

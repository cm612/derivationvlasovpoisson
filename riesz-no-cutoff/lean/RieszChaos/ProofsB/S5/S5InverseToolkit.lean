module

public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

open scoped BigOperators

namespace RieszChaos.ProofsB.S5InverseToolkit

/-! Neumann-series inverse bounds and explicit Lipschitz estimates in a complete normed ring. -/
section NormedRing

variable {R : Type*} [NormedRing R] [NormOneClass R] [HasSummableGeomSeries R]

omit [NormOneClass R] in
lemma val_inv_oneSub_eq_tsum (t : R) (ht : ‖t‖ < 1) :
    (((Units.oneSub t ht)⁻¹ : Rˣ) : R) = ∑' n : ℕ, t ^ n := by
  rw [← NormedRing.inverse_one_sub t ht, ← geom_series_eq_inverse t ht]

lemma norm_inv_oneSub_le (t : R) (ht : ‖t‖ < 1) :
    ‖(((Units.oneSub t ht)⁻¹ : Rˣ) : R)‖ ≤ (1 - ‖t‖)⁻¹ := by
  rw [val_inv_oneSub_eq_tsum]
  have hgeom : Summable (fun n : ℕ => ‖t‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg t) ht
  have hnormsum : Summable (fun n : ℕ => ‖t ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hgeom
    intro n
    exact norm_pow_le t n
  calc ‖∑' n : ℕ, t ^ n‖ ≤ ∑' n : ℕ, ‖t ^ n‖ := norm_tsum_le_tsum_norm hnormsum
    _ ≤ ∑' n : ℕ, ‖t‖ ^ n := by
      refine Summable.tsum_le_tsum ?_ hnormsum hgeom
      intro n
      exact norm_pow_le t n
    _ = (1 - ‖t‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg t) ht

lemma norm_inv_oneSub_sub_one_le (t : R) (ht : ‖t‖ < 1) :
    ‖(((Units.oneSub t ht)⁻¹ : Rˣ) : R) - 1‖ ≤ ‖t‖ * (1 - ‖t‖)⁻¹ := by
  set s : R := (((Units.oneSub t ht)⁻¹ : Rˣ) : R)
  have hmul : (1 - t) * s = 1 := by simp [s, Units.val_oneSub]
  have hs : s - 1 = t * s := by
    have h1 : s = (1 - t) * s + t * s := by noncomm_ring
    calc s - 1 = ((1 - t) * s + t * s) - 1 := by rw [← h1]
      _ = 1 + t * s - 1 := by rw [hmul]
      _ = t * s := by noncomm_ring
  calc ‖s - 1‖ = ‖t * s‖ := by rw [hs]
    _ ≤ ‖t‖ * ‖s‖ := norm_mul_le t s
    _ ≤ ‖t‖ * (1 - ‖t‖)⁻¹ := by
      exact mul_le_mul_of_nonneg_left (norm_inv_oneSub_le t ht) (norm_nonneg t)

/-- The unit `1 + t` for `‖t‖ < 1`, built from `Units.oneSub (-t)`. -/
noncomputable def oneAddUnit (t : R) (h : ‖t‖ < 1) : Rˣ :=
  Units.oneSub (-t) (by simpa using h)

omit [NormOneClass R] in
lemma oneAddUnit_val (t : R) (h : ‖t‖ < 1) :
    (oneAddUnit t h : R) = 1 + t := by
  simp [oneAddUnit, Units.val_oneSub]

lemma norm_inv_oneAddUnit_le (t : R) (h : ‖t‖ < 1) :
    ‖(((oneAddUnit t h)⁻¹ : Rˣ) : R)‖ ≤ (1 - ‖t‖)⁻¹ := by
  simpa [oneAddUnit, norm_neg] using norm_inv_oneSub_le (-t) (by simpa using h)

lemma norm_inv_oneAddUnit_sub_one_le (t : R) (h : ‖t‖ < 1) :
    ‖(((oneAddUnit t h)⁻¹ : Rˣ) : R) - 1‖ ≤ ‖t‖ / (1 - ‖t‖) := by
  simpa [oneAddUnit, norm_neg, div_eq_mul_inv] using norm_inv_oneSub_sub_one_le (-t) (by simpa using h)

lemma norm_inv_oneAddUnit_sub_inv_oneAddUnit_le (t s : R) (ht : ‖t‖ < 1) (hs : ‖s‖ < 1) :
    ‖(((oneAddUnit t ht)⁻¹ : Rˣ) : R) - (((oneAddUnit s hs)⁻¹ : Rˣ) : R)‖ ≤
      ‖t - s‖ * (1 - ‖t‖)⁻¹ * (1 - ‖s‖)⁻¹ := by
  set U : R := (((oneAddUnit t ht)⁻¹ : Rˣ) : R)
  set V : R := (((oneAddUnit s hs)⁻¹ : Rˣ) : R)
  have hUt : U * (1 + t) = 1 := by
    have := Units.inv_val (oneAddUnit t ht)
    simp [U, oneAddUnit_val]
  have hVs : (1 + s) * V = 1 := by
    have := Units.val_inv (oneAddUnit s hs)
    simp [V, oneAddUnit_val]
  have h1 : U * (1 + t) * V = V := by rw [hUt]; noncomm_ring
  have h2 : U * (1 + s) * V = U := by rw [mul_assoc, hVs, mul_one]
  have hVU : V - U = U * (t - s) * V := by
    calc V - U = U * (1 + t) * V - U * (1 + s) * V := by rw [h1, h2]
      _ = (U * (1 + t) - U * (1 + s)) * V := by noncomm_ring
      _ = U * (t - s) * V := by noncomm_ring
  calc ‖U - V‖ = ‖V - U‖ := norm_sub_rev U V
    _ = ‖U * (t - s) * V‖ := by rw [hVU]
    _ ≤ ‖U * (t - s)‖ * ‖V‖ := norm_mul_le _ _
    _ ≤ (‖U‖ * ‖t - s‖) * ‖V‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ ((1 - ‖t‖)⁻¹ * ‖t - s‖) * (1 - ‖s‖)⁻¹ := by
      gcongr
      · exact norm_inv_oneAddUnit_le t ht
      · exact norm_inv_oneAddUnit_le s hs
    _ = ‖t - s‖ * (1 - ‖t‖)⁻¹ * (1 - ‖s‖)⁻¹ := by ring

end NormedRing

/-! Continuous linear endomorphisms near the identity -/
section ContinuousLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

noncomputable def unitInvCLM (A : E →L[ℝ] E) (hA : ‖A‖ < 1) : E →L[ℝ] E :=
  (((oneAddUnit A hA)⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)

omit [Nontrivial E] in
lemma one_add_mul_unitInvCLM (A : E →L[ℝ] E) (hA : ‖A‖ < 1) :
    (1 + A) * unitInvCLM A hA = 1 := by
  simp [unitInvCLM, oneAddUnit_val]

omit [Nontrivial E] in
lemma unitInvCLM_mul_one_add (A : E →L[ℝ] E) (hA : ‖A‖ < 1) :
    unitInvCLM A hA * (1 + A) = 1 := by
  simp [unitInvCLM, oneAddUnit_val]

lemma norm_unitInvCLM_le (A : E →L[ℝ] E) (hA : ‖A‖ < 1) :
    ‖unitInvCLM A hA‖ ≤ (1 - ‖A‖)⁻¹ := by
  simpa [unitInvCLM] using norm_inv_oneAddUnit_le A hA

lemma norm_unitInvCLM_sub_one_le (A : E →L[ℝ] E) (hA : ‖A‖ < 1) :
    ‖unitInvCLM A hA - 1‖ ≤ ‖A‖ / (1 - ‖A‖) := by
  simpa [unitInvCLM] using norm_inv_oneAddUnit_sub_one_le A hA

lemma norm_unitInvCLM_sub_unitInvCLM_le (A B : E →L[ℝ] E) (hA : ‖A‖ < 1) (hB : ‖B‖ < 1) :
    ‖unitInvCLM A hA - unitInvCLM B hB‖ ≤
      ‖A - B‖ * (1 - ‖A‖)⁻¹ * (1 - ‖B‖)⁻¹ := by
  simpa [unitInvCLM] using norm_inv_oneAddUnit_sub_inv_oneAddUnit_le A B hA hB

omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma norm_one_add_mul_le (A : E →L[ℝ] E) (_hA : ‖A‖ < 1) (x : E) :
    (1 - ‖A‖) * ‖x‖ ≤ ‖(1 + A) x‖ := by
  have hsplit : (1 + A) x = x + A x := by simp
  have hAx : ‖A x‖ ≤ ‖A‖ * ‖x‖ := ContinuousLinearMap.le_opNorm A x
  have htri : ‖x‖ - ‖A x‖ ≤ ‖x + A x‖ := by
    have := norm_sub_norm_le x (-(A x))
    simpa [sub_eq_add_neg] using this
  calc (1 - ‖A‖) * ‖x‖ = ‖x‖ - ‖A‖ * ‖x‖ := by ring
    _ ≤ ‖x‖ - ‖A x‖ := by linarith
    _ ≤ ‖(1 + A) x‖ := by rw [hsplit]; exact htri

omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma inj_of_norm_sub_id_lt_one (T : E →L[ℝ] E) (hT : ‖T - 1‖ < 1) :
    Function.Injective T := by
  intro x y hxy
  have hmul := norm_one_add_mul_le (T - 1) hT (x - y)
  have hTeq : T (x - y) = (1 + (T - 1)) (x - y) := by congr 1; abel
  have hTzero : T (x - y) = 0 := by
    have : T (x - y) = T x - T y := by simp [map_sub]
    rw [this, hxy, sub_self]
  have h0 : ‖(1 + (T - 1)) (x - y)‖ = 0 := by rw [← hTeq, hTzero, norm_zero]
  have hpos : 0 < 1 - ‖T - 1‖ := by linarith
  have hle : (1 - ‖T - 1‖) * ‖x - y‖ ≤ 0 := by rw [h0] at hmul; exact hmul
  have hnormzero : ‖x - y‖ = 0 := by
    by_contra hne
    have hposnorm : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith [mul_pos hpos hposnorm]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnormzero)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma norm_le_of_T (T : E →L[ℝ] E) (hT : ‖T - 1‖ < 1) (x : E) :
    (1 - ‖T - 1‖) * ‖x‖ ≤ ‖T x‖ := by
  have h := norm_one_add_mul_le (T - 1) hT x
  have hTeq : T x = (1 + (T - 1)) x := by congr 1; abel
  simpa [← hTeq] using h

omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma norm_sub_le_inv_mul (T : E →L[ℝ] E) (hT : ‖T - 1‖ < 1) (x y : E) :
    ‖x - y‖ ≤ (1 - ‖T - 1‖)⁻¹ * ‖T x - T y‖ := by
  have hpos : 0 < 1 - ‖T - 1‖ := by linarith
  have h := norm_le_of_T T hT (x - y)
  have hTxy : T (x - y) = T x - T y := by simp [map_sub]
  rw [hTxy] at h
  exact (le_inv_mul_iff₀ hpos).mpr h

omit [Nontrivial E] in
lemma unit_of_close_val (T : E →L[ℝ] E) (hT : ‖T - 1‖ < 1) :
    ((oneAddUnit (T - 1) hT : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = T := by
  rw [oneAddUnit_val]; abel

noncomputable def unitOfClose (T : E →L[ℝ] E) (hT : ‖T - 1‖ < 1) : (E →L[ℝ] E)ˣ where
  val := T
  inv := (oneAddUnit (T - 1) hT).inv
  val_inv := by
    have h := Units.val_inv (oneAddUnit (T - 1) hT)
    rwa [unit_of_close_val T hT] at h
  inv_val := by
    have h := Units.inv_val (oneAddUnit (T - 1) hT)
    rwa [unit_of_close_val T hT] at h

omit [Nontrivial E] in
@[simp] lemma unitOfClose_val (T : E →L[ℝ] E) (hT : ‖T - 1‖ < 1) :
    ((unitOfClose T hT : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = T := rfl

omit [Nontrivial E] in
lemma isUnit_of_norm_sub_id_lt_one (T : E →L[ℝ] E) (hT : ‖T - 1‖ < 1) :
    IsUnit T := ⟨unitOfClose T hT, by simp⟩

omit [Nontrivial E] in
lemma isInvertible_of_norm_sub_id_lt_one (T : E →L[ℝ] E) (hT : ‖T - 1‖ < 1) :
    ContinuousLinearMap.IsInvertible T := by
  refine ⟨ContinuousLinearEquiv.ofUnit (unitOfClose T hT), ?_⟩
  ext x
  change ((unitOfClose T hT : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) x = T x
  rw [unitOfClose_val]

omit [Nontrivial E] in
lemma inverse_eq_unitInvCLM (T : E →L[ℝ] E) (hT : ‖T - 1‖ < 1) :
    ContinuousLinearMap.inverse T = unitInvCLM (T - 1) hT := by
  apply ContinuousLinearMap.inverse_eq (g := unitInvCLM (T - 1) hT)
  · have h := one_add_mul_unitInvCLM (T - 1) hT
    have hTeq : (1 + (T - 1) : E →L[ℝ] E) = T := by abel
    rw [hTeq] at h
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using h
  · have h := unitInvCLM_mul_one_add (T - 1) hT
    have hTeq : (1 + (T - 1) : E →L[ℝ] E) = T := by abel
    rw [hTeq] at h
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using h

lemma norm_inverse_le_of_norm_sub_id_lt_one (T : E →L[ℝ] E) (hT : ‖T - 1‖ < 1) :
    ‖ContinuousLinearMap.inverse T‖ ≤ (1 - ‖T - 1‖)⁻¹ := by
  rw [inverse_eq_unitInvCLM T hT]
  exact norm_unitInvCLM_le _ hT

omit [Nontrivial E] in
lemma det_ne_zero_of_norm_sub_id_lt_one (T : E →L[ℝ] E) (hT : ‖T - 1‖ < 1) :
    T.det ≠ 0 := by
  have hunit : IsUnit T := isUnit_of_norm_sub_id_lt_one T hT
  have hunitLin : IsUnit (T : E →ₗ[ℝ] E) := by
    have hmap := hunit.map (ContinuousLinearMap.toLinearMapRingHom (R₁ := ℝ) (M₁ := E))
    simpa using hmap
  have hdet : IsUnit (LinearMap.det (T : E →ₗ[ℝ] E)) :=
    (LinearMap.isUnit_iff_isUnit_det _).mp hunitLin
  have hdet' : IsUnit T.det := by simpa [ContinuousLinearMap.det] using hdet
  exact hdet'.ne_zero

lemma fderiv_inverse_le_of_close (f : E → E) (x : E)
    (h : ‖fderiv ℝ f x - 1‖ < 1) :
    ContinuousLinearMap.IsInvertible (fderiv ℝ f x) ∧
      Function.Injective (fderiv ℝ f x) ∧
      ‖ContinuousLinearMap.inverse (fderiv ℝ f x)‖ ≤ (1 - ‖fderiv ℝ f x - 1‖)⁻¹ ∧
      (fderiv ℝ f x).det ≠ 0 := by
  refine ⟨isInvertible_of_norm_sub_id_lt_one _ h, inj_of_norm_sub_id_lt_one _ h, ?_,
    det_ne_zero_of_norm_sub_id_lt_one _ h⟩
  rw [inverse_eq_unitInvCLM _ h]
  exact norm_unitInvCLM_le _ h

end ContinuousLinear

/-! Scaled copies of the identity, matching the S5 `u • id` perturbations. -/
section ScaledLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma norm_scaledA_eq (u : ℝ) (hu : 0 < u) (T : E →L[ℝ] E) :
    ‖(u⁻¹ : ℝ) • T - 1‖ = u⁻¹ * ‖T - u • (1 : E →L[ℝ] E)‖ := by
  have hA : (u⁻¹ : ℝ) • T - 1 = (u⁻¹ : ℝ) • (T - u • (1 : E →L[ℝ] E)) := by
    ext x
    simp
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hu.ne', one_smul]
  rw [hA, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu)]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma norm_scaledA_lt_one (u : ℝ) (hu : 0 < u) (T : E →L[ℝ] E)
    (hT : ‖T - u • (1 : E →L[ℝ] E)‖ < u) :
    ‖(u⁻¹ : ℝ) • T - 1‖ < 1 := by
  rw [norm_scaledA_eq u hu T, inv_mul_lt_iff₀ hu]
  simpa using hT

omit [FiniteDimensional ℝ E] [Nontrivial E] in
lemma eq_smul_one_add (u : ℝ) (hu : 0 < u) (T : E →L[ℝ] E) :
    T = (u : ℝ) • (1 + ((u⁻¹ : ℝ) • T - 1)) := by
  ext x
  simp [smul_smul, mul_inv_cancel₀ hu.ne']

noncomputable def invOfScaled (u : ℝ) (A : E →L[ℝ] E) (hA : ‖A‖ < 1) : E →L[ℝ] E :=
  (u⁻¹ : ℝ) • unitInvCLM A hA

omit [Nontrivial E] in
lemma invOfScaled_mul (u : ℝ) (hu : 0 < u) (A : E →L[ℝ] E) (hA : ‖A‖ < 1) :
    ((u : ℝ) • (1 + A)) * invOfScaled u A hA = 1 := by
  unfold invOfScaled
  rw [smul_mul_smul_comm u (1 + A) u⁻¹ (unitInvCLM A hA)]
  rw [mul_inv_cancel₀ hu.ne', one_smul, one_add_mul_unitInvCLM A hA]

omit [Nontrivial E] in
lemma mul_invOfScaled (u : ℝ) (hu : 0 < u) (A : E →L[ℝ] E) (hA : ‖A‖ < 1) :
    invOfScaled u A hA * ((u : ℝ) • (1 + A)) = 1 := by
  unfold invOfScaled
  rw [smul_mul_smul_comm u⁻¹ (unitInvCLM A hA) u (1 + A)]
  rw [inv_mul_cancel₀ hu.ne', one_smul, unitInvCLM_mul_one_add A hA]

noncomputable def scaledUnitInvCLM (u : ℝ) (T : E →L[ℝ] E) (hu : 0 < u)
    (hT : ‖T - u • (1 : E →L[ℝ] E)‖ < u) : E →L[ℝ] E :=
  invOfScaled u ((u⁻¹ : ℝ) • T - 1) (norm_scaledA_lt_one u hu T hT)

omit [Nontrivial E] in
lemma scaled_mul_inv (u : ℝ) (T : E →L[ℝ] E) (hu : 0 < u)
    (hT : ‖T - u • (1 : E →L[ℝ] E)‖ < u) :
    T * scaledUnitInvCLM u T hu hT = 1 := by
  set A : E →L[ℝ] E := (u⁻¹ : ℝ) • T - 1
  have hA : ‖A‖ < 1 := norm_scaledA_lt_one u hu T hT
  have hTeq : T = (u : ℝ) • (1 + A) := eq_smul_one_add u hu T
  have hscaled : scaledUnitInvCLM u T hu hT = invOfScaled u A hA := rfl
  rw [hscaled, hTeq]
  exact invOfScaled_mul u hu A hA

omit [Nontrivial E] in
lemma inv_mul_scaled (u : ℝ) (T : E →L[ℝ] E) (hu : 0 < u)
    (hT : ‖T - u • (1 : E →L[ℝ] E)‖ < u) :
    scaledUnitInvCLM u T hu hT * T = 1 := by
  set A : E →L[ℝ] E := (u⁻¹ : ℝ) • T - 1
  have hA : ‖A‖ < 1 := norm_scaledA_lt_one u hu T hT
  have hTeq : T = (u : ℝ) • (1 + A) := eq_smul_one_add u hu T
  have hscaled : scaledUnitInvCLM u T hu hT = invOfScaled u A hA := rfl
  rw [hscaled, hTeq]
  exact mul_invOfScaled u hu A hA

omit [Nontrivial E] in
lemma isInvertible_of_scaled_close (u : ℝ) (T : E →L[ℝ] E) (hu : 0 < u)
    (hT : ‖T - u • (1 : E →L[ℝ] E)‖ < u) :
    ContinuousLinearMap.IsInvertible T := by
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := scaledUnitInvCLM u T hu hT)
  · have h := scaled_mul_inv u T hu hT
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using h
  · have h := inv_mul_scaled u T hu hT
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using h

lemma norm_scaledUnitInvCLM_le (u : ℝ) (T : E →L[ℝ] E) (hu : 0 < u)
    (hT : ‖T - u • (1 : E →L[ℝ] E)‖ < u) :
    ‖scaledUnitInvCLM u T hu hT‖ ≤ u⁻¹ * (1 - u⁻¹ * ‖T - u • (1 : E →L[ℝ] E)‖)⁻¹ := by
  have hA := norm_scaledA_lt_one u hu T hT
  unfold scaledUnitInvCLM invOfScaled
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu)]
  gcongr
  have h := norm_unitInvCLM_le ((u⁻¹ : ℝ) • T - 1) hA
  rwa [norm_scaledA_eq u hu T] at h

omit [Nontrivial E] in
lemma scaledUnitInvCLM_sub_eq (u : ℝ) (T : E →L[ℝ] E) (hu : 0 < u)
    (hT : ‖T - u • (1 : E →L[ℝ] E)‖ < u) :
    scaledUnitInvCLM u T hu hT - (u⁻¹ : ℝ) • (1 : E →L[ℝ] E) =
      (u⁻¹ : ℝ) • (unitInvCLM ((u⁻¹ : ℝ) • T - 1) (norm_scaledA_lt_one u hu T hT) - 1) := by
  unfold scaledUnitInvCLM invOfScaled
  rw [smul_sub]

lemma norm_scaledUnitInvCLM_sub_smul_inv_le (u : ℝ) (T : E →L[ℝ] E) (hu : 0 < u)
    (hT : ‖T - u • (1 : E →L[ℝ] E)‖ < u) :
    ‖scaledUnitInvCLM u T hu hT - (u⁻¹ : ℝ) • (1 : E →L[ℝ] E)‖ ≤
      u⁻¹ * (u⁻¹ * ‖T - u • (1 : E →L[ℝ] E)‖ /
        (1 - u⁻¹ * ‖T - u • (1 : E →L[ℝ] E)‖)) := by
  have hA := norm_scaledA_lt_one u hu T hT
  rw [scaledUnitInvCLM_sub_eq u T hu hT, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hu)]
  gcongr
  have h := norm_unitInvCLM_sub_one_le ((u⁻¹ : ℝ) • T - 1) hA
  rwa [norm_scaledA_eq u hu T] at h

lemma norm_scaledUnitInvCLM_le_of_twenty (u : ℝ) (T : E →L[ℝ] E) (hu : 0 < u)
    (hT : ‖T - u • (1 : E →L[ℝ] E)‖ ≤ (1 / 20 : ℝ) * u) :
    ‖scaledUnitInvCLM u T hu (by
      have : 0 ≤ ‖T - u • (1 : E →L[ℝ] E)‖ := norm_nonneg _
      nlinarith : ‖T - u • (1 : E →L[ℝ] E)‖ < u)‖ ≤ (20 / 19 : ℝ) * u⁻¹ := by
  set eps := ‖T - u • (1 : E →L[ℝ] E)‖
  have heps_nonneg : 0 ≤ eps := norm_nonneg _
  have hlt : eps < u := by nlinarith
  have h := norm_scaledUnitInvCLM_le u T hu hlt
  have hnormA : u⁻¹ * eps ≤ (1 / 20 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hT (inv_nonneg.mpr hu.le)
    have hcancel : u⁻¹ * ((1 / 20 : ℝ) * u) = (1 / 20 : ℝ) := by field_simp
    rw [hcancel] at hmul
    simpa [eps, mul_comm] using hmul
  have hdenpos : 0 < 1 - u⁻¹ * eps := by linarith
  have hinv : (1 - u⁻¹ * eps)⁻¹ ≤ (20 / 19 : ℝ) := by
    rw [inv_le_comm₀ hdenpos (by norm_num)]; linarith
  calc ‖scaledUnitInvCLM u T hu hlt‖
      ≤ u⁻¹ * (1 - u⁻¹ * eps)⁻¹ := h
    _ ≤ u⁻¹ * (20 / 19 : ℝ) := by gcongr
    _ = (20 / 19 : ℝ) * u⁻¹ := by ring

lemma norm_scaledUnitInvCLM_sub_smul_inv_le_of_twenty (u : ℝ) (T : E →L[ℝ] E) (hu : 0 < u)
    (hT : ‖T - u • (1 : E →L[ℝ] E)‖ ≤ (1 / 20 : ℝ) * u) :
    ‖scaledUnitInvCLM u T hu (by
      have : 0 ≤ ‖T - u • (1 : E →L[ℝ] E)‖ := norm_nonneg _
      nlinarith : ‖T - u • (1 : E →L[ℝ] E)‖ < u) -
        (u⁻¹ : ℝ) • (1 : E →L[ℝ] E)‖ ≤ (1 / 19 : ℝ) * u⁻¹ := by
  set eps := ‖T - u • (1 : E →L[ℝ] E)‖
  have heps_nonneg : 0 ≤ eps := norm_nonneg _
  have hlt : eps < u := by nlinarith
  have h := norm_scaledUnitInvCLM_sub_smul_inv_le u T hu hlt
  have hnormA : u⁻¹ * eps ≤ (1 / 20 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hT (inv_nonneg.mpr hu.le)
    have hcancel : u⁻¹ * ((1 / 20 : ℝ) * u) = (1 / 20 : ℝ) := by field_simp
    rw [hcancel] at hmul
    simpa [eps, mul_comm] using hmul
  have hratio : u⁻¹ * eps / (1 - u⁻¹ * eps) ≤ (1 / 19 : ℝ) := by
    have hdenpos : 0 < 1 - u⁻¹ * eps := by linarith
    rw [div_le_iff₀ hdenpos]; nlinarith
  calc ‖scaledUnitInvCLM u T hu hlt - (u⁻¹ : ℝ) • (1 : E →L[ℝ] E)‖
      ≤ u⁻¹ * (u⁻¹ * eps / (1 - u⁻¹ * eps)) := h
    _ ≤ u⁻¹ * (1 / 19 : ℝ) := by gcongr
    _ = (1 / 19 : ℝ) * u⁻¹ := by ring

omit [Nontrivial E] in
lemma scaled_inverse_eq_of_close (u : ℝ) (T : E →L[ℝ] E) (hu : 0 < u)
    (hT : ‖T - u • (1 : E →L[ℝ] E)‖ < u) :
    ContinuousLinearMap.inverse T = scaledUnitInvCLM u T hu hT := by
  apply ContinuousLinearMap.inverse_eq (g := scaledUnitInvCLM u T hu hT)
  · have h := scaled_mul_inv u T hu hT
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using h
  · have h := inv_mul_scaled u T hu hT
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using h

lemma fderiv_scaled_inverse_le_of_close (f : E → E) (x : E) (u : ℝ) (hu : 0 < u)
    (h : ‖fderiv ℝ f x - u • (1 : E →L[ℝ] E)‖ < u) :
    ‖ContinuousLinearMap.inverse (fderiv ℝ f x)‖ ≤
      u⁻¹ * (1 - u⁻¹ * ‖fderiv ℝ f x - u • (1 : E →L[ℝ] E)‖)⁻¹ := by
  rw [scaled_inverse_eq_of_close u (fderiv ℝ f x) hu h]
  exact norm_scaledUnitInvCLM_le u _ hu h

lemma fderiv_scaled_inverse_le_of_twenty (f : E → E) (x : E) (u : ℝ) (hu : 0 < u)
    (h : ‖fderiv ℝ f x - u • (1 : E →L[ℝ] E)‖ ≤ (1 / 20 : ℝ) * u) :
    ‖ContinuousLinearMap.inverse (fderiv ℝ f x)‖ ≤ (20 / 19 : ℝ) * u⁻¹ := by
  have hlt : ‖fderiv ℝ f x - u • (1 : E →L[ℝ] E)‖ < u := by
    have := norm_nonneg (fderiv ℝ f x - u • (1 : E →L[ℝ] E)); nlinarith
  rw [scaled_inverse_eq_of_close u (fderiv ℝ f x) hu hlt]
  exact norm_scaledUnitInvCLM_le_of_twenty u _ hu h

lemma fderiv_scaled_inverse_sub_le_of_twenty (f : E → E) (x : E) (u : ℝ) (hu : 0 < u)
    (h : ‖fderiv ℝ f x - u • (1 : E →L[ℝ] E)‖ ≤ (1 / 20 : ℝ) * u) :
    ‖ContinuousLinearMap.inverse (fderiv ℝ f x) - (u⁻¹ : ℝ) • (1 : E →L[ℝ] E)‖ ≤
      (1 / 19 : ℝ) * u⁻¹ := by
  have hlt : ‖fderiv ℝ f x - u • (1 : E →L[ℝ] E)‖ < u := by
    have := norm_nonneg (fderiv ℝ f x - u • (1 : E →L[ℝ] E)); nlinarith
  rw [scaled_inverse_eq_of_close u (fderiv ℝ f x) hu hlt]
  exact norm_scaledUnitInvCLM_sub_smul_inv_le_of_twenty u _ hu h

end ScaledLinear
end RieszChaos.ProofsB.S5InverseToolkit

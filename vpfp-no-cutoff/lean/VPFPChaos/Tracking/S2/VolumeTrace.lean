module

public import VPFPChaos.Tracking.S2.SmoothCont
public import VPFPChaos.Tracking.S2.DerivativeBound
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Variational solution estimates for the S2 fixed-noise flow

This file collects the elementary bounds for the variational equation along a measurable
path: the trace-free identity for the reference field, the semigroup property of
`trkS2_varSol`, norm bounds on the linearized field and on the small-time variational map,
and the basis formula for `LinearMap.trace`.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Topology

namespace VPFPChaos.Tracking.S2


/-- The derivative of the reference field in the phase variable is trace-free. -/
lemma trkS2_trace_refField_fderiv_zero
    {T : ℝ} (hT : 0 ≤ T) {E : ℝ → Pos → Pos}
    (hE : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (fun x : Pos => E r x))
    (ν s : ℝ) (p : C(ℝ≥0, Pos)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) (z : Phase) :
    LinearMap.trace ℝ Phase (fderiv ℝ (trkS2_refField T ν E p s r) z) = 0 := by
  rw [trkS2_refField_fderiv hT hE ν s p hr z]
  classical
  let b := Module.finBasis ℝ Pos
  let e := b.prod b
  rw [LinearMap.trace_eq_matrix_trace ℝ e]
  set B := fderiv ℝ (fun x : Pos => E r x) z.1
  set A : Phase →L[ℝ] Phase :=
    (ContinuousLinearMap.snd ℝ Pos Pos).prod
      (B.comp (ContinuousLinearMap.fst ℝ Pos Pos)) with hA
  have hAapp : ∀ w : Phase, A w = (w.2, B w.1) := by
    intro w; rfl
  have hdiag : ∀ i : Fin (Module.finrank ℝ Pos) ⊕ Fin (Module.finrank ℝ Pos),
      (LinearMap.toMatrix e e (A : Phase →ₗ[ℝ] Phase)) i i = 0 := by
    intro i
    rw [LinearMap.toMatrix_apply]
    cases i with
    | inl j =>
        have hbj : e (Sum.inl j) = (b j, (0 : Pos)) := by
          simp [e, Module.Basis.prod_apply]
        rw [hbj]
        change (e.repr (A (b j, (0 : Pos)))) (Sum.inl j) = 0
        rw [hAapp]
        simp [e, Module.Basis.prod_repr_inl]
    | inr j =>
        have hbj : e (Sum.inr j) = ((0 : Pos), b j) := by
          simp [e, Module.Basis.prod_apply]
        rw [hbj]
        change (e.repr (A ((0 : Pos), b j))) (Sum.inr j) = 0
        rw [hAapp]
        simp [e, Module.Basis.prod_repr_inr]
  simp [Matrix.trace, hdiag]

/-- Semigroup property of the variational solution along a fixed measurable path. -/
lemma trkS2_varSol_semigroup {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ : ℝ → Phase} (hγ : Measurable γ)
    {u w : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) (hu : u ∈ Icc s T) (hw : w ∈ Icc u T)
    (z : Phase) :
    trkS2_varSol hFB hC1 hγ hs hsT z w =
      trkS2_varSol hFB hC1 hγ (hs.trans hu.1) hu.2
        (trkS2_varSol hFB hC1 hγ hs hsT z u) w := by
  let A := trkS2_varField F T γ
  let η := trkS2_varSol hFB hC1 hγ hs hsT z
  let ζ := trkS2_varSol hFB hC1 hγ (hs.trans hu.1) hu.2 (η u)
  have hvc := (trkS2_varField_bound hFB
    (fun r hr => (hC1 r hr).differentiable one_ne_zero) hγ).bound
  obtain ⟨hηsol, hη0, -⟩ := trkS2_varSol_spec hFB hC1 hγ hs hsT z
  obtain ⟨hζsol, hζ0, -⟩ := trkS2_varSol_spec hFB hC1 hγ (hs.trans hu.1) hu.2 (η u)
  have hη_from_u : trkS2_IsSolOn A u T η := by
    refine ⟨hu.2, hηsol.continuousOn.mono ?_, ?_, ?_⟩
    · intro r hr
      exact ⟨hu.1.trans hr.1, hr.2⟩
    · refine hηsol.integrable.mono_set ?_
      rw [uIcc_of_le hu.2, uIcc_of_le hsT]
      exact Icc_subset_Icc (by linarith [hu.1]) le_rfl
    · intro r hr
      have hrT : r ∈ Icc s T := ⟨hu.1.trans hr.1, hr.2⟩
      have hru : u ∈ Icc s u := ⟨hu.1, le_rfl⟩
      have hf_int_st : IntervalIntegrable (fun q => A q (η q)) volume s T := hηsol.integrable
      have hf_su : IntervalIntegrable (fun q => A q (η q)) volume s u :=
        hf_int_st.mono_set (by
          rw [uIcc_of_le hu.1, uIcc_of_le hsT]
          exact Icc_subset_Icc le_rfl hu.2)
      have hf_ur : IntervalIntegrable (fun q => A q (η q)) volume u r :=
        hf_int_st.mono_set (by
          rw [uIcc_of_le hr.1, uIcc_of_le hsT]
          exact Icc_subset_Icc (by linarith [hu.1]) hr.2)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hf_su hf_ur
      have hη_u : η u = η s + (∫ q in s..u, A q (η q)) := hηsol.eq hu
      calc η r = η s + (∫ q in s..r, A q (η q)) := hηsol.eq hrT
        _ = η s + ((∫ q in s..u, A q (η q)) + (∫ q in u..r, A q (η q))) := by
              rw [← hsplit]
        _ = (η s + (∫ q in s..u, A q (η q))) + (∫ q in u..r, A q (η q)) := by
              rw [add_assoc]
        _ = η u + (∫ q in u..r, A q (η q)) := by
              rw [← hη_u]
  exact trkS2_sol_unique hvc (hs.trans hu.1) hη_from_u hζsol (η u) rfl hζ0 w hw


/-- Pointwise norm bound for the linearized field: `‖DF(r, γ r) z‖ ≤ L ‖z‖`. -/
lemma trkS2_varField_norm_le {F : ℝ → Phase → Phase} {T L M : ℝ}
    (hFB : trkS2_FieldBound F T L M) {γ : ℝ → Phase} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T)
    (z : Phase) :
    ‖trkS2_varField F T γ r z‖ ≤ L * ‖z‖ := by
  have hrT : r ∈ Icc (0 : ℝ) T := hr
  simp only [trkS2_varField, hrT, if_pos]
  calc ‖fderiv ℝ (F r) (γ r) z‖
      ≤ ‖fderiv ℝ (F r) (γ r)‖ * ‖z‖ := (fderiv ℝ (F r) (γ r)).le_opNorm z
    _ ≤ L * ‖z‖ := mul_le_mul_of_nonneg_right (trkS2_refField_fderiv_norm_le hFB hr (γ r))
        (norm_nonneg z)

/-- A variational solution with initial datum `z` at time `a` differs from `z` at time `u`
by at most `L exp (L (T-a)) ‖z‖ (u-a)`. -/
lemma trkS2_varSol_diff_init_bound {F : ℝ → Phase → Phase} {T L M : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ : ℝ → Phase} (hγ : Measurable γ)
    {a : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) (z : Phase) (u : ℝ) (hu : u ∈ Icc a T) :
    ‖trkS2_varSol hFB hC1 hγ ha haT z u - z‖ ≤
      L * Real.exp (L * (T - a)) * ‖z‖ * (u - a) := by
  let η := trkS2_varSol hFB hC1 hγ ha haT z
  obtain ⟨hηsol, hη0, -⟩ := trkS2_varSol_spec hFB hC1 hγ ha haT z
  have hηeq : η u = z + ∫ r in a..u, trkS2_varField F T γ r (η r) := by
    have h := hηsol.eq hu
    simpa [η, hη0] using h
  have hint : IntervalIntegrable (fun r => trkS2_varField F T γ r (η r)) volume a u := by
    refine hηsol.integrable.mono_set ?_
    rw [uIcc_of_le hu.1, uIcc_of_le haT]
    exact Icc_subset_Icc le_rfl hu.2
  have hbound : ∀ r ∈ Icc a u,
      ‖trkS2_varField F T γ r (η r)‖ ≤ L * (‖z‖ * Real.exp (L * (T - a))) := by
    intro r hr
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨ha.trans hr.1, hr.2.trans hu.2⟩
    have h1 := trkS2_varField_norm_le (γ := γ) hFB hrT (η r)
    have h2 := trkS2_varSol_norm_le hFB hC1 hγ ha haT z r ⟨hr.1, hr.2.trans hu.2⟩
    have hLnn : 0 ≤ L := hFB.L_nonneg
    calc ‖trkS2_varField F T γ r (η r)‖ ≤ L * ‖η r‖ := h1
      _ ≤ L * (‖z‖ * Real.exp (L * (T - a))) :=
          mul_le_mul_of_nonneg_left h2 hLnn
  have hint_bound : ∫ r in a..u, ‖trkS2_varField F T γ r (η r)‖ ≤
      ∫ r in a..u, L * (‖z‖ * Real.exp (L * (T - a))) := by
    refine intervalIntegral.integral_mono_on hu.1 hint.norm intervalIntegrable_const ?_
    intro r hr
    exact hbound r hr
  have hdiff : η u - z = ∫ r in a..u, trkS2_varField F T γ r (η r) := by
    rw [hηeq]; abel
  have hintval : ∫ r in a..u, L * (‖z‖ * Real.exp (L * (T - a))) =
      L * Real.exp (L * (T - a)) * ‖z‖ * (u - a) := by
    rw [intervalIntegral.integral_const]
    simp [sub_eq_add_neg]
    ring
  calc ‖η u - z‖ = ‖∫ r in a..u, trkS2_varField F T γ r (η r)‖ := by rw [hdiff]
    _ ≤ ∫ r in a..u, ‖trkS2_varField F T γ r (η r)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hu.1
    _ ≤ ∫ r in a..u, L * (‖z‖ * Real.exp (L * (T - a))) := hint_bound
    _ = L * Real.exp (L * (T - a)) * ‖z‖ * (u - a) := hintval

/-- Small-time operator-norm bound `‖Φ(a,u) - 1‖ ≤ L exp (L (T-a)) (u-a)`. -/
lemma trkS2_varLin_sub_one_norm_le {F : ℝ → Phase → Phase} {T L M : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ : ℝ → Phase} (hγ : Measurable γ)
    {a : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) (u : ℝ) (hu : u ∈ Icc a T) :
    ‖trkS2_varLin hFB hC1 hγ ha haT 0 u hu - (1 : Phase →L[ℝ] Phase)‖ ≤
      L * Real.exp (L * (T - a)) * (u - a) := by
  have hLnn : 0 ≤ L := hFB.L_nonneg
  have hexp : 0 < Real.exp (L * (T - a)) := Real.exp_pos _
  have hCnn : 0 ≤ L * Real.exp (L * (T - a)) * (u - a) :=
    mul_nonneg (mul_nonneg hLnn hexp.le) (sub_nonneg.mpr hu.1)
  refine ContinuousLinearMap.opNorm_le_bound _ hCnn fun y => ?_
  have happ : (trkS2_varLin hFB hC1 hγ ha haT 0 u hu - (1 : Phase →L[ℝ] Phase)) y =
      trkS2_varSol hFB hC1 hγ ha haT y u - y := by
    simp [trkS2_varLin_apply]
  rw [happ]
  have hb := trkS2_varSol_diff_init_bound hFB hC1 hγ ha haT y u hu
  calc ‖trkS2_varSol hFB hC1 hγ ha haT y u - y‖
      ≤ L * Real.exp (L * (T - a)) * ‖y‖ * (u - a) := hb
    _ = L * Real.exp (L * (T - a)) * (u - a) * ‖y‖ := by ring

/-- A continuous linear functional preserves interval integrability. -/
lemma trkS2_intervalIntegrable_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x : ℝ => L (f x)) volume a b := by
  rw [intervalIntegrable_iff]
  exact L.integrable_comp hf.def'

/-- The trace of a continuous linear endomorphism is the sum of its diagonal matrix entries in
the chosen finite basis. -/
lemma trkS2_trace_clm_eq_basis_sum (T : Phase →L[ℝ] Phase) :
    LinearMap.trace ℝ Phase (T : Phase →ₗ[ℝ] Phase) =
      ∑ i, (Module.finBasis ℝ Phase).coord i (T (Module.finBasis ℝ Phase i)) := by
  classical
  let b := Module.finBasis ℝ Phase
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp [b, Matrix.trace, LinearMap.toMatrix_apply, Module.Basis.coord_apply]


end VPFPChaos.Tracking.S2

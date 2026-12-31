module

public import VPFPChaos.Tracking.S2.Variational
public import VPFPChaos.Tracking.S2.GlobalFlow
public import VPFPChaos.Tracking.S2.Gronwall
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Asymptotics.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Variational solutions for the fixed-noise Carathéodory flow (S2)

For a Carathéodory field `F` on `[0,T]` which is `C¹` in the phase variable and has
a uniform Lipschitz bound, the endpoint map `z ↦ γ_z u` of the flow is differentiable,
with derivative given by the variational equation `η' = DF(r, γ_z r) η`.  This file
constructs the variational solutions, proves their linearity and uniform bound, and
packages the endpoint derivative as a continuous linear map.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S2

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal

/-! ## The variational solution and its linearity -/

/-- A chosen global solution of the linearized field along a measurable path `γ`,
starting from `z` at time `s`. -/
noncomputable def trkS2_varSol {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ : ℝ → Phase} (hγ : Measurable γ) (hs : 0 ≤ s) (hsT : s ≤ T) (z : Phase) :
    ℝ → Phase :=
  Classical.choose
    (trkS2_exists_globalSol
      (trkS2_varField_bound hFB (fun r hr => (hC1 r hr).differentiable one_ne_zero) hγ).bound
      hs hsT z)

/-- Specification of `trkS2_varSol`: it solves the variational equation, starts at
`z`, and is measurable. -/
lemma trkS2_varSol_spec {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ : ℝ → Phase} (hγ : Measurable γ) (hs : 0 ≤ s) (hsT : s ≤ T) (z : Phase) :
    trkS2_IsSolOn (trkS2_varField F T γ) s T (trkS2_varSol hFB hC1 hγ hs hsT z) ∧
      trkS2_varSol hFB hC1 hγ hs hsT z s = z ∧
      Measurable (trkS2_varSol hFB hC1 hγ hs hsT z) :=
  Classical.choose_spec
    (trkS2_exists_globalSol
      (trkS2_varField_bound hFB (fun r hr => (hC1 r hr).differentiable one_ne_zero) hγ).bound
      hs hsT z)

/-- The linearized field is additive in the phase variable at every time. -/
lemma trkS2_varField_add (F : ℝ → Phase → Phase) (T : ℝ) (γ : ℝ → Phase) (r : ℝ)
    (a b : Phase) :
    trkS2_varField F T γ r (a + b) =
      trkS2_varField F T γ r a + trkS2_varField F T γ r b := by
  unfold trkS2_varField
  split_ifs with hr
  · exact map_add _ a b
  · simp

/-- The linearized field is homogeneous in the phase variable at every time. -/
lemma trkS2_varField_smul (F : ℝ → Phase → Phase) (T : ℝ) (γ : ℝ → Phase) (r : ℝ)
    (c : ℝ) (a : Phase) :
    trkS2_varField F T γ r (c • a) = c • trkS2_varField F T γ r a := by
  unfold trkS2_varField
  split_ifs with hr
  · exact map_smul _ c a
  · simp

/-- The pointwise sum of two solutions of the linearized field is again a solution,
with the sum of the initial values. -/
lemma trkS2_varSol_isSol_add {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ : ℝ → Phase} (hγ : Measurable γ) (hs : 0 ≤ s) (hsT : s ≤ T)
    (z₁ z₂ : Phase) :
    trkS2_IsSolOn (trkS2_varField F T γ) s T
      (fun u => trkS2_varSol hFB hC1 hγ hs hsT z₁ u +
        trkS2_varSol hFB hC1 hγ hs hsT z₂ u) := by
  set η₁ := trkS2_varSol hFB hC1 hγ hs hsT z₁
  set η₂ := trkS2_varSol hFB hC1 hγ hs hsT z₂
  obtain ⟨h₁, h₁0, h₁m⟩ := trkS2_varSol_spec hFB hC1 hγ hs hsT z₁
  obtain ⟨h₂, h₂0, h₂m⟩ := trkS2_varSol_spec hFB hC1 hγ hs hsT z₂
  have hmeas : Measurable (fun u => η₁ u + η₂ u) := h₁m.add h₂m
  have hcont : ContinuousOn (fun u => η₁ u + η₂ u) (Icc s T) :=
    h₁.continuousOn.add h₂.continuousOn
  have hsub : Icc s T ⊆ Icc (0 : ℝ) T := fun r hr => ⟨hs.trans hr.1, hr.2⟩
  have hvc := (trkS2_varField_bound hFB
    (fun r hr => (hC1 r hr).differentiable one_ne_zero) hγ).bound
  have hint : IntervalIntegrable
      (fun r : ℝ => trkS2_varField F T γ r (η₁ r + η₂ r)) volume s T :=
    trkS2_intervalIntegrable_comp hvc hsT hsub hcont hmeas
  refine ⟨hsT, hcont, hint, fun u hu => ?_⟩
  change η₁ u + η₂ u = (η₁ s + η₂ s) +
    ∫ r in s..u, trkS2_varField F T γ r (η₁ r + η₂ r)
  rw [show η₁ s + η₂ s = z₁ + z₂ by simp only [η₁, η₂, h₁0, h₂0]]
  have hsubu : uIcc s u ⊆ uIcc s T := by
    rw [uIcc_of_le hu.1, uIcc_of_le hsT]
    exact Icc_subset_Icc le_rfl hu.2
  have hi₁ : IntervalIntegrable (fun r : ℝ => trkS2_varField F T γ r (η₁ r)) volume s u :=
    h₁.integrable.mono_set hsubu
  have hi₂ : IntervalIntegrable (fun r : ℝ => trkS2_varField F T γ r (η₂ r)) volume s u :=
    h₂.integrable.mono_set hsubu
  have h1u : η₁ u = z₁ + ∫ r in s..u, trkS2_varField F T γ r (η₁ r) := by
    simpa [η₁, h₁0] using h₁.eq hu
  have h2u : η₂ u = z₂ + ∫ r in s..u, trkS2_varField F T γ r (η₂ r) := by
    simpa [η₂, h₂0] using h₂.eq hu
  calc η₁ u + η₂ u
      = (z₁ + ∫ r in s..u, trkS2_varField F T γ r (η₁ r)) +
          (z₂ + ∫ r in s..u, trkS2_varField F T γ r (η₂ r)) := by
        rw [h1u, h2u]
    _ = (z₁ + z₂) + ((∫ r in s..u, trkS2_varField F T γ r (η₁ r)) +
          ∫ r in s..u, trkS2_varField F T γ r (η₂ r)) := by abel
    _ = (z₁ + z₂) + ∫ r in s..u,
          (trkS2_varField F T γ r (η₁ r) + trkS2_varField F T γ r (η₂ r)) := by
        rw [intervalIntegral.integral_add hi₁ hi₂]
    _ = (z₁ + z₂) + ∫ r in s..u, trkS2_varField F T γ r (η₁ r + η₂ r) := by
        congr 1
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le hu.1] at hr
        exact (trkS2_varField_add F T γ r (η₁ r) (η₂ r)).symm

/-- Additivity of `trkS2_varSol` in the initial datum on `[s,T]`. -/
lemma trkS2_varSol_add {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ : ℝ → Phase} (hγ : Measurable γ) (hs : 0 ≤ s) (hsT : s ≤ T)
    (z₁ z₂ : Phase) :
    ∀ u ∈ Icc s T,
      trkS2_varSol hFB hC1 hγ hs hsT (z₁ + z₂) u =
        trkS2_varSol hFB hC1 hγ hs hsT z₁ u +
          trkS2_varSol hFB hC1 hγ hs hsT z₂ u := by
  have hvc := (trkS2_varField_bound hFB
    (fun r hr => (hC1 r hr).differentiable one_ne_zero) hγ).bound
  obtain ⟨h₀, h₀0, -⟩ := trkS2_varSol_spec hFB hC1 hγ hs hsT (z₁ + z₂)
  obtain ⟨h₁, h₁0, -⟩ := trkS2_varSol_spec hFB hC1 hγ hs hsT z₁
  obtain ⟨h₂, h₂0, -⟩ := trkS2_varSol_spec hFB hC1 hγ hs hsT z₂
  have hsum := trkS2_varSol_isSol_add hFB hC1 hγ hs hsT z₁ z₂
  have hinit : (fun u => trkS2_varSol hFB hC1 hγ hs hsT z₁ u +
      trkS2_varSol hFB hC1 hγ hs hsT z₂ u) s = z₁ + z₂ := by
    simp [h₁0, h₂0]
  exact trkS2_sol_unique hvc hs h₀ hsum (z₁ + z₂) h₀0 hinit

/-- The pointwise scalar multiple of a variational solution is a variational solution
with the scaled initial value. -/
lemma trkS2_varSol_isSol_smul {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ : ℝ → Phase} (hγ : Measurable γ) (hs : 0 ≤ s) (hsT : s ≤ T)
    (c : ℝ) (z : Phase) :
    trkS2_IsSolOn (trkS2_varField F T γ) s T
      (fun u => c • trkS2_varSol hFB hC1 hγ hs hsT z u) := by
  set η := trkS2_varSol hFB hC1 hγ hs hsT z
  obtain ⟨h, h0, hm⟩ := trkS2_varSol_spec hFB hC1 hγ hs hsT z
  have hmeas : Measurable (fun u => c • η u) := (measurable_const_smul c).comp hm
  have hcont : ContinuousOn (fun u => c • η u) (Icc s T) :=
    h.continuousOn.const_smul c
  have hsub : Icc s T ⊆ Icc (0 : ℝ) T := fun r hr => ⟨hs.trans hr.1, hr.2⟩
  have hvc := (trkS2_varField_bound hFB
    (fun r hr => (hC1 r hr).differentiable one_ne_zero) hγ).bound
  have hint : IntervalIntegrable
      (fun r : ℝ => trkS2_varField F T γ r (c • η r)) volume s T :=
    trkS2_intervalIntegrable_comp hvc hsT hsub hcont hmeas
  refine ⟨hsT, hcont, hint, fun u hu => ?_⟩
  change c • η u = c • η s + ∫ r in s..u, trkS2_varField F T γ r (c • η r)
  rw [show c • η s = c • z by simp only [η, h0]]
  have hsubu : uIcc s u ⊆ uIcc s T := by
    rw [uIcc_of_le hu.1, uIcc_of_le hsT]
    exact Icc_subset_Icc le_rfl hu.2
  have hi : IntervalIntegrable (fun r : ℝ => trkS2_varField F T γ r (η r)) volume s u :=
    h.integrable.mono_set hsubu
  have hu' : η u = z + ∫ r in s..u, trkS2_varField F T γ r (η r) := by
    simpa [η, h0] using h.eq hu
  calc c • η u
      = c • (z + ∫ r in s..u, trkS2_varField F T γ r (η r)) := by
        rw [hu']
    _ = c • z + c • ∫ r in s..u, trkS2_varField F T γ r (η r) := by
        rw [smul_add]
    _ = c • z + ∫ r in s..u, c • trkS2_varField F T γ r (η r) := by
        rw [intervalIntegral.integral_smul]
    _ = c • z + ∫ r in s..u, trkS2_varField F T γ r (c • η r) := by
        congr 1
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le hu.1] at hr
        exact (trkS2_varField_smul F T γ r c (η r)).symm

/-- Homogeneity of `trkS2_varSol` in the initial datum on `[s,T]`. -/
lemma trkS2_varSol_smul {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ : ℝ → Phase} (hγ : Measurable γ) (hs : 0 ≤ s) (hsT : s ≤ T)
    (c : ℝ) (z : Phase) :
    ∀ u ∈ Icc s T,
      trkS2_varSol hFB hC1 hγ hs hsT (c • z) u =
        c • trkS2_varSol hFB hC1 hγ hs hsT z u := by
  have hvc := (trkS2_varField_bound hFB
    (fun r hr => (hC1 r hr).differentiable one_ne_zero) hγ).bound
  obtain ⟨h₀, h₀0, -⟩ := trkS2_varSol_spec hFB hC1 hγ hs hsT (c • z)
  obtain ⟨h, h0, -⟩ := trkS2_varSol_spec hFB hC1 hγ hs hsT z
  have hsmul := trkS2_varSol_isSol_smul hFB hC1 hγ hs hsT c z
  have hinit : (fun u => c • trkS2_varSol hFB hC1 hγ hs hsT z u) s = c • z := by
    simp [h0]
  exact trkS2_sol_unique hvc hs h₀ hsmul (c • z) h₀0 hinit

/-- The variational solution with zero initial datum vanishes on `[s,T]`. -/
lemma trkS2_varSol_zero {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ : ℝ → Phase} (hγ : Measurable γ) (hs : 0 ≤ s) (hsT : s ≤ T)
    (u : ℝ) (hu : u ∈ Icc s T) :
    trkS2_varSol hFB hC1 hγ hs hsT (0 : Phase) u = 0 := by
  have h := trkS2_varSol_smul hFB hC1 hγ hs hsT (0 : ℝ) 0 u hu
  simpa using h

/-- Norm bound of the variational solution along a flow. -/
lemma trkS2_varSol_norm_le {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ : ℝ → Phase} (hγ : Measurable γ) (hs : 0 ≤ s) (hsT : s ≤ T)
    (z : Phase) (u : ℝ) (hu : u ∈ Icc s T) :
    ‖trkS2_varSol hFB hC1 hγ hs hsT z u‖ ≤
      ‖z‖ * Real.exp (L * (T - s)) := by
  have hvc := (trkS2_varField_bound hFB
    (fun r hr => (hC1 r hr).differentiable one_ne_zero) hγ).bound
  obtain ⟨h, h0, -⟩ := trkS2_varSol_spec hFB hC1 hγ hs hsT z
  obtain ⟨h'₀, h'₀0, -⟩ := trkS2_varSol_spec hFB hC1 hγ hs hsT (0 : Phase)
  have hlip := trkS2_sol_lip hvc hs h h'₀ z 0 h0 h'₀0 u hu
  have hnorm0 : ‖z - (0 : Phase)‖ = ‖z‖ := by simp
  rw [hnorm0] at hlip
  have hzero : ∀ v ∈ Icc s T, trkS2_varSol hFB hC1 hγ hs hsT (0 : Phase) v = 0 :=
    fun v hv => trkS2_varSol_zero hFB hC1 hγ hs hsT v hv
  rw [hzero u hu] at hlip
  simpa using hlip

/-- The continuous linear map `h ↦ η_h(u)` given by the variational equation along
a fixed solution at time `u ∈ [s,T]`. -/
noncomputable def trkS2_varLin {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ : ℝ → Phase} (hγ : Measurable γ) (hs : 0 ≤ s) (hsT : s ≤ T)
    (z : Phase) (u : ℝ) (hu : u ∈ Icc s T) : Phase →L[ℝ] Phase :=
  let lin : Phase →ₗ[ℝ] Phase :=
    { toFun := fun h => trkS2_varSol hFB hC1 hγ hs hsT h u
      map_add' := fun a b => trkS2_varSol_add hFB hC1 hγ hs hsT a b u hu
      map_smul' := fun c a => trkS2_varSol_smul hFB hC1 hγ hs hsT c a u hu }
  lin.mkContinuous (Real.exp (L * (T - s)))
    (fun h => by
      have hb := trkS2_varSol_norm_le hFB hC1 hγ hs hsT h u hu
      calc ‖lin h‖ ≤ ‖h‖ * Real.exp (L * (T - s)) := hb
        _ = Real.exp (L * (T - s)) * ‖h‖ := mul_comm _ _)

/-- Value of `trkS2_varLin` on an initial direction. -/
lemma trkS2_varLin_apply {F : ℝ → Phase → Phase} {T L M s : ℝ}
    (hFB : trkS2_FieldBound F T L M)
    (hC1 : ∀ r ∈ Icc (0 : ℝ) T, ContDiff ℝ 1 (F r))
    {γ : ℝ → Phase} (hγ : Measurable γ) (hs : 0 ≤ s) (hsT : s ≤ T)
    (z : Phase) (u : ℝ) (hu : u ∈ Icc s T) (h : Phase) :
    trkS2_varLin hFB hC1 hγ hs hsT z u hu h =
      trkS2_varSol hFB hC1 hγ hs hsT h u := rfl

end VPFPChaos.Tracking.S2

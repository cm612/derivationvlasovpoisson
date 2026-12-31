module

public import RieszChaos.ProofsB.SignCore.SgqDefs
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Support

/-! # Q7 (analysis helpers): smoothness, supports and one integration by parts -/

set_option linter.unusedSectionVars false

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Topology

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A directional derivative of a function vanishing near `x` is zero. -/
theorem sgq7_pd_of_ev_zero (c : ι × κ) {h : (ι × κ → ℝ) → ℝ} {x : ι × κ → ℝ}
    (hx : h =ᶠ[𝓝 x] 0) : sgqPd c h x = 0 := by
  simp [sgqPd, hx.fderiv_eq]

/-- A set-theoretic support statement gives a support statement for the closure. -/
theorem sgq7_tsupport_sub {h : (ι × κ → ℝ) → ℝ} {T : Set (ι × κ → ℝ)} (hT : IsClosed T)
    (hz : ∀ x ∉ T, h x = 0) : tsupport h ⊆ T :=
  closure_minimal (fun x hx => by_contra fun hxT => hx (hz x hxT)) hT

/-- Compact support from a compact set outside which the function vanishes. -/
theorem sgq7_cs {φ : (ι × κ → ℝ) → ℝ} (hc : HasCompactSupport φ) {h : (ι × κ → ℝ) → ℝ}
    (hz : ∀ x ∉ tsupport φ, h x = 0) : HasCompactSupport h :=
  HasCompactSupport.intro hc.isCompact hz

/-- The derivative of a `C^∞` function on an open set is `C^∞` there. -/
theorem sgq7_pd_contDiffOn {U : Set (ι × κ → ℝ)} (hU : IsOpen U) {g : (ι × κ → ℝ) → ℝ}
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (c : ι × κ) : ContDiffOn ℝ (⊤ : ℕ∞) (sgqPd c g) U := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by simp)
  exact h1.clm_apply contDiffOn_const

/-- The derivative of a `C^∞` function is `C^∞`. -/
theorem sgq7_pd_contDiff {g : (ι × κ → ℝ) → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : ι × κ) :
    ContDiff ℝ (⊤ : ℕ∞) (sgqPd c g) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  exact h1.clm_apply contDiff_const

/-- Locality: a function `C^∞` on an open set `U` and vanishing outside a closed subset
of `U` is `C^∞` on the whole space. -/
theorem sgq7_ext {U : Set (ι × κ → ℝ)} (hU : IsOpen U) {h : (ι × κ → ℝ) → ℝ}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U) (hs : tsupport h ⊆ U) : ContDiff ℝ (⊤ : ℕ∞) h := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hh.contDiffAt (hU.mem_nhds hx)
  · have hx' : x ∉ tsupport h := fun h' => hx (hs h')
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.1 hx')

/-- Integrability of a function continuous on an open set `U` and vanishing outside a
compact subset of `U`. -/
theorem sgq7_int {U : Set (ι × κ → ℝ)} (hU : IsOpen U) {h : (ι × κ → ℝ) → ℝ}
    (hh : ContinuousOn h U) {K : Set (ι × κ → ℝ)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hz : ∀ x ∉ K, h x = 0) : Integrable h := by
  have hc : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ U
    · exact hh.continuousAt (hU.mem_nhds hx)
    · have hxK : x ∉ K := fun h' => hx (hKU h')
      have hev : h =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hxK) (fun y hy => hz y hy)
      exact (continuousAt_const).congr hev.symm
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hz)

/-- Determinant of a matrix-valued function with smooth entries is smooth. -/
theorem sgq7_det_contDiffOn {U : Set (ι × κ → ℝ)}
    {M : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => M x i j) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (M x).det) U := by
  simp only [Matrix.det_apply]
  refine ContDiffOn.sum fun σ _ => ?_
  have h : ∀ x, (Equiv.Perm.sign σ • ∏ i, M x (σ i) i)
      = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M x (σ i) i := fun x => by
    rw [Units.smul_def, zsmul_eq_mul]
  simp only [h]
  exact contDiffOn_const.mul (contDiffOn_prod fun i _ => hM (σ i) i)

/-- Entries of the inverse of a matrix-valued function with smooth entries and invertible
values on `U` are smooth on `U`. -/
theorem sgq7_inv_contDiffOn {U : Set (ι × κ → ℝ)}
    {M : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => M x i j) U)
    (hdet : ∀ x ∈ U, (M x).det ≠ 0) (i j : ι × κ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (M x)⁻¹ i j) U := by
  have key : ∀ x, (M x)⁻¹ i j
      = ((M x).det)⁻¹ * (((M x).updateRow j (Pi.single i 1)).det) := by
    intro x
    rw [Matrix.inv_def]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
    rw [Ring.inverse_eq_inv']
  have hu : ∀ a c, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (M x).updateRow j (Pi.single i 1) a c) U := by
    intro a c
    by_cases ha : a = j
    · subst ha
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne ha]
      exact hM a c
  refine ContDiffOn.congr (f := fun x => ((M x).det)⁻¹ *
    (((M x).updateRow j (Pi.single i 1)).det)) ?_ (fun x _ => key x)
  exact (sgq7_det_contDiffOn hM |>.inv hdet).mul (sgq7_det_contDiffOn hu)

/-- The integration by parts in one direction, with a function vanishing outside `U`. -/
theorem sgq7_dir {U : Set (ι × κ → ℝ)} (hU : IsOpen U) {F : (ι × κ → ℝ) → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) {a : (ι × κ → ℝ) → ℝ} (ha : ContDiff ℝ (⊤ : ℕ∞) a)
    (hac : HasCompactSupport a) (has : tsupport a ⊆ U) (v : ι × κ → ℝ) :
    ∫ x, F x * fderiv ℝ a x v = -∫ x, fderiv ℝ F x v * a x := by
  set Fe := U.indicator F with hFe_def
  have hFe : ∀ x ∈ U, Fe =ᶠ[𝓝 x] F := fun x hx =>
    Filter.eventually_of_mem (hU.mem_nhds hx) (fun y hy => by simp [Fe, indicator_of_mem hy])
  have hFeq : ∀ y ∈ U, Fe y = F y := fun y hy => by simp [Fe, indicator_of_mem hy]
  have hK : IsCompact (tsupport a) := hac.isCompact
  have hcdF : ContinuousOn (fun x => fderiv ℝ F x v) U :=
    ((hF.fderiv_of_isOpen (m := (⊤ : ℕ∞)) hU (by simp)).continuousOn).clm_apply continuousOn_const
  have hdfa0 : ∀ x ∉ tsupport a, fderiv ℝ a x v = 0 := fun x hx => by
    have h0 : a =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    simp [h0.fderiv_eq]
  have ha0 : ∀ x ∉ tsupport a, a x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hcontFe : ContinuousOn Fe U := hF.continuousOn.congr fun y hy => hFeq y hy
  have hi1 : Integrable (fun x => fderiv ℝ Fe x v * a x) := by
    refine sgq7_int hU (K := tsupport a) (h := fun x => fderiv ℝ Fe x v * a x)
      ?_ hK has (fun x hx => by simp [ha0 x hx])
    exact ContinuousOn.congr (hcdF.mul ha.continuous.continuousOn)
      (fun x hx => by simp [(hFe x hx).fderiv_eq])
  have hi2 : Integrable (fun x => Fe x * fderiv ℝ a x v) := by
    refine sgq7_int hU (K := tsupport a) (h := fun x => Fe x * fderiv ℝ a x v)
      ?_ hK has (fun x hx => by simp [hdfa0 x hx])
    have hcd : Continuous (fun x => fderiv ℝ a x v) :=
      (ha.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hcontFe.mul hcd.continuousOn
  have hi3 : Integrable (fun x => Fe x * a x) := by
    refine sgq7_int hU (K := tsupport a) (h := fun x => Fe x * a x)
      (hcontFe.mul ha.continuous.continuousOn) hK has (fun x hx => by simp [ha0 x hx])
    -- the integrand vanishes outside the support of `a`
  have hf : ∀ x ∈ tsupport a, DifferentiableAt ℝ Fe x := fun x hx =>
    ((hF.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (has hx))).congr_of_eventuallyEq
      (hFe x (has hx))
  have hg : ∀ x ∈ tsupport Fe, DifferentiableAt ℝ a x := fun x _ =>
    (ha.differentiable (by simp)) x
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := Fe)
    (g := a) (v := v) hi1 hi2 hi3 hf hg
  have eL : ∀ x, F x * fderiv ℝ a x v = Fe x * fderiv ℝ a x v := by
    intro x
    by_cases hx : x ∈ U
    · rw [hFeq x hx]
    · have hxt : x ∉ tsupport a := fun h' => hx (has h')
      simp [hdfa0 x hxt]
  have eR : ∀ x, fderiv ℝ Fe x v * a x = fderiv ℝ F x v * a x := by
    intro x
    by_cases hx : x ∈ U
    · rw [(hFe x hx).fderiv_eq]
    · have hxt : x ∉ tsupport a := fun h' => hx (has h')
      simp [ha0 x hxt]
  calc ∫ x, F x * fderiv ℝ a x v = ∫ x, Fe x * fderiv ℝ a x v :=
        integral_congr_ae (Filter.Eventually.of_forall eL)
    _ = -∫ x, fderiv ℝ Fe x v * a x := key
    _ = -∫ x, fderiv ℝ F x v * a x := by
        congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall eR)

end RieszChaos.ProofsB

module
public import ChaosF.Section4.Proofs.ContactWindowSum
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section
namespace ChaosF.Proofs
open Set Filter Topology MeasureTheory Classical
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false

/-- Smooth activation before a contact; no artificial Hessian jump at
the start of its short window. -/
noncomputable def contactActivation (z : ℝ) : ℝ := Real.smoothTransition (2-2*z)

theorem contact_activation_smooth : ContDiff ℝ (⊤ : ℕ∞) contactActivation :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem contact_activation_range (z : ℝ) :
    0≤contactActivation z ∧ contactActivation z≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
theorem contact_activation_one {z : ℝ} (h : z≤1/2) : contactActivation z=1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem contact_activation_zero {z : ℝ} (h : 1≤z) : contactActivation z=0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem contact_activation_deriv_bound : ∃ C : ℝ,0<C ∧ ∀ z, |deriv contactActivation z| ≤ C := by
  have hc : Continuous (deriv contactActivation) := contact_activation_smooth.continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc (1/2:ℝ) 1) hc.continuousOn
  refine ⟨max C 1,lt_of_lt_of_le one_pos (le_max_right _ _),fun z=>?_⟩
  by_cases h₁ : z < 1/2
  · have he : contactActivation =ᶠ[𝓝 z] fun _ => (1:ℝ) := by
      filter_upwards [Iio_mem_nhds h₁] with w hw
      exact contact_activation_one hw.le
    rw [he.deriv_eq]
    simp
  by_cases h₂ : 1<z
  · have he : contactActivation =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
      filter_upwards [Ioi_mem_nhds h₂] with w hw
      exact contact_activation_zero hw.le
    rw [he.deriv_eq]
    simp
  have hz : z∈Icc (1/2:ℝ) 1 := ⟨le_of_not_gt h₁,le_of_not_gt h₂⟩
  have h : |deriv contactActivation z|≤C := by simpa [Real.norm_eq_abs] using hC z hz
  exact h.trans (le_max_left _ _)

theorem contact_Ag_time_mul (θ : ℝ→ℝ) (g : ℝ→Phase→ℝ) (u : ℝ) (x v : Pos) :
    Work.Ag (fun u z => θ u*g u z) u x v = θ u • Work.Ag g u x v := by
  unfold Work.Ag
  change fderiv ℝ ((θ u) • (fun v => g u (x,v))) v = _
  rw [fderiv_const_smul_field]
  rfl

theorem contact_Hg_time_mul (θ : ℝ→ℝ) (g : ℝ→Phase→ℝ) (u : ℝ) (x v : Pos) :
    Work.Hg (fun u z => θ u*g u z) u x v = θ u • Work.Hg g u x v := by
  unfold Work.Hg
  simp_rw [contact_Ag_time_mul θ g]
  change fderiv ℝ ((θ u) • (fun v => Work.Ag g u x v)) v = _
  rw [fderiv_const_smul_field]
  rfl

theorem contact_deriv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ→ℝ) (f : ℝ→E) (x : ℝ) (ha : DifferentiableAt ℝ a x)
    (hf : DifferentiableAt ℝ f x) :
    deriv (fun t=>a t • f t) x = deriv a x • f x+a x • deriv f x := by
  have hs := (ha.hasDerivAt.smul hf.hasDerivAt).deriv
  change deriv (a • f) x = _
  simpa [Pi.smul_apply,add_comm] using hs

theorem contact_DHg_time_mul (θ : ℝ→ℝ) (g : ℝ→Phase→ℝ) (u : ℝ) (x v : Pos)
    (hθ : DifferentiableAt ℝ θ u)
    (hg : DifferentiableAt ℝ (fun h : ℝ => Work.Hg g (u+h) (x+h•v) v) 0) :
    Work.DHg (fun u z => θ u*g u z) u x v =
      deriv θ u • Work.Hg g u x v + θ u • Work.DHg g u x v := by
  unfold Work.DHg
  simp_rw [contact_Hg_time_mul θ g]
  have hθ' : HasDerivAt (fun h : ℝ => θ (u+h)) (deriv θ u) 0 := by
    have h1 : HasDerivAt θ (deriv θ u) (u+(0:ℝ)) := by simpa using hθ.hasDerivAt
    have h2 : HasDerivAt (fun h : ℝ => u+h) 1 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_add u
    simpa [Function.comp_def] using h1.comp 0 h2
  rw [contact_deriv_smul (fun h : ℝ=>θ (u+h)) (fun h : ℝ=>Work.Hg g (u+h) (x+h•v) v) 0 hθ'.differentiableAt hg]
  rw [hθ'.deriv]
  simp

/-- Differentiation of the normalized activation incurs only the expected
inverse window length and the derivative vanishes outside the transition. -/
theorem contact_activation_scaled (t a : ℝ) (ha : 0<a) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u => contactActivation ((t-u)/a)) ∧
    ∀ u, deriv (fun u => contactActivation ((t-u)/a)) u =
      -a⁻¹*deriv contactActivation ((t-u)/a) := by
  refine ⟨contact_activation_smooth.comp (by fun_prop),fun u=>?_⟩
  have h := ((hasDerivAt_id u).const_sub t).div_const a
  have h' := (contact_activation_smooth.differentiable (by simp) ((t-u)/a)).hasDerivAt.comp u h
  have hd : deriv (fun u => contactActivation ((t-u)/a)) u =
      deriv contactActivation ((t-u)/a)*(-1/a) := by simpa [Function.comp_def,id_eq] using h'.deriv
  rw [hd]
  ring

end ChaosF.Proofs

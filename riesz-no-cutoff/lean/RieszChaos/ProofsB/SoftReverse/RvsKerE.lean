module

public import RieszChaos.ProofsB.SoftReverse.RvsDefs
public import RieszChaos.Proofs.KernelHS
public import RieszChaos.ProofsB.KernelNorm
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

variable {Ω : Type} [MeasurableSpace Ω]

/-- Feature data: a bounded measurable, centred, isotropic feature map `e : Ω → ℝ^m`. -/
structure RvsFeat (μ : Measure Ω) (m : ℕ) where
  e : Ω → RvsV m
  meas : Measurable e
  bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖e z‖ ≤ C
  mean : ∫ z, e z ∂μ = 0
  cov : ∀ a b : RvsV m, ∫ z, inner ℝ (e z) a * inner ℝ (e z) b ∂μ = inner ℝ a b

namespace RvsFeat

variable {μ : Measure Ω} {m : ℕ}

lemma inner_meas (F : RvsFeat μ m) (a : RvsV m) : Measurable fun z => inner ℝ (F.e z) a :=
  (continuous_inner.measurable).comp (F.meas.prodMk measurable_const)

lemma inner_bdd (F : RvsFeat μ m) (a : RvsV m) :
    ∃ C : ℝ, ∀ z, ‖inner ℝ (F.e z) a‖ ≤ C := by
  obtain ⟨C, -, hC⟩ := F.bdd
  refine ⟨C * ‖a‖, fun z => ?_⟩
  rw [Real.norm_eq_abs]
  calc |inner ℝ (F.e z) a| ≤ ‖F.e z‖ * ‖a‖ := abs_real_inner_le_norm _ _
    _ ≤ C * ‖a‖ := mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)

section Prob

variable [IsProbabilityMeasure μ]

lemma memLp_inner (F : RvsFeat μ m) (a : RvsV m) : MemLp (fun z => inner ℝ (F.e z) a) 2 μ := by
  obtain ⟨C, hC⟩ := F.inner_bdd a
  exact MemLp.of_bound (F.inner_meas a).aestronglyMeasurable C (Eventually.of_forall hC)

/-- The `L²` class of `z ↦ ⟪e z, a⟫`. -/
noncomputable def lp (F : RvsFeat μ m) (a : RvsV m) : Lp ℝ 2 μ :=
  (F.memLp_inner a).toLp _

lemma coe_lp (F : RvsFeat μ m) (a : RvsV m) :
    (F.lp a : Ω → ℝ) =ᵐ[μ] fun z => inner ℝ (F.e z) a :=
  MemLp.coeFn_toLp _

lemma lp_add (F : RvsFeat μ m) (a b : RvsV m) : F.lp (a + b) = F.lp a + F.lp b := by
  apply Lp.ext
  filter_upwards [F.coe_lp (a + b), Lp.coeFn_add (F.lp a) (F.lp b), F.coe_lp a, F.coe_lp b]
    with z h1 h2 h3 h4
  simp only [Pi.add_apply] at h2
  rw [h1, h2, h3, h4, inner_add_right]

lemma lp_smul (F : RvsFeat μ m) (c : ℝ) (a : RvsV m) : F.lp (c • a) = c • F.lp a := by
  apply Lp.ext
  filter_upwards [F.coe_lp (c • a), Lp.coeFn_smul c (F.lp a), F.coe_lp a] with z h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  rw [h1, h2, h3, inner_smul_right]

/-- The linear embedding `V → L²(μ)`, `a ↦ (z ↦ ⟪e z, a⟫)`. -/
noncomputable def embLin (F : RvsFeat μ m) : RvsV m →ₗ[ℝ] Lp ℝ 2 μ where
  toFun := F.lp
  map_add' := F.lp_add
  map_smul' := F.lp_smul

/-- The continuous embedding `E : V →L[ℝ] L²(μ)`. -/
noncomputable def emb (F : RvsFeat μ m) : RvsV m →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.toContinuousLinearMap F.embLin

lemma emb_apply (F : RvsFeat μ m) (a : RvsV m) : F.emb a = F.lp a := by
  simp [emb, embLin]

lemma emb_coe (F : RvsFeat μ m) (a : RvsV m) :
    (F.emb a : Ω → ℝ) =ᵐ[μ] fun z => inner ℝ (F.e z) a := by
  rw [emb_apply]; exact F.coe_lp a

/-- `E` is an isometry: `⟪E a, E b⟫ = ⟪a, b⟫`. -/
lemma emb_inner (F : RvsFeat μ m) (a b : RvsV m) :
    inner ℝ (F.emb a) (F.emb b) = inner ℝ a b := by
  rw [L2.inner_def]
  have h1 : ∫ z, inner ℝ ((F.emb a : Ω → ℝ) z) ((F.emb b : Ω → ℝ) z) ∂μ
      = ∫ z, inner ℝ (F.e z) a * inner ℝ (F.e z) b ∂μ := by
    apply integral_congr_ae
    filter_upwards [F.emb_coe a, F.emb_coe b] with z h1 h2
    rw [h1, h2]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [h1, F.cov]

lemma emb_norm (F : RvsFeat μ m) (a : RvsV m) : ‖F.emb a‖ = ‖a‖ := by
  have h := F.emb_inner a a
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have h2 : ‖F.emb a‖ ^ 2 = ‖a‖ ^ 2 := h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- The adjoint `E† : L²(μ) → V` of the embedding. -/
noncomputable abbrev adj (F : RvsFeat μ m) : Lp ℝ 2 μ →L[ℝ] RvsV m := F.emb†

lemma adj_emb (F : RvsFeat μ m) (a : RvsV m) : F.adj (F.emb a) = a := by
  refine ext_inner_left (𝕜 := ℝ) fun b => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, F.emb_inner]

/-- Adjoint identity `⟪E† f, a⟫ = ⟪f, E a⟫`. -/
lemma adj_inner (F : RvsFeat μ m) (f : Lp ℝ 2 μ) (a : RvsV m) :
    inner ℝ (F.adj f) a = inner ℝ f (F.emb a) :=
  ContinuousLinearMap.adjoint_inner_left F.emb a f

/-- The operator `T_h = E ∘ h ∘ E†` on `L²(μ)`. -/
noncomputable def Th (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  F.emb.comp (h.comp F.adj)

/-- The kernel `⟪e x, h (e y)⟫` of `T_h`. -/
noncomputable def Kh (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m) : Ω → Ω → ℝ :=
  fun x y => inner ℝ (F.e x) (h (F.e y))

lemma Th_apply (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m) (f : Lp ℝ 2 μ) :
    F.Th h f = F.emb (h (F.adj f)) := rfl

/-- The `T_h` integral representation (K1). -/
theorem rep_Th (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m) (hh : h.toLinearMap.IsSymmetric) :
    RepresentsIntegralOperator (F.Kh h) (F.Th h) := by
  have hA : ∀ u w : RvsV m, inner ℝ (h u) w = inner ℝ u (h w) := fun u w => hh u w
  intro f
  filter_upwards [F.emb_coe (h (F.adj f))] with x hx
  rw [Th_apply, hx, ← hA (F.e x) (F.adj f), ← real_inner_comm (h (F.e x)) (F.adj f),
    F.adj_inner, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [F.emb_coe (h (F.e x))] with y hy
  have hk : inner ℝ (F.e y) (h (F.e x)) = inner ℝ (F.e x) (h (F.e y)) := by
    rw [← hA, real_inner_comm]
  rw [hy]
  simp only [Kh]
  rw [hk]
  simp only [RCLike.inner_apply, conj_trivial]

lemma kernel_meas (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m) :
    Measurable (fun p : Ω × Ω => F.Kh h p.1 p.2) :=
  (continuous_inner.measurable).comp
    ((F.meas.comp measurable_fst).prodMk (h.continuous.measurable.comp (F.meas.comp measurable_snd)))

lemma Kh_bdd (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m) :
    ∃ C : ℝ, ∀ x y, ‖F.Kh h x y‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := F.bdd
  refine ⟨C * (‖h‖ * C), fun x y => ?_⟩
  simp only [Kh]
  calc ‖inner ℝ (F.e x) (h (F.e y))‖ ≤ ‖F.e x‖ * ‖h (F.e y)‖ := norm_inner_le_norm _ _
    _ ≤ C * (‖h‖ * C) :=
      mul_le_mul (hC x) ((h.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)))
        (norm_nonneg _) hC0

lemma kernel_hs (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m) :
    IsHilbertSchmidtKernel μ (F.Kh h) := by
  obtain ⟨C, hC⟩ := F.Kh_bdd h
  exact MemLp.of_bound (F.kernel_meas h).aestronglyMeasurable C (Eventually.of_forall fun p => hC p.1 p.2)

/-- `T_h` is Hilbert–Schmidt (K1). -/
theorem Th_hs (F : RvsFeat μ m) (h : RvsV m →L[ℝ] RvsV m) (hh : h.toLinearMap.IsSymmetric) :
    IsHilbertSchmidt (F.Th h) :=
  RieszChaos.Proofs.isHilbertSchmidt_of_representsIntegralOperator_proof (F.kernel_hs h)
    (F.rep_Th h hh)

end Prob

end RvsFeat

end RieszChaos.ProofsB

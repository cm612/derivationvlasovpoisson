module

public import RieszChaos.ProofsB.StrongProfile.Dilation.SPDilationCore
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# The dilation theorem for classical Riesz–Vlasov solutions

If `f` is a classical solution on `[0, τ]` (`IsClassicalVlasovOnInterval α (τ - 1) f`),
then its mass-preserving dilate `spDil α μ f` is a classical solution on
`[0, τ / spDilT α μ]`.  The proof checks the chain rule in `(t, z)`, the
covariance of the characteristic vector field
`(1, (v, E_g(t, x))) ↦ λ • (1, (ν v, E_f(λt, μx)))`, and the field scaling
`E_g(t, x) = μ^α • E_f(λt, μx)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.I1

open RieszChaos

/-- The linear map `(t, z) ↦ (λ t, μ x, ν v)` on time–phase space. -/
noncomputable def dilTimeCLM (α μ : ℝ) : (ℝ × Phase) →L[ℝ] (ℝ × Phase) :=
  ((spDilT α μ) • ContinuousLinearMap.fst ℝ ℝ Phase).prod
    ((μ • ((ContinuousLinearMap.fst ℝ Pos Pos).comp
        (ContinuousLinearMap.snd ℝ ℝ Phase))).prod
      ((spDilV α μ) • ((ContinuousLinearMap.snd ℝ Pos Pos).comp
        (ContinuousLinearMap.snd ℝ ℝ Phase))))

lemma dilTimeCLM_apply (α μ : ℝ) (p : ℝ × Phase) :
    dilTimeCLM α μ p =
      (spDilT α μ * p.1, (μ • p.2.1, spDilV α μ • p.2.2)) := by
  simp [dilTimeCLM]

/-- **Dilation theorem for `IsClassicalVlasovOnInterval`.**
A classical Riesz–Vlasov solution on `[0, τ]` dilates to a classical solution
on `[0, τ / λ]` with `λ = spDilT α μ`. -/
theorem spDil_classical {α μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVlasovOnInterval α (τ - 1) f) :
    IsClassicalVlasovOnInterval α (τ / spDilT α μ - 1) (spDil α μ f) := by
  have hlam : 0 < spDilT α μ := spDilT_pos hμ
  have hnu : 0 < spDilV α μ := spDilV_pos hμ
  have hτ' : 0 < τ / spDilT α μ := div_pos hτ hlam
  have hT1 : profileTimeInterval (τ - 1) = Set.Icc 0 τ := profileTimeInterval_sub_one τ
  have hT2 : profileTimeInterval (τ / spDilT α μ - 1) = Set.Icc 0 (τ / spDilT α μ) := by
    unfold profileTimeInterval
    congr 2
    ring
  let F : ℝ × Phase → ℝ := fun q => f q.1 q.2
  let G : ℝ × Phase → ℝ := fun p => spDil α μ f p.1 p.2
  have hmap : MapsTo (dilTimeCLM α μ)
      (profileTimeInterval (τ / spDilT α μ - 1) ×ˢ (Set.univ : Set Phase))
      (profileTimeInterval (τ - 1) ×ˢ (Set.univ : Set Phase)) := by
    intro p hp
    obtain ⟨hp1, -⟩ := hp
    rw [hT2] at hp1
    refine ⟨?_, Set.mem_univ _⟩
    rw [hT1]
    have h := htime_mem (α := α) (μ := μ) (τ := τ) (t := p.1) hμ hp1
    rwa [hT1] at h
  have hDilOn : ContDiffOn ℝ 1 (fun q : ℝ × Phase => f (dilTimeCLM α μ q).1
      (dilTimeCLM α μ q).2)
      (profileTimeInterval (τ / spDilT α μ - 1) ×ˢ (Set.univ : Set Phase)) := by
    have hF : ContDiffOn ℝ 1 F (profileTimeInterval (τ - 1) ×ˢ (Set.univ : Set Phase)) :=
      hf.contDiffOn
    exact hF.comp (dilTimeCLM α μ).contDiff.contDiffOn hmap
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- joint `C¹`
    have hGfun : (fun p : ℝ × Phase => spDil α μ f p.1 p.2) =
        fun p : ℝ × Phase => spDilA α μ * f (dilTimeCLM α μ p).1 (dilTimeCLM α μ p).2 := by
      funext p
      rw [dilTimeCLM_apply]
      rfl
    rw [hGfun]
    exact contDiffOn_const.mul hDilOn
  · -- integrability on the phase space
    intro t ht
    rw [hT2] at ht
    have hlamt := htime_mem (α := α) (μ := μ) (τ := τ) (t := t) hμ ht
    have hi := hf.integrable (spDilT α μ * t) hlamt
    have hcompint : Integrable (fun z : Phase =>
        f (spDilT α μ * t) (dilLin μ (spDilV α μ) z)) :=
      integrable_dil hi hμ hnu
    have hfun : spDil α μ f t =
        fun z : Phase => spDilA α μ * f (spDilT α μ * t) (dilLin μ (spDilV α μ) z) := by
      funext z
      rfl
    rw [hfun]
    exact hcompint.const_mul _
  · -- velocity-slice integrability
    intro t ht x
    rw [hT2] at ht
    have hlamt := htime_mem (α := α) (μ := μ) (τ := τ) (t := t) hμ ht
    have hslice := hf.spatialDensity_integrable (spDilT α μ * t) hlamt (μ • x)
    have hcomp : Integrable (fun v : Pos =>
        f (spDilT α μ * t) (μ • x, spDilV α μ • v)) :=
      hslice.comp_smul (R := spDilV α μ) hnu.ne'
    have hfun : (fun v : Pos => spDil α μ f t (x, v)) =
        fun v : Pos => spDilA α μ * f (spDilT α μ * t) (μ • x, spDilV α μ • v) := rfl
    rw [hfun]
    exact hcomp.const_mul _
  · -- field-convolution integrability
    intro t ht x
    rw [hT2] at ht
    exact field_integrable_spDil hμ hf ht x
  · -- the Vlasov equation
    intro t ht z
    rw [hT2] at ht
    obtain ⟨ht0, htτ⟩ := ht
    have ht' : t ∈ Set.Icc 0 (τ / spDilT α μ) := ⟨ht0, htτ⟩
    let p : ℝ × Phase := (t, z)
    have hpS' : p ∈ profileTimeInterval (τ / spDilT α μ - 1) ×ˢ (Set.univ : Set Phase) :=
      ⟨by rw [hT2]; exact ⟨ht0, htτ⟩, Set.mem_univ z⟩
    have hUDS' : UniqueDiffWithinAt ℝ
        (profileTimeInterval (τ / spDilT α μ - 1) ×ˢ (Set.univ : Set Phase)) p := by
      rw [hT2]
      exact ((uniqueDiffOn_Icc (a := 0) (b := τ / spDilT α μ) hτ').prod
        (uniqueDiffOn_univ (E := Phase))) p ⟨⟨ht0, htτ⟩, trivial⟩
    have hFdiff : DifferentiableWithinAt ℝ F
        (profileTimeInterval (τ - 1) ×ˢ (Set.univ : Set Phase)) (dilTimeCLM α μ p) :=
      (hf.contDiffOn (x := dilTimeCLM α μ p) (hmap hpS')).differentiableWithinAt (by simp)
    have hΦdiff : DifferentiableWithinAt ℝ (fun q => dilTimeCLM α μ q)
        (profileTimeInterval (τ / spDilT α μ - 1) ×ˢ (Set.univ : Set Phase)) p :=
      (dilTimeCLM α μ).differentiableAt.differentiableWithinAt
    have hcompdiff : DifferentiableWithinAt ℝ
        (fun q : ℝ × Phase => F (dilTimeCLM α μ q))
        (profileTimeInterval (τ / spDilT α μ - 1) ×ˢ (Set.univ : Set Phase)) p :=
      hFdiff.comp p hΦdiff hmap
    have hG_eq : G = fun q : ℝ × Phase => spDilA α μ * F (dilTimeCLM α μ q) := by
      funext q
      rw [show G q = spDilA α μ * f (spDilT α μ * q.1)
          (μ • q.2.1, spDilV α μ • q.2.2) from rfl, dilTimeCLM_apply]
    have hGderiv : fderivWithin ℝ G
        (profileTimeInterval (τ / spDilT α μ - 1) ×ˢ (Set.univ : Set Phase)) p =
        spDilA α μ • ((fderivWithin ℝ F
          (profileTimeInterval (τ - 1) ×ˢ (Set.univ : Set Phase))
          (dilTimeCLM α μ p)).comp (dilTimeCLM α μ)) := by
      rw [hG_eq, fderivWithin_const_mul hUDS' hcompdiff (spDilA α μ)]
      congr 1
      have hcomp' := fderivWithin_comp (g := F) (f := dilTimeCLM α μ) p hFdiff hΦdiff hmap hUDS'
      rw [show fderivWithin ℝ (fun q : ℝ × Phase => dilTimeCLM α μ q)
          (profileTimeInterval (τ / spDilT α μ - 1) ×ˢ (Set.univ : Set Phase)) p =
          dilTimeCLM α μ from (dilTimeCLM α μ).fderivWithin hUDS'] at hcomp'
      exact hcomp'
    let V : ℝ × Phase := (1, (z.2, rieszField α (spDil α μ f) t (z.1)))
    have hfield := rieszField_spDil hμ hf ht' z.1
    have hV : dilTimeCLM α μ V =
        spDilT α μ • (1, (velocity (dilTimeCLM α μ p).2,
          rieszField α f (dilTimeCLM α μ p).1 (position (dilTimeCLM α μ p).2))) := by
      rw [dilTimeCLM_apply]
      apply Prod.ext
      · simp [V]
      · apply Prod.ext
        · simp only [dilTimeCLM_apply, V, Prod.smul_fst, Prod.smul_snd,
            Prod.fst, Prod.snd, position, velocity]
          rw [smul_smul, spDilT_mul_spDilV (α := α) hμ]
        · simp only [dilTimeCLM_apply, V, Prod.smul_fst, Prod.smul_snd,
            Prod.fst, Prod.snd, position, velocity]
          rw [hfield, smul_smul, spDilV_mul_rpow (α := α) hμ]
    have hlin : fderivWithin ℝ F
        (profileTimeInterval (τ - 1) ×ˢ (Set.univ : Set Phase))
        (dilTimeCLM α μ p) (dilTimeCLM α μ V) = 0 := by
      rw [hV, map_smul]
      have hlamt : (dilTimeCLM α μ p).1 ∈ profileTimeInterval (τ - 1) := by
        have h := htime_mem (α := α) (μ := μ) (τ := τ) (t := t) hμ ⟨ht0, htτ⟩
        simpa [dilTimeCLM_apply] using h
      have hzero := hf.equation (dilTimeCLM α μ p).1 hlamt (dilTimeCLM α μ p).2
      have hzero' : fderivWithin ℝ F
          (profileTimeInterval (τ - 1) ×ˢ (Set.univ : Set Phase))
          (dilTimeCLM α μ p)
          (1, (velocity (dilTimeCLM α μ p).2,
            rieszField α f (dilTimeCLM α μ p).1 (position (dilTimeCLM α μ p).2))) = 0 := hzero
      rw [hzero', smul_zero]
    rw [hGderiv]
    change spDilA α μ • (((fderivWithin ℝ F
      (profileTimeInterval (τ - 1) ×ˢ (Set.univ : Set Phase))
      (dilTimeCLM α μ p)).comp (dilTimeCLM α μ)) V) = 0
    rw [ContinuousLinearMap.comp_apply, hlin, smul_zero]


/-! ## Bounded-Lipschitz field and score preservation -/

lemma phaseDist_eq_sqrt (z z' : Phase) :
    phaseDist z z' = Real.sqrt (‖z.1 - z'.1‖ ^ 2 + ‖z.2 - z'.2‖ ^ 2) := by
  simp [phaseDist, phaseNorm, phaseNormSq]

lemma norm_fst_sub_le_phaseDist (z z' : Phase) :
    ‖z.1 - z'.1‖ ≤ phaseDist z z' := by
  rw [phaseDist_eq_sqrt]
  calc ‖z.1 - z'.1‖ = Real.sqrt (‖z.1 - z'.1‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖z.1 - z'.1‖ ^ 2 + ‖z.2 - z'.2‖ ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖z.2 - z'.2‖])

lemma phaseDist_dilLin_le {μ ν : ℝ} (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (z z' : Phase) :
    phaseDist (dilLin μ ν z) (dilLin μ ν z') ≤ max μ ν * phaseDist z z' := by
  have hmax : 0 ≤ max μ ν := le_trans hμ (le_max_left _ _)
  have hm1 : μ ^ 2 ≤ (max μ ν) ^ 2 := by gcongr; exact le_max_left _ _
  have hm2 : ν ^ 2 ≤ (max μ ν) ^ 2 := by gcongr; exact le_max_right _ _
  have hdil : phaseDist (dilLin μ ν z) (dilLin μ ν z') =
      Real.sqrt (μ ^ 2 * ‖z.1 - z'.1‖ ^ 2 + ν ^ 2 * ‖z.2 - z'.2‖ ^ 2) := by
    rw [phaseDist_eq_sqrt]
    congr 1
    simp only [dilLin, Prod.fst, Prod.snd]
    rw [← smul_sub, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hμ, abs_of_nonneg hν]
    ring
  have hsq : (max μ ν * Real.sqrt (‖z.1 - z'.1‖ ^ 2 + ‖z.2 - z'.2‖ ^ 2)) ^ 2 =
      (max μ ν) ^ 2 * (‖z.1 - z'.1‖ ^ 2 + ‖z.2 - z'.2‖ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hA : μ ^ 2 * ‖z.1 - z'.1‖ ^ 2 + ν ^ 2 * ‖z.2 - z'.2‖ ^ 2 ≤
      (max μ ν * Real.sqrt (‖z.1 - z'.1‖ ^ 2 + ‖z.2 - z'.2‖ ^ 2)) ^ 2 := by
    rw [hsq]
    nlinarith [sq_nonneg ‖z.1 - z'.1‖, sq_nonneg ‖z.2 - z'.2‖]
  rw [hdil, phaseDist_eq_sqrt]
  calc Real.sqrt (μ ^ 2 * ‖z.1 - z'.1‖ ^ 2 + ν ^ 2 * ‖z.2 - z'.2‖ ^ 2)
      ≤ Real.sqrt ((max μ ν * Real.sqrt
          (‖z.1 - z'.1‖ ^ 2 + ‖z.2 - z'.2‖ ^ 2)) ^ 2) := Real.sqrt_le_sqrt hA
    _ = max μ ν * Real.sqrt (‖z.1 - z'.1‖ ^ 2 + ‖z.2 - z'.2‖ ^ 2) :=
        Real.sqrt_sq (mul_nonneg hmax (Real.sqrt_nonneg _))

lemma phaseDist_shift_zero_le {μ : ℝ} (hμ : 0 ≤ μ) (z z' : Phase) :
    phaseDist ((μ • z.1, 0) : Phase) ((μ • z'.1, 0) : Phase) ≤ μ * phaseDist z z' := by
  have hfun : phaseDist ((μ • z.1, 0) : Phase) ((μ • z'.1, 0) : Phase) =
      μ * ‖z.1 - z'.1‖ := by
    rw [phaseDist_eq_sqrt]
    have hsub : μ • z.1 - μ • z'.1 = μ • (z.1 - z'.1) := by rw [smul_sub]
    simp only [Prod.fst, Prod.snd, sub_zero, norm_zero]
    norm_num
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ]
  rw [hfun]
  exact mul_le_mul_of_nonneg_left (norm_fst_sub_le_phaseDist z z') hμ

/-- Preservation of `UniformBoundedLipschitzField` under the dilation. -/
theorem spDil_field_boundedLipschitz {α μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVlasovOnInterval α (τ - 1) f)
    (hbl : UniformBoundedLipschitzField α (τ - 1) f) :
    UniformBoundedLipschitzField α (τ / spDilT α μ - 1) (spDil α μ f) := by
  have hlam : 0 < spDilT α μ := spDilT_pos hμ
  have hμ0 : 0 ≤ μ ^ α := Real.rpow_nonneg hμ.le α
  have hT2 : profileTimeInterval (τ / spDilT α μ - 1) = Set.Icc 0 (τ / spDilT α μ) := by
    unfold profileTimeInterval
    congr 2
    ring
  constructor
  · obtain ⟨C, hC0, hC⟩ := hbl.bounded
    refine ⟨μ ^ α * C, mul_nonneg hμ0 hC0, fun t ht z => ?_⟩
    rw [hT2] at ht
    have hlamt := htime_mem (α := α) (μ := μ) (τ := τ) (t := t) hμ ht
    rw [rieszField_spDil hμ hf ht (position z)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ0]
    have hb := hC (spDilT α μ * t) hlamt ((μ • position z, 0) : Phase)
    calc μ ^ α * ‖rieszField α f (spDilT α μ * t) (μ • position z)‖
        = μ ^ α * ‖(fun (t : ℝ) (z : Phase) => rieszField α f t (position z))
            (spDilT α μ * t) (μ • position z, 0)‖ := by
          simp [position]
      _ ≤ μ ^ α * C := mul_le_mul_of_nonneg_left hb hμ0
  · obtain ⟨L, hL0, hL⟩ := hbl.lipschitz
    have hα1 : 0 ≤ μ ^ (α + 1) := Real.rpow_nonneg hμ.le _
    refine ⟨μ ^ (α + 1) * L, mul_nonneg hα1 hL0, fun t ht z z' => ?_⟩
    rw [hT2] at ht
    have hlamt := htime_mem (α := α) (μ := μ) (τ := τ) (t := t) hμ ht
    rw [rieszField_spDil hμ hf ht (position z), rieszField_spDil hμ hf ht (position z')]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ0]
    have hb := hL (spDilT α μ * t) hlamt
      ((μ • position z, 0) : Phase) ((μ • position z', 0) : Phase)
    have hpd : phaseDist ((μ • position z, 0) : Phase) ((μ • position z', 0) : Phase)
        ≤ μ * phaseDist z z' :=
      phaseDist_shift_zero_le hμ.le z z'
    have hb' : ‖rieszField α f (spDilT α μ * t) (μ • position z) -
        rieszField α f (spDilT α μ * t) (μ • position z')‖
        ≤ L * phaseDist ((μ • position z, 0) : Phase) ((μ • position z', 0) : Phase) := by
      simpa [position] using hb
    calc μ ^ α * ‖rieszField α f (spDilT α μ * t) (μ • position z) -
            rieszField α f (spDilT α μ * t) (μ • position z')‖
        ≤ μ ^ α * (L * phaseDist ((μ • position z, 0) : Phase)
            ((μ • position z', 0) : Phase)) :=
          mul_le_mul_of_nonneg_left hb' hμ0
      _ ≤ μ ^ α * (L * (μ * phaseDist z z')) := by
          gcongr
      _ = μ ^ (α + 1) * L * phaseDist z z' := by
          have hpow : μ ^ (α + 1) = μ ^ α * μ := by
            rw [Real.rpow_add hμ α 1, Real.rpow_one]
          rw [hpow]
          ring

/-! ## Velocity score under dilation -/

lemma gradient_comp_smul {ν : ℝ} {h : Pos → ℝ} {v : Pos}
    (hd : DifferentiableAt ℝ h (ν • v)) :
    gradient (fun w : Pos => h (ν • w)) v = ν • gradient h (ν • v) := by
  apply ext_inner_right ℝ
  intro y
  rw [inner_gradient_left]
  have hlin : HasFDerivAt (fun w : Pos => ν • w) (ν • ContinuousLinearMap.id ℝ Pos) v :=
    (ν • ContinuousLinearMap.id ℝ Pos).hasFDerivAt
  have hcomp : HasFDerivAt (fun w : Pos => h (ν • w))
      ((fderiv ℝ h (ν • v)).comp (ν • ContinuousLinearMap.id ℝ Pos)) v :=
    hd.hasFDerivAt.comp v hlin
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hsmul : (ν • ContinuousLinearMap.id ℝ Pos) y = ν • y := by simp
  rw [hsmul, map_smul, inner_smul_left, inner_gradient_left, smul_eq_mul]
  rfl

lemma spDil_slice_differentiable {α μ τ : ℝ} (hμ : 0 < μ)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVlasovOnInterval α (τ - 1) f)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (τ / spDilT α μ)) (x : Pos) :
    Differentiable ℝ (fun w : Pos => f (spDilT α μ * t) (μ • x, w)) := by
  have hlamt : spDilT α μ * t ∈ profileTimeInterval (τ - 1) :=
    htime_mem (α := α) (μ := μ) (τ := τ) (t := t) hμ ht
  let S : Set (ℝ × Phase) := profileTimeInterval (τ - 1) ×ˢ (Set.univ : Set Phase)
  let F : ℝ × Phase → ℝ := fun q => f q.1 q.2
  let line : Pos → ℝ × Phase := fun w' => (spDilT α μ * t, (μ • x, w'))
  have hmaps : MapsTo line (Set.univ : Set Pos) S := by
    intro w' _
    exact ⟨hlamt, Set.mem_univ _⟩
  intro w
  have hline : DifferentiableAt ℝ line w := by
    unfold line
    fun_prop
  have hFdiff : DifferentiableWithinAt ℝ F S (line w) := by
    have h := (hf.contDiffOn (x := line w) (by
      apply hmaps; exact Set.mem_univ w)).differentiableWithinAt (by simp)
    simpa [S, F, line] using h
  have hcomp : HasFDerivWithinAt (F ∘ line)
      ((fderivWithin ℝ F S (line w)).comp (fderiv ℝ line w)) (Set.univ : Set Pos) w :=
    hFdiff.hasFDerivWithinAt.comp w hline.hasFDerivAt.hasFDerivWithinAt hmaps
  have hcomp' : DifferentiableWithinAt ℝ (F ∘ line) (Set.univ : Set Pos) w :=
    hcomp.differentiableWithinAt
  have hcomp'' : DifferentiableAt ℝ (F ∘ line) w := hcomp'.differentiableAt Filter.univ_mem
  simpa [F, line, Function.comp_def] using hcomp''

/-- The velocity score transforms as `ψ_g(t, z) = ν • ψ_f(λt, μx, νv)`. -/
lemma velocityScore_spDil {α μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVlasovOnInterval α (τ - 1) f)
    (hfpos : ∀ t ∈ profileTimeInterval (τ - 1), ∀ z : Phase, 0 < f t z)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (τ / spDilT α μ)) (z : Phase) :
    velocityScore (spDil α μ f) t z =
      spDilV α μ • velocityScore f (spDilT α μ * t)
        (μ • z.1, spDilV α μ • z.2) := by
  have hA : 0 < spDilA α μ := spDilA_pos hμ
  have hlamt : spDilT α μ * t ∈ profileTimeInterval (τ - 1) :=
    htime_mem (α := α) (μ := μ) (τ := τ) (t := t) hμ ht
  have hgpos : 0 < spDil α μ f t z := by
    unfold spDil
    exact mul_pos hA (hfpos (spDilT α μ * t) hlamt (μ • z.1, spDilV α μ • z.2))
  have hfpos' : 0 < f (spDilT α μ * t) (μ • z.1, spDilV α μ • z.2) :=
    hfpos (spDilT α μ * t) hlamt (μ • z.1, spDilV α μ • z.2)
  rw [velocityScore_of_pos _ _ _ hgpos, velocityScore_of_pos _ _ _ hfpos']
  have hslice : Differentiable ℝ (fun w : Pos => f (spDilT α μ * t) (μ • z.1, w)) :=
    spDil_slice_differentiable hμ hf ht z.1
  have hlogdiff : DifferentiableAt ℝ
      (fun w : Pos => Real.log (f (spDilT α μ * t) (μ • z.1, w))) (spDilV α μ • z.2) :=
    (hslice (spDilV α μ • z.2)).log (ne_of_gt hfpos')
  let H : Pos → ℝ := fun w : Pos => Real.log (f (spDilT α μ * t) (μ • z.1, w))
  have hfun : (fun w : Pos => Real.log (spDil α μ f t (z.1, w))) =
      fun w : Pos => Real.log (spDilA α μ) + H (spDilV α μ • w) := by
    funext w
    have hposw : 0 < f (spDilT α μ * t) (μ • z.1, spDilV α μ • w) :=
      hfpos (spDilT α μ * t) hlamt (μ • z.1, spDilV α μ • w)
    have hgw : 0 < spDil α μ f t (z.1, w) := by
      unfold spDil
      exact mul_pos hA (hfpos (spDilT α μ * t) hlamt (μ • z.1, spDilV α μ • w))
    show Real.log (spDil α μ f t (z.1, w)) = Real.log (spDilA α μ) +
      H (spDilV α μ • w)
    unfold spDil H
    rw [Real.log_mul (ne_of_gt hA) (ne_of_gt hposw)]
  rw [hfun]
  have hHcomp : DifferentiableAt ℝ (fun w : Pos => H (spDilV α μ • w)) z.2 := by
    unfold H
    exact hlogdiff.comp z.2
      (by fun_prop : DifferentiableAt ℝ (fun w : Pos => spDilV α μ • w) z.2)
  have hgrad_add : gradient (fun w : Pos => Real.log (spDilA α μ) +
      H (spDilV α μ • w)) z.2 = gradient (fun w : Pos => H (spDilV α μ • w)) z.2 := by
    unfold gradient
    congr 1
    have h1 : HasFDerivAt (fun w : Pos => Real.log (spDilA α μ) + H (spDilV α μ • w))
        (fderiv ℝ (fun w : Pos => H (spDilV α μ • w)) z.2) z.2 :=
      hHcomp.hasFDerivAt.const_add (Real.log (spDilA α μ))
    rw [h1.fderiv]
  rw [hgrad_add]
  exact gradient_comp_smul (ν := spDilV α μ) (h := H) (v := z.2) hlogdiff

/-- Preservation of `UniformBoundedLipschitzScore` under the dilation. -/
theorem spDil_score_boundedLipschitz {α μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVlasovOnInterval α (τ - 1) f)
    (hfpos : ∀ t ∈ profileTimeInterval (τ - 1), ∀ z : Phase, 0 < f t z)
    (hbl : UniformBoundedLipschitzScore (τ - 1) f) :
    UniformBoundedLipschitzScore (τ / spDilT α μ - 1) (spDil α μ f) := by
  have hν : 0 < spDilV α μ := spDilV_pos hμ
  have hT2 : profileTimeInterval (τ / spDilT α μ - 1) = Set.Icc 0 (τ / spDilT α μ) := by
    unfold profileTimeInterval
    congr 2
    ring
  constructor
  · obtain ⟨M, hM0, hM⟩ := hbl.bounded
    refine ⟨spDilV α μ * M, mul_nonneg hν.le hM0, fun t ht z => ?_⟩
    rw [hT2] at ht
    rw [velocityScore_spDil hμ hτ hf hfpos ht z]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν]
    have hlamt := htime_mem (α := α) (μ := μ) (τ := τ) (t := t) hμ ht
    have hb := hM (spDilT α μ * t) hlamt (μ • z.1, spDilV α μ • z.2)
    exact mul_le_mul_of_nonneg_left hb hν.le
  · obtain ⟨L, hL0, hL⟩ := hbl.lipschitz
    refine ⟨spDilV α μ * L * max μ (spDilV α μ),
      mul_nonneg (mul_nonneg hν.le hL0) (le_trans hμ.le (le_max_left _ _)),
      fun t ht z z' => ?_⟩
    rw [hT2] at ht
    rw [velocityScore_spDil hμ hτ hf hfpos ht z, velocityScore_spDil hμ hτ hf hfpos ht z']
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hν]
    have hlamt := htime_mem (α := α) (μ := μ) (τ := τ) (t := t) hμ ht
    have hb := hL (spDilT α μ * t) hlamt (μ • z.1, spDilV α μ • z.2)
      (μ • z'.1, spDilV α μ • z'.2)
    have hb' : ‖velocityScore f (spDilT α μ * t) (dilLin μ (spDilV α μ) z) -
        velocityScore f (spDilT α μ * t) (dilLin μ (spDilV α μ) z')‖ ≤
        L * phaseDist (dilLin μ (spDilV α μ) z) (dilLin μ (spDilV α μ) z') := by
      simpa [dilLin] using hb
    have hpd := phaseDist_dilLin_le (μ := μ) (ν := spDilV α μ) hμ.le hν.le z z'
    calc spDilV α μ * ‖velocityScore f (spDilT α μ * t) (μ • z.1, spDilV α μ • z.2) -
            velocityScore f (spDilT α μ * t) (μ • z'.1, spDilV α μ • z'.2)‖
        ≤ spDilV α μ * (L * phaseDist (dilLin μ (spDilV α μ) z)
            (dilLin μ (spDilV α μ) z')) :=
          mul_le_mul_of_nonneg_left hb' hν.le
      _ ≤ spDilV α μ * (L * (max μ (spDilV α μ) * phaseDist z z')) := by
          gcongr
      _ = spDilV α μ * L * max μ (spDilV α μ) * phaseDist z z' := by ring

end RieszChaos.I1

module

public import RieszChaos.ProofsB.Lead.PthFddA
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Finset Filter Topology Function
open scoped BigOperators
open RieszChaos

/-! # Joint CLT for a finite family of pair statistics, via Lévy continuity -/

lemma pth_kernel_bound {ι : Type} [Fintype ι] (ξ : ι → ℝ) (H : ι → Phase → Phase → ℝ) (C : ℝ)
    (hb : ∀ i x y, |H i x y| ≤ C) (x y : Phase) :
    |∑ i, ξ i * H i x y| ≤ (∑ i, |ξ i|) * C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb i x y) (abs_nonneg _)

lemma pth_pka_meas {N : ℕ} {P : Phase → Phase → ℝ} (hP : Measurable (uncurry P)) :
    Measurable (fun Z : Config N => pairKernelAverage P Z) := by
  unfold pairKernelAverage
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
  by_cases hab : a < b
  · simp only [hab, if_true]
    have hg : Measurable (fun Z : Config N => (Z a, Z b)) :=
      (measurable_pi_apply a).prodMk (measurable_pi_apply b)
    exact hP.comp hg
  · simp only [hab, if_false]
    exact measurable_const

/-- Convergence of the characteristic function along one direction `ξ`. -/
lemma pth_clt_xi {ι : Type} [Fintype ι] {μ : Measure Phase} [IsProbabilityMeasure μ]
    (H : ι → ℕ → Phase → Phase → ℝ) (L : ℕ → ℝ) (c : ι → ι → ℝ) (R : ℝ)
    (hm : ∀ i N, Measurable (Function.uncurry (H i N)))
    (hs : ∀ i N x y, H i N x y = H i N y x)
    (hc : ∀ i N, IsSeparatelyCentredKernel μ (H i N))
    (hb : ∀ i N x y, |H i N x y| ≤ L N)
    (hrow : ∀ i, ∀ᶠ N in atTop, ∀ x, ∫ y, H i N x y ^ 2 ∂μ ≤ R)
    (hcov : ∀ i j, Tendsto (fun N => ∫ x, ∫ y, H i N x y * H j N x y ∂μ ∂μ) atTop (𝓝 (c i j)))
    (hG : ∀ i j, Tendsto (fun N => ∫ x, ∫ y, (∫ w, H i N x w * H j N w y ∂μ) ^ 2 ∂μ ∂μ) atTop (𝓝 0))
    (hL : Tendsto (fun N => L N ^ 2 / N) atTop (𝓝 0))
    (ξ : ι → ℝ) (t : ℝ) :
    Tendsto (fun N => ∫ Z : Config N,
        Complex.exp (Complex.I * (t : ℂ) *
          ((pairKernelAverage (fun x y => ∑ i, ξ i * H i N x y) Z : ℝ) : ℂ))
        ∂(Measure.pi fun _ : Fin N => μ))
      atTop (𝓝 (Complex.exp (((-(t ^ 2 * (∑ i, ∑ j, ξ i * ξ j * c i j) / 4)) : ℝ) : ℂ))) := by
  have hP : ∀ i N, PthBdd (H i N) := fun i N => ⟨hm i N, L N, hb i N⟩
  have hK : ∀ N, PthBdd (fun x y => ∑ i, ξ i * H i N x y) := fun N =>
    pthBdd_sum fun i => pthBdd_const_mul _ (hP i N)
  have hs' : ∀ N x y, (∑ i, ξ i * H i N x y) = ∑ i, ξ i * H i N y x := fun N x y =>
    Finset.sum_congr rfl fun i _ => by rw [hs i N x y]
  have hc' : ∀ N, IsSeparatelyCentredKernel μ (fun x y => ∑ i, ξ i * H i N x y) := by
    intro N
    constructor
    · intro z
      show ∫ z', ∑ i, ξ i * H i N z z' ∂μ = 0
      rw [integral_finsetSum _ fun i _ => (pthBdd_int_sec (hP i N) z).const_mul (ξ i)]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [integral_const_mul, (hc i N).1 z, mul_zero]
    · intro z'
      show ∫ z, ∑ i, ξ i * H i N z z' ∂μ = 0
      rw [integral_finsetSum _ fun i _ => (pthBdd_int_sec' (hP i N) z').const_mul (ξ i)]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [integral_const_mul, (hc i N).2 z', mul_zero]
  have hb' : ∀ N x y, |∑ i, ξ i * H i N x y| ≤ (∑ i, |ξ i|) * L N := fun N x y =>
    pth_kernel_bound ξ (fun i => H i N) (L N) (fun i x y => hb i N x y) x y
  have hrow' : ∀ᶠ N in atTop, ∀ x, ∫ y, (∑ i, ξ i * H i N x y) ^ 2 ∂μ
      ≤ (Fintype.card ι : ℝ) * ∑ i, ξ i ^ 2 * R := by
    filter_upwards [Filter.eventually_all.2 hrow] with N hN x
    exact pth_row ξ (fun i => hP i N) (fun i x => hN i x) x
  have hHS : Tendsto (fun N => ∫ x, ∫ y, (∑ i, ξ i * H i N x y) ^ 2 ∂μ ∂μ) atTop
      (𝓝 (∑ i, ∑ j, ξ i * ξ j * c i j)) := by
    have e : ∀ N, ∫ x, ∫ y, (∑ i, ξ i * H i N x y) ^ 2 ∂μ ∂μ
        = ∑ i, ∑ j, ξ i * ξ j * ∫ x, ∫ y, H i N x y * H j N x y ∂μ ∂μ :=
      fun N => pth_hHS_eq ξ (fun i => hP i N)
    simp only [e]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hcov i j).const_mul (ξ i * ξ j)
  have hG' : Tendsto (fun N => ∫ x, ∫ y, (∫ w, (∑ i, ξ i * H i N x w) * (∑ j, ξ j * H j N w y) ∂μ) ^ 2
      ∂μ ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _)
      (fun N => pth_hG_bound ξ (fun i => hP i N)) ?_
    have h0 : Tendsto (fun N => ∑ i, ∑ j, (ξ i * ξ j) ^ 2 *
        ∫ x, ∫ y, (∫ w, H i N x w * H j N w y ∂μ) ^ 2 ∂μ ∂μ) atTop
        (𝓝 (∑ i, ∑ j, (ξ i * ξ j) ^ 2 * 0)) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hG i j).const_mul _
    have h1 := h0.const_mul ((Fintype.card ι : ℝ) ^ 2)
    simpa using h1
  have hL' : Tendsto (fun N => ((∑ i, |ξ i|) * L N) ^ 2 / N) atTop (𝓝 0) := by
    have := hL.const_mul ((∑ i, |ξ i|) ^ 2)
    rw [mul_zero] at this
    refine Tendsto.congr (fun N => ?_) this
    ring
  have hcl := RieszChaos.ProofsB.lead_degenerate_pair_clt (fun N x y => ∑ i, ξ i * H i N x y)
    (fun N => (∑ i, |ξ i|) * L N) (∑ i, ∑ j, ξ i * ξ j * c i j)
    ((Fintype.card ι : ℝ) * ∑ i, ξ i ^ 2 * R)
    (fun N => (hK N).1) (fun N x y => hs' N x y) hc' hb' hrow' hHS hG' hL' t
  convert hcl using 2
  push_cast
  ring_nf

/-- The pair statistic as an `EuclideanSpace`-valued random vector. -/
lemma pth_inner_e {ι : Type} [Fintype ι] (v : ι → ℝ) (t : EuclideanSpace ℝ ι) :
    @inner ℝ _ _ (EuclideanSpace.equiv ι ℝ |>.symm v) t = ∑ i, v i * t i := by
  simp [PiLp.inner_apply, mul_comm]

theorem pth_family_clt {ι : Type} [Fintype ι] {μ : Measure Phase} [IsProbabilityMeasure μ]
    (H : ι → ℕ → Phase → Phase → ℝ) (L : ℕ → ℝ) (c : ι → ι → ℝ) (R : ℝ)
    (hm : ∀ i N, Measurable (Function.uncurry (H i N))) (hs : ∀ i N x y, H i N x y = H i N y x)
    (hc : ∀ i N, IsSeparatelyCentredKernel μ (H i N)) (hb : ∀ i N x y, |H i N x y| ≤ L N)
    (hrow : ∀ i, ∀ᶠ N in atTop, ∀ x, ∫ y, H i N x y ^ 2 ∂μ ≤ R)
    (hcov : ∀ i j, Tendsto (fun N => ∫ x, ∫ y, H i N x y * H j N x y ∂μ ∂μ) atTop (𝓝 (c i j)))
    (hG : ∀ i j, Tendsto (fun N => ∫ x, ∫ y, (∫ w, H i N x w * H j N w y ∂μ) ^ 2 ∂μ ∂μ) atTop (𝓝 0))
    (hL : Tendsto (fun N => L N ^ 2 / N) atTop (𝓝 0))
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (Y : Ω → ι → ℝ) (hYm : AEMeasurable Y ν)
    (hY : ∀ ξ : ι → ℝ, ∫ ω, Complex.exp (Complex.I * ∑ i, ξ i * Y ω i) ∂ν
      = Complex.exp (-((∑ i, ∑ j, ξ i * ξ j * c i j : ℝ) : ℂ) / 4)) :
    TendstoInDistribution (fun N (Z : Config N) i => pairKernelAverage (H i N) Z) atTop Y
      (fun N => Measure.pi fun _ : Fin N => μ) ν := by
  set e := EuclideanSpace.equiv ι ℝ with he
  have hXm : ∀ N, AEMeasurable (fun Z : Config N => e.symm (fun i => pairKernelAverage (H i N) Z))
      (Measure.pi fun _ : Fin N => μ) := fun N =>
    (e.symm.continuous.measurable.comp (measurable_pi_iff.mpr fun i =>
      pth_pka_meas (hm i N))).aemeasurable
  have hYm' : AEMeasurable (fun ω => e.symm (Y ω)) ν :=
    (e.symm.continuous.measurable.comp_aemeasurable hYm)
  have hXe : TendstoInDistribution (fun N (Z : Config N) => e.symm (fun i => pairKernelAverage (H i N) Z))
      atTop (fun ω => e.symm (Y ω)) (fun N => Measure.pi fun _ : Fin N => μ) ν := by
    refine TendstoInDistribution.of_tendsto_charFun hXm hYm' fun t => ?_
    have hC := pth_clt_xi H L c R hm hs hc hb hrow hcov hG hL (fun i => t i) 1
    have hcont : Continuous fun x : EuclideanSpace ℝ ι =>
        Complex.exp (((@inner ℝ _ _ x t : ℝ) : ℂ) * Complex.I) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
    have hcharN : ∀ N, charFun ((Measure.pi fun _ : Fin N => μ).map
        (fun Z : Config N => e.symm (fun i => pairKernelAverage (H i N) Z))) t
        = ∫ Z : Config N, Complex.exp (Complex.I * ((1:ℝ):ℂ) *
            ((pairKernelAverage (fun x y => ∑ i, t i * H i N x y) Z : ℝ) : ℂ))
          ∂(Measure.pi fun _ : Fin N => μ) := by
      intro N
      rw [charFun_apply, integral_map (hXm N) hcont.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun Z => ?_)
      show Complex.exp (((@inner ℝ _ _ (e.symm (fun i => pairKernelAverage (H i N) Z)) t : ℝ) : ℂ)
          * Complex.I) = _
      congr 1
      rw [pth_inner_e, pth_pka_linear]
      push_cast
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hcharY : charFun (ν.map (fun ω => e.symm (Y ω))) t
        = Complex.exp (-((∑ i, ∑ j, t i * t j * c i j : ℝ) : ℂ) / 4) := by
      rw [charFun_apply, integral_map hYm' hcont.aestronglyMeasurable]
      rw [← hY (fun i => t i)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      show Complex.exp (((@inner ℝ _ _ (e.symm (Y ω)) t : ℝ) : ℂ) * Complex.I) = _
      congr 1
      rw [pth_inner_e]
      push_cast
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp only [hcharN]
    rw [hcharY]
    convert hC using 2
    congr 1
    push_cast
    ring
  have final := hXe.continuous_comp e.continuous
  have hF : (fun N (Z : Config N) i => pairKernelAverage (H i N) Z)
      = fun N => (fun Z : Config N => e (e.symm (fun i => pairKernelAverage (H i N) Z))) := by
    funext N Z
    exact (e.apply_symm_apply _).symm
  have hGY : Y = fun ω => e (e.symm (Y ω)) := by
    funext ω
    exact (e.apply_symm_apply _).symm
  rw [hF, hGY]
  exact final

module

public import RieszChaos.ProofsB.Cut.DiscardSplit
public import RieszChaos.ProofsB.Cut.DiscardProjection
public import RieszChaos.ProofsB.IndCVar

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Finset
open scoped ENNReal

/-- A symmetric pair statistic consists of its degenerate kernel, the
sum of its two first projections, and one constant pair statistic. -/
theorem cut_source_average_split {μ : Measure Phase} {K : Phase → Phase → ℝ}
    (hK : ∀ z w, K z w = K w z) {N : ℕ} (Z : Config N) :
    let J := fun x => ∫ y, K x y ∂μ
    let m := ∫ x, J x ∂μ
    pairKernelAverage K Z = pairKernelAverage (separatelyCentredKernel μ K) Z +
      ((N : ℝ)⁻¹ * ((N : ℝ) - 1) * ∑ i, (J (Z i) - m)) +
      pairKernelAverage (fun _ _ => m) Z := by
  intro J m
  have hk (z w : Phase) : K z w = separatelyCentredKernel μ K z w +
      ((J z - m) + (J w - m)) + m := by
    have hs : (∫ y, K y w ∂μ) = J w := by
      exact integral_congr_ae (ae_of_all _ fun y => hK y w)
    unfold separatelyCentredKernel
    change K z w = K z w - J z - (∫ y, K y w ∂μ) + m + _ + _
    rw [hs]
    ring
  conv_lhs =>
    arg 1
    ext x y
    rw [hk x y]
  rw [cut_discard_average_add, cut_discard_average_add, cut_projection_sum]

/-- The second norm of a one-mark projection sum is bounded by the sum
of its individual second norms. -/
theorem cut_source_mark_sum_norm {μ : Measure Phase} [IsProbabilityMeasure μ]
    {J : Phase → ℝ} {N : ℕ} {B : ℝ} (hJ : MemLp J 2 μ)
    (hbound : eLpNorm J 2 μ ≤ ENNReal.ofReal B) :
    eLpNorm (fun Z : Config N => ∑ i, J (Z i)) 2 (Measure.pi fun _ : Fin N => μ) ≤
      ENNReal.ofReal ((N : ℝ) * B) := by
  let f := fun i (Z : Config N) => J (Z i)
  calc
    _ ≤ ∑ i : Fin N, eLpNorm (f i) 2 (Measure.pi fun _ : Fin N => μ) := by
      convert eLpNorm_sum_le (f := f) (s := Finset.univ) (p := 2) (by norm_num) using 2
      funext Z
      simp [f, Finset.sum_apply]
    _ ≤ ∑ _ : Fin N, ENNReal.ofReal B := Finset.sum_le_sum fun i _ => by
      rw [show f i = J ∘ (fun Z : Config N => Z i) by rfl,
        eLpNorm_comp_measurePreserving hJ.aestronglyMeasurable
          (measurePreserving_eval (fun _ : Fin N => μ) i)]
      exact hbound
    _ = _ := by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]; simp

/-- For the source second norm, the term with coinciding indices is
controlled by the canonical kernel norm and the remaining terms by
one-mark projection norms. -/
theorem cut_source_pair_L2 {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : Phase → Phase → ℝ} (hK : ∀ z w, K z w = K w z) {N : ℕ} (hN : 1 ≤ N)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq : Measurable (Function.uncurry (separatelyCentredKernel μ K)))
    (hqi : Integrable (fun p : Phase × Phase => separatelyCentredKernel μ K p.1 p.2 ^ 2)
      (μ.prod μ))
    (hqL : ∀ w, ∫ z, separatelyCentredKernel μ K z w ∂μ = 0)
    (hqR : ∀ z, ∫ w, separatelyCentredKernel μ K z w ∂μ = 0)
    (hq2 : (∫ p : Phase × Phase, separatelyCentredKernel μ K p.1 p.2 ^ 2 ∂(μ.prod μ)) ≤ A^2)
    (hproj : let J := fun x => ∫ y, K x y ∂μ
      let m := ∫ x, J x ∂μ
      MemLp (fun x => J x - m) 2 μ ∧
      eLpNorm (fun x => J x - m) 2 μ ≤ ENNReal.ofReal B ∧ |m| ≤ B) :
    let ν := Measure.pi fun _ : Fin N => μ
    MemLp (pairKernelAverage K) 2 ν ∧
      eLpNorm (pairKernelAverage K) 2 ν ≤ ENNReal.ofReal (A + 2 * (N : ℝ) * B) := by
  intro ν
  let J := fun x => ∫ y, K x y ∂μ
  let m := ∫ x, J x ∂μ
  let q := separatelyCentredKernel μ K
  let cf := (N : ℝ)⁻¹ * ((N : ℝ) - 1)
  let P := fun Z : Config N => ∑ i, (J (Z i) - m)
  let X := pairKernelAverage (N := N) q
  let Y := fun Z => cf * P Z
  let M := pairKernelAverage (N := N) (fun _ _ => m)
  obtain ⟨hJ,hJB,hm⟩ := hproj
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ := zero_lt_one.trans_le hN₁
  have hcf : 0 ≤ cf := mul_nonneg (inv_nonneg.mpr hN₀.le) (sub_nonneg.mpr hN₁)
  have hcf₁ : cf ≤ 1 := by
    dsimp [cf]
    rw [← div_eq_inv_mul, div_le_one hN₀]
    linarith
  have heq : pairKernelAverage K = X + Y + M := by
    funext Z
    exact cut_source_average_split hK Z
  have hx : MemLp X 2 ν := indc_pairAvg_memLp μ q hq hqi
  have hxb : eLpNorm X 2 ν ≤ ENNReal.ofReal A := by
    refine indc_pairAvg_L2 μ q hq hqi hqL hqR hA ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hqi (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hq2
  have hy : MemLp Y 2 ν := (cut_discard_mark_sum_memLp (N := N) hJ).const_mul cf
  have hyb : eLpNorm Y 2 ν ≤ ENNReal.ofReal ((N : ℝ) * B) := by
    change eLpNorm (cf • P) 2 ν ≤ _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hcf]
    calc
      _ ≤ 1 * ENNReal.ofReal ((N : ℝ) * B) :=
        mul_le_mul' (by simpa using ENNReal.ofReal_le_ofReal hcf₁)
          (cut_source_mark_sum_norm hJ hJB)
      _ = _ := one_mul _
  have hmLp : MemLp M 2 ν := indc_pairAvg_memLp (N := N) μ (fun _ _ => m)
    measurable_const (integrable_const (m ^ 2))
  have hmb : eLpNorm M 2 ν ≤ ENNReal.ofReal ((N : ℝ) * B) := by
    have hc := eLpNorm_le_of_ae_bound (p := 2) hmLp.aestronglyMeasurable
      (ae_of_all ν fun Z => by
        rw [Real.norm_eq_abs]
        exact pairKernelAverage_abs_le (fun _ _ => hm) Z)
    simpa using hc
  rw [heq]
  refine ⟨(hx.add hy).add hmLp, ?_⟩
  calc
    _ ≤ eLpNorm X 2 ν + eLpNorm Y 2 ν + eLpNorm M 2 ν :=
      (eLpNorm_add_le (by norm_num)).trans
        (add_le_add (eLpNorm_add_le (by norm_num)) le_rfl)
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal ((N : ℝ) * B) + ENNReal.ofReal ((N : ℝ) * B) :=
      add_le_add (add_le_add hxb hyb) hmb
    _ = _ := by
      rw [← ENNReal.ofReal_add hA (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end RieszChaos.ProofsB

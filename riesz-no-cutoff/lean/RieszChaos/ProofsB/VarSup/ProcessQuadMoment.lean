module

public import RieszChaos.ProofsB.VarSup.ProcessQuadratic

@[expose] public section

open MeasureTheory Filter

namespace RieszChaos.ProofsB

private theorem varSup_quad_kernel_integrable {μ : Measure Phase} [IsProbabilityMeasure μ]
    {T : ℝ} (Q : VarSupQuadratic μ T) (t : processTimeInterval T) :
    MemLp (Function.uncurry (Q.K t)) 2 (μ.prod μ) ∧
      ∀ x, Integrable (Q.K t x) μ ∧ Integrable (fun y => Q.K t y x) μ := by
  obtain ⟨C, _, hC⟩ := Q.bounded t
  have hQ : MemLp (Function.uncurry (Q.K t)) 2 (μ.prod μ) :=
    MemLp.of_bound (Q.meas t).aestronglyMeasurable C
      (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs, Function.uncurry] using hC p.1 p.2)
  have hslice (x : Phase) : Integrable (Q.K t x) μ ∧ Integrable (fun y => Q.K t y x) μ :=
    ⟨Integrable.of_bound (Q.meas t).of_uncurry_left.aestronglyMeasurable C
        (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hC x y),
      Integrable.of_bound (Q.meas t).of_uncurry_right.aestronglyMeasurable C
        (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hC y x)⟩
  exact ⟨hQ, hslice⟩

/-- The mean-square difference of two pair statistics is bounded by the
squared distance between their centred kernels in the product space. -/
theorem varSup_quad_sub {μ : Measure Phase} [IsProbabilityMeasure μ] {T : ℝ}
    (Q : VarSupQuadratic μ T) (t : processTimeInterval T)
    {H : Phase → Phase → ℝ} (hm : Measurable (Function.uncurry H))
    (h2 : MemLp (Function.uncurry H) 2 (μ.prod μ)) (hc : IsSeparatelyCentred μ H)
    (hs : ∀ x, Integrable (H x) μ ∧ Integrable (fun y => H y x) μ) (n : ℕ) :
    Integrable (fun z : Config n => (pairKernelAverage (Q.K t) z - pairKernelAverage H z)^2)
      (productMeasure μ n) ∧
      (∫ z : Config n, (pairKernelAverage (Q.K t) z - pairKernelAverage H z)^2
        ∂productMeasure μ n) ≤ ∫ p, (Q.K t p.1 p.2 - H p.1 p.2)^2 ∂μ.prod μ := by
  obtain ⟨hQ, hslice⟩ := varSup_quad_kernel_integrable Q t
  let F (x y : Phase) := Q.K t x y - H x y
  have hcentre : IsSeparatelyCentred μ F := by
    constructor <;> intro x
    · change (∫ y, Q.K t x y - H x y ∂μ) = 0
      rw [integral_sub (hslice x).1 (hs x).1, (Q.centre t).1 x, hc.1 x, sub_zero]
    · change (∫ y, Q.K t y x - H y x ∂μ) = 0
      rw [integral_sub (hslice x).2 (hs x).2, (Q.centre t).2 x, hc.2 x, sub_zero]
  simp only [varSup_quad_pair_sub]
  exact varSup_process_pair_l2 (K := F) ((Q.meas t).sub hm) (hQ.sub h2) hcentre n

/-- The quadratic path increments obey one second-moment bound uniformly in
the number of particles. -/
theorem varSup_quad_moment {μ : Measure Phase} [IsProbabilityMeasure μ] {T : ℝ}
    (Q : VarSupQuadratic μ T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (n : ℕ) (s t : processTimeInterval T),
      Integrable (fun z : Config n => (varSupQuadPath Q z t - varSupQuadPath Q z s)^2)
        (productMeasure μ n) ∧
      (∫ z : Config n, (varSupQuadPath Q z t - varSupQuadPath Q z s)^2
        ∂productMeasure μ n) ≤ L * dist s t ^ 2 := by
  obtain ⟨L, hL, htime⟩ := Q.time
  refine ⟨2 * (L + L^2), by positivity, ?_⟩
  intro n s t
  let ν := productMeasure μ n
  let _ : IsProbabilityMeasure ν :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ)))
  have hm := Q.meas s
  obtain ⟨h2, hslice⟩ := varSup_quad_kernel_integrable Q s
  let X (z : Config n) := pairKernelAverage (Q.K t) z - pairKernelAverage (Q.K s) z
  let c := Q.c t - Q.c s
  have hX := varSup_quad_sub Q t hm h2 (Q.centre s) hslice n
  have hmX : Measurable X := (measurable_pairKernelAverage (Q.meas t)).sub
    (measurable_pairKernelAverage hm)
  have hXi : Integrable (fun z => X z ^ 2) ν := hX.1
  have hmemX := (memLp_two_iff_integrable_sq hmX.aestronglyMeasurable).2 hXi
  have hint : Integrable (fun z => (X z + c)^2) ν :=
    (hmemX.add (memLp_const c)).integrable_sq
  have he (z : Config n) : varSupQuadPath Q z t - varSupQuadPath Q z s = X z + c := by
    unfold varSupQuadPath X c
    ring
  simp only [he]
  refine ⟨hint, ?_⟩
  have hcsq : c^2 ≤ L^2 * dist s t ^ 2 := by
    rw [← mul_pow, ← sq_abs c]
    exact pow_le_pow_left₀ (abs_nonneg _) (htime s t).1 2
  have hXs : (∫ z, X z ^ 2 ∂ν) ≤ L * dist s t ^ 2 :=
    hX.2.trans (htime s t).2
  calc
    (∫ z, (X z + c)^2 ∂ν) ≤ ∫ z, 2 * X z ^ 2 + 2 * c ^ 2 ∂ν := by
      apply integral_mono hint ((hXi.const_mul 2).add (integrable_const (2 * c^2)))
      intro z
      change (X z + c)^2 ≤ 2 * X z ^ 2 + 2 * c ^ 2
      nlinarith only [sq_nonneg (X z - c)]
    _ = 2 * (∫ z, X z ^ 2 ∂ν) + 2 * c ^ 2 := by
      rw [integral_add (hXi.const_mul 2) (integrable_const (2 * c^2)), integral_const_mul]
      simp
    _ ≤ _ := by nlinarith only [hXs, hcsq]

end RieszChaos.ProofsB

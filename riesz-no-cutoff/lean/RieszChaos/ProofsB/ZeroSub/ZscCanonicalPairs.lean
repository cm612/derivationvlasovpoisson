module

public import RieszChaos.ProofsB.ZeroSub.ZscPoint
public import RieszChaos.ProofsB.ZeroSub.ZscReferenceNorm
public import RieszChaos.ProofsB.ZeroSub.ZscSpectralApprox
public import RieszChaos.ProofsB.ZeroSub.ZscMixtureRows
public import RieszChaos.ProofsB.ZeroSub.ZscTransferPair

/-! # Fixed-grid pair estimates for the canonical mixture -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {D : LinearisedData α T f} {χ : ℝ → ℝ}

/-- The limiting representative, its HS property and the two convergence
components used by the fixed-time particle comparison. -/
structure ZscReferenceLimit (P : ZsbArray D F χ) where
  Q : ∀ R : ℝ, 0 < R → ZsbBackwardData D f χ R
  measurable : ∀ R hR t, t ∈ processTimeInterval T →
    Measurable (Function.uncurry ((Q R hR).P 0 t))
  squareIntegrable : ∀ R hR t, t ∈ processTimeInterval T →
    IsHilbertSchmidtKernel (vlasovMeasure f 0) ((Q R hR).P 0 t)
  lift : ∀ R : ℝ, ∀ hR : 0 < R, ∀ t ∈ processTimeInterval T,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ hn : 1 ≤ n,
      eLpNorm (zsbLift (F n 0) ((P R hR n hn).P 0 t) -
        zsbLift (f 0) ((Q R hR).P 0 t)) 2 volume ≤ ENNReal.ofReal ε
  cutoff : ∀ t ∈ processTimeInterval T, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ hR : 0 < R,
      ∃ hh : IsHilbertSchmidt (A_t_R (Q R hR).UR t - A_t D.Ufam t),
        hsNorm _ hh ≤ ε

private theorem zsc_tensor_sum_slice {ι : Type*} {μ : Measure Phase}
    (s : Finset ι) (a : ι → ℝ) {g : ι → Phase → ℝ} (hg : ∀ i, Integrable (g i) μ) (z : Phase) :
    Integrable (zsc_tensor_sum s a g z) μ ∧
      Integrable (fun w => zsc_tensor_sum s a g w z) μ :=
  ⟨integrable_finsetSum _ (fun i _ => ((hg i).const_mul _).const_mul _),
    integrable_finsetSum _ (fun i _ => ((hg i).mul_const _).const_mul _)⟩

private theorem zsc_centred_sub {μ : Measure Phase} {K J : Phase → Phase → ℝ}
    (hK : IsSeparatelyCentred μ K) (hJ : IsSeparatelyCentred μ J)
    (hKi : ∀ x, Integrable (K x) μ ∧ Integrable (fun y => K y x) μ)
    (hJi : ∀ x, Integrable (J x) μ ∧ Integrable (fun y => J y x) μ) :
    IsSeparatelyCentred μ (K - J) := by
  constructor <;> intro z
  · change (∫ w, K z w - J z w ∂μ) = 0
    rw [integral_sub (hKi z).1 (hJi z).1, hK.1 z, hJ.1 z, sub_zero]
  · change (∫ w, K w z - J w z ∂μ) = 0
    rw [integral_sub (hKi z).2 (hJi z).2, hK.2 z, hJ.2 z, sub_zero]

set_option maxHeartbeats 600000 in
theorem zsc_canonical_pair_approximation (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    {g₀ : Phase → ℝ} (hg₀ : ZlgEnvelope f g₀)
    {P : ZsbArray D (zsbF hα hf g₀) χ} (hP : ZsbRegular P)
    (hQ : ZscReferenceLimit P)
    (rs : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t)) :
    ZscPairGridApproximation P rs := by
  classical
  let F := zsbF hα hf g₀
  let μ (n : ℕ) := vlasovMeasure (F n) 0
  let μ₀ := vlasovMeasure f 0
  let _ : IsProbabilityMeasure μ₀ := hf.isProbabilityMeasure_vlasovMeasure_zero
  let _ := D.finiteMeasure
  have H := zsb_family hα hf hg₀
  have h0 := zov_zero_mem hf.hT
  intro t ε hε δ hd
  by_cases hδ : δ = ⊤
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ _ =>
      Eventually.of_forall fun _ _ => hδ.symm ▸ le_top
  let e := ε / 3
  have he : 0 < e := by dsimp [e]; positivity
  let q := δ / 2 / 2
  have hq : 0 < q := ENNReal.half_pos (ENNReal.half_pos hd.ne').ne'
  have hq' : q ≠ ⊤ := by unfold q; finiteness
  let r := e * Real.sqrt q.toReal
  have hr : 0 < r := mul_pos he (Real.sqrt_pos.2 (ENNReal.toReal_pos hq.ne' hq'))
  have hbudget : ENNReal.ofReal (r ^ 2 / e ^ 2) +
      (ENNReal.ofReal (r ^ 2 / e ^ 2) + δ / 2) ≤ δ := by
    have heq : r ^ 2 / e ^ 2 = q.toReal := by
      change (e * Real.sqrt q.toReal) ^ 2 / e^2 = q.toReal
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      field_simp [he.ne']
    rw [heq, ENNReal.ofReal_toReal hq', ← add_assoc,
      show q + q = δ / 2 from ENNReal.add_halves _, ENNReal.add_halves]
  have hr₈ : 0 < r / 8 := by positivity
  have hr₄ : 0 < r / 4 := by positivity
  have ht := mem_profileTimeInterval_of_mem_processTimeInterval t.2
  let spec := zsc_res D rs t
  filter_upwards [(I1.hsNorm_sub_truncOp_tendsto_zero spec).eventually_le_const hr₈] with k hk
  let I := ↥(thresholdFinset spec k)
  let a (i : I) := spec.lam i
  let x (i : I) : Lp ℝ 2 μ₀ := spec.b i
  have hx (i : I) : ∫ z, x i z ∂μ₀ = 0 := by
    rw [← integralCLM₂_apply]
    exact zsc_eigen_centred D rs t i (thresholdFinset_subset_nonzero spec k i i.property)
  obtain ⟨g, hg, hgapprox⟩ := zsc_finite_tensor_approx (s := Finset.univ) x a hx hr₄
  choose C hC using fun i => (hg i).2.1
  let L₀ := zsc_tensor_sum Finset.univ a g
  let J := zsc_spectral_kernel D rs t k
  let L (n : ℕ) := zsc_tensor_sum Finset.univ a (fun i => zsc_recenter (μ n) (g i))
  obtain ⟨hL, hL₀m, hL₀c, hLlift, hLpair⟩ :=
    zsc_mixture_rows hα hf hg₀ Finset.univ a C g
      (fun i => (hg i).1.continuous.measurable) hC (fun i => (hg i).2.2)
  have hJ : J = zsc_tensor_sum Finset.univ a (fun i => x i) := by
    funext z w
    exact (Finset.sum_coe_sort (thresholdFinset spec k)
      (fun i => spec.lam i * (spec.b i z * spec.b i w))).symm
  have hJm : Measurable (Function.uncurry J) := by
    rw [hJ]
    exact zsc_tensor_sum_measurable Finset.univ a
      (fun i => (Lp.stronglyMeasurable (x i)).measurable)
  have hJc : IsSeparatelyCentred μ₀ J := by
    rw [hJ]
    exact zsc_tensor_sum_centre μ₀ Finset.univ a
      (fun i => (Lp.memLp (x i)).integrable one_le_two) hx
  have hJi (z : Phase) : Integrable (J z) μ₀ ∧ Integrable (fun w => J w z) μ₀ := by
    rw [hJ]
    exact zsc_tensor_sum_slice Finset.univ a (fun i => (Lp.memLp (x i)).integrable one_le_two) z
  have hgi (ν : Measure Phase) [IsProbabilityMeasure ν] (i : I) : Integrable (g i) ν :=
    Integrable.of_bound (hg i).1.continuous.measurable.aestronglyMeasurable _
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hC i z)
  have hL₀i (z : Phase) : Integrable (L₀ z) μ₀ ∧ Integrable (fun w => L₀ w z) μ₀ :=
    zsc_tensor_sum_slice Finset.univ a (hgi μ₀) z
  have hKapprox : eLpNorm (zsbLift (f 0) (J - L₀)) 2 volume ≤ ENNReal.ofReal (r/4) := by
    have hdiff : Measurable (Function.uncurry (J - L₀)) := hJm.sub hL₀m
    rw [← zsc_lift_norm (g := f 0) ((hf.schwartz.contDiff 0 h0).continuous.measurable)
      (hf.nonnegative 0 h0) hdiff]
    have heq : Function.uncurry (J - L₀) = fun p : Phase × Phase =>
        ∑ i : I, a i * (x i p.1 * x i p.2 - g i p.1 * g i p.2) := by
      funext p
      change J p.1 p.2 - L₀ p.1 p.2 = _
      rw [hJ]
      change zsc_tensor_sum Finset.univ a (fun i => x i) p.1 p.2 -
        zsc_tensor_sum Finset.univ a g p.1 p.2 = _
      simp only [zsc_tensor_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    exact hgapprox
  have hLapprox : eLpNorm (zsbLift (f 0) (L₀-J)) 2 volume ≤ ENNReal.ofReal r := by
    have heq : zsbLift (f 0) (L₀-J) = -zsbLift (f 0) (J-L₀) := by
      funext p
      simp only [zsbLift, Pi.sub_apply, Pi.neg_apply]
      ring
    rw [heq, eLpNorm_neg]
    exact hKapprox.trans (ENNReal.ofReal_le_ofReal (by linarith))
  filter_upwards [hQ.cutoff t t.2 _ hr₈] with R hR'
  intro hR
  obtain ⟨hh, hhh⟩ := hR' hR
  let Q := hQ.Q R hR
  let K (n : ℕ) (z w : Phase) :=
    if hn : 1 ≤ n then -(P R hR n hn).P 0 t z w else 0
  let K₀ (z w : Phase) := -Q.P 0 t z w
  have hK₀ : eLpNorm (zsbLift (f 0) (K₀ - J)) 2 volume ≤ ENNReal.ofReal (r/4) :=
    (zsc_reference_kernel_bound hf D rs t k Q (hQ.measurable R hR t t.2)
      (hQ.squareIntegrable R hR t t.2) hh).trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hrow : ∀ᶠ n in atTop, Measurable (Function.uncurry (K n - L n)) ∧
      IsSeparatelyCentred (μ n) (K n - L n) ∧
      eLpNorm (zsbLift (F n 0) (K n - L n)) 2 volume ≤ ENNReal.ofReal r := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hQ.lift R hR t t.2 _ hr₄,
      hLlift _ hr₄] with n hn hKa hLa
    have hKn : K n = fun z w => -(P R hR n hn).P 0 t z w := by
      funext z w
      simp only [K, dite_eq_left hn]
    have hmK : Measurable (Function.uncurry (K n)) := by
      rw [hKn]
      exact (zsc_backward_hs H hP hR hn h0 ht).1.neg
    have hcK : IsSeparatelyCentred (μ n) (K n) := by
      rw [hKn]
      exact ⟨fun z => by rw [integral_neg, ((P R hR n hn).centred 0 h0 t ht).1 z, neg_zero],
        fun z => by rw [integral_neg, ((P R hR n hn).centred 0 h0 t ht).2 z, neg_zero]⟩
    have hiK (z : Phase) : Integrable (K n z) (μ n) ∧ Integrable (fun w => K n w z) (μ n) := by
      rw [hKn]
      have hi := (zsc_backward_slice H hP hR hn h0 ht z).neg
      refine ⟨hi, hi.congr (Eventually.of_forall fun w => ?_)⟩
      exact congrArg Neg.neg (((P R hR n hn).symmetric 0 h0 t ht z w))
    let _ : IsProbabilityMeasure (μ n) := zer_oneParticle_isProb _ (H.prob n 0 h0)
    have hiL (z : Phase) : Integrable (L n z) (μ n) ∧
        Integrable (fun w => L n w z) (μ n) :=
      zsc_tensor_sum_slice Finset.univ a (fun i => (hgi (μ n) i).sub (integrable_const _)) z
    refine ⟨hmK.sub (hL n).1, zsc_centred_sub hcK (hL n).2 hiK hiL, ?_⟩
    have haN : eLpNorm (zsbLift (F n 0) (K n) - zsbLift (f 0) K₀) 2 volume ≤
        ENNReal.ofReal (r/4) := by
      rw [hKn, show zsbLift (F n 0) (fun x y => -(P R hR n hn).P 0 t x y) - zsbLift (f 0) K₀ =
        -(zsbLift (F n 0) ((P R hR n hn).P 0 t) - zsbLift (f 0) (Q.P 0 t)) from
          funext fun p => by simp only [zsbLift, Pi.sub_apply, Pi.neg_apply, K₀]; ring,
        eLpNorm_neg]
      exact hKa hn
    let U₁ := zsbLift (F n 0) (K n) - zsbLift (f 0) K₀
    let U₂ := zsbLift (f 0) (K₀-J)
    let U₃ := zsbLift (f 0) (J-L₀)
    let U₄ := zsbLift (F n 0) (L n) - zsbLift (f 0) L₀
    have heq : zsbLift (F n 0) (K n-L n) = ((U₁+U₂)+U₃) + -U₄ := by
      funext p
      dsimp [U₁,U₂,U₃,U₄,zsbLift]
      ring
    have htri := (eLpNorm_add_le (μ := (volume : Measure (Phase × Phase))) (p := 2)
      (f := (U₁+U₂)+U₃) (g := -U₄) (by norm_num)).trans
      (add_le_add ((eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
        (add_le_add ((eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
          (add_le_add haN hK₀)) hKapprox)) (by simpa only [eLpNorm_neg] using hLa))
    rw [heq]
    refine htri.trans_eq ?_
    change ENNReal.ofReal (r/4) + ENNReal.ofReal (r/4) + ENNReal.ofReal (r/4) +
      ENNReal.ofReal (r/4) = ENNReal.ofReal r
    rw [← ENNReal.ofReal_add hr₄.le hr₄.le,
      ← ENNReal.ofReal_add (add_nonneg hr₄.le hr₄.le) hr₄.le,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hr₄.le hr₄.le) hr₄.le) hr₄.le]
    congr 1
    ring
  have h := zsc_transfer_pair hf H (L := L) (L₀ := L₀) (J := J)
    he hr.le (hL₀m.sub hJm) (zsc_centred_sub hL₀c hJc hL₀i hJi)
    hLapprox hrow (hLpair e he) hd hbudget
  filter_upwards [h] with n hn hn'
  have heq : 3 * e = ε := by dsimp [e]; ring
  simpa only [heq, K, dite_eq_left hn', J, zsbF] using hn

#print axioms zsc_tensor_sum_slice
#print axioms zsc_centred_sub
#print axioms zsc_canonical_pair_approximation

end RieszChaos.ProofsB

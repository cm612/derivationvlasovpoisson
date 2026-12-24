module

public import RieszChaos.Proofs.BackwardErrorQ
public import RieszChaos.Proofs.BeApply
public import RieszChaos.Proofs.BeIdentityD
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Time integral of the physical kernel and the static error (prefix `bf_`)

The static error `beErr` is linear in the kernel, except that `beG` is a velocity derivative.
This file shows that `beG` commutes with the time integral `∫ r in s..t, q r` (differentiation
under the integral with a uniform gradient bound), and then that `beErr` of the time integral
is the time integral of `beErr`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace ENNReal
open RieszChaos

namespace RieszChaos.Proofs

/-- The velocity slice of `K` has derivative the Riesz dual of its velocity gradient. -/
theorem bf_slice_hasFDerivAt {K : Phase → Phase → ℝ}
    (hK : Differentiable ℝ (fun p : Phase × Phase => K p.1 p.2)) (x v : Pos) (y : Phase) :
    HasFDerivAt (fun u : Pos => K (x, u) y) (InnerProductSpace.toDual ℝ Pos (beG K (x, v) y)) v := by
  have hd : Differentiable ℝ (fun u : Pos => K (x, u) y) :=
    hK.comp (((differentiable_const x).prodMk differentiable_id).prodMk (differentiable_const y))
  have e : InnerProductSpace.toDual ℝ Pos (beG K (x, v) y) =
      fderiv ℝ (fun u : Pos => K (x, u) y) v := by
    unfold beG gradient
    exact LinearIsometryEquiv.apply_symm_apply _ _
  rw [e]
  exact (hd v).hasFDerivAt

/-- **Velocity gradient commutes with the time integral.** For `s ≤ t`, the gradient of the
time-integrated kernel is the time integral of the gradients, provided the kernels are `C¹`,
continuous in time, and their gradients are uniformly bounded on `(s,t]`. -/
theorem bf_beG_integral {q : ℝ → Phase → Phase → ℝ} {s t C : ℝ} (hst : s ≤ t)
    (hdiff : ∀ r, ContDiff ℝ 1 (fun p : Phase × Phase => q r p.1 p.2))
    (hqc : ∀ z z', Continuous fun r => q r z z')
    (hbc : ∀ z z', Continuous fun r => beG (q r) z z')
    (hgb : ∀ r ∈ Ioc s t, ∀ z z', ‖beG (q r) z z'‖ ≤ C) (z z' : Phase) :
    beG (fun a b => ∫ r in Ioc s t, q r a b) z z' = ∫ r in Ioc s t, beG (q r) z z' := by
  rcases z with ⟨x, v⟩
  have hint : ∀ w : Phase, Integrable (fun r => InnerProductSpace.toDual ℝ Pos (beG (q r) w z'))
      (volume.restrict (Ioc s t)) := fun w =>
    ((InnerProductSpace.toDual ℝ Pos).continuous.comp (hbc w z')).integrableOn_Ioc
  have hbint : ∀ w : Phase, Integrable (fun r => beG (q r) w z') (volume.restrict (Ioc s t)) :=
    fun w => (hbc w z').integrableOn_Ioc
  -- the derivative of the time integral in the velocity variable
  have hD : HasFDerivAt (fun u : Pos => ∫ r in Ioc s t, q r (x, u) z')
      (∫ r in Ioc s t, InnerProductSpace.toDual ℝ Pos (beG (q r) (x, v) z')) v := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict (Ioc s t))
      (F := fun u r => q r (x, u) z')
      (F' := fun u r => InnerProductSpace.toDual ℝ Pos (beG (q r) (x, u) z'))
      (bound := fun _ => C) (s := univ) univ_mem ?_ ?_ ?_ ?_ (integrable_const C) ?_
    · exact Eventually.of_forall fun u => (hqc _ _).integrableOn_Ioc.aestronglyMeasurable
    · exact (hqc _ _).integrableOn_Ioc
    · exact (hint (x, v)).aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr u _ => ?_
      rw [LinearIsometryEquiv.norm_map]
      exact hgb r hr (x, u) z'
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun r _ u _ => ?_
      exact bf_slice_hasFDerivAt ((hdiff r).differentiable (by norm_num)) x u z'
  apply ext_inner_right ℝ
  intro a
  have e1 : inner ℝ (beG (fun a b => ∫ r in Ioc s t, q r a b) (x, v) z') a =
      fderiv ℝ (fun u : Pos => ∫ r in Ioc s t, q r (x, u) z') v a := by
    unfold beG gradient
    exact InnerProductSpace.toDual_symm_apply
  rw [e1, hD.fderiv, ContinuousLinearMap.integral_apply (hint (x, v))]
  have e2 : inner ℝ (∫ r in Ioc s t, beG (q r) (x, v) z') a =
      ∫ r in Ioc s t, inner ℝ (beG (q r) (x, v) z') a := by
    rw [real_inner_comm, ← integral_inner (hbint (x, v)) a]
    congr 1
    funext r
    exact real_inner_comm _ _
  rw [e2]
  simp only [InnerProductSpace.toDual_apply_apply]

/-! ## Fubini swaps for the pair and slice integrals -/

/-- Row integrability of the linearised kernel `w ↦ L(w, y)` against `vlasovMeasure f s`. -/
theorem bf_lin_row {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    [IsProbabilityMeasure (vlasovMeasure f s)] (y : Phase) :
    Integrable (fun w : Phase => linearisedKernel α f s w y) (vlasovMeasure f s) := by
  obtain ⟨B, hB0, hB⟩ := pr_score_bound hbase.toC2
  obtain ⟨M, hM0, hM⟩ := pr_field_bounded hbase.toC2
  obtain ⟨Kr, hKr0, hKr⟩ := be_K_norm_bound hbase hα
  have hK : Integrable (fun w : Phase => ‖rieszKernel α (w.1 - y.1)‖) (vlasovMeasure f s) :=
    (hKr s hs y.1).1
  have hLmeas := pr_linK_measurable hbase.toC2 hs
  have hc : Measurable (fun w : Phase => ((w, y) : Phase × Phase)) :=
    Measurable.prodMk measurable_id measurable_const
  have hmeas : Measurable (fun w : Phase => linearisedKernel α f s w y) :=
    Measurable.comp (g := fun p : Phase × Phase => linearisedKernel α f s p.1 p.2)
      (f := fun w : Phase => ((w, y) : Phase × Phase)) hLmeas hc
  have hg : Integrable (fun w : Phase => B * (‖rieszKernel α (w.1 - y.1)‖ + M))
      (vlasovMeasure f s) :=
    (hK.add (integrable_const M)).const_mul B
  have hpt : ∀ w : Phase, ‖linearisedKernel α f s w y‖ ≤
      B * (‖rieszKernel α (w.1 - y.1)‖ + M) := fun w =>
    pr_linK_norm_le (fun z => hB s hs z) (fun x => hM s hs x) w y
  exact hg.mono' hmeas.aestronglyMeasurable (Eventually.of_forall hpt)

/-- Integrability of `(w,r) ↦ g w * h r` type products with a bounded `r`-factor. -/
theorem bf_pair_int_of_bound {ρ : Measure Phase} [IsFiniteMeasure ρ] {ν : Measure ℝ}
    [IsFiniteMeasure ν] {g : Phase → ℝ} (hg : Integrable g ρ) {C : ℝ} :
    Integrable (fun z : Phase × ℝ => g z.1 * C) (ρ.prod ν) :=
  (hg.comp_fst ν).mul_const C

/-- **Pair swap.** `∫_μ×μ (∫_{(s,t]} q_r) L = ∫_{(s,t]} ∫_{μ×μ} q_r L`. -/
theorem bf_pair_swap {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    [IsProbabilityMeasure (vlasovMeasure f s)] {q : ℝ → Phase → Phase → ℝ} {t C : ℝ}
    (hjc : Continuous fun p : ℝ × (Phase × Phase) => q p.1 p.2.1 p.2.2)
    (hqb : ∀ r ∈ Ioc s t, ∀ z z', |q r z z'| ≤ C) :
    ∫ p : Phase × Phase, (∫ r in Ioc s t, q r p.1 p.2) * linearisedKernel α f s p.1 p.2
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) =
      ∫ r in Ioc s t, ∫ p : Phase × Phase, q r p.1 p.2 * linearisedKernel α f s p.1 p.2
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
  set μ := vlasovMeasure f s with hμ
  have hL2 : Integrable (fun p : Phase × Phase => linearisedKernel α f s p.1 p.2)
      (μ.prod μ) := bi_lin_prod_integrable hbase hα hs
  have hLm : Measurable (fun p : Phase × Phase => linearisedKernel α f s p.1 p.2) :=
    pr_linK_measurable hbase hs
  have hjc' : Continuous fun z : (Phase × Phase) × ℝ => q z.2 z.1.1 z.1.2 :=
    hjc.comp (continuous_snd.prodMk continuous_fst)
  have hI : Integrable (Function.uncurry fun (p : Phase × Phase) (r : ℝ) =>
      q r p.1 p.2 * linearisedKernel α f s p.1 p.2) ((μ.prod μ).prod (volume.restrict (Ioc s t))) := by
    refine Integrable.mono' (g := fun z : (Phase × Phase) × ℝ =>
        (fun p : Phase × Phase => C * ‖linearisedKernel α f s p.1 p.2‖) z.1)
      ?_ ?_ ?_
    · exact ((hL2.norm.const_mul C).comp_fst (volume.restrict (Ioc s t)))
    · have hLz : Measurable (fun z : (Phase × Phase) × ℝ => linearisedKernel α f s z.1.1 z.1.2) :=
        Measurable.comp (g := fun p : Phase × Phase => linearisedKernel α f s p.1 p.2)
          (f := fun z : (Phase × Phase) × ℝ => z.1) hLm measurable_fst
      exact (hjc'.measurable.mul hLz).aestronglyMeasurable
    · refine (Measure.quasiMeasurePreserving_snd).ae (ae_restrict_mem measurableSet_Ioc) |>.mono
        fun z hz => ?_
      show ‖q z.2 z.1.1 z.1.2 * linearisedKernel α f s z.1.1 z.1.2‖ ≤
        C * ‖linearisedKernel α f s z.1.1 z.1.2‖
      rw [norm_mul]
      have h1 : ‖q z.2 z.1.1 z.1.2‖ ≤ C := by
        rw [Real.norm_eq_abs]; exact hqb z.2 hz _ _
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  calc ∫ p : Phase × Phase, (∫ r in Ioc s t, q r p.1 p.2) * linearisedKernel α f s p.1 p.2
        ∂(μ.prod μ)
      = ∫ p : Phase × Phase, (∫ r in Ioc s t, q r p.1 p.2 * linearisedKernel α f s p.1 p.2)
          ∂(μ.prod μ) := by
        congr 1
        funext p
        exact (integral_mul_const _ _).symm
    _ = ∫ r in Ioc s t, ∫ p : Phase × Phase, q r p.1 p.2 * linearisedKernel α f s p.1 p.2
          ∂(μ.prod μ) := integral_integral_swap hI

/-- **Slice swap.** `∫_μ (∫_{(s,t]} q_r(z,w)) L(w,z') dμ(w) = ∫_{(s,t]} ∫_μ q_r(z,w) L(w,z')`. -/
theorem bf_slice_swap {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    [IsProbabilityMeasure (vlasovMeasure f s)] {q : ℝ → Phase → Phase → ℝ} {t C : ℝ}
    (hjc : Continuous fun p : ℝ × (Phase × Phase) => q p.1 p.2.1 p.2.2)
    (hqb : ∀ r ∈ Ioc s t, ∀ z z', |q r z z'| ≤ C) (z z' : Phase) :
    ∫ w, (∫ r in Ioc s t, q r z w) * linearisedKernel α f s w z' ∂(vlasovMeasure f s) =
      ∫ r in Ioc s t, ∫ w, q r z w * linearisedKernel α f s w z' ∂(vlasovMeasure f s) := by
  set μ := vlasovMeasure f s with hμ
  have hrow : Integrable (fun w : Phase => linearisedKernel α f s w z') μ :=
    bf_lin_row hα hbase hs z'
  have hLm : Measurable (fun p : Phase × Phase => linearisedKernel α f s p.1 p.2) :=
    pr_linK_measurable hbase hs
  have hLw : Measurable (fun w : Phase => linearisedKernel α f s w z') := by
    have hc : Measurable (fun w : Phase => ((w, z') : Phase × Phase)) :=
      Measurable.prodMk measurable_id measurable_const
    exact Measurable.comp (g := fun p : Phase × Phase => linearisedKernel α f s p.1 p.2)
      (f := fun w : Phase => ((w, z') : Phase × Phase)) hLm hc
  have hLz : Measurable (fun x : ℝ × Phase => linearisedKernel α f s x.2 z') :=
    Measurable.comp (g := fun w : Phase => linearisedKernel α f s w z')
      (f := fun x : ℝ × Phase => x.2) hLw measurable_snd
  have hqz : Continuous fun x : ℝ × Phase => q x.1 z x.2 :=
    hjc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hI : Integrable (Function.uncurry fun (w : Phase) (r : ℝ) =>
      q r z w * linearisedKernel α f s w z') (μ.prod (volume.restrict (Ioc s t))) := by
    refine Integrable.mono' (g := fun x : Phase × ℝ => (fun w : Phase => C * ‖linearisedKernel α f s w z'‖) x.1)
      ?_ ?_ ?_
    · exact ((hrow.norm.const_mul C).comp_fst (volume.restrict (Ioc s t)))
    · exact (hqz.measurable.comp (measurable_snd.prodMk measurable_fst)).mul
        (hLz.comp (measurable_snd.prodMk measurable_fst)) |>.aestronglyMeasurable
    · refine (Measure.quasiMeasurePreserving_snd).ae (ae_restrict_mem measurableSet_Ioc) |>.mono
        fun x hx => ?_
      show ‖q x.2 z x.1 * linearisedKernel α f s x.1 z'‖ ≤ C * ‖linearisedKernel α f s x.1 z'‖
      rw [norm_mul]
      have h1 : ‖q x.2 z x.1‖ ≤ C := by
        rw [Real.norm_eq_abs]; exact hqb x.2 hx z x.1
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  calc ∫ w, (∫ r in Ioc s t, q r z w) * linearisedKernel α f s w z' ∂μ
      = ∫ w, (∫ r in Ioc s t, q r z w * linearisedKernel α f s w z') ∂μ := by
        congr 1
        funext w
        exact (integral_mul_const _ _).symm
    _ = ∫ r in Ioc s t, ∫ w, q r z w * linearisedKernel α f s w z' ∂μ := integral_integral_swap hI

/-- Continuity in the time variable of the pair integral. -/
theorem bf_cont_pair {α T : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ} {S : Set ℝ}
    [IsProbabilityMeasure (vlasovMeasure f s)] {q : ℝ → Phase → Phase → ℝ} {C : ℝ}
    (hL2 : Integrable (fun p : Phase × Phase => linearisedKernel α f s p.1 p.2)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)))
    (hLm : Measurable (fun p : Phase × Phase => linearisedKernel α f s p.1 p.2))
    (hjc : Continuous fun p : ℝ × (Phase × Phase) => q p.1 p.2.1 p.2.2)
    (hqb : ∀ r ∈ S, ∀ z z', |q r z z'| ≤ C) :
    ContinuousOn (fun r : ℝ => ∫ p : Phase × Phase, q r p.1 p.2 * linearisedKernel α f s p.1 p.2
      ∂((vlasovMeasure f s).prod (vlasovMeasure f s))) S := by
  refine continuousOn_of_dominated (bound := fun p : Phase × Phase => C * ‖linearisedKernel α f s p.1 p.2‖)
    (fun r _ => ?_) (fun r hr => Eventually.of_forall fun p => ?_) (hL2.norm.const_mul C)
    (Eventually.of_forall fun p => ?_)
  · exact ((hjc.comp (continuous_const.prodMk continuous_id)).measurable.mul hLm).aestronglyMeasurable
  · rw [norm_mul]
    have h1 : ‖q r p.1 p.2‖ ≤ C := by rw [Real.norm_eq_abs]; exact hqb r hr _ _
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · exact ((hjc.comp (continuous_id.prodMk continuous_const)).continuousOn.mul continuousOn_const)

/-- Continuity in the time variable of the slice integral. -/
theorem bf_cont_slice {α T : ℝ} {f : ℝ → Phase → ℝ} {s : ℝ} {S : Set ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hs : s ∈ profileTimeInterval T)
    [IsProbabilityMeasure (vlasovMeasure f s)] {q : ℝ → Phase → Phase → ℝ} {C : ℝ}
    (hjc : Continuous fun p : ℝ × (Phase × Phase) => q p.1 p.2.1 p.2.2)
    (hqb : ∀ r ∈ S, ∀ z z', |q r z z'| ≤ C) (z z' : Phase) :
    ContinuousOn (fun r : ℝ => ∫ w : Phase, q r z w * linearisedKernel α f s w z'
      ∂(vlasovMeasure f s)) S := by
  have hrow : Integrable (fun w : Phase => linearisedKernel α f s w z') (vlasovMeasure f s) :=
    bf_lin_row hα hbase hs z'
  have hLm : Measurable (fun p : Phase × Phase => linearisedKernel α f s p.1 p.2) :=
    pr_linK_measurable hbase hs
  have hLw : Measurable (fun w : Phase => linearisedKernel α f s w z') := by
    have hc : Measurable (fun w : Phase => ((w, z') : Phase × Phase)) :=
      Measurable.prodMk measurable_id measurable_const
    exact Measurable.comp (g := fun p : Phase × Phase => linearisedKernel α f s p.1 p.2)
      (f := fun w : Phase => ((w, z') : Phase × Phase)) hLm hc
  refine continuousOn_of_dominated (bound := fun w : Phase => C * ‖linearisedKernel α f s w z'‖)
    (fun r _ => ?_) (fun r hr => Eventually.of_forall fun w => ?_) (hrow.norm.const_mul C)
    (Eventually.of_forall fun w => ?_)
  · have hq1 : Continuous fun w : Phase => q r z w :=
      hjc.comp (f := fun w : Phase => (r, (z, w)))
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hm : Measurable (fun w : Phase => q r z w * linearisedKernel α f s w z') :=
      hq1.measurable.mul hLw
    exact hm.aestronglyMeasurable
  · rw [norm_mul]
    have h1 : ‖q r z w‖ ≤ C := by rw [Real.norm_eq_abs]; exact hqb r hr z w
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · have hc : Continuous fun r : ℝ => q r z w :=
      hjc.comp (f := fun r : ℝ => (r, (z, w))) (continuous_id.prodMk continuous_const)
    exact hc.continuousOn.mul continuousOn_const

/-! ## Finite sums and the interchange of sums with the time integral -/

theorem bf_inner_int {G : ℝ → Pos} {s t : ℝ} (hG : Continuous G) (v : Pos) :
    inner ℝ (∫ r in Ioc s t, G r) v = ∫ r in Ioc s t, inner ℝ (G r) v := by
  rw [real_inner_comm, ← integral_inner hG.integrableOn_Ioc v]
  congr 1
  funext r
  exact real_inner_comm _ _

theorem bf_sum2_int {N : ℕ} (s t : ℝ) (F : Fin N → Fin N → ℝ → ℝ)
    (hF : ∀ i j, IntegrableOn (F i j) (Ioc s t)) :
    ∑ i, ∑ j, ∫ r in Ioc s t, F i j r = ∫ r in Ioc s t, ∑ i, ∑ j, F i j r := by
  calc ∑ i, ∑ j, ∫ r in Ioc s t, F i j r
      = ∑ i, ∫ r in Ioc s t, ∑ j, F i j r :=
        Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hF i j).symm
    _ = ∫ r in Ioc s t, ∑ i, ∑ j, F i j r :=
        (integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hF i j).symm

theorem bf_sum3_int {N : ℕ} (s t : ℝ) (F : Fin N → Fin N → Fin N → ℝ → ℝ)
    (hF : ∀ i j k, IntegrableOn (F i j k) (Ioc s t)) :
    ∑ i, ∑ j, ∑ k, ∫ r in Ioc s t, F i j k r = ∫ r in Ioc s t, ∑ i, ∑ j, ∑ k, F i j k r := by
  have h1 : ∀ i j, ∑ k, ∫ r in Ioc s t, F i j k r = ∫ r in Ioc s t, ∑ k, F i j k r :=
    fun i j => (integral_finsetSum _ fun k _ => hF i j k).symm
  simp only [h1]
  exact bf_sum2_int s t (fun i j r => ∑ k, F i j k r)
    (fun i j => integrable_finsetSum _ fun k _ => hF i j k)

theorem bf_ite_integrableOn {P : Prop} [Decidable P] {F : ℝ → ℝ} {S : Set ℝ}
    (h : IntegrableOn F S) : IntegrableOn (fun r => if P then F r else 0) S := by
  by_cases hP : P
  · simpa [hP] using h
  · simpa [hP] using (integrableOn_zero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) S)

theorem bf_ite_int {P : Prop} [Decidable P] (F : ℝ → ℝ) (s t : ℝ) :
    (if P then ∫ r in Ioc s t, F r else 0) = ∫ r in Ioc s t, (if P then F r else 0) := by
  by_cases hP : P
  · simp [hP]
  · simp [hP]

/-- The static error of the time integral, sum by sum: the pair and triple parts. -/
theorem bf_A_integral {N : ℕ} (s t : ℝ) {G : ℝ → Phase → Phase → Pos}
    (hG : ∀ z z' : Phase, Continuous fun r => G r z z') (Zc : Fin N → Phase)
    (c : Fin N → Fin N → Pos) (d : Fin N → Fin N → Fin N → Pos) :
    (∑ i, ∑ j, (if i ≠ j then inner ℝ (∫ r in Ioc s t, G r (Zc i) (Zc j)) (c i j) else 0)) +
      (∑ i, ∑ j, ∑ k, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then
        inner ℝ (∫ r in Ioc s t, G r (Zc i) (Zc j)) (d i j k) else 0)) =
    ∫ r in Ioc s t, ((∑ i, ∑ j, (if i ≠ j then inner ℝ (G r (Zc i) (Zc j)) (c i j) else 0)) +
      (∑ i, ∑ j, ∑ k, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then
        inner ℝ (G r (Zc i) (Zc j)) (d i j k) else 0))) := by
  have hc1 : ∀ i j, Continuous fun r => (if i ≠ j then inner ℝ (G r (Zc i) (Zc j)) (c i j) else 0) :=
    fun i j => by
      by_cases h : i ≠ j
      · simpa [h] using (hG (Zc i) (Zc j)).inner (continuous_const (y := c i j))
      · simpa [h] using (continuous_const (y := (0 : ℝ)))
  have hc2 : ∀ i j k, Continuous fun r => (if i ≠ j ∧ i ≠ k ∧ j ≠ k then
      inner ℝ (G r (Zc i) (Zc j)) (d i j k) else 0) := fun i j k => by
    by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · simpa [h] using (hG (Zc i) (Zc j)).inner (continuous_const (y := d i j k))
    · simpa [h] using (continuous_const (y := (0 : ℝ)))
  have hX : Continuous fun r => ∑ i, ∑ j, (if i ≠ j then inner ℝ (G r (Zc i) (Zc j)) (c i j) else 0) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hc1 i j
  have hY : Continuous fun r => ∑ i, ∑ j, ∑ k, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then
      inner ℝ (G r (Zc i) (Zc j)) (d i j k) else 0) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => hc2 i j k
  have hA : (∑ i, ∑ j, (if i ≠ j then inner ℝ (∫ r in Ioc s t, G r (Zc i) (Zc j)) (c i j) else 0)) =
      ∫ r in Ioc s t, ∑ i, ∑ j, (if i ≠ j then inner ℝ (G r (Zc i) (Zc j)) (c i j) else 0) := by
    have h1 : ∀ i j, (if i ≠ j then inner ℝ (∫ r in Ioc s t, G r (Zc i) (Zc j)) (c i j) else 0) =
        ∫ r in Ioc s t, (if i ≠ j then inner ℝ (G r (Zc i) (Zc j)) (c i j) else 0) := by
      intro i j
      by_cases h : i ≠ j
      · simp only [if_pos h]
        exact bf_inner_int (hG (Zc i) (Zc j)) (c i j)
      · simp [h]
    simp only [h1]
    exact bf_sum2_int s t (fun i j r => if i ≠ j then inner ℝ (G r (Zc i) (Zc j)) (c i j) else 0)
      (fun i j => (hc1 i j).integrableOn_Ioc)
  have hB : (∑ i, ∑ j, ∑ k, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then
        inner ℝ (∫ r in Ioc s t, G r (Zc i) (Zc j)) (d i j k) else 0)) =
      ∫ r in Ioc s t, ∑ i, ∑ j, ∑ k, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then
        inner ℝ (G r (Zc i) (Zc j)) (d i j k) else 0) := by
    have h1 : ∀ i j k, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then
        inner ℝ (∫ r in Ioc s t, G r (Zc i) (Zc j)) (d i j k) else 0) =
        ∫ r in Ioc s t, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then
          inner ℝ (G r (Zc i) (Zc j)) (d i j k) else 0) := by
      intro i j k
      by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
      · simp only [if_pos h]
        exact bf_inner_int (hG (Zc i) (Zc j)) (d i j k)
      · simp [h]
    simp only [h1]
    exact bf_sum3_int s t (fun i j k r => if i ≠ j ∧ i ≠ k ∧ j ≠ k then
      inner ℝ (G r (Zc i) (Zc j)) (d i j k) else 0) (fun i j k => (hc2 i j k).integrableOn_Ioc)
  rw [hA, hB, integral_add hX.integrableOn_Ioc hY.integrableOn_Ioc]

/-- Sums of time integrals of the slice integrals, with the `j ≠ k` restriction. -/
theorem bf_W_integral {N : ℕ} (s t : ℝ) (Fw : Fin N → Fin N → ℝ → ℝ)
    (hF : ∀ j k, IntegrableOn (Fw j k) (Ioc s t)) :
    (∑ j, ∑ k, (if j ≠ k then ∫ r in Ioc s t, Fw j k r else 0)) =
      ∫ r in Ioc s t, ∑ j, ∑ k, (if j ≠ k then Fw j k r else 0) := by
  have h1 : ∀ j k, (if j ≠ k then ∫ r in Ioc s t, Fw j k r else 0) =
      ∫ r in Ioc s t, (if j ≠ k then Fw j k r else 0) := fun j k => bf_ite_int _ s t
  simp only [h1]
  exact bf_sum2_int s t (fun j k r => if j ≠ k then Fw j k r else 0)
    (fun j k => bf_ite_integrableOn (hF j k))

/-- Continuity of the pair sum of a continuous family of gradients. -/
theorem bf_cont_ite_sum2 {N : ℕ} {G : ℝ → Phase → Phase → Pos}
    (hG : ∀ z z' : Phase, Continuous fun r => G r z z') (Zc : Fin N → Phase)
    (c : Fin N → Fin N → Pos) :
    Continuous fun r => ∑ i, ∑ j, (if i ≠ j then inner ℝ (G r (Zc i) (Zc j)) (c i j) else 0) := by
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  by_cases h : i ≠ j
  · simpa [h] using (hG (Zc i) (Zc j)).inner (continuous_const (y := c i j))
  · simpa [h] using (continuous_const (y := (0 : ℝ)))

/-- Continuity of the triple sum of a continuous family of gradients. -/
theorem bf_cont_ite_sum3 {N : ℕ} {G : ℝ → Phase → Phase → Pos}
    (hG : ∀ z z' : Phase, Continuous fun r => G r z z') (Zc : Fin N → Phase)
    (d : Fin N → Fin N → Fin N → Pos) :
    Continuous fun r => ∑ i, ∑ j, ∑ k, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then
      inner ℝ (G r (Zc i) (Zc j)) (d i j k) else 0) := by
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ => ?_
  by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · simpa [h] using (hG (Zc i) (Zc j)).inner (continuous_const (y := d i j k))
  · simpa [h] using (continuous_const (y := (0 : ℝ)))

end RieszChaos.Proofs

module

public import RieszChaos.Proofs.KernelP13
public import RieszChaos.ProofsB.ECM1WeakChainAdjoint
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology Asymptotics
open scoped Topology Interval InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB.M6

open RieszChaos RieszChaos.Proofs
variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

/-- Fubini for a bounded continuous kernel against an `L¹` function, with centred kernel
integrated in the outer variable. -/
lemma kp12_fub0 (K : Phase → Phase → ℝ) (hKc : Continuous (fun q : Phase × Phase => K q.1 q.2))
    {CK : ℝ} (hKb : ∀ z w, |K z w| ≤ CK) (hc : ∀ w, ∫ z, K z w ∂μ = 0) (g : Lp ℝ 2 μ) :
    ∫ z, (∫ w, K z w * (g : Phase → ℝ) w ∂μ) ∂μ = 0 := by
  have hg1 : Integrable (g : Phase → ℝ) μ := (Lp.memLp g).integrable one_le_two
  have hgm : AEStronglyMeasurable (fun q : Phase × Phase => (g : Phase → ℝ) q.2) (μ.prod μ) :=
    hg1.aestronglyMeasurable.comp_snd
  have hint : Integrable (fun q : Phase × Phase => K q.1 q.2 * (g : Phase → ℝ) q.2) (μ.prod μ) := by
    refine Integrable.mono' (((hg1.comp_snd μ).norm).const_mul CK) (hKc.aestronglyMeasurable.mul hgm)
      (ae_of_all _ fun q => ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hKb _ _) (abs_nonneg _)
  rw [integral_integral_swap (μ := μ) (ν := μ) (f := fun z w => K z w * (g : Phase → ℝ) w) hint]
  have h0 : ∀ w, ∫ z, K z w * (g : Phase → ℝ) w ∂μ = 0 := fun w => by
    rw [integral_mul_const, hc w, zero_mul]
  simp [h0]

/-- The integral kernel `kpB` is separately centred in its second phase variable. -/
lemma kp12_kpB_zero_z' (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (r r' : ℝ) (z : Phase) :
    ∫ z', kpB hK Tx r r' z z' ∂μ = 0 := by
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  set g : Lp ℝ 2 μ := (ContinuousLinearMap.adjoint (pr_U Tx r r')) (kpSec hK r z) with hg
  have hpt : ∀ z', kpB hK Tx r r' z z' = ∫ w, Kx r' w z' * (g : Phase → ℝ) w ∂μ := by
    intro z'
    unfold kpB
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_comm, kp_inner_secL]
  have e : (fun z' => kpB hK Tx r r' z z') = fun z' => ∫ w, Kx r' w z' * (g : Phase → ℝ) w ∂μ :=
    funext hpt
  rw [e]
  exact kp12_fub0 (fun a b => Kx r' b a)
    (hK.cont.comp (f := fun q : Phase × Phase => (r', q.2, q.1)) (by fun_prop))
    (fun a b => hCK r' b a) (fun w => (hK.centred r').1 w) g

/-- The integral kernel `kpB` is separately centred in its first phase variable. -/
lemma kp12_kpB_zero_z (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (r r' : ℝ) (z' : Phase) :
    ∫ z, kpB hK Tx r r' z z' ∂μ = 0 := by
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  set g : Lp ℝ 2 μ := pr_U Tx r r' (kpSecL hK r' z') with hg
  have e : (fun z => kpB hK Tx r r' z z') = fun z => ∫ w, Kx r z w * (g : Phase → ℝ) w ∂μ :=
    funext fun z => kp_inner_sec hK r z g
  rw [e]
  exact kp12_fub0 (fun a b => Kx r a b)
    (hK.cont.comp (f := fun q : Phase × Phase => (r, q.1, q.2)) (by fun_prop))
    (fun a b => hCK r a b) (fun w => (hK.centred r).2 w) g

/-- Centring of `-∫ₛᵗ F r v dr + ∫ₛᵗ ∫ₛʳ G r r' v dr' dr` in the variable `v`. -/
lemma kp12_interval_centre {F : ℝ → Phase → ℝ} {G : ℝ → ℝ → Phase → ℝ} {R CK Bk : ℝ}
    (hCK0 : 0 ≤ CK) (hBk0 : 0 ≤ Bk)
    (hFc : Continuous (fun p : ℝ × Phase => F p.1 p.2))
    (hFb : ∀ r v, |F r v| ≤ CK)
    (hGc : Continuous (fun p : ℝ × ℝ × Phase => G p.1 p.2.1 p.2.2))
    (hGb : ∀ r ∈ Icc (-R) R, ∀ r' ∈ Icc (-R) R, ∀ v, |G r r' v| ≤ Bk)
    (hF0 : ∀ r, ∫ v, F r v ∂μ = 0) (hG0 : ∀ r r', ∫ v, G r r' v ∂μ = 0)
    {s t : ℝ} (hs : s ∈ Icc (-R) R) (ht : t ∈ Icc (-R) R) :
    ∫ v, (-(∫ r in s..t, F r v) + ∫ r in s..t, ∫ r' in s..r, G r r' v) ∂μ = 0 := by
  -- the inner primitive `H r v = ∫ₛʳ G r r' v dr'`
  have hHc : Continuous (fun p : ℝ × Phase => ∫ r' in s..p.1, G p.1 r' p.2) :=
    kp7_cont_var (F := fun p r' => G p.1 r' p.2)
      (hGc.comp (f := fun q : (ℝ × Phase) × ℝ => (q.1.1, q.2, q.1.2)) (by fun_prop))
      continuous_const continuous_fst
  have hAc : Continuous (fun v : Phase => ∫ r in s..t, F r v) :=
    kp7_cont_var (F := fun v r => F r v)
      (hFc.comp (f := fun q : Phase × ℝ => (q.2, q.1)) (by fun_prop))
      continuous_const continuous_const
  have hBc : Continuous (fun v : Phase => ∫ r in s..t, ∫ r' in s..r, G r r' v) :=
    kp7_cont_var (F := fun v r => ∫ r' in s..r, G r r' v)
      (hHc.comp (f := fun q : Phase × ℝ => (q.2, q.1)) (by fun_prop))
      continuous_const continuous_const
  have hR1 : uIcc s t ⊆ Icc (-R) R := uIcc_subset_Icc hs ht
  have hR2 : ∀ r ∈ uIcc s t, ∀ r' ∈ uIoc s r, r' ∈ Icc (-R) R := fun r hr r' hr' =>
    uIcc_subset_Icc hs (hR1 hr) (uIoc_subset_uIcc hr')
  have hlen : ∀ a b : ℝ, a ∈ Icc (-R) R → b ∈ Icc (-R) R → |b - a| ≤ 2 * R := fun a b ha hb => by
    rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  -- bounds on the primitive and on the outer integrals
  have hHb : ∀ r ∈ uIcc s t, ∀ v, |∫ r' in s..r, G r r' v| ≤ Bk * (2 * R) := fun r hr v => by
    have hrR : r ∈ Icc (-R) R := hR1 hr
    have h1 : ‖∫ r' in s..r, G r r' v‖ ≤ Bk * |r - s| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun r' hr' => by
        rw [Real.norm_eq_abs]
        exact hGb r hrR r' (hR2 r hr r' hr') v
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hlen s r hs hrR) hBk0)
  have hAb : ∀ v, |∫ r in s..t, F r v| ≤ CK * |t - s| := fun v => by
    have h1 : ‖∫ r in s..t, F r v‖ ≤ CK * |t - s| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => by
        rw [Real.norm_eq_abs]; exact hFb r v
    rw [Real.norm_eq_abs] at h1; exact h1
  have hBb : ∀ v, |∫ r in s..t, ∫ r' in s..r, G r r' v| ≤ (Bk * (2 * R)) * |t - s| := fun v => by
    have h1 : ‖∫ r in s..t, ∫ r' in s..r, G r r' v‖ ≤ (Bk * (2 * R)) * |t - s| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => by
        rw [Real.norm_eq_abs]
        exact (hHb r (by
          rw [uIoc] at hr; exact (uIoc_subset_uIcc (by rw [uIoc]; exact hr))) v)
    rw [Real.norm_eq_abs] at h1; exact h1
  have hAi : Integrable (fun v : Phase => ∫ r in s..t, F r v) μ :=
    Integrable.of_bound hAc.aestronglyMeasurable _ (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs]; exact hAb v)
  have hBi : Integrable (fun v : Phase => ∫ r in s..t, ∫ r' in s..r, G r r' v) μ :=
    Integrable.of_bound hBc.aestronglyMeasurable _ (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs]; exact hBb v)
  have e1 : ∫ v, (-(∫ r in s..t, F r v) + ∫ r in s..t, ∫ r' in s..r, G r r' v) ∂μ
      = ∫ v, -(∫ r in s..t, F r v) ∂μ + ∫ v, (∫ r in s..t, ∫ r' in s..r, G r r' v) ∂μ :=
    integral_add hAi.neg hBi
  have hA0 : ∫ v, (∫ r in s..t, F r v) ∂μ = 0 := by
    rw [← kp9_fubini (μ := μ) (F := F) (a := s) (b := t) hFc.aestronglyMeasurable
      (g0 := fun _ => CK) (integrable_const CK) (fun x _ z => hFb x z)]
    simp [hF0]
  have hinner : ∀ r ∈ uIcc s t, ∫ v, (∫ r' in s..r, G r r' v) ∂μ = 0 := fun r hr => by
    have hrR : r ∈ Icc (-R) R := hR1 hr
    rw [← kp9_fubini (μ := μ) (F := fun r' v => G r r' v) (a := s) (b := r)
      (hGc.comp (f := fun p : ℝ × Phase => (r, p.1, p.2)) (by fun_prop)).aestronglyMeasurable
      (g0 := fun _ => Bk) (integrable_const Bk)
      (fun x hx z => hGb r hrR x (hR2 r hr x hx) z)]
    simp [hG0]
  have hB0 : ∫ v, (∫ r in s..t, ∫ r' in s..r, G r r' v) ∂μ = 0 := by
    rw [← kp9_fubini (μ := μ) (F := fun r v => ∫ r' in s..r, G r r' v) (a := s) (b := t)
      hHc.aestronglyMeasurable (g0 := fun _ => Bk * (2 * R)) (integrable_const _)
      (fun x hx z => hHb x (uIoc_subset_uIcc hx) z)]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun r hr => hinner r hr)]
    simp
  rw [e1, integral_neg, hA0, hB0]
  simp

/-- Separate centring of `kpC` in its second phase variable. -/
lemma kp12_kpC_zero_z' (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (t s : ℝ) (z : Phase) :
    ∫ z', kpC hK Tx t s z z' ∂μ = 0 := by
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  set R : ℝ := |t| + |s| with hR
  have htI : t ∈ Icc (-R) R :=
    ⟨by rw [hR]; linarith [neg_abs_le t, abs_nonneg s],
      by rw [hR]; linarith [le_abs_self t, abs_nonneg s]⟩
  have hsI : s ∈ Icc (-R) R :=
    ⟨by rw [hR]; linarith [neg_abs_le s, abs_nonneg t],
      by rw [hR]; linarith [le_abs_self s, abs_nonneg t]⟩
  obtain ⟨Bk, hBk0, hBk⟩ := kp9_kpB_bound hK hTc hM (-R) R
  have hI : uIcc (-R) R = Icc (-R) R := uIcc_of_le (by linarith [htI.1, htI.2])
  have hBk' : ∀ r ∈ Icc (-R) R, ∀ r' ∈ Icc (-R) R, ∀ v : Phase, |kpB hK Tx r r' z v| ≤ Bk :=
    fun r hr r' hr' v => hBk r (by rw [hI]; exact hr) r' (by rw [hI]; exact hr') z v
  have hG := kp12_interval_centre (μ := μ) (F := fun r v => Kx r z v)
    (G := fun r r' v => kpB hK Tx r r' z v) (R := R) (CK := CK) (Bk := Bk) hCK0 hBk0
    (hK.cont.comp (f := fun p : ℝ × Phase => (p.1, z, p.2)) (by fun_prop))
    (fun r v => hCK r z v)
    ((kpB_continuous hK hTc hM).comp (f := fun p : ℝ × ℝ × Phase => (p.1, p.2.1, z, p.2.2))
      (by fun_prop))
    (fun r hr r' hr' v => hBk' r hr r' hr' v)
    (fun r => (hK.centred r).1 z)
    (fun r r' => kp12_kpB_zero_z' hK r r' z)
    hsI htI
  unfold kpC
  exact hG

/-- Separate centring of `kpC` in its first phase variable. -/
lemma kp12_kpC_zero_z (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (t s : ℝ) (z' : Phase) :
    ∫ z, kpC hK Tx t s z z' ∂μ = 0 := by
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  set R : ℝ := |t| + |s| with hR
  have htI : t ∈ Icc (-R) R :=
    ⟨by rw [hR]; linarith [neg_abs_le t, abs_nonneg s],
      by rw [hR]; linarith [le_abs_self t, abs_nonneg s]⟩
  have hsI : s ∈ Icc (-R) R :=
    ⟨by rw [hR]; linarith [neg_abs_le s, abs_nonneg t],
      by rw [hR]; linarith [le_abs_self s, abs_nonneg t]⟩
  obtain ⟨Bk, hBk0, hBk⟩ := kp9_kpB_bound hK hTc hM (-R) R
  have hI : uIcc (-R) R = Icc (-R) R := uIcc_of_le (by linarith [htI.1, htI.2])
  have hBk' : ∀ r ∈ Icc (-R) R, ∀ r' ∈ Icc (-R) R, ∀ v : Phase, |kpB hK Tx r r' v z'| ≤ Bk :=
    fun r hr r' hr' v => hBk r (by rw [hI]; exact hr) r' (by rw [hI]; exact hr') v z'
  have hG := kp12_interval_centre (μ := μ) (F := fun r v => Kx r v z')
    (G := fun r r' v => kpB hK Tx r r' v z') (R := R) (CK := CK) (Bk := Bk) hCK0 hBk0
    (hK.cont.comp (f := fun p : ℝ × Phase => (p.1, p.2, z')) (by fun_prop))
    (fun r v => hCK r v z')
    ((kpB_continuous hK hTc hM).comp (f := fun p : ℝ × ℝ × Phase => (p.1, p.2.1, p.2.2, z'))
      (by fun_prop))
    (fun r hr r' hr' v => hBk' r hr r' hr' v)
    (fun r => (hK.centred r).2 z')
    (fun r r' => kp12_kpB_zero_z hK r r' z')
    hsI htI
  unfold kpC
  exact hG

/-- The composed kernel `kp10P` is separately centred. -/
lemma kp12_kp10P_centred (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (s t : ℝ) :
    IsSeparatelyCentredKernel μ (kp10P hK Tx s t) := by
  obtain ⟨B, hB⟩ := kp10_kpC_bdd hK hTc hM t s
  obtain ⟨BJ, hBJ⟩ := (kp10_I_props hK hTc hM t s).1
  have hJc := (kp10_I_props hK hTc hM t s).2
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0)
  have hint : ∀ f : Phase → ℝ, Continuous f → ∀ C : ℝ, (∀ x, |f x| ≤ C) → Integrable f μ :=
    fun f hf C hC => Integrable.of_bound hf.aestronglyMeasurable C
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)
  have hAc : ∀ z : Phase, Continuous (fun z' => kpC hK Tx t s z z') := fun z =>
    (kpC_continuous hK hTc hM).comp (f := fun z' : Phase => (t, s, z, z')) (by fun_prop)
  have hBc : ∀ z : Phase, Continuous (fun z' => kpC hK Tx t s z' z) := fun z =>
    (kpC_continuous hK hTc hM).comp (f := fun z' : Phase => (t, s, z', z)) (by fun_prop)
  have hJz : ∀ z : Phase, Continuous (fun z' => ∫ w, kpC hK Tx t s w z * kpC hK Tx t s w z' ∂μ) :=
    fun z => hJc.comp (f := fun z' : Phase => (z, z')) (by fun_prop)
  have hfirst : ∀ z : Phase, ∫ z', kp10P hK Tx s t z z' ∂μ = 0 := by
    intro z
    have e : (fun z' => kp10P hK Tx s t z z') = fun z' =>
        -(kpC hK Tx t s z z' + kpC hK Tx t s z' z
          + ∫ w, kpC hK Tx t s w z * kpC hK Tx t s w z' ∂μ) := rfl
    have hA := hint _ (hAc z) B (fun z' => hB z z')
    have hBi := hint _ (hBc z) B (fun z' => hB z' z)
    have hJi := hint _ (hJz z) BJ (fun z' => hBJ z z')
    have hint2 : Integrable (fun q : Phase × Phase =>
        kpC hK Tx t s q.2 z * kpC hK Tx t s q.2 q.1) (μ.prod μ) := by
      have hcont : Continuous (fun q : Phase × Phase =>
          kpC hK Tx t s q.2 z * kpC hK Tx t s q.2 q.1) :=
        ((kpC_continuous hK hTc hM).comp (f := fun q : Phase × Phase => (t, s, q.2, z))
          (by fun_prop)).mul
          ((kpC_continuous hK hTc hM).comp (f := fun q : Phase × Phase => (t, s, q.2, q.1))
            (by fun_prop))
      refine Integrable.of_bound hcont.aestronglyMeasurable (B * B)
        (ae_of_all _ fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hB q.2 z) (hB q.2 q.1) (abs_nonneg _) hB0
    have hJ0 : ∫ z', ∫ w, kpC hK Tx t s w z * kpC hK Tx t s w z' ∂μ ∂μ = 0 := by
      rw [integral_integral_swap (μ := μ) (ν := μ)
        (f := fun z' w => kpC hK Tx t s w z * kpC hK Tx t s w z') hint2]
      have h0 : ∀ w, ∫ z', kpC hK Tx t s w z * kpC hK Tx t s w z' ∂μ = 0 := fun w => by
        rw [integral_const_mul, kp12_kpC_zero_z' hK hTc hM t s w, mul_zero]
      simp [h0]
    have e1 : ∫ z', (kpC hK Tx t s z z' + kpC hK Tx t s z' z
        + ∫ w, kpC hK Tx t s w z * kpC hK Tx t s w z' ∂μ) ∂μ
        = ∫ z', (kpC hK Tx t s z z' + kpC hK Tx t s z' z) ∂μ
          + ∫ z', (∫ w, kpC hK Tx t s w z * kpC hK Tx t s w z' ∂μ) ∂μ :=
      integral_add (hA.add hBi) hJi
    have e2 : ∫ z', (kpC hK Tx t s z z' + kpC hK Tx t s z' z) ∂μ
        = ∫ z', kpC hK Tx t s z z' ∂μ + ∫ z', kpC hK Tx t s z' z ∂μ :=
      integral_add hA hBi
    rw [e, integral_neg, e1, e2, hJ0, kp12_kpC_zero_z' hK hTc hM t s z,
      kp12_kpC_zero_z hK hTc hM t s z]
    simp
  refine ⟨hfirst, fun z' => ?_⟩
  have e : (fun z => kp10P hK Tx s t z z') = fun z => kp10P hK Tx s t z' z :=
    funext fun z => kp10_symm hK s t z z'
  rw [e]
  exact hfirst z'


end RieszChaos.ProofsB.M6

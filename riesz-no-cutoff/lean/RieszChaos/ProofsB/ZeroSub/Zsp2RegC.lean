module

public import RieszChaos.Proofs.BeInitial
public import RieszChaos.ProofsB.ZeroSub.Zsp2RegC0
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # zsp_2: the initial-time derivative of the backward kernel with weighted kernels

The kernels are dominated by weights `V z`, `V z V w`; the derivative identity is tested
against indicator functions and recovered everywhere by continuity and full support. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace ENNReal
open RieszChaos RieszChaos.Proofs

namespace RieszChaos.ProofsB

theorem zsp2r_deriv {T : ℝ} (hT : 0 < T) {μ : Measure Phase} [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure]
    {K P : ℝ → Phase → Phase → ℝ} {t : ℝ}
    {TR : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} {UR : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (ht : t ∈ Icc (0 : ℝ) (T + 1))
    (hprop : IsLinearisedPropagator (Icc (0 : ℝ) (T + 1)) K TR UR)
    (hTc' : ContinuousOn TR (Icc (0 : ℝ) (T + 1)))
    (hPrep : ∀ s ∈ Icc (0 : ℝ) (T + 1), RepresentsIntegralOperator (P s) (P_R UR s t))
    (hKc' : ContinuousOn (fun p : ℝ × (Phase × Phase) => K p.1 p.2.1 p.2.2)
      (Icc (0 : ℝ) (T + 1) ×ˢ univ))
    (hPc' : ContinuousOn (fun p : ℝ × (Phase × Phase) => P p.1 p.2.1 p.2.2)
      (Icc (0 : ℝ) (T + 1) ×ˢ univ))
    {V W : Phase → ℝ} (hWc : Continuous W) (hWi : Integrable W μ)
    (hV0 : ∀ z, 0 ≤ V z) (hW1 : ∀ z, 1 ≤ W z) (hVW : ∀ z, V z * V z ≤ W z)
    {CK CP : ℝ} (hCK : 0 ≤ CK) (hCP : 0 ≤ CP)
    (hKb : ∀ s ∈ Icc (0 : ℝ) (T + 1), ∀ z w, |K s z w| ≤ CK * V z)
    (hPb : ∀ s ∈ Icc (0 : ℝ) (T + 1), ∀ z w, |P s z w| ≤ CP * V z * V w) :
    let G : ℝ → Phase → Phase → ℝ := fun s z w =>
      (∫ u, K s u z * P s u w ∂μ) + (∫ u, K s u w * P s u z ∂μ) - (K s z w + K s w z)
    ContinuousOn (fun p : ℝ × (Phase × Phase) => G p.1 p.2.1 p.2.2)
      (Icc (0 : ℝ) (T + 1) ×ˢ univ) ∧
    ∀ s ∈ Icc (0 : ℝ) (T + 1), ∀ z w,
      HasDerivWithinAt (fun r => P r z w) (G s z w) (Icc (0 : ℝ) (T + 1)) s := by
  intro G
  have hab : (0 : ℝ) ≤ T + 1 := by linarith
  set pj : ℝ → ℝ := kpProj 0 (T + 1) with hpj
  have hpjc : Continuous pj := kpProj_continuous 0 (T + 1)
  have hpjm : ∀ x, pj x ∈ Icc (0 : ℝ) (T + 1) := fun x => kpProj_mem hab x
  set Kc : ℝ → Phase → Phase → ℝ := fun u => K (pj u) with hKcd
  set Pk : ℝ → Phase → Phase → ℝ := fun u => P (pj u) with hPkd
  have hcomp : ∀ H : ℝ × (Phase × Phase) → ℝ,
      ContinuousOn H (Icc (0 : ℝ) (T + 1) ×ˢ univ) →
      Continuous (fun q : ℝ × (Phase × Phase) => H (pj q.1, q.2)) := fun H hH =>
    hH.comp_continuous ((hpjc.comp continuous_fst).prodMk continuous_snd)
      (fun q => ⟨hpjm q.1, mem_univ _⟩)
  have hKc : Continuous fun q : ℝ × (Phase × Phase) => Kc q.1 q.2.1 q.2.2 := hcomp _ hKc'
  have hPk : Continuous fun q : ℝ × (Phase × Phase) => Pk q.1 q.2.1 q.2.2 := hcomp _ hPc'
  have hKcb : ∀ u z w, |Kc u z w| ≤ CK * V z := fun u z w => hKb _ (hpjm u) z w
  have hPkb : ∀ u z w, |Pk u z w| ≤ CP * V z * V w := fun u z w => hPb _ (hpjm u) z w
  have hW0 : ∀ z, 0 ≤ W z := fun z => zero_le_one.trans (hW1 z)
  have hVleW : ∀ z, V z ≤ W z := by
    intro z
    rcases le_or_gt (V z) 1 with h | h
    · exact h.trans (hW1 z)
    · exact (le_mul_of_one_le_left (hV0 z) h.le).trans (hVW z)
  have hKW : ∀ u z w, |Kc u z w| ≤ CK * (W z * W w) := fun u z w =>
    (hKcb u z w).trans (mul_le_mul_of_nonneg_left
      ((hVleW z).trans (le_mul_of_one_le_right (hW0 z) (hW1 w))) hCK)
  have hPW : ∀ u z w, |Pk u z w| ≤ CP * (W z * W w) := fun u z w =>
    (hPkb u z w).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hVleW z) (hVleW w) (hV0 w) (hW0 z)) hCP)
  have hprodb : ∀ u x z w, |Kc u x z * Pk u x w| ≤ CK * CP * (W x * W w) := by
    intro u x z w
    rw [abs_mul]
    refine (mul_le_mul (hKcb u x z) (hPkb u x w) (abs_nonneg _)
      (mul_nonneg hCK (hV0 x))).trans ?_
    calc CK * V x * (CP * V x * V w) = CK * CP * ((V x * V x) * V w) := by ring
      _ ≤ CK * CP * (W x * W w) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hVW x) (hVleW w) (hV0 w) (hW0 x))
            (mul_nonneg hCK hCP)
  -- the extended integrand
  set G' : ℝ → Phase → Phase → ℝ := fun s z w =>
    (∫ u, Kc s u z * Pk s u w ∂μ) + (∫ u, Kc s u w * Pk s u z ∂μ) - (Kc s z w + Kc s w z)
    with hG'
  have hGeq : ∀ s ∈ Icc (0 : ℝ) (T + 1), ∀ z w, G' s z w = G s z w := by
    intro s hs z w
    have e : pj s = s := kpProj_of_mem hs
    simp only [hG', hKcd, hPkd, G, e]
  have hslice : ∀ q : ℝ × (Phase × Phase), ∀ z : Phase,
      Continuous fun u : Phase => Kc q.1 u z := fun q z =>
    hKc.comp (f := fun u : Phase => (q.1, (u, z)))
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hsliceP : ∀ q : ℝ × (Phase × Phase), ∀ z : Phase,
      Continuous fun u : Phase => Pk q.1 u z := fun q z =>
    hPk.comp (f := fun u : Phase => (q.1, (u, z)))
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have hcompc : ∀ i j : Phase × Phase → Phase, Continuous i → Continuous j →
      Continuous (fun q : ℝ × (Phase × Phase) => ∫ u, Kc q.1 u (i q.2) * Pk q.1 u (j q.2) ∂μ) := by
    intro i j hi hj
    refine continuous_iff_continuousAt.2 fun q0 => ?_
    refine continuousAt_of_dominated
      (bound := fun u => CK * CP * (W u * (W (j q0.2) + 1))) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun q =>
        ((hslice q (i q.2)).mul (hsliceP q (j q.2))).aestronglyMeasurable
    · have hev : ∀ᶠ q : ℝ × (Phase × Phase) in 𝓝 q0, W (j q.2) < W (j q0.2) + 1 :=
        ((hWc.comp (hj.comp continuous_snd)).tendsto q0).eventually_lt_const (lt_add_one _)
      filter_upwards [hev] with q hq
      refine Eventually.of_forall fun u => ?_
      rw [Real.norm_eq_abs]
      exact (hprodb _ _ _ _).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hq.le (hW0 u)) (mul_nonneg hCK hCP))
    · exact (hWi.mul_const _).const_mul _
    · refine Eventually.of_forall fun u => ?_
      have h1 : Continuous fun q : ℝ × (Phase × Phase) => Kc q.1 u (i q.2) :=
        hKc.comp (f := fun q : ℝ × (Phase × Phase) => (q.1, (u, i q.2)))
          (continuous_fst.prodMk (continuous_const.prodMk (hi.comp continuous_snd)))
      have h2 : Continuous fun q : ℝ × (Phase × Phase) => Pk q.1 u (j q.2) :=
        hPk.comp (f := fun q : ℝ × (Phase × Phase) => (q.1, (u, j q.2)))
          (continuous_fst.prodMk (continuous_const.prodMk (hj.comp continuous_snd)))
      exact (h1.mul h2).continuousAt
  have hG'c : Continuous fun q : ℝ × (Phase × Phase) => G' q.1 q.2.1 q.2.2 := by
    have h1 := hcompc Prod.fst Prod.snd continuous_fst continuous_snd
    have h2 := hcompc Prod.snd Prod.fst continuous_snd continuous_fst
    have h3 : Continuous fun q : ℝ × (Phase × Phase) => Kc q.1 q.2.2 q.2.1 :=
      hKc.comp (f := fun q : ℝ × (Phase × Phase) => (q.1, (q.2.2, q.2.1)))
        (continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk
          (continuous_fst.comp continuous_snd)))
    exact (h1.add h2).sub (hKc.add h3)
  set M : ℝ := 2 * (CK * CP * ∫ u, W u ∂μ) + 2 * CK with hM
  have hIW : 0 ≤ ∫ u, W u ∂μ := integral_nonneg hW0
  have hM0 : 0 ≤ M := by
    have := mul_nonneg (mul_nonneg hCK hCP) hIW
    linarith
  have hG'b : ∀ u z w, |G' u z w| ≤ M * (W z * W w) := by
    intro u z w
    have hc : ∀ z w, |∫ x, Kc u x z * Pk u x w ∂μ| ≤ (CK * CP * ∫ x, W x ∂μ) * W w := by
      intro z w
      have h := norm_integral_le_of_norm_le (μ := μ) (f := fun x => Kc u x z * Pk u x w)
        ((hWi.mul_const (W w)).const_mul (CK * CP))
        (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hprodb u x z w)
      rw [Real.norm_eq_abs, integral_const_mul, integral_mul_const] at h
      exact h.trans_eq (by ring)
    have hn : 0 ≤ CK * CP * ∫ x, W x ∂μ := mul_nonneg (mul_nonneg hCK hCP) hIW
    have h1 := (hc z w).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (hW0 w) (hW1 z)) hn)
    have h2 := (hc w z).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (hW0 z) (hW1 w)) hn)
    have h3 := hKW u z w
    have h4 := hKW u w z
    rw [mul_comm (W w) (W z)] at h4
    calc |G' u z w| ≤ |∫ x, Kc u x z * Pk u x w ∂μ| + |∫ x, Kc u x w * Pk u x z ∂μ|
          + (|Kc u z w| + |Kc u w z|) :=
          (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
      _ ≤ M * (W z * W w) := by
          rw [hM]
          linarith
  -- the operator family
  have hrepI : ∀ r ∈ Icc (0 : ℝ) (T + 1), RepresentsIntegralOperator (K r) (TR r) :=
    hprop.represents
  set Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) := kpExt TR 0 (T + 1) with hTx
  have hTc : Continuous Tx := hTc'.comp_continuous hpjc hpjm
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T + 1)).exists_bound_of_continuousOn hTc'
  have hTM : ∀ r, ‖Tx r‖ ≤ C := fun r => hC _ (hpjm r)
  have hV := kp_isProp (K := K) hrepI hTc' hab
  have hid := IsLinearisedPropagator.unique (a := 0) (b := T + 1) (K := K) (T := TR)
    hprop hV hTc'
  have hUR : ∀ t ∈ Icc (0 : ℝ) (T + 1), ∀ s ∈ Icc (0 : ℝ) (T + 1),
      UR t s = pr_U Tx t s := fun t ht s hs => hid s hs t ht
  have hPc : ∀ s ∈ Icc (0 : ℝ) (T + 1), RepresentsIntegralOperator (P s) (bi_Pg Tx t s) := by
    intro s hs
    have e : bi_Pg Tx t s = P_R UR s t := by
      unfold bi_Pg P_R
      rw [hUR t ht s hs]
      rfl
    rw [e]
    exact hPrep s hs
  have hKrep : ∀ u, RepresentsIntegralOperator (Kc u) (Tx u) := fun u => hrepI _ (hpjm u)
  have hPkrep : ∀ u, RepresentsIntegralOperator (Pk u) (bi_Pg Tx t (pj u)) :=
    fun u => hPc _ (hpjm u)
  have hsa : ∀ (x : ℝ) (f g : Lp ℝ 2 μ), ⟪f, bi_Pg Tx t x g⟫_ℝ = ⟪bi_Pg Tx t x f, g⟫_ℝ := by
    intro x f g
    have h : ∀ f g : Lp ℝ 2 μ, ⟪f, bi_Pg Tx t x g⟫_ℝ =
        ⟪f, g⟫_ℝ - ⟪pr_U Tx t x f, pr_U Tx t x g⟫_ℝ := by
      intro f g
      have e : bi_Pg Tx t x g = g - ContinuousLinearMap.adjoint (pr_U Tx t x) (pr_U Tx t x g) := rfl
      rw [e, inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
    rw [h f g, real_inner_comm g (bi_Pg Tx t x f), h g f, real_inner_comm g f,
      real_inner_comm (pr_U Tx t x g)]
  have hinner : ∀ f g : Lp ℝ 2 μ, ⟪f, g⟫_ℝ = ∫ x, (f : Phase → ℝ) x * (g : Phase → ℝ) x ∂μ := by
    intro f g
    rw [L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp [mul_comm]
  -- testing against indicators
  have htest : ∀ A : Set Phase, ∀ hA : MeasurableSet A, ∀ B : Set Phase, ∀ hB : MeasurableSet B,
      ∀ s ∈ Icc (0 : ℝ) (T + 1), ∀ r ∈ Icc (0 : ℝ) (T + 1),
      ∫ q in A ×ˢ B, (Pk r q.1 q.2 - Pk s q.1 q.2 - ∫ u in s..r, G' u q.1 q.2)
        ∂(μ.prod μ) = 0 := by
    intro A hA B hB s hs r hr
    set φ : Lp ℝ 2 μ := indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ) with hφ
    set ψ : Lp ℝ 2 μ := indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℝ) with hψ
    have hrow : ∀ (E : Set Phase) (hE : MeasurableSet E) (k : Phase → Phase → ℝ)
        (Op : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ), RepresentsIntegralOperator k Op →
        (Op (indicatorConstLp 2 hE (measure_ne_top μ E) (1 : ℝ)) : Phase → ℝ) =ᵐ[μ]
          fun x => ∫ y in E, k x y ∂μ := by
      intro E hE k Op h
      filter_upwards [h (indicatorConstLp 2 hE (measure_ne_top μ E) (1 : ℝ))] with x hx
      rw [hx, ← integral_indicator hE]
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hE) (hμs := measure_ne_top μ E)
        (c := (1 : ℝ))] with y hy
      rw [hy]
      by_cases h : y ∈ E <;> simp [h]
    have hrect : ∀ (E F : Set Phase) (hE : MeasurableSet E) (hF : MeasurableSet F)
        (k : Phase → Phase → ℝ) (Op : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
        RepresentsIntegralOperator k Op → Integrable (fun p : Phase × Phase => k p.1 p.2)
          (μ.prod μ) →
        ⟪indicatorConstLp 2 hE (measure_ne_top μ E) (1 : ℝ),
          Op (indicatorConstLp 2 hF (measure_ne_top μ F) (1 : ℝ))⟫_ℝ =
          ∫ q in E ×ˢ F, k q.1 q.2 ∂(μ.prod μ) := by
      intro E F hE hF k Op h hk
      rw [L2.inner_indicatorConstLp_one, setIntegral_prod _ hk.integrableOn]
      exact integral_congr_ae (ae_restrict_of_ae (hrow F hF k Op h))
    have hWW : Integrable (fun p : Phase × Phase => W p.1 * W p.2) (μ.prod μ) := hWi.mul_prod hWi
    have hdom : ∀ (k : Phase → Phase → ℝ), Continuous (fun p : Phase × Phase => k p.1 p.2) →
        ∀ c : ℝ, (∀ z w, |k z w| ≤ c * (W z * W w)) →
        Integrable (fun p : Phase × Phase => k p.1 p.2) (μ.prod μ) := by
      intro k hk c hb
      exact (hWW.const_mul c).mono' hk.aestronglyMeasurable
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb _ _)
    have hKi : ∀ u, Integrable (fun p : Phase × Phase => Kc u p.1 p.2) (μ.prod μ) := fun u =>
      hdom _ (hKc.comp (f := fun p : Phase × Phase => (u, p))
        (continuous_const.prodMk continuous_id)) CK (hKW u)
    have hPi : ∀ u, Integrable (fun p : Phase × Phase => Pk u p.1 p.2) (μ.prod μ) := fun u =>
      hdom _ (hPk.comp (f := fun p : Phase × Phase => (u, p))
        (continuous_const.prodMk continuous_id)) CP (hPW u)
    have hGi : ∀ u, Integrable (fun p : Phase × Phase => G' u p.1 p.2) (μ.prod μ) := fun u =>
      hdom _ (hG'c.comp (f := fun p : Phase × Phase => (u, p))
        (continuous_const.prodMk continuous_id)) M (hG'b u)
    have hop : ∀ u ∈ Icc (0 : ℝ) (T + 1),
        ⟪φ, bi_Gop Tx (bi_Pg Tx t) u ψ⟫_ℝ = ∫ q in A ×ˢ B, G' u q.1 q.2 ∂(μ.prod μ) := by
      intro u hu
      have hpu : pj u = u := kpProj_of_mem hu
      have hPu : RepresentsIntegralOperator (Pk u) (bi_Pg Tx t u) := by
        have h := hPkrep u
        rwa [hpu] at h
      have hKu : Continuous fun p : Phase × Phase => Kc u p.1 p.2 :=
        hKc.comp (f := fun p : Phase × Phase => (u, p)) (continuous_const.prodMk continuous_id)
      have hPuc : Continuous fun p : Phase × Phase => Pk u p.1 p.2 :=
        hPk.comp (f := fun p : Phase × Phase => (u, p)) (continuous_const.prodMk continuous_id)
      have h3b : ∀ x z w, |Kc u x z * Pk u x w| ≤ CK * CP * (W x * (W z * W w)) := by
        intro x z w
        refine (hprodb u x z w).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hW0 w) (hW1 z)) (hW0 x))
          (mul_nonneg hCK hCP))
      have h4b : ∀ x z w, |Pk u x z * Kc u x w| ≤ CK * CP * (W x * (W z * W w)) := by
        intro x z w
        rw [mul_comm (Pk u x z)]
        refine (hprodb u x w z).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (hW0 z) (hW1 w)) (hW0 x))
          (mul_nonneg hCK hCP))
      have t1 : ⟪φ, Tx u ψ⟫_ℝ = ∫ q in A ×ˢ B, Kc u q.1 q.2 ∂(μ.prod μ) :=
        hrect A B hA hB _ _ (hKrep u) (hKi u)
      have t2 : ⟪φ, ContinuousLinearMap.adjoint (Tx u) ψ⟫_ℝ = ∫ q in A ×ˢ B, Kc u q.2 q.1 ∂(μ.prod μ) := by
        rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm,
          hrect B A hB hA _ _ (hKrep u) (hKi u), ← Measure.prod_restrict,
          ← Measure.prod_restrict]
        exact integral_prod_swap (μ := μ.restrict A) (ν := μ.restrict B)
          (fun p : Phase × Phase => Kc u p.2 p.1)
      have t3 : ⟪φ, ContinuousLinearMap.adjoint (Tx u) (bi_Pg Tx t u ψ)⟫_ℝ =
          ∫ q in A ×ˢ B, (∫ x, Kc u x q.1 * Pk u x q.2 ∂μ) ∂(μ.prod μ) := by
        rw [ContinuousLinearMap.adjoint_inner_right, hinner,
          ← zsp2r_triple (a := Kc u) (b := Pk u) hKu hPuc hWi h3b]
        refine integral_congr_ae ?_
        filter_upwards [hrow A hA _ _ (hKrep u), hrow B hB _ _ hPu] with x h1 h2
        rw [h1, h2]
      have t4 : ⟪φ, bi_Pg Tx t u (Tx u ψ)⟫_ℝ =
          ∫ q in A ×ˢ B, (∫ x, Kc u x q.2 * Pk u x q.1 ∂μ) ∂(μ.prod μ) := by
        have e : (fun q : Phase × Phase => ∫ x, Kc u x q.2 * Pk u x q.1 ∂μ) =
            fun q => ∫ x, Pk u x q.1 * Kc u x q.2 ∂μ := by
          funext q
          exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
        rw [hsa, hinner, e,
          ← zsp2r_triple (a := Pk u) (b := Kc u) hPuc hKu hWi h4b]
        refine integral_congr_ae ?_
        filter_upwards [hrow A hA _ _ hPu, hrow B hB _ _ (hKrep u)] with x h1 h2
        rw [h1, h2]
      have eop : bi_Gop Tx (bi_Pg Tx t) u ψ =
          -(Tx u ψ + ContinuousLinearMap.adjoint (Tx u) ψ) +
            ContinuousLinearMap.adjoint (Tx u) (bi_Pg Tx t u ψ) + bi_Pg Tx t u (Tx u ψ) := rfl
      rw [eop, inner_add_right, inner_add_right, inner_neg_right, inner_add_right, t1, t2, t3, t4]
      have hsw : Integrable (fun q : Phase × Phase => Kc u q.2 q.1) (μ.prod μ) := (hKi u).swap
      have hc1 : Integrable (fun q : Phase × Phase => ∫ x, Kc u x q.1 * Pk u x q.2 ∂μ)
          (μ.prod μ) := by
        have hc : Continuous fun q : Phase × Phase => ∫ x, Kc u x q.1 * Pk u x q.2 ∂μ :=
          (hcompc Prod.fst Prod.snd continuous_fst continuous_snd).comp
            (f := fun p : Phase × Phase => (u, p)) (continuous_const.prodMk continuous_id)
        refine (hWW.const_mul (CK * CP * ∫ x, W x ∂μ)).mono' hc.aestronglyMeasurable
          (Eventually.of_forall fun q => ?_)
        have h := norm_integral_le_of_norm_le (μ := μ) (f := fun x => Kc u x q.1 * Pk u x q.2)
          ((hWi.mul_const (W q.2)).const_mul (CK * CP))
          (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hprodb u x q.1 q.2)
        rw [integral_const_mul, integral_mul_const] at h
        refine h.trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hW0 _) (hW1 _))
          (mul_nonneg (mul_nonneg hCK hCP) hIW)
      have hc2 : Integrable (fun q : Phase × Phase => ∫ x, Kc u x q.2 * Pk u x q.1 ∂μ)
          (μ.prod μ) := hc1.swap
      have eG : (fun q : Phase × Phase => G' u q.1 q.2) = fun q =>
          ((∫ x, Kc u x q.1 * Pk u x q.2 ∂μ) + (∫ x, Kc u x q.2 * Pk u x q.1 ∂μ)) -
            (Kc u q.1 q.2 + Kc u q.2 q.1) := rfl
      rw [eG, integral_sub (hc1.fun_add hc2).integrableOn ((hKi u).fun_add hsw).integrableOn,
        integral_add hc1.integrableOn hc2.integrableOn,
        integral_add (hKi u).integrableOn hsw.integrableOn]
      ring
    have hPgd : ∀ u, HasDerivAt (bi_Pg Tx t) (bi_Gop Tx (bi_Pg Tx t) u) u :=
      fun u => bi_P_hasDerivAt hTc hTM t u
    have hPgc : Continuous (bi_Pg Tx t) :=
      continuous_iff_continuousAt.2 fun u => (hPgd u).continuousAt
    have hGopc : Continuous (bi_Gop Tx (bi_Pg Tx t)) := bi_Gop_cont hTc hPgc
    have hd : ∀ u, HasDerivAt (fun x => ⟪φ, bi_Pg Tx t x ψ⟫_ℝ)
        ⟪φ, bi_Gop Tx (bi_Pg Tx t) u ψ⟫_ℝ u := by
      intro u
      have h := (hPgd u).clm_apply (hasDerivAt_const u ψ)
      rw [map_zero, add_zero] at h
      have h' := (hasDerivAt_const u φ).inner ℝ h
      rwa [inner_zero_left, add_zero] at h'
    have hFTC : ∫ u in s..r, ⟪φ, bi_Gop Tx (bi_Pg Tx t) u ψ⟫_ℝ =
        ⟪φ, bi_Pg Tx t r ψ⟫_ℝ - ⟪φ, bi_Pg Tx t s ψ⟫_ℝ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
        ((continuous_const.inner (hGopc.clm_apply continuous_const)).intervalIntegrable s r)
    have hprs : ∀ x ∈ Icc (0 : ℝ) (T + 1),
        ⟪φ, bi_Pg Tx t x ψ⟫_ℝ = ∫ q in A ×ˢ B, Pk x q.1 q.2 ∂(μ.prod μ) := by
      intro x hx
      have h := hPkrep x
      rw [show pj x = x from kpProj_of_mem hx] at h
      exact hrect A B hA hB _ _ h (hPi x)
    have hswap : ∫ u in s..r, (∫ q in A ×ˢ B, G' u q.1 q.2 ∂(μ.prod μ)) =
        ∫ q in A ×ˢ B, (∫ u in s..r, G' u q.1 q.2) ∂(μ.prod μ) := by
      refine intervalIntegral_integral_swap (f := fun u (q : Phase × Phase) => G' u q.1 q.2) ?_
      have hbd : Integrable (fun p : ℝ × (Phase × Phase) => M * (W p.2.1 * W p.2.2))
          ((volume.restrict (uIoc s r)).prod ((μ.prod μ).restrict (A ×ˢ B))) := by
        haveI : IsFiniteMeasure (volume.restrict (uIoc s r)) :=
          ⟨by rw [Measure.restrict_apply_univ, uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        have h := (integrable_const (μ := volume.restrict (uIoc s r)) (1 : ℝ)).mul_prod
          ((hWW.restrict (s := A ×ˢ B)).const_mul M)
        simpa using h
      exact hbd.mono' hG'c.aestronglyMeasurable
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hG'b _ _ _)
    have hIeq : ∫ u in s..r, ⟪φ, bi_Gop Tx (bi_Pg Tx t) u ψ⟫_ℝ =
        ∫ u in s..r, (∫ q in A ×ˢ B, G' u q.1 q.2 ∂(μ.prod μ)) :=
      intervalIntegral.integral_congr fun u hu => hop u (uIcc_subset_Icc hs hr hu)
    have hFi : Integrable (fun q : Phase × Phase => ∫ u in s..r, G' u q.1 q.2) (μ.prod μ) := by
      have hc : Continuous fun q : Phase × Phase => ∫ u in s..r, G' u q.1 q.2 :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (q : Phase × Phase) (u : ℝ) => G' u q.1 q.2)
          (hG'c.comp (f := fun p : (Phase × Phase) × ℝ => (p.2, p.1))
            (continuous_snd.prodMk continuous_fst)) s r
      refine (hWW.const_mul (M * |r - s|)).mono' hc.aestronglyMeasurable
        (Eventually.of_forall fun q => ?_)
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := r)
        (C := M * (W q.1 * W q.2)) (f := fun u => G' u q.1 q.2)
        (fun u _ => by rw [Real.norm_eq_abs]; exact hG'b u _ _)
      exact h.trans_eq (by ring)
    have h1 : Integrable (fun q : Phase × Phase => Pk r q.1 q.2 - Pk s q.1 q.2) (μ.prod μ) :=
      (hPi r).sub (hPi s)
    rw [integral_sub h1.integrableOn hFi.integrableOn,
      integral_sub (hPi r).integrableOn (hPi s).integrableOn, ← hswap, ← hIeq, hFTC,
      hprs r hr, hprs s hs, sub_self]
  have hmain : ∀ s ∈ Icc (0 : ℝ) (T + 1), ∀ r ∈ Icc (0 : ℝ) (T + 1), ∀ z w,
      P r z w = P s z w + ∫ u in s..r, G' u z w := by
    intro s hs r hr z w
    set H : Phase × Phase → ℝ := fun q =>
      Pk r q.1 q.2 - Pk s q.1 q.2 - ∫ u in s..r, G' u q.1 q.2 with hH
    have hFc : Continuous fun q : Phase × Phase => ∫ u in s..r, G' u q.1 q.2 :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (q : Phase × Phase) (u : ℝ) => G' u q.1 q.2)
        (hG'c.comp (f := fun p : (Phase × Phase) × ℝ => (p.2, p.1))
          (continuous_snd.prodMk continuous_fst)) s r
    have hPsl : ∀ u, Continuous fun q : Phase × Phase => Pk u q.1 q.2 := fun u =>
      hPk.comp (f := fun p : Phase × Phase => (u, p)) (continuous_const.prodMk continuous_id)
    have hHc : Continuous H := ((hPsl r).sub (hPsl s)).sub hFc
    have hHi : Integrable H (μ.prod μ) := by
      have hWW : Integrable (fun p : Phase × Phase => W p.1 * W p.2) (μ.prod μ) := hWi.mul_prod hWi
      refine (hWW.const_mul (CP + CP + M * |r - s|)).mono' hHc.aestronglyMeasurable
        (Eventually.of_forall fun q => ?_)
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := r)
        (C := M * (W q.1 * W q.2)) (f := fun u => G' u q.1 q.2)
        (fun u _ => by rw [Real.norm_eq_abs]; exact hG'b u _ _)
      refine (norm_sub_le _ _).trans ?_
      refine (add_le_add ((norm_sub_le _ _).trans (add_le_add
        (show ‖Pk r q.1 q.2‖ ≤ CP * (W q.1 * W q.2) by
          rw [Real.norm_eq_abs]; exact hPW r q.1 q.2)
        (show ‖Pk s q.1 q.2‖ ≤ CP * (W q.1 * W q.2) by
          rw [Real.norm_eq_abs]; exact hPW s q.1 q.2))) h).trans_eq (by ring)
    have hae : H =ᵐ[μ.prod μ] 0 :=
      zsp2r_ae_zero_of_rect hHi (fun A hA B hB => htest A hA B hB s hs r hr)
    have h0 : H = 0 := (Continuous.ae_eq_iff_eq (μ.prod μ) hHc continuous_const).1 hae
    have h := congr_fun h0 (z, w)
    have er : pj r = r := kpProj_of_mem hr
    have es : pj s = s := kpProj_of_mem hs
    simp only [hH, hPkd, er, es, Pi.zero_apply] at h
    linarith
  constructor
  · refine hG'c.continuousOn.congr (fun p hp => ?_)
    exact (hGeq p.1 hp.1 _ _).symm
  · intro s hs z w
    have hc : Continuous fun u => G' u z w :=
      hG'c.comp (f := fun u : ℝ => (u, (z, w))) (continuous_id.prodMk continuous_const)
    have hd := ((hc.integral_hasStrictDerivAt s s).hasDerivAt.hasDerivWithinAt
      (s := Icc (0 : ℝ) (T + 1))).const_add (P s z w)
    rw [hGeq s hs] at hd
    exact hd.congr (fun r hr => hmain s hs r hr z w) (hmain s hs s hs z w)

end RieszChaos.ProofsB

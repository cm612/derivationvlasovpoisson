module

public import RieszChaos.ProofsB.Lead.LimCovG1

@[expose] public section
open MeasureTheory Filter Topology Set
open scoped InnerProduct ENNReal NNReal

namespace RieszChaos.LimCovG2

open RieszChaos RieszChaos.ProofsB RieszChaos.LimNorm RieszChaos.LimJ
open RieszChaos.LimCovG RieszChaos.LimCovG1

/-- Scalar multiples of a kernel representation: `a K` represents `a T`. -/
theorem lim_rep_scale {μ : Measure Phase} {K : Phase → Phase → ℝ}
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (a : ℝ) (hT : RepresentsIntegralOperator K T) :
    RepresentsIntegralOperator (fun x y => a * K x y) (a • T) := by
  intro g
  filter_upwards [hT g, Lp.coeFn_smul a (T g)] with x hx hs
  rw [show ((a • T) g) = a • T g from rfl, hs, Pi.smul_apply, smul_eq_mul, hx, ← integral_const_mul]
  congr 1
  funext y
  ring

/-- The HS norm squared of `A_t^R` is the iterated integral of `P²`. -/
theorem lim_hsNorm_sq_P {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    ∃ hHS : IsHilbertSchmidt (A_t_R (D.ops.Ud N) t),
      hsNorm _ hHS ^ 2
        = ∫ x, ∫ y, (D.ops.Pkernel N 0 t x y) ^ 2 ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) := E4Inc.e4_prob0 D
  obtain ⟨-, hrep, hmem, hHS⟩ := krn_A D hN ht
  have hmemN : MemLp (Function.uncurry (fun z z' => -D.ops.Pkernel N 0 t z z')) 2
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    convert hmem.neg using 1
    funext p
    simp [Function.uncurry]
  refine ⟨hHS, ?_⟩
  rw [lim_kernel_sq_eq_hsNorm hmemN hrep hHS]
  simp only [neg_sq]

/-- Scaled composition bound: the squared composed kernel `(c P_t)(c' P_{t'})`. -/
theorem lim_G_scaled {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {t t' : ℝ}
    (ht : t ∈ softTimeInterval T0) (ht' : t' ∈ softTimeInterval T0) (c c' : ℝ) :
    ∫ x, ∫ y, (∫ w, (c * D.ops.Pkernel N 0 t x w) * (c' * D.ops.Pkernel N 0 t' w y)
        ∂(vlasovMeasure f 0)) ^ 2 ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)
      ≤ c ^ 2 * c' ^ 2 * (‖A_t_R (D.ops.Ud N) t‖ ^ 2
          * ∫ x, ∫ y, (D.ops.Pkernel N 0 t' x y) ^ 2 ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) := E4Inc.e4_prob0 D
  obtain ⟨C, hC0, hCb⟩ := D.ops.Pkernel_bounded
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, D.base.hT0.le⟩
  obtain ⟨-, hrep, -, -⟩ := krn_A D hN ht
  obtain ⟨-, hrep', -, -⟩ := krn_A D hN ht'
  obtain ⟨hHS', hsq'⟩ := lim_hsNorm_sq_P D hN ht'
  have hPm : Measurable (Function.uncurry (D.ops.Pkernel N 0 t)) :=
    (D.ops.Pkernel_phase_contDiff N 0 h0 t ht).continuous.measurable
  have hPm' : Measurable (Function.uncurry (D.ops.Pkernel N 0 t')) :=
    (D.ops.Pkernel_phase_contDiff N 0 h0 t' ht').continuous.measurable
  have hrepc : RepresentsIntegralOperator (fun x y => c * D.ops.Pkernel N 0 t x y)
      ((-c) • A_t_R (D.ops.Ud N) t) := by
    have e : (fun x y => c * D.ops.Pkernel N 0 t x y)
        = fun x y => (-c) * (fun z z' => -D.ops.Pkernel N 0 t z z') x y := by
      funext x y
      simp only [neg_mul_neg]
    rw [e]
    exact lim_rep_scale (-c) hrep
  have hrepc' : RepresentsIntegralOperator (fun x y => c' * D.ops.Pkernel N 0 t' x y)
      ((-c') • A_t_R (D.ops.Ud N) t') := by
    have e : (fun x y => c' * D.ops.Pkernel N 0 t' x y)
        = fun x y => (-c') * (fun z z' => -D.ops.Pkernel N 0 t' z z') x y := by
      funext x y
      simp only [neg_mul_neg]
    rw [e]
    exact lim_rep_scale (-c') hrep'
  have hd0 : 0 ≤ C / softCutoffScale σ N :=
    div_nonneg hC0 (by unfold softCutoffScale; exact Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hKb : ∀ z z', |c * D.ops.Pkernel N 0 t z z'| ≤ |c| * (C / softCutoffScale σ N) := fun z z' => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hCb N hN 0 h0 t ht z z') (abs_nonneg _)
  have hKb' : ∀ z z', |c' * D.ops.Pkernel N 0 t' z z'| ≤ |c'| * (C / softCutoffScale σ N) :=
    fun z z' => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hCb N hN 0 h0 t' ht' z z') (abs_nonneg _)
  have hKm : Measurable (Function.uncurry (fun x y => c * D.ops.Pkernel N 0 t x y)) :=
    hPm.const_mul c
  have hK'm : Measurable (Function.uncurry (fun x y => c' * D.ops.Pkernel N 0 t' x y)) :=
    hPm'.const_mul c'
  have key := lim_comp_hs (μ := vlasovMeasure f 0) hKm hK'm
    (mul_nonneg (abs_nonneg c) hd0) (mul_nonneg (abs_nonneg c') hd0) hKb hKb'
    hrepc hrepc' (isHilbertSchmidt_smul _ hHS' (-c'))
  have hn1 : ‖(-c) • A_t_R (D.ops.Ud N) t‖ ^ 2 = c ^ 2 * ‖A_t_R (D.ops.Ud N) t‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
  have hn2 : hsNorm ((-c') • A_t_R (D.ops.Ud N) t')
      (isHilbertSchmidt_smul _ hHS' (-c')) ^ 2 = c' ^ 2 * hsNorm _ hHS' ^ 2 := by
    rw [sd_hsNorm_smul _ hHS' (-c'), mul_pow, sq_abs, neg_sq]
  rw [hn1, hn2, hsq'] at key
  exact key.trans_eq (by ring)

/-- Generic limit: the composed integral with normalisations `a N`, `b N` tends to `0`. -/
theorem lim_G_generic {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f)
    {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) (limT T0 B)) (ht' : t' ∈ Icc (0 : ℝ) (limT T0 B))
    (a b : ℕ → ℝ)
    (hab : ∀ᶠ N : ℕ in atTop, 1 ≤ softLogScale σ N ∧ 0 < a N ∧ 0 < b N ∧
      softLogScale σ N ^ 2 ≤ a N ^ 2 * b N ^ 2) :
    Tendsto (fun N : ℕ => ∫ x, ∫ y, (∫ w, (D.ops.Pkernel N 0 t x w / a N)
        * (D.ops.Pkernel N 0 t' w y / b N) ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) atTop (𝓝 0) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) := E4Inc.e4_prob0 D
  obtain ⟨CA, hCA0, hCA⟩ := lim_A_op D
  obtain ⟨CP, hCP0, hCP⟩ := lim_P_sq h D
  have hT0 : limT T0 B ≤ T0 := limT_le_T0 T0 B
  have hσ : 0 < σ := h.hσ0
  set T := limT T0 B with hTdef
  set K' := CA ^ 2 * T ^ 2 * CP with hK'def
  have hK'0 : 0 ≤ K' := mul_nonneg (mul_nonneg (sq_nonneg CA) (sq_nonneg T)) hCP0
  have hℓtop : Tendsto (fun N : ℕ => softLogScale σ N) atTop atTop :=
    tendsto_softLogScale_atTop hσ
  have hg : Tendsto (fun N : ℕ => 2 * K' / softLogScale σ N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hℓtop
  have hup : ∀ᶠ N : ℕ in atTop,
      ∫ x, ∫ y, (∫ w, (D.ops.Pkernel N 0 t x w / a N)
        * (D.ops.Pkernel N 0 t' w y / b N) ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)
        ≤ 2 * K' / softLogScale σ N := by
    filter_upwards [hab, eventually_ge_atTop 2] with N hN hN2
    obtain ⟨hℓ1, ha, hb, hsq⟩ := hN
    have hN1 : 1 ≤ N := le_trans (by norm_num) hN2
    have ht0 : t ∈ softTimeInterval T0 := ⟨ht.1, le_trans ht.2 hT0⟩
    have ht0' : t' ∈ softTimeInterval T0 := ⟨ht'.1, le_trans ht'.2 hT0⟩
    have hℓ0 : 0 < softLogScale σ N := by linarith
    have eqG : (∫ x, ∫ y, (∫ w, (D.ops.Pkernel N 0 t x w / a N)
        * (D.ops.Pkernel N 0 t' w y / b N) ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0))
        = ∫ x, ∫ y, (∫ w, ((a N)⁻¹ * D.ops.Pkernel N 0 t x w)
          * ((b N)⁻¹ * D.ops.Pkernel N 0 t' w y) ∂(vlasovMeasure f 0)) ^ 2
            ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0) := by
      simp only [div_eq_inv_mul]
    rw [eqG]
    have hG := lim_G_scaled D hN1 ht0 ht0' (a N)⁻¹ (b N)⁻¹
    refine hG.trans ?_
    have hs : (a N)⁻¹ ^ 2 * (b N)⁻¹ ^ 2 ≤ 1 / softLogScale σ N ^ 2 := by
      have e : (a N)⁻¹ ^ 2 * (b N)⁻¹ ^ 2 = 1 / (a N ^ 2 * b N ^ 2) := by
        field_simp
      rw [e]
      exact one_div_le_one_div_of_le (pow_pos hℓ0 2) hsq
    have hnA : ‖A_t_R (D.ops.Ud N) t‖ ^ 2 ≤ (CA * T) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (le_trans (hCA N hN1 t ht0) (mul_le_mul_of_nonneg_left ht.2 hCA0)) 2
    have hHS := hCP N hN2 t' ht'
    have hX0 : 0 ≤ ∫ x, ∫ y, (D.ops.Pkernel N 0 t' x y) ^ 2
        ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0) :=
      integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
    have hXle : ‖A_t_R (D.ops.Ud N) t‖ ^ 2 * ∫ x, ∫ y, (D.ops.Pkernel N 0 t' x y) ^ 2
        ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)
        ≤ (CA * T) ^ 2 * (CP * (softLogScale σ N + 1)) :=
      mul_le_mul hnA hHS hX0 (by positivity)
    have hfin : 1 / softLogScale σ N ^ 2 * (K' * (softLogScale σ N + 1))
        ≤ 2 * K' / softLogScale σ N := by
      rw [show 1 / softLogScale σ N ^ 2 * (K' * (softLogScale σ N + 1))
          = K' * (softLogScale σ N + 1) / softLogScale σ N ^ 2 by ring,
        div_le_div_iff₀ (by positivity) hℓ0]
      nlinarith [mul_nonneg (mul_nonneg hK'0 hℓ0.le) (sub_nonneg.2 hℓ1)]
    calc (a N)⁻¹ ^ 2 * (b N)⁻¹ ^ 2 * (‖A_t_R (D.ops.Ud N) t‖ ^ 2
          * ∫ x, ∫ y, (D.ops.Pkernel N 0 t' x y) ^ 2 ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0))
        ≤ 1 / softLogScale σ N ^ 2 * ((CA * T) ^ 2 * (CP * (softLogScale σ N + 1))) :=
          mul_le_mul hs hXle (mul_nonneg (sq_nonneg _) hX0) (by positivity)
      _ = 1 / softLogScale σ N ^ 2 * (K' * (softLogScale σ N + 1)) := by
          rw [hK'def]
          ring
      _ ≤ 2 * K' / softLogScale σ N := hfin
  have hlow : ∀ᶠ N : ℕ in atTop, (0 : ℝ) ≤ ∫ x, ∫ y, (∫ w, (D.ops.Pkernel N 0 t x w / a N)
        * (D.ops.Pkernel N 0 t' w y / b N) ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0) :=
    Eventually.of_forall fun N => integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg hlow hup

/-- **Limit (4), first-first.** `P_t/√ℓ` against `P_{t'}/√ℓ`. -/
theorem lim_G_ff {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f)
    {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) (limT T0 B)) (ht' : t' ∈ Icc (0 : ℝ) (limT T0 B)) :
    Tendsto (fun N : ℕ => ∫ x, ∫ y, (∫ w, (D.ops.Pkernel N 0 t x w / Real.sqrt (softLogScale σ N))
        * (D.ops.Pkernel N 0 t' w y / Real.sqrt (softLogScale σ N)) ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) atTop (𝓝 0) := by
  refine lim_G_generic h D ht ht' (fun N => Real.sqrt (softLogScale σ N))
    (fun N => Real.sqrt (softLogScale σ N)) ?_
  filter_upwards [(tendsto_softLogScale_atTop h.hσ0).eventually (eventually_ge_atTop 1)] with N hN
  have hℓ0 : 0 ≤ softLogScale σ N := by linarith
  have hs : 0 < Real.sqrt (softLogScale σ N) := Real.sqrt_pos.2 (by linarith)
  refine ⟨hN, hs, hs, ?_⟩
  rw [Real.sq_sqrt hℓ0]
  exact le_of_eq (by ring)

/-- **Limit (4), first-layer.** `P_t/√ℓ` against `P_u/ℓ`. -/
theorem lim_G_fl {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f)
    {t u M' : ℝ} (hM' : M' ≤ limT T0 B) (ht : t ∈ Icc (0 : ℝ) (limT T0 B))
    (hu : u ∈ Icc (0 : ℝ) M') :
    Tendsto (fun N : ℕ => ∫ x, ∫ y, (∫ w, (D.ops.Pkernel N 0 t x w / Real.sqrt (softLogScale σ N))
        * (D.ops.Pkernel N 0 u w y / softLogScale σ N) ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) atTop (𝓝 0) := by
  refine lim_G_generic h D ht ⟨hu.1, hu.2.trans hM'⟩ (fun N => Real.sqrt (softLogScale σ N))
    (fun N => softLogScale σ N) ?_
  filter_upwards [(tendsto_softLogScale_atTop h.hσ0).eventually (eventually_ge_atTop 1)] with N hN
  have hℓ0 : 0 ≤ softLogScale σ N := by linarith
  have hs : 0 < Real.sqrt (softLogScale σ N) := Real.sqrt_pos.2 (by linarith)
  refine ⟨hN, hs, by linarith, ?_⟩
  rw [Real.sq_sqrt hℓ0]
  exact le_mul_of_one_le_left (sq_nonneg _) hN

/-- **Limit (4), layer-first.** `P_u/ℓ` against `P_t/√ℓ`. -/
theorem lim_G_lf {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f)
    {t u M' : ℝ} (hM' : M' ≤ limT T0 B) (ht : t ∈ Icc (0 : ℝ) (limT T0 B))
    (hu : u ∈ Icc (0 : ℝ) M') :
    Tendsto (fun N : ℕ => ∫ x, ∫ y, (∫ w, (D.ops.Pkernel N 0 u x w / softLogScale σ N)
        * (D.ops.Pkernel N 0 t w y / Real.sqrt (softLogScale σ N)) ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) atTop (𝓝 0) := by
  refine lim_G_generic h D ⟨hu.1, hu.2.trans hM'⟩ ht (fun N => softLogScale σ N)
    (fun N => Real.sqrt (softLogScale σ N)) ?_
  filter_upwards [(tendsto_softLogScale_atTop h.hσ0).eventually (eventually_ge_atTop 1)] with N hN
  have hℓ0 : 0 ≤ softLogScale σ N := by linarith
  have hs : 0 < Real.sqrt (softLogScale σ N) := Real.sqrt_pos.2 (by linarith)
  refine ⟨hN, by linarith, hs, ?_⟩
  rw [Real.sq_sqrt hℓ0]
  exact le_mul_of_one_le_right (sq_nonneg _) hN

/-- **Limit (4), layer-layer.** `P_u/ℓ` against `P_{u'}/ℓ`. -/
theorem lim_G_ll {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds} {f : ℝ → Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} (h : SoftSetup σ T0 χ B f fd) (D : ExactCoulombSetup σ T0 χ f)
    {u u' M' : ℝ} (hM' : M' ≤ limT T0 B) (hu : u ∈ Icc (0 : ℝ) M')
    (hu' : u' ∈ Icc (0 : ℝ) M') :
    Tendsto (fun N : ℕ => ∫ x, ∫ y, (∫ w, (D.ops.Pkernel N 0 u x w / softLogScale σ N)
        * (D.ops.Pkernel N 0 u' w y / softLogScale σ N) ∂(vlasovMeasure f 0)) ^ 2
          ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) atTop (𝓝 0) := by
  refine lim_G_generic h D ⟨hu.1, hu.2.trans hM'⟩ ⟨hu'.1, hu'.2.trans hM'⟩
    (fun N => softLogScale σ N) (fun N => softLogScale σ N) ?_
  filter_upwards [(tendsto_softLogScale_atTop h.hσ0).eventually (eventually_ge_atTop 1)] with N hN
  have hℓ0 : 0 ≤ softLogScale σ N := by linarith
  refine ⟨hN, by linarith, by linarith, ?_⟩
  exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hN)

end RieszChaos.LimCovG2

module

public import RieszChaos.ProofsB.E4Inc.E4IncPhysAdapter
public import RieszChaos.ProofsB.E3.RowPkernel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-! ## Small generic helpers -/

/-- `L²` triangle inequality for a finite sum of real functions, stated with
absolute values so that no sign hypothesis on the summands is needed. -/
lemma lintegral_sum_sq_le_of_abs {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    (f : Fin n → X → ℝ) (hfm : ∀ i, AEMeasurable (f i) μ)
    (B : Fin n → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hF : ∀ i, ∫⁻ x, ENNReal.ofReal ((f i x) ^ 2) ∂μ ≤ ENNReal.ofReal (B i ^ 2)) :
    ∫⁻ x, ENNReal.ofReal ((∑ i : Fin n, f i x) ^ 2) ∂μ ≤
      ENNReal.ofReal ((∑ i : Fin n, B i) ^ 2) := by
  have h := RieszChaos.ProofsB.lintegral_sum_sq_le (μ := μ)
    (fun i x => |f i x|) (fun i x => abs_nonneg _)
    (fun i => (hfm i).abs) B hB
    (fun i => by simpa [sq_abs] using hF i)
  refine (lintegral_mono ?_).trans h
  intro x
  apply ENNReal.ofReal_le_ofReal
  have h1 : |∑ i : Fin n, f i x| ≤ ∑ i : Fin n, |f i x| :=
    Finset.abs_sum_le_sum_abs _ _
  calc (∑ i : Fin n, f i x) ^ 2 = |∑ i : Fin n, f i x| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ i : Fin n, |f i x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2

lemma sqrt_rpow_neg_one_eq {a : ℝ} (ha : 0 < a) :
    Real.sqrt (a ^ (-1 : ℝ)) = a ^ (-(1 / 2 : ℝ)) := by
  have hx0 : 0 ≤ a ^ (-1 : ℝ) := Real.rpow_nonneg ha.le _
  have hy0 : 0 ≤ a ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ha.le _
  rw [Real.sqrt_eq_iff_eq_sq hx0 hy0]
  exact (rpow_neg_half_sq ha).symm

lemma sqrt_one_add_log_le {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (1 + Real.log (N : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog := Real.log_nonneg hNge
  have hx0 : 0 ≤ 1 + Real.log (N : ℝ) := by linarith
  have hx1 : 1 ≤ 1 + Real.log (N : ℝ) := by linarith
  rw [Real.sqrt_le_left hx0]
  calc 1 + Real.log (N : ℝ) = (1 + Real.log (N : ℝ)) * 1 := (mul_one _).symm
    _ ≤ (1 + Real.log (N : ℝ)) * (1 + Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hx1 hx0
    _ = (1 + Real.log (N : ℝ)) ^ 2 := by ring

lemma log_one_div_softCutoffScale_eq {σ : ℝ} {N : ℕ} (hN : 0 < N) :
    Real.log (1 / softCutoffScale σ N) = σ * Real.log (N : ℝ) := by
  have hx : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hd : 1 / softCutoffScale σ N = (N : ℝ) ^ σ := by
    unfold softCutoffScale
    rw [one_div, Real.rpow_neg (Nat.cast_nonneg N) σ, inv_inv]
  rw [hd, Real.log_rpow hx]

lemma log_one_div_softCutoffScale_nonneg {σ : ℝ} (hσ0 : 0 < σ) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ Real.log (1 / softCutoffScale σ N) := by
  have hNpos : 0 < N := by omega
  have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [log_one_div_softCutoffScale_eq hNpos]
  exact mul_nonneg hσ0.le (Real.log_nonneg hNge)

lemma log_one_div_softCutoffScale_le {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) :
    Real.log (1 / softCutoffScale σ N) ≤ Real.log (N : ℝ) := by
  have hNpos : 0 < N := by omega
  have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [log_one_div_softCutoffScale_eq hNpos]
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNge
  nlinarith

/-- `min` comparison used to convert the row `L²` bound
`min (√(Δ (1+log(1/d)))) (Δ/√d)` into `√(1+log(1/d))` times the truncated
increment modulus `min (√Δ) (Δ/√d)`. -/
lemma min_sqrt_mul_le {Δ L d : ℝ} (hΔ : 0 ≤ Δ) (hL : 0 ≤ L) (hd : 0 < d) :
    min (Real.sqrt (Δ * (1 + L))) (Δ / Real.sqrt d) ≤
      Real.sqrt (1 + L) * min (Real.sqrt Δ) (Δ / Real.sqrt d) := by
  have h1L : 0 ≤ 1 + L := by linarith
  have hs1 : 1 ≤ Real.sqrt (1 + L) := by
    rw [Real.le_sqrt (by norm_num) h1L]
    norm_num
    linarith
  have hA : Real.sqrt (Δ * (1 + L)) = Real.sqrt (1 + L) * Real.sqrt Δ := by
    rw [Real.sqrt_mul hΔ (1 + L), mul_comm]
  have hB0 : 0 ≤ Δ / Real.sqrt d := div_nonneg hΔ (Real.sqrt_nonneg _)
  by_cases hle : Real.sqrt Δ ≤ Δ / Real.sqrt d
  · calc min (Real.sqrt (Δ * (1 + L))) (Δ / Real.sqrt d)
        ≤ Real.sqrt (Δ * (1 + L)) := min_le_left _ _
      _ = Real.sqrt (1 + L) * Real.sqrt Δ := hA
      _ = Real.sqrt (1 + L) * min (Real.sqrt Δ) (Δ / Real.sqrt d) := by
          rw [min_eq_left hle]
  · have hge : Δ / Real.sqrt d ≤ Real.sqrt Δ := le_of_not_ge hle
    calc min (Real.sqrt (Δ * (1 + L))) (Δ / Real.sqrt d)
        ≤ Δ / Real.sqrt d := min_le_right _ _
      _ ≤ Real.sqrt (1 + L) * (Δ / Real.sqrt d) :=
          le_trans (le_of_eq (one_mul _).symm)
            (mul_le_mul_of_nonneg_right hs1 hB0)
      _ = Real.sqrt (1 + L) * min (Real.sqrt Δ) (Δ / Real.sqrt d) := by
          rw [min_eq_right hge]

/-! ## Measurability helpers -/

lemma measurable_pairRowMean_e4 {μ : Measure Phase} [IsProbabilityMeasure μ]
    {h : Phase → Phase → ℝ} (hhm : Measurable (Function.uncurry h)) :
    Measurable (pairRowMean μ h) := by
  have h0 : Measurable (fun x : Phase => ∫ y : Phase, h x y ∂μ) :=
    (hhm.stronglyMeasurable.integral_prod_right').measurable
  exact h0.sub measurable_const

lemma measurable_pairColMean_e4 {μ : Measure Phase} [IsProbabilityMeasure μ]
    {h : Phase → Phase → ℝ} (hhm : Measurable (Function.uncurry h)) :
    Measurable (pairColMean μ h) := by
  have h0 : Measurable (fun y : Phase => ∫ x : Phase, h x y ∂μ) :=
    ((hhm.comp measurable_swap).stronglyMeasurable.integral_prod_right').measurable
  exact h0.sub measurable_const

lemma measurable_empirical_row_e4 {N : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {h : Phase → Phase → ℝ} (hhm : Measurable (Function.uncurry h)) :
    Measurable (fun W : Config N => (N : ℝ)⁻¹ * ∑ i : Fin N, pairRowMean μ h (W i)) := by
  refine Measurable.const_mul ?_ _
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_pairRowMean_e4 hhm).comp (measurable_pi_apply i)

lemma measurable_empirical_col_e4 {N : ℕ} {μ : Measure Phase} [IsProbabilityMeasure μ]
    {h : Phase → Phase → ℝ} (hhm : Measurable (Function.uncurry h)) :
    Measurable (fun W : Config N => (N : ℝ)⁻¹ * ∑ i : Fin N, pairColMean μ h (W i)) := by
  refine Measurable.const_mul ?_ _
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_pairColMean_e4 hhm).comp (measurable_pi_apply i)

lemma measurable_mc_e4 (μ : Measure Phase) [IsProbabilityMeasure μ]
    (g L : Phase → Phase → Pos)
    (hgm : Measurable (Function.uncurry g)) (hLm : Measurable (Function.uncurry L)) :
    Measurable (fun p : Phase × Phase × Phase =>
      tripleDotKernel g L p.1 p.2.1 p.2.2 -
        RieszChaos.ProofsB.inde_q μ (tripleDotKernel g L) p.2.1 p.2.2) := by
  have hgm3 : Measurable (fun p : Phase × Phase × Phase => g p.1 p.2.1) :=
    hgm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hLm3 : Measurable (fun p : Phase × Phase × Phase => L p.1 p.2.2) :=
    hLm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hm : Measurable (fun p : Phase × Phase × Phase =>
      tripleDotKernel g L p.1 p.2.1 p.2.2) := by
    dsimp [tripleDotKernel]
    exact continuous_inner.measurable.comp (hgm3.prodMk hLm3)
  have hqm : Measurable (Function.uncurry
      (RieszChaos.ProofsB.inde_q μ (tripleDotKernel g L))) :=
    RieszChaos.ProofsB.inde_q_meas μ (tripleDotKernel g L) hm
  have hq3 : Measurable (fun p : Phase × Phase × Phase =>
      RieszChaos.ProofsB.inde_q μ (tripleDotKernel g L) p.2.1 p.2.2) :=
    hqm.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp measurable_snd))
  exact hm.sub hq3

lemma measurable_indeA_mc_e4 {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (g L : Phase → Phase → Pos)
    (hgm : Measurable (Function.uncurry g)) (hLm : Measurable (Function.uncurry L)) :
    Measurable (indeA (fun x y z => tripleDotKernel g L x y z -
      RieszChaos.ProofsB.inde_q μ (tripleDotKernel g L) y z) N) :=
  RieszChaos.ProofsB.inde_meas_indeA (N := N) (measurable_mc_e4 μ g L hgm hLm)

lemma integrable_sq_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hgm : Measurable g) {C : ℝ} (hC0 : 0 ≤ C)
    (h : ∀ x, |g x| ≤ C) : Integrable (fun x => g x ^ 2) μ := by
  refine integrable_bdd_prob (hgm.pow_const 2) (C := C ^ 2) (fun x => ?_)
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h x) 2

lemma empiricalMean_abs_le {N : ℕ} (hN : 1 ≤ N) {φ : Phase → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hφ : ∀ x, |φ x| ≤ C) (W : Config N) :
    |(N : ℝ)⁻¹ * ∑ i : Fin N, φ (W i)| ≤ C := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNinv0 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hNpos.le
  rw [abs_mul, abs_of_nonneg hNinv0]
  calc (N : ℝ)⁻¹ * |∑ i : Fin N, φ (W i)|
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |φ (W i)| := by
        apply mul_le_mul_of_nonneg_left ?_ hNinv0
        exact Finset.abs_sum_le_sum_abs (fun i => φ (W i)) Finset.univ
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, C := by
        apply mul_le_mul_of_nonneg_left ?_ hNinv0
        exact Finset.sum_le_sum fun i _ => hφ (W i)
    _ = C := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

lemma indeA_mc_abs_le {N : ℕ} (hN : 1 ≤ N) {μ : Measure Phase} [IsProbabilityMeasure μ]
    {g L : Phase → Phase → Pos} {Mg ML : ℝ}
    (hMg0 : 0 ≤ Mg) (hML0 : 0 ≤ ML)
    (hg_bd : ∀ x y : Phase, ‖g x y‖ ≤ Mg) (hL_bd : ∀ x z : Phase, ‖L x z‖ ≤ ML)
    (W : Config N) :
    |indeA (fun x y z => tripleDotKernel g L x y z -
        RieszChaos.ProofsB.inde_q μ (tripleDotKernel g L) y z) N W| ≤
      (N : ℝ) * (2 * Mg * ML) := by
  let m₀ : Phase → Phase → Phase → ℝ := tripleDotKernel g L
  have hm0_bd : ∀ x y z : Phase, |m₀ x y z| ≤ Mg * ML := by
    intro x y z
    dsimp [m₀, tripleDotKernel]
    have h1 := abs_real_inner_le_norm (g x y) (L x z)
    exact h1.trans (mul_le_mul (hg_bd x y) (hL_bd x z) (norm_nonneg _) hMg0)
  have hq_bd : ∀ y z : Phase,
      |RieszChaos.ProofsB.inde_q μ m₀ y z| ≤ Mg * ML :=
    fun y z => RieszChaos.ProofsB.inde_q_bdd μ m₀ (Mg * ML) hm0_bd y z
  have hmc_bd : ∀ x y z : Phase,
      |m₀ x y z - RieszChaos.ProofsB.inde_q μ m₀ y z| ≤ 2 * Mg * ML := by
    intro x y z
    calc |m₀ x y z - RieszChaos.ProofsB.inde_q μ m₀ y z|
        ≤ |m₀ x y z| + |RieszChaos.ProofsB.inde_q μ m₀ y z| := abs_sub _ _
      _ ≤ Mg * ML + Mg * ML := add_le_add (hm0_bd x y z) (hq_bd y z)
      _ = 2 * Mg * ML := by ring
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hsum := RieszChaos.ProofsB.inde_triple_bdd
    (fun i j k : Fin N => m₀ (W i) (W j) (W k) -
      RieszChaos.ProofsB.inde_q μ m₀ (W j) (W k))
    (2 * Mg * ML) (fun i j k => hmc_bd _ _ _)
  have hc0 : 0 ≤ 2 * Mg * ML := by positivity
  have hcabs : |2 * Mg * ML| = 2 * Mg * ML := abs_of_nonneg hc0
  dsimp [indeA]
  rw [abs_mul, abs_of_nonneg (sq_nonneg ((N : ℝ)⁻¹))]
  calc ((N : ℝ)⁻¹) ^ 2 * |∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          if i ≠ j ∧ j ≠ k ∧ i ≠ k then
            m₀ (W i) (W j) (W k) - RieszChaos.ProofsB.inde_q μ m₀ (W j) (W k) else 0|
      ≤ ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) ^ 3 * |2 * Mg * ML|) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = (N : ℝ) * (2 * Mg * ML) := by
        rw [hcabs]
        field_simp

/-! ## The five-piece decomposition with the pairing divided by `N` -/

theorem exactCoulombBackwardErrorTruncated_sub_eq_five
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 2 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T s t t' : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc s T) (ht' : t' ∈ Set.Icc t T)
    {Mg : ℝ} (hQg_bd : ∀ z z' : Phase,
      ‖beG (physIncrementKernel D N s t t') z z'‖ ≤ Mg)
    (Z : Config N) :
    let μ := vlasovMeasure f s
    let Q := physIncrementKernel D N s t t'
    let g : Phase → Phase → Pos := beG Q
    let a : ℝ := exactTruncationScale N
    let L : Phase → Phase → Pos :=
      fun x y : Phase => regularisedForceKernel 2 χ a f s x y
    let h : Phase → Phase → ℝ := fun x y => inner ℝ (g x y) (L x y)
    let ER : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, pairRowMean μ h (Z i)
    let EC : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, pairColMean μ h (Z i)
    let mc : Phase → Phase → Phase → ℝ :=
      fun x y z => tripleDotKernel g L x y z -
        RieszChaos.ProofsB.inde_q μ (tripleDotKernel g L) y z
    exactCoulombBackwardErrorTruncated D T N s t' Z -
        exactCoulombBackwardErrorTruncated D T N s t Z =
      physIncFreeQuadRemainder D T N s t t' Z +
        (((N : ℝ) - 1) / (N : ℝ)) * ER +
        (((N : ℝ) - 1) / (N : ℝ)) * EC +
        indeA mc N Z +
        kernelPairing (vlasovMeasure f 0) (qKernelD D N s t t')
          (regularisedPulledBackKernel 2 χ a f D.Φ s) / (N : ℝ) := by
  intro μ Q g a L h ER EC mc
  have hN1 : 1 ≤ N := by omega
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, le_trans hs.2 hT⟩
  have ht0 : t ∈ softTimeInterval T0 := ⟨le_trans hs.1 ht.1, le_trans ht.2 hT⟩
  have ht'0 : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, le_trans ht'.2 hT⟩
  have ha : 0 < a := exactTruncationScale_pos (by omega)
  have hgroup :=
    exactCoulombBackwardErrorTruncated_sub_eq_grouped D hN hTpos hT hs ht ht' hQg_bd Z
  dsimp only at hgroup
  have hML := physIncrement_pairOverallMean_eq_neg_kernelPairing D hN1 hs0 ht0 ht'0 ha hQg_bd
  have hML' : pairOverallMean (vlasovMeasure f s)
      (fun x y : Phase => inner ℝ (beG Q x y)
        (regularisedForceKernel 2 χ a f s x y)) =
      - kernelPairing (vlasovMeasure f 0) (qKernelD D N s t t')
          (regularisedPulledBackKernel 2 χ a f D.Φ s) := by
    simpa [Q] using hML
  rw [hML'] at hgroup
  have hNne : (N : ℝ) ≠ 0 := by positivity
  calc exactCoulombBackwardErrorTruncated D T N s t' Z -
        exactCoulombBackwardErrorTruncated D T N s t Z
      = physIncFreeQuadRemainder D T N s t t' Z +
          (((N : ℝ) - 1) / (N : ℝ)) * ER +
          (((N : ℝ) - 1) / (N : ℝ)) * EC + indeA mc N Z +
          ((((N : ℝ) - 1) / (N : ℝ)) *
              (-kernelPairing (vlasovMeasure f 0) (qKernelD D N s t t')
                (regularisedPulledBackKernel 2 χ a f D.Φ s)) +
            kernelPairing (vlasovMeasure f 0) (qKernelD D N s t t')
              (regularisedPulledBackKernel 2 χ a f D.Φ s)) := hgroup
    _ = physIncFreeQuadRemainder D T N s t t' Z +
          (((N : ℝ) - 1) / (N : ℝ)) * ER +
          (((N : ℝ) - 1) / (N : ℝ)) * EC + indeA mc N Z +
          kernelPairing (vlasovMeasure f 0) (qKernelD D N s t t')
            (regularisedPulledBackKernel 2 χ a f D.Φ s) / (N : ℝ) := by
        field_simp
        ring


end RieszChaos.ProofsB.E4Inc

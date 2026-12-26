module

public import RieszChaos.ProofsB.E4Disc.TransportSupport

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Disc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E4Inc

variable {X : Type*} [MeasurableSpace X]
variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}


lemma sum_fin_fin_inv_sq_mul {N : ℕ} (hN : 0 < N) (x : ℝ≥0∞) :
    (∑ _i : Fin N, ∑ _k : Fin N,
        ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) * x) = x := by
  let cN : ℝ≥0∞ := ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2)
  have hsum : (∑ _i : Fin N, ∑ _k : Fin N, cN * x) =
      (N : ℝ≥0∞) * ((N : ℝ≥0∞) * (cN * x)) := by
    simp [Finset.sum_const, Finset.card_univ]
  rw [hsum]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hN)
  have hNenn : (N : ℝ≥0∞) * (N : ℝ≥0∞) = ENNReal.ofReal ((N : ℝ) ^ 2) := by
    rw [← ENNReal.ofReal_natCast]
    rw [← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    congr 1
    ring
  have hcN : cN * ENNReal.ofReal ((N : ℝ) ^ 2) = 1 := by
    dsimp [cN]
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    have : ((N : ℝ)⁻¹) ^ 2 * (N : ℝ) ^ 2 = 1 := by
      rw [inv_pow]
      field_simp
    rw [this, ENNReal.ofReal_one]
  calc (N : ℝ≥0∞) * ((N : ℝ≥0∞) * (cN * x))
      = ((N : ℝ≥0∞) * (N : ℝ≥0∞)) * (cN * x) := by rw [mul_assoc]
    _ = ENNReal.ofReal ((N : ℝ) ^ 2) * (cN * x) := by rw [hNenn]
    _ = (cN * ENNReal.ofReal ((N : ℝ) ^ 2)) * x := by
        rw [mul_left_comm, mul_assoc]
    _ = 1 * x := by rw [hcN]
    _ = x := one_mul x

/-- Finite-sum assembly of the weighted terminal-supremum chaining bound: the
normalised triple sum of a centred drift gradient against an `L¹` force kernel
has terminal-supremum integral bounded by `√N · AL · A · D` with the `N⁻²`
normalisation recovering exactly one factor of the bound. -/
theorem lintegral_triple_sup_le {N : ℕ} (hN : 3 ≤ N)
    {μ : Measure X} [IsProbabilityMeasure μ] {L s A d AL Dd Mg : ℝ}
    (hL : 0 < L) (hd : 0 < d) (hA : 0 ≤ A)
    (g : ℝ → X → X → Pos)
    (hg_meas : ∀ t, Measurable (Function.uncurry (g t)))
    (hg_cont : ∀ x y, ContinuousOn (fun t => g t x y) (Set.Icc s (s + L)))
    (hg_zero : ∀ x y, g s x y = 0)
    (hMg0 : 0 ≤ Mg) (hg_bd : ∀ t x y, ‖g t x y‖ ≤ Mg)
    (hcent : ∀ t x, ∫ y, g t x y ∂μ = 0)
    (hinc : ∀ t t', s ≤ t → t ≤ t' → t' ≤ s + L →
      ∫ x, ∫ y, ‖g t' x y - g t x y‖ ^ 2 ∂μ ∂μ ≤
        (A * min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt d)) ^ 2)
    (h : X → X → ℝ) (hh : Measurable (Function.uncurry h))
    (hh_nonneg : ∀ x y, 0 ≤ h x y)
    (hAL0 : 0 ≤ AL)
    (hslice_int : ∀ x, Integrable (fun y => h x y) μ)
    (hrow : ∀ x, ∫ y, h x y ∂μ ≤ AL)
    (hD : ∀ K : ℕ,
      (∑ n ∈ Finset.range K,
        Real.sqrt (2 * (2 : ℝ) ^ n) *
          min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d)) ≤ Dd) :
    (∫⁻ W : Fin N → X,
        ∑ i : Fin N, ∑ k : Fin N,
          if k ≠ i then
            ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) *
              (sSup (Set.range fun t : Set.Icc s (s + L) =>
                ENNReal.ofReal
                  ‖∑ j ∈ (Finset.univ.erase i).erase k, g t.1 (W i) (W j)‖)) *
              ENNReal.ofReal (h (W i) (W k))
          else 0
        ∂(Measure.pi fun _ : Fin N => μ))
      ≤ ENNReal.ofReal (Real.sqrt (N : ℝ) * AL * (A * Dd)) := by
  classical
  let ν : Measure (Fin N → X) := Measure.pi fun _ : Fin N => μ
  haveI hν : IsProbabilityMeasure ν := by infer_instance
  let cN : ℝ≥0∞ := ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2)
  let E : Fin N → Fin N → (Fin N → X) → ℝ≥0∞ := fun i k W =>
    sSup (Set.range fun t : Set.Icc s (s + L) =>
      ENNReal.ofReal
        ‖∑ j ∈ (Finset.univ.erase i).erase k, g t.1 (W i) (W j)‖)
  let G : Fin N → Fin N → (Fin N → X) → ℝ≥0∞ := fun i k W =>
    ENNReal.ofReal (h (W i) (W k))
  let term : Fin N → Fin N → (Fin N → X) → ℝ≥0∞ := fun i k W =>
    cN * E i k W * G i k W
  let B : (Fin N → X) → ℝ≥0∞ := fun W =>
    ∑ i : Fin N, ∑ k : Fin N, if k ≠ i then term i k W else 0
  have hEmeas : ∀ i k : Fin N, Measurable (E i k) := by
    intro i k
    exact measurable_terminalSup_norm_sum (s := s) (L := L) g hg_meas hg_cont (i := i) (k := k)
  have hGmeas : ∀ i k : Fin N, Measurable (G i k) := by
    intro i k
    have hp : Measurable (fun W : Fin N → X => ((W i, W k) : X × X)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply k)
    exact ENNReal.measurable_ofReal.comp (hh.comp hp)
  have hterm_meas : ∀ i k : Fin N, Measurable (term i k) := by
    intro i k
    exact (measurable_const.mul (hEmeas i k)).mul (hGmeas i k)
  have hIfMeas : ∀ i k : Fin N,
      Measurable (fun W : Fin N → X => if k ≠ i then term i k W else 0) := by
    intro i k
    by_cases hki : k ≠ i
    · have hEq : (fun W : Fin N → X => if k ≠ i then term i k W else 0) = term i k := by
        funext W
        rw [ite_eq_left hki]
      rw [hEq]
      exact hterm_meas i k
    · have hEq : (fun W : Fin N → X => if k ≠ i then term i k W else 0) =
          fun _ => (0 : ℝ≥0∞) := by
        funext W
        rw [ite_eq_right hki]
      rw [hEq]
      exact measurable_const
  have hterm_le : ∀ i k : Fin N,
      (∫⁻ W : Fin N → X, if k ≠ i then term i k W else 0 ∂ν) ≤
        cN * ENNReal.ofReal (Real.sqrt (N : ℝ) * AL * (A * Dd)) := by
    intro i k
    by_cases hki : k ≠ i
    · have hEq : (fun W : Fin N → X => if k ≠ i then term i k W else 0) =
          fun W => cN * (E i k W * G i k W) := by
        funext W
        rw [ite_eq_left hki]
        dsimp [term]
        rw [mul_assoc]
      rw [hEq]
      have hEGm : Measurable (fun W : Fin N → X => E i k W * G i k W) :=
        (hEmeas i k).mul (hGmeas i k)
      rw [lintegral_const_mul cN hEGm]
      have hbound := weighted_terminalSup_le' (N := N) hN (μ := μ) hL hd hA
        g hg_meas hg_cont hg_zero hMg0 hg_bd hcent hinc h hh hh_nonneg hAL0
        hslice_int hrow (Ne.symm hki) Dd hD
      exact mul_le_mul_right hbound cN
    · have hEq : (fun W : Fin N → X => if k ≠ i then term i k W else 0) =
          fun _ => (0 : ℝ≥0∞) := by
        funext W
        rw [ite_eq_right hki]
      rw [hEq]
      simp only [lintegral_zero]
      exact bot_le
  have hBeq : (∫⁻ W : Fin N → X, B W ∂ν) =
      ∑ i : Fin N, ∑ k : Fin N,
        ∫⁻ W : Fin N → X, (if k ≠ i then term i k W else 0) ∂ν := by
    dsimp [B]
    rw [lintegral_finset_sum_of_measurable Finset.univ
      (fun i W => ∑ k : Fin N, if k ≠ i then term i k W else 0)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [lintegral_finset_sum_of_measurable Finset.univ
        (fun k W => if k ≠ i then term i k W else 0)]
      intro k _
      exact hIfMeas i k
    · intro i _
      exact Finset.measurable_sum Finset.univ (fun k _ => hIfMeas i k)
  have hsum_le : (∫⁻ W : Fin N → X, B W ∂ν) ≤
      ∑ i : Fin N, ∑ k : Fin N,
        cN * ENNReal.ofReal (Real.sqrt (N : ℝ) * AL * (A * Dd)) := by
    rw [hBeq]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
    exact hterm_le i k
  have hcollapse : (∑ _i : Fin N, ∑ _k : Fin N,
        cN * ENNReal.ofReal (Real.sqrt (N : ℝ) * AL * (A * Dd))) =
      ENNReal.ofReal (Real.sqrt (N : ℝ) * AL * (A * Dd)) := by
    have hNpos : 0 < N := by omega
    exact sum_fin_fin_inv_sq_mul hNpos _
  have hfinal : (∫⁻ W : Fin N → X, B W ∂ν) ≤
      ENNReal.ofReal (Real.sqrt (N : ℝ) * AL * (A * Dd)) := by
    calc (∫⁻ W : Fin N → X, B W ∂ν)
        ≤ ∑ i : Fin N, ∑ k : Fin N,
            cN * ENNReal.ofReal (Real.sqrt (N : ℝ) * AL * (A * Dd)) := hsum_le
      _ = ENNReal.ofReal (Real.sqrt (N : ℝ) * AL * (A * Dd)) := hcollapse
  simpa only [B, term, E, G, cN, ν] using hfinal

lemma ofReal_forceRepeatedPairSum_le {N : ℕ} (W : Config N)
    (g L : Phase → Phase → Pos) {Mg : ℝ} (hMg0 : 0 ≤ Mg)
    (hMg : ∀ x y, ‖g x y‖ ≤ Mg) :
    ENNReal.ofReal |forceRepeatedPairSum g L N W| ≤
      ENNReal.ofReal (Mg * ((N : ℝ)⁻¹) ^ 2 *
        ∑ i : Fin N, ∑ j : Fin N,
          if i ≠ j then ‖L (W i) (W j)‖ else 0) :=
  ENNReal.ofReal_le_ofReal (abs_forceRepeatedPairSum_le W g L hMg0 hMg)

/-- Pointwise ENNReal bound of the normalised triple sum by the finite sum of
weighted terminal suprema of the centred inner sums. -/
lemma ofReal_tripleDotSum_le_sup_sum {N : ℕ} {s T : ℝ}
    (g : ℝ → Phase → Phase → Pos) (L : Phase → Phase → Pos) (W : Config N)
    (t : Set.Icc s T) :
    ENNReal.ofReal |tripleDotSum (g t.1) L N W| ≤
      ∑ i : Fin N, ∑ k : Fin N,
        if k ≠ i then
          ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) *
            (sSup (Set.range fun u : Set.Icc s T =>
              ENNReal.ofReal
                ‖∑ j ∈ (Finset.univ.erase i).erase k, g u.1 (W i) (W j)‖)) *
            ENNReal.ofReal (‖L (W i) (W k)‖)
        else 0 := by
  classical
  let c : ℝ := ((N : ℝ)⁻¹) ^ 2
  have hc0 : 0 ≤ c := sq_nonneg _
  let cN : ℝ≥0∞ := ENNReal.ofReal c
  let E : Fin N → Fin N → ℝ≥0∞ := fun i k =>
    sSup (Set.range fun u : Set.Icc s T =>
      ENNReal.ofReal
        ‖∑ j ∈ (Finset.univ.erase i).erase k, g u.1 (W i) (W j)‖)
  let Sreal : ℝ := ∑ i : Fin N, ∑ k : Fin N,
    if k ≠ i then
      ‖∑ j ∈ (Finset.univ.erase i).erase k, g t.1 (W i) (W j)‖ *
        ‖L (W i) (W k)‖
    else 0
  have hSnonneg_term : ∀ i k : Fin N,
      0 ≤ (if k ≠ i then
        ‖∑ j ∈ (Finset.univ.erase i).erase k, g t.1 (W i) (W j)‖ *
          ‖L (W i) (W k)‖
      else 0) := by
    intro i k
    by_cases hki : k ≠ i
    · rw [ite_eq_left hki]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · rw [ite_eq_right hki]
  have hSnonneg : 0 ≤ Sreal := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hSnonneg_term i k
  have habs := tripleDotSum_abs_le (g t.1) L N W
  have h1 : ENNReal.ofReal |tripleDotSum (g t.1) L N W| ≤
      ENNReal.ofReal (c * Sreal) := by
    apply ENNReal.ofReal_le_ofReal
    simpa [Sreal, c] using habs
  have hofS : ENNReal.ofReal Sreal =
      ∑ i : Fin N, ∑ k : Fin N,
        if k ≠ i then
          ENNReal.ofReal
            (‖∑ j ∈ (Finset.univ.erase i).erase k, g t.1 (W i) (W j)‖ *
              ‖L (W i) (W k)‖)
        else 0 := by
    dsimp [Sreal]
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hki : k ≠ i
        · rw [ite_eq_left hki, ite_eq_left hki]
        · rw [ite_eq_right hki, ite_eq_right hki]
          simp
      · intro k _
        exact hSnonneg_term i k
    · intro i _
      exact Finset.sum_nonneg fun k _ => hSnonneg_term i k
  have hsum_le : ENNReal.ofReal Sreal ≤
      ∑ i : Fin N, ∑ k : Fin N,
        if k ≠ i then E i k * ENNReal.ofReal (‖L (W i) (W k)‖) else 0 := by
    rw [hofS]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
    by_cases hki : k ≠ i
    · rw [ite_eq_left hki, ite_eq_left hki]
      rw [ENNReal.ofReal_mul (norm_nonneg _)]
      have hsup : ENNReal.ofReal
            ‖∑ j ∈ (Finset.univ.erase i).erase k, g t.1 (W i) (W j)‖ ≤ E i k := by
        refine le_sSup ?_
        exact ⟨⟨t.1, t.2⟩, rfl⟩
      exact mul_le_mul_left hsup _
    · rw [ite_eq_right hki, ite_eq_right hki]
  have h2 : ENNReal.ofReal (c * Sreal) ≤
      ∑ i : Fin N, ∑ k : Fin N,
        if k ≠ i then cN * E i k * ENNReal.ofReal (‖L (W i) (W k)‖) else 0 := by
    rw [ENNReal.ofReal_mul hc0]
    have hmul := mul_le_mul_right hsum_le cN
    calc cN * ENNReal.ofReal Sreal
        ≤ cN * ∑ i : Fin N, ∑ k : Fin N,
            if k ≠ i then E i k * ENNReal.ofReal (‖L (W i) (W k)‖) else 0 := hmul
      _ = ∑ i : Fin N, ∑ k : Fin N,
            if k ≠ i then cN * E i k * ENNReal.ofReal (‖L (W i) (W k)‖) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hki : k ≠ i
          · rw [ite_eq_left hki, ite_eq_left hki, mul_assoc]
          · rw [ite_eq_right hki, ite_eq_right hki, mul_zero]
  exact le_trans h1 h2


/-- The discarded transport term vanishes at `s = t = T` on free
configurations: the physical backward pair kernel is zero on the diagonal
family `Pkernel N T T`. -/
lemma exactCoulombDiscTransportTerm_self_eq_zero
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    {Z : Config N} (hZ : IsCollisionFree Z) :
    exactCoulombDiscTransportTerm D T N T T Z = 0 := by
  have hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero D.base.limiting D.base.hT0
  have hTmem : T ∈ softTimeInterval T0 := ⟨le_of_lt hTpos, hT⟩
  rw [exactCoulombDiscTransportTerm_eq_forceTermOf (s := T) (t := T)
    D hN hTpos hT ⟨le_of_lt hTpos, le_rfl⟩ hTmem hZ]
  have hPzero : (fun z z' : Phase => exactCoulombPhysicalKernel D N T T z z') =
      fun _ _ => (0 : ℝ) := by
    funext z z'
    unfold exactCoulombPhysicalKernel
    exact ec_Pkernel_diagonal_zero D hN hTmem (D.Φ 0 T z) (D.Φ 0 T z')
  rw [hPzero]
  unfold forceTermOf
  simp [pairKernelVelocityDerivFirst, pairKernelVelocityDerivSecond,
    phaseVelocityTangent]

/-- Almost-everywhere vanishing of the terminal transport supremum at the
degenerate left endpoint `s = T`. -/
lemma exactCoulombDiscTransportInnerSup_self_zero
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 3 ≤ N)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∀ᵐ Z ∂(productLaw f T N),
      exactCoulombDiscTransportInnerSup D T N T Z = 0 := by
  have hTmem : T ∈ softTimeInterval T0 := ⟨le_of_lt hTpos, hT⟩
  filter_upwards [ae_isCollisionFree_productLaw D (s := T) hTmem N] with Z hZ
  have hterm0 := exactCoulombDiscTransportTerm_self_eq_zero D (by omega) hTpos hT hZ
  unfold exactCoulombDiscTransportInnerSup
  have hrange : (Set.range fun t : Set.Icc T T =>
      ENNReal.ofReal |exactCoulombDiscTransportTerm D T N T t.1 Z|) = {0} := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      have ht : t.1 = T := le_antisymm t.2.2 t.2.1
      simp [ht, hterm0]
    · intro hy
      simp only [Set.mem_singleton_iff] at hy
      subst hy
      refine ⟨⟨T, le_rfl, le_rfl⟩, ?_⟩
      simp [hterm0]
  rw [hrange]
  simp

end RieszChaos.ProofsB.E4Disc

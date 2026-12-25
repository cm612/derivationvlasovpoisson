module

public import RieszChaos.ProofsB.GaussianSeparationReduction
public import RieszChaos.ProofsB.Target1
public import RieszChaos.ProofsB.TailLocalization
public import RieszChaos.Proofs.BeMomentsPair
public import RieszChaos.ProofsB.RadialKernelMoment
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import RieszChaos.ProofsB.M3BackwardIdentity

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {T : ℝ} {f : ℝ → Phase → ℝ}

lemma m3_rieszPotential_two_eq_kernel (x : Pos) :
    rieszPotential 2 x = ‖rieszKernel 2 x‖ ^ (1 / 2 : ℝ) := by
  have hnorm := RieszChaos.M15.norm_rieszKernel_two x
  rw [hnorm]
  unfold rieszPotential
  rw [← Real.rpow_mul (norm_nonneg x) (-2) (1 / 2 : ℝ)]
  norm_num

lemma m3_pairPotential_measurable :
    Measurable (fun q : Phase × Phase =>
      rieszPotential 2 (position q.1 - position q.2)) := by
  have hpos : Continuous (fun q : Phase × Phase => position q.1 - position q.2) := by
    have h1 : Continuous (fun q : Phase × Phase => position q.1) :=
      continuous_fst.comp continuous_fst
    have h2 : Continuous (fun q : Phase × Phase => position q.2) :=
      continuous_fst.comp continuous_snd
    exact h1.sub h2
  have hK : Measurable (fun q : Phase × Phase =>
      ‖rieszKernel 2 (position q.1 - position q.2)‖) :=
    ((RieszChaos.Proofs.pr_rieszKernel_measurable 2).comp hpos.measurable).norm
  have hpow : Measurable (fun q : Phase × Phase =>
      ‖rieszKernel 2 (position q.1 - position q.2)‖ ^ (1 / 2 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).measurable.comp hK
  have hfun : (fun q : Phase × Phase =>
      rieszPotential 2 (position q.1 - position q.2)) =
      fun q : Phase × Phase =>
        ‖rieszKernel 2 (position q.1 - position q.2)‖ ^ (1 / 2 : ℝ) := by
    funext q
    exact m3_rieszPotential_two_eq_kernel _
  rw [hfun]
  exact hpow

lemma m3_pairPotential_data (hbase : PathLossProfile T f) :
    ∃ Cpot : ℝ, 0 ≤ Cpot ∧
      Integrable (fun q : Phase × Phase =>
        rieszPotential 2 (position q.1 - position q.2))
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ∧
      (∫ q : Phase × Phase,
        rieszPotential 2 (position q.1 - position q.2)
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) ≤ Cpot := by
  obtain ⟨Ck, hCk0, hCk⟩ := kernel_position_integrable_bound hbase
    (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  let μ : Measure Phase := vlasovMeasure f 0
  haveI hprobμ : IsProbabilityMeasure μ := m3_probabilityMeasure_vlasov_zero hbase
  haveI hfinμ : IsFiniteMeasure μ :=
    ⟨by rw [hprobμ.measure_univ]; simp⟩
  let G : Phase × Phase → ℝ := fun q =>
    rieszPotential 2 (position q.1 - position q.2)
  have hG_eq : ∀ q : Phase × Phase,
      G q = ‖rieszKernel 2 (position q.1 - position q.2)‖ ^ (1 / 2 : ℝ) :=
    fun q => m3_rieszPotential_two_eq_kernel _
  have hG_meas : Measurable G := m3_pairPotential_measurable
  have hG_sec : ∀ z : Phase, Integrable (fun z' : Phase => G (z, z')) μ := by
    intro z
    have h := (hCk 0 (m3_mem_profile_zero hbase) (position z)).1
    refine h.congr (Filter.Eventually.of_forall fun z' => ?_)
    show ‖rieszKernel 2 (position z - position z')‖ ^ (1 / 2 : ℝ) = G (z, z')
    rw [hG_eq]
  have hG_int : Integrable G (μ.prod μ) := by
    refine (integrable_prod_iff hG_meas.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards with z
      exact hG_sec z
    · have hmeas_int : AEStronglyMeasurable
          (fun z : Phase => ∫ z' : Phase, ‖G (z, z')‖ ∂μ) μ :=
        (hG_meas.aestronglyMeasurable.norm).integral_prod_right'
      have hbound : ∀ z : Phase, ∫ z' : Phase, ‖G (z, z')‖ ∂μ ≤ Ck := by
        intro z
        have hfun : (fun z' : Phase => ‖G (z, z')‖) =
            fun z' : Phase => ‖rieszKernel 2 (position z - position z')‖ ^ (1 / 2 : ℝ) := by
          funext z'
          rw [hG_eq (z, z'), Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        rw [hfun]
        exact (hCk 0 (m3_mem_profile_zero hbase) (position z)).2
      refine Integrable.mono' (integrable_const Ck) hmeas_int ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z' => norm_nonneg _)]
      exact hbound z
  have hG_bound : ∫ q : Phase × Phase, G q ∂(μ.prod μ) ≤ Ck := by
    rw [integral_prod _ hG_int]
    have hinner_int : Integrable (fun z : Phase => ∫ z' : Phase, G (z, z') ∂μ) μ :=
      hG_int.integral_prod_left
    have hinner_le : ∀ z : Phase, (∫ z' : Phase, G (z, z') ∂μ) ≤ Ck := by
      intro z
      have hfun : (fun z' : Phase => G (z, z')) =
          fun z' : Phase => ‖rieszKernel 2 (position z - position z')‖ ^ (1 / 2 : ℝ) := by
        funext z'
        exact hG_eq (z, z')
      rw [hfun]
      exact (hCk 0 (m3_mem_profile_zero hbase) (position z)).2
    calc ∫ z : Phase, (∫ z' : Phase, G (z, z') ∂μ) ∂μ
        ≤ ∫ _z : Phase, Ck ∂μ := by
          refine integral_mono hinner_int (integrable_const Ck) hinner_le
      _ = Ck := by
          rw [integral_const, smul_eq_mul, Measure.real_def, hprobμ.measure_univ]
          simp
  exact ⟨Ck, hCk0, hG_int, hG_bound⟩

lemma m3_isProbabilityMeasure_initialProductLaw_zero
    (hbase : PathLossProfile T f) (N : ℕ) :
    IsProbabilityMeasure (initialProductLaw (f 0) N) := by
  have hprob : IsProbabilityMeasure (oneParticleMeasure (f 0)) :=
    m3_probabilityMeasure_vlasov_zero hbase
  exact isProbabilityMeasure_initialProductLaw hprob

lemma m3_kinetic_data (hbase : PathLossProfile T f) :
    ∃ Ckin : ℝ, 0 ≤ Ckin ∧ ∀ N : ℕ,
      Integrable (fun Z : Config N =>
        (1 / 2 : ℝ) * ∑ i : Fin N, ‖configVelocity Z i‖ ^ 2)
        (initialProductLaw (f 0) N) ∧
      (∫ Z : Config N,
        (1 / 2 : ℝ) * ∑ i : Fin N, ‖configVelocity Z i‖ ^ 2
        ∂(initialProductLaw (f 0) N)) ≤ Ckin * (N : ℝ) := by
  obtain ⟨M2, hM20, hM2⟩ := pl_jb_pow_moment hbase 2
  refine ⟨M2 / 2, by positivity, fun N => ?_⟩
  let μN : Measure (Config N) := initialProductLaw (f 0) N
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := m3_mem_profile_zero hbase
  have hcont_i : ∀ i : Fin N, Continuous (fun Z : Config N =>
      ‖configVelocity Z i‖ ^ 2) := by
    intro i
    change Continuous (fun Z : Config N => ‖(Z i).2‖ ^ 2)
    exact ((continuous_snd.comp (continuous_apply i)).norm.pow 2)
  have hbound_pt : ∀ i : Fin N, ∀ Z : Config N,
      ‖configVelocity Z i‖ ^ 2 ≤ japaneseBracket (Z i) ^ 2 := by
    intro i Z
    have h1 : ‖configVelocity Z i‖ ^ 2 ≤ phaseNormSq (Z i) := by
      unfold phaseNormSq
      change ‖(Z i).2‖ ^ 2 ≤ ‖(Z i).1‖ ^ 2 + ‖(Z i).2‖ ^ 2
      linarith [sq_nonneg ‖(Z i).1‖]
    have h2 : phaseNormSq (Z i) ≤ japaneseBracket (Z i) ^ 2 := by
      rw [japaneseBracket_sq]
      linarith
    exact h1.trans h2
  have hvel_int : ∀ i : Fin N, Integrable (fun Z : Config N =>
      ‖configVelocity Z i‖ ^ 2) μN := by
    intro i
    have hjb : Integrable (fun Z : Config N =>
        japaneseBracket (Z i) ^ 2) μN :=
      productLaw_integrable_jb_pow_eval hbase h0 N i 2
    refine Integrable.mono' hjb (hcont_i i).aestronglyMeasurable ?_
    filter_upwards with Z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbound_pt i Z
  have hvel_le : ∀ i : Fin N,
      (∫ Z : Config N, ‖configVelocity Z i‖ ^ 2 ∂μN) ≤ M2 := by
    intro i
    have hjb : Integrable (fun Z : Config N =>
        japaneseBracket (Z i) ^ 2) μN :=
      productLaw_integrable_jb_pow_eval hbase h0 N i 2
    have hmono := integral_mono (hvel_int i) hjb (fun Z => hbound_pt i Z)
    have hjb_eq : (∫ Z : Config N, japaneseBracket (Z i) ^ 2 ∂μN) =
        ∫ z : Phase, japaneseBracket z ^ 2 ∂(vlasovMeasure f 0) := by
      simpa [μN, initialProductLaw, productLaw, productMeasure] using
        productLaw_integral_jb_pow_eval hbase h0 N i 2
    rw [hjb_eq] at hmono
    exact hmono.trans (hM2 0 h0)
  have hsum_int : Integrable (fun Z : Config N =>
      ∑ i : Fin N, ‖configVelocity Z i‖ ^ 2) μN :=
    integrable_finsetSum Finset.univ (fun i _ => hvel_int i)
  have hsum_le : (∫ Z : Config N,
      ∑ i : Fin N, ‖configVelocity Z i‖ ^ 2 ∂μN) ≤ (N : ℝ) * M2 := by
    rw [integral_finsetSum Finset.univ (fun i _ => hvel_int i)]
    calc ∑ i : Fin N, (∫ Z : Config N, ‖configVelocity Z i‖ ^ 2 ∂μN)
        ≤ ∑ _i : Fin N, M2 := Finset.sum_le_sum fun i _ => hvel_le i
      _ = (N : ℝ) * M2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  refine ⟨?_, ?_⟩
  · exact hsum_int.const_mul (1 / 2 : ℝ)
  · rw [integral_const_mul]
    calc (1 / 2 : ℝ) * (∫ Z : Config N,
          ∑ i : Fin N, ‖configVelocity Z i‖ ^ 2 ∂μN)
        ≤ (1 / 2 : ℝ) * ((N : ℝ) * M2) :=
          mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ = (M2 / 2) * (N : ℝ) := by ring

lemma m3_potential_data (hbase : PathLossProfile T f) :
    ∃ Cpot : ℝ, 0 ≤ Cpot ∧ ∀ N : ℕ, 2 ≤ N →
      Integrable (fun Z : Config N =>
        (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          rieszPotential 2 (configPosition Z i - configPosition Z j))
        (initialProductLaw (f 0) N) ∧
      (∫ Z : Config N,
        (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          rieszPotential 2 (configPosition Z i - configPosition Z j)
        ∂(initialProductLaw (f 0) N)) ≤ Cpot * (N : ℝ) := by
  obtain ⟨Cpot, hCpot0, hG_int, hG_bound⟩ := m3_pairPotential_data hbase
  let μ1 : Measure Phase := oneParticleMeasure (f 0)
  have hprob1 : IsProbabilityMeasure μ1 :=
    m3_probabilityMeasure_vlasov_zero hbase
  let G : Phase × Phase → ℝ := fun q =>
    rieszPotential 2 (position q.1 - position q.2)
  have hG_meas : Measurable G := m3_pairPotential_measurable
  have hG_int1 : Integrable G (μ1.prod μ1) := by
    simpa [μ1, vlasovMeasure, oneParticleMeasure] using hG_int
  have hG_bound1 : (∫ q : Phase × Phase, G q ∂(μ1.prod μ1)) ≤ Cpot := by
    simpa [μ1, vlasovMeasure, oneParticleMeasure] using hG_bound
  refine ⟨Cpot, hCpot0, fun N hN => ?_⟩
  let μN : Measure (Config N) := initialProductLaw (f 0) N
  haveI hprobN : IsProbabilityMeasure μN :=
    m3_isProbabilityMeasure_initialProductLaw_zero hbase N
  have hpair_int : ∀ i j : Fin N, i ≠ j →
      Integrable (fun Z : Config N => G (Z i, Z j)) μN := by
    intro i j hij
    have h := be_integrable_pair (μ := μ1) hij hG_meas hG_int1
    simpa [μN, initialProductLaw, productMeasure, μ1] using h
  have hpair_ll : ∀ i j : Fin N, i ≠ j →
      (∫ Z : Config N, G (Z i, Z j) ∂μN) =
        ∫ q : Phase × Phase, G q ∂(μ1.prod μ1) := by
    intro i j hij
    have h := be_integral_pair (μ := μ1) hij hG_meas
    simpa [μN, initialProductLaw, productMeasure, μ1] using h
  let term : Fin N → Fin N → Config N → ℝ := fun i j Z => G (Z i, Z j)
  have hinner_int : ∀ i : Fin N, Integrable (fun Z : Config N =>
      ∑ j ∈ Finset.univ.erase i, term i j Z) μN := by
    intro i
    refine integrable_finsetSum (Finset.univ.erase i) ?_
    intro j hj
    exact hpair_int i j (by
      have := (Finset.mem_erase.mp hj).1
      exact fun h => this h.symm)
  have hPraw_int : Integrable (fun Z : Config N =>
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, term i j Z) μN :=
    integrable_finsetSum Finset.univ (fun i _ => hinner_int i)
  have hPraw_le : (∫ Z : Config N,
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, term i j Z ∂μN) ≤
        (N : ℝ) * ((N : ℝ) - 1) * Cpot := by
    rw [integral_finsetSum Finset.univ (fun i _ => hinner_int i)]
    have hstep : ∀ i : Fin N,
        (∫ Z : Config N, ∑ j ∈ Finset.univ.erase i, term i j Z ∂μN) ≤
          ((N : ℝ) - 1) * Cpot := by
      intro i
      rw [integral_finsetSum (Finset.univ.erase i) (fun j hj =>
        hpair_int i j (by
          have := (Finset.mem_erase.mp hj).1
          exact fun h => this h.symm))]
      calc ∑ j ∈ Finset.univ.erase i,
            (∫ Z : Config N, term i j Z ∂μN)
          ≤ ∑ _j ∈ Finset.univ.erase i, Cpot := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [hpair_ll i j (by
              have := (Finset.mem_erase.mp hj).1
              exact fun h => this h.symm)]
            exact hG_bound1
        _ = ((N : ℝ) - 1) * Cpot := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : (Finset.univ.erase i).card = N - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
              simp
            rw [hcard]
            have hNm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ N)]
              simp
            rw [hNm1]
    calc ∑ i : Fin N,
          (∫ Z : Config N, ∑ j ∈ Finset.univ.erase i, term i j Z ∂μN)
        ≤ ∑ _i : Fin N, (((N : ℝ) - 1) * Cpot) :=
          Finset.sum_le_sum fun i _ => hstep i
      _ = (N : ℝ) * (((N : ℝ) - 1) * Cpot) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (N : ℝ) * ((N : ℝ) - 1) * Cpot := by ring
  refine ⟨?_, ?_⟩
  · exact hPraw_int.const_mul ((2 * (N : ℝ))⁻¹)
  · rw [integral_const_mul]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hcoef : (2 * (N : ℝ))⁻¹ * ((N : ℝ) * ((N : ℝ) - 1)) ≤ (N : ℝ) := by
      have h2Npos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
      rw [inv_mul_le_iff₀ h2Npos]
      nlinarith [hNpos]
    calc (2 * (N : ℝ))⁻¹ * (∫ Z : Config N,
          ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, term i j Z ∂μN)
        ≤ (2 * (N : ℝ))⁻¹ * ((N : ℝ) * ((N : ℝ) - 1) * Cpot) :=
          mul_le_mul_of_nonneg_left hPraw_le (by positivity)
      _ = ((2 * (N : ℝ))⁻¹ * ((N : ℝ) * ((N : ℝ) - 1))) * Cpot := by ring
      _ ≤ (N : ℝ) * Cpot := mul_le_mul_of_nonneg_right hcoef hCpot0
      _ = Cpot * (N : ℝ) := by ring

lemma m3_energy_expectation (hbase : PathLossProfile T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
      Integrable (fun Z : Config N => rieszEnergy 2 N Z)
        (initialProductLaw (f 0) N) ∧
      (∫ Z : Config N, rieszEnergy 2 N Z ∂(initialProductLaw (f 0) N)) ≤
        C * (N : ℝ) := by
  obtain ⟨Ckin, hCkin0, hkin⟩ := m3_kinetic_data hbase
  obtain ⟨Cpot, hCpot0, hpot⟩ := m3_potential_data hbase
  refine ⟨Ckin + Cpot, add_nonneg hCkin0 hCpot0, fun N hN => ?_⟩
  obtain ⟨hkin_int, hkin_le⟩ := hkin N
  obtain ⟨hpot_int, hpot_le⟩ := hpot N hN
  have hdef : (fun Z : Config N => rieszEnergy 2 N Z) =
      fun Z : Config N =>
        (1 / 2 : ℝ) * ∑ i : Fin N, ‖configVelocity Z i‖ ^ 2 +
          (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
            rieszPotential 2 (configPosition Z i - configPosition Z j) := by
    funext Z
    rfl
  have hEint : Integrable (fun Z : Config N => rieszEnergy 2 N Z)
      (initialProductLaw (f 0) N) := by
    rw [hdef]
    exact hkin_int.add hpot_int
  refine ⟨hEint, ?_⟩
  rw [hdef]
  have hsum_int := hkin_int.add hpot_int
  rw [integral_add hkin_int hpot_int]
  have hbound := add_le_add hkin_le hpot_le
  calc (∫ Z : Config N,
        (1 / 2 : ℝ) * ∑ i : Fin N, ‖configVelocity Z i‖ ^ 2
        ∂(initialProductLaw (f 0) N)) +
      (∫ Z : Config N,
        (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          rieszPotential 2 (configPosition Z i - configPosition Z j)
        ∂(initialProductLaw (f 0) N))
      ≤ Ckin * (N : ℝ) + Cpot * (N : ℝ) := hbound
    _ = (Ckin + Cpot) * (N : ℝ) := by ring

theorem gaussianInitialEnergyTail_of_profile (hbase : PathLossProfile T f) :
    GaussianInitialEnergyTail (f := f) := by
  obtain ⟨C0, hC00, henergy⟩ := m3_energy_expectation hbase
  refine ⟨2 * C0, by positivity, fun N hN => ?_⟩
  let μN : Measure (Config N) := initialProductLaw (f 0) N
  haveI hprobN : IsProbabilityMeasure μN :=
    m3_isProbabilityMeasure_initialProductLaw_zero hbase N
  obtain ⟨hEint, hEle⟩ := henergy N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hεpos : (0 : ℝ) < (N : ℝ) ^ 2 / 2 := by positivity
  have hE_nonneg : 0 ≤ᵐ[μN] fun Z : Config N => rieszEnergy 2 N Z :=
    Eventually.of_forall fun Z => rieszEnergy_nonneg (by norm_num) N Z
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hE_nonneg hEint
    ((N : ℝ) ^ 2 / 2)
  have hsub : {Z0 : Config N | (N : ℝ) ^ 2 / 2 < rieszEnergy 2 N Z0} ⊆
      {Z0 : Config N | (N : ℝ) ^ 2 / 2 ≤ rieszEnergy 2 N Z0} := by
    intro Z0 hZ0
    exact le_of_lt (by simpa using hZ0)
  have hmono : μN.real {Z0 : Config N | (N : ℝ) ^ 2 / 2 < rieszEnergy 2 N Z0} ≤
      μN.real {Z0 : Config N | (N : ℝ) ^ 2 / 2 ≤ rieszEnergy 2 N Z0} :=
    measureReal_mono hsub
  have hmarkov_sw : ((N : ℝ) ^ 2 / 2) *
      μN.real {Z0 : Config N | (N : ℝ) ^ 2 / 2 ≤ rieszEnergy 2 N Z0} ≤
      ∫ Z : Config N, rieszEnergy 2 N Z ∂μN := by
    simpa [mul_comm] using hmarkov
  have hstep : ((N : ℝ) ^ 2 / 2) *
      μN.real {Z0 : Config N | (N : ℝ) ^ 2 / 2 < rieszEnergy 2 N Z0} ≤
      C0 * (N : ℝ) := by
    calc ((N : ℝ) ^ 2 / 2) *
          μN.real {Z0 : Config N | (N : ℝ) ^ 2 / 2 < rieszEnergy 2 N Z0}
        ≤ ((N : ℝ) ^ 2 / 2) *
          μN.real {Z0 : Config N | (N : ℝ) ^ 2 / 2 ≤ rieszEnergy 2 N Z0} :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ ∫ Z : Config N, rieszEnergy 2 N Z ∂μN := hmarkov_sw
      _ ≤ C0 * (N : ℝ) := hEle
  have hdiv : μN.real {Z0 : Config N | (N : ℝ) ^ 2 / 2 < rieszEnergy 2 N Z0} ≤
      (C0 * (N : ℝ)) / ((N : ℝ) ^ 2 / 2) := by
    rw [le_div_iff₀ hεpos]
    calc μN.real {Z0 : Config N | (N : ℝ) ^ 2 / 2 < rieszEnergy 2 N Z0} *
          ((N : ℝ) ^ 2 / 2)
        = ((N : ℝ) ^ 2 / 2) *
            μN.real {Z0 : Config N | (N : ℝ) ^ 2 / 2 < rieszEnergy 2 N Z0} := by ring
      _ ≤ C0 * (N : ℝ) := hstep
  have hcoef : (C0 * (N : ℝ)) / ((N : ℝ) ^ 2 / 2) = (2 * C0) / (N : ℝ) := by
    field_simp [hNpos.ne']
  have hfinal : μN.real {Z0 : Config N | (N : ℝ) ^ 2 / 2 < rieszEnergy 2 N Z0} ≤
      (2 * C0) / (N : ℝ) := by
    simpa [hcoef] using hdiv
  simpa [μN] using hfinal

theorem gaussianSeparationEvent_of_profile (hbase : PathLossProfile T f)
    (tStar : ℝ) :
    GaussianSeparationEvent (f := f) tStar :=
  gaussianSeparationEvent_of_initialEnergyTail hbase tStar
    (gaussianInitialEnergyTail_of_profile hbase)

end RieszChaos.ProofsB

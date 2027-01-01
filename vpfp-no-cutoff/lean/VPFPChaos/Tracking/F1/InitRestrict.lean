module

public import VPFPChaos.Tracking.F1.InitNear
public import VPFPChaos.Tracking.F1.InitFarTail
public import VPFPChaos.Tracking.F1.Existence

/-!
# Block F1: bound on the initial inverse-distance restriction

This file assembles the initial-restriction estimate: under `sampleLaw n fIn W`, the
probability that `max_i N^{-1} ∑_{j ≠ i} |X_i - X_j|^{-1} > M_0` fails is at most `C/N`,
uniformly in the data, the diffusivity and the number of particles.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The extended inverse distance `|x|^{-1}` is measurable. -/
lemma trkF1_invLen_measurable : Measurable (trkF1_invLen) := by
  unfold trkF1_invLen
  have hZ : MeasurableSet {x : Pos | ‖x‖ = 0} :=
    (isClosed_singleton.preimage continuous_norm).measurableSet
  exact Measurable.ite hZ measurable_const
    (ENNReal.measurable_ofReal.comp measurable_norm.inv)

/-- The initial-restriction event is measurable. -/
lemma trkF1_initOK_measurableSet (N : ℕ) (M0 : ℝ) (n : ℕ) :
    MeasurableSet {X : Fin n → Pos | trkF1_initOK N M0 X} := by
  classical
  have hset : {X : Fin n → Pos | trkF1_initOK N M0 X}
      = ⋂ i : Fin n, {X : Fin n → Pos | (N : ℝ≥0∞)⁻¹ *
          ∑ j ∈ Finset.univ.erase i, trkF1_invLen (X i - X j)
            ≤ ENNReal.ofReal M0} := by
    ext X
    simp [trkF1_initOK]
  rw [hset]
  refine MeasurableSet.iInter (fun i : Fin n => ?_)
  have hsum : Measurable (fun X : Fin n → Pos =>
      ∑ j ∈ Finset.univ.erase i, trkF1_invLen (X i - X j)) := by
    refine Finset.measurable_sum _ fun j _ => ?_
    exact trkF1_invLen_measurable.comp
      ((measurable_pi_apply i).sub (measurable_pi_apply j))
  exact measurableSet_le (measurable_const.mul hsum) measurable_const

/-- On the no-near-pair event, failure of the initial restriction at a centre implies
that the real sum of truncated inverse distances exceeds `N M_0`. -/
lemma trkF1_bad_center_sum_gt {N n : ℕ} (hN : 0 < N) {M0 : ℝ} (hM0 : 0 ≤ M0)
    (X : Fin n → Pos) (i : Fin n)
    (hnear : ∀ j ∈ Finset.univ.erase i, (N : ℝ)⁻¹ < ‖X i - X j‖)
    (hbad : ¬ ((N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i,
        trkF1_invLen (X i - X j) ≤ ENNReal.ofReal M0)) :
    (N : ℝ) * M0 < ∑ j ∈ Finset.univ.erase i,
      trkF1_cut N (X i - X j) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let S : ℝ := ∑ j ∈ Finset.univ.erase i, trkF1_cut N (X i - X j)
  have hSnn : ∀ j ∈ Finset.univ.erase i, 0 ≤ trkF1_cut N (X i - X j) :=
    fun j _ => (trkF1_cut_spec N hN).1 _
  have hsum_eq : (∑ j ∈ Finset.univ.erase i, trkF1_invLen (X i - X j))
      = ENNReal.ofReal S := by
    have hcongr : (∑ j ∈ Finset.univ.erase i, trkF1_invLen (X i - X j))
        = ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal (trkF1_cut N (X i - X j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt := hnear j hj
      have hpos : 0 < ‖X i - X j‖ := lt_trans (inv_pos.mpr hNpos) hlt
      have hlt' : (1 : ℝ) / (N : ℝ) < ‖X i - X j‖ := by simpa [one_div] using hlt
      have hcut_eq : trkF1_cut N (X i - X j) = ‖X i - X j‖⁻¹ :=
        (trkF1_cut_spec N hN).2.2.2.1 (X i - X j) hlt'
      unfold trkF1_invLen
      rw [ite_eq_right (ne_of_gt hpos), hcut_eq]
    rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg hSnn]
  have hNinv : (N : ℝ≥0∞)⁻¹ = ENNReal.ofReal (N : ℝ)⁻¹ := by
    have hcast : (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) := (ENNReal.ofReal_natCast N).symm
    rw [hcast, ← ENNReal.ofReal_inv_of_pos hNpos]
  have hmul_eq : (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i,
      trkF1_invLen (X i - X j) = ENNReal.ofReal ((N : ℝ)⁻¹ * S) := by
    rw [hsum_eq, hNinv, ← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le)]
  have hge : M0 < (N : ℝ)⁻¹ * S := by
    by_contra hle
    exact hbad (by rw [hmul_eq]; exact (ENNReal.ofReal_le_ofReal_iff hM0).2 (le_of_not_gt hle))
  have hmul := mul_lt_mul_of_pos_left hge hNpos
  have hS_eq : (N : ℝ) * ((N : ℝ)⁻¹ * S) = S := by
    field_simp [hNpos.ne']
  rwa [hS_eq] at hmul

/-- On the no-near-pair event and given the mean bound `K1` for the truncated kernel,
failure at one centre implies the centred-sum lower bound with threshold `N (M_0 - K_1)`. -/
lemma trkF1_center_bad_subset_far {fIn : Phase → ℝ} {d N : ℕ} (hN : 0 < N) {M0 K1 : ℝ}
    (hM0 : 0 ≤ M0) (hK1 : 0 ≤ K1) (hM0K1 : K1 < M0)
    (i : Fin (d + 1)) (hd : (d : ℝ) ≤ (N : ℝ))
    (X : Fin (d + 1) → Pos)
    (hno : ∀ j ∈ Finset.univ.erase i, (N : ℝ)⁻¹ < ‖X i - X j‖)
    (hbad : ¬ ((N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i,
        trkF1_invLen (X i - X j) ≤ ENNReal.ofReal M0))
    (hc_le : ∀ x : Pos, (∫ y : Pos, trkF1_cut N (x - y)
        ∂(marginalX (initialMeasure fIn))) ≤ K1) :
    (N : ℝ) * (M0 - K1) ≤
      ∑ j ∈ Finset.univ.erase i,
        (trkF1_cut N (X i - X j) - ∫ y : Pos, trkF1_cut N (X i - y)
          ∂(marginalX (initialMeasure fIn))) := by
  classical
  have hgt := trkF1_bad_center_sum_gt hN hM0 X i hno hbad
  let c : ℝ := ∫ y : Pos, trkF1_cut N (X i - y) ∂(marginalX (initialMeasure fIn))
  have hcard : (Finset.univ.erase i).card = d := by
    simp
  have hsum_sub : (∑ j ∈ Finset.univ.erase i,
        (trkF1_cut N (X i - X j) - c))
      = (∑ j ∈ Finset.univ.erase i, trkF1_cut N (X i - X j)) - (d : ℝ) * c := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hsum_sub]
  have hc0 : 0 ≤ c := integral_nonneg fun y => (trkF1_cut_spec N hN).1 _
  have hcle : c ≤ K1 := hc_le _
  have hdc : (d : ℝ) * c ≤ (N : ℝ) * K1 :=
    mul_le_mul hd hcle hc0 (Nat.cast_nonneg N)
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith [hgt, hdc, hN0, hK1, hM0K1]


/-- **Initial restriction estimate** for block F1: the probability that the initial
inverse-distance restriction fails is at most `C/N`, uniformly in the data, diffusivity,
particle number and stopping parameter. -/
theorem trkF1_initRestrict_bound (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ) :
    ∃ M0 C : ℝ, 0 < M0 ∧ 0 < C ∧
      ∀ (b : ℝ), 0 < b →
        ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → 0 ≤ ν → ν ≤ 1 →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          IsData T C0 m κ ν fIn W E γ →
          ∀ (n : ℕ), (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) →
            (n : ℝ) ≤ (N : ℝ) →
            (sampleLaw n fIn W) {ω : Config n × Noise n |
                ¬ trkF1_initOK N M0 (fun i : Fin n => (ω.1 i).1)}
              ≤ ENNReal.ofReal (C / (N : ℝ)) := by
  classical
  obtain ⟨Cρ, hCρ, hρunif⟩ := trkF1_rho_uniform_bound C0 hκ m
  let V : ℝ := volume.real (Metric.ball (0 : Pos) 1)
  have hV : 0 ≤ V := measureReal_nonneg
  let K1 : ℝ := trkF1_cutK1 Cρ m
  let Kfar : ℝ := trkF1_centerKfar Cρ m
  have hK1nn : 0 ≤ K1 := trkF1_cutK1_nonneg hCρ hm
  have hKfarnn : 0 ≤ Kfar := trkF1_centerKfar_nonneg hCρ hm
  let M0 : ℝ := 2 * K1 + 1
  have hM0pos : 0 < M0 := by dsimp [M0]; linarith
  have hM0nn : 0 ≤ M0 := hM0pos.le
  have hM0K1 : K1 < M0 := by dsimp [M0]; linarith
  have hdenpos : 0 < K1 + 1 := by linarith
  let C : ℝ := max 1 (Cρ * V + Kfar / (K1 + 1) ^ 4)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨M0, C, hM0pos, hCpos, ?_⟩
  intro b hb N ν hN hν0 hν1 fIn W E γ hD n hnlo hnhi
  have hfm : Measurable fIn := hD.measurable
  haveI hμprob : IsProbabilityMeasure (initialMeasure fIn) :=
    trkF1_initialMeasure_isProb hD.mass
  haveI hνprob : IsProbabilityMeasure (marginalX (initialMeasure fIn)) :=
    trkF1_marginal_isProb
  haveI hWprob : IsProbabilityMeasure W := hD.wiener.isProbabilityMeasure
  have hρ : ∀ x : Pos, trkF1_rho fIn x ≤
      ENNReal.ofReal (Cρ * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) := by
    intro x
    exact hρunif hD x
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hNne : (N : ℝ) ≠ 0 := hNposR.ne'
  have hnpos : 0 < n := trkF1_n_pos_of_bounds hN hnlo
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hd_le : (d : ℝ) ≤ (N : ℝ) := by
    have hdn : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
    exact hdn.trans hnhi
  let νm : Measure Pos := marginalX (initialMeasure fIn)
  let Pn : Measure (Fin (d + 1) → Pos) := Measure.pi fun _ : Fin (d + 1) => νm
  -- measurable events and transfer from sampleLaw
  let S : Set (Fin (d + 1) → Pos) := {X | ¬ trkF1_initOK N M0 X}
  have hSmeas : MeasurableSet S := (trkF1_initOK_measurableSet N M0 (d + 1)).compl
  have hlaw : (sampleLaw (d + 1) fIn W)
        {ω : Config (d + 1) × Noise (d + 1) |
          ¬ trkF1_initOK N M0 (fun i : Fin (d + 1) => (ω.1 i).1)}
      = Pn S := by
    have h := trkF1_sampleLaw_init_event (n := d + 1) (fIn := fIn) (W := W)
      hD.mass S hSmeas
    have hset1 : {ω : Config (d + 1) × Noise (d + 1) | trkF1_initPos ω ∈ S}
        = {ω : Config (d + 1) × Noise (d + 1) |
            ¬ trkF1_initOK N M0 (fun i : Fin (d + 1) => (ω.1 i).1)} := by
      ext ω
      rfl
    rw [hset1] at h
    simpa [Pn, νm] using h
  rw [hlaw]
  -- moment bounds and the far-tail bound
  obtain ⟨hK1pos, hK4pos, hmom⟩ :=
    trkF1_cut_real_moment_bounds_fixed hfm hCρ hm hρ
  obtain ⟨hKfarnn', hfar_all⟩ := trkF1_pi_center_far_tail hfm hCρ hm hρ
  have hmomK : ∀ (N : ℕ), 0 < N → ∀ x : Pos,
      (∫ y : Pos, trkF1_cut N (x - y) ∂νm) ≤ K1 ∧
      (∫ y : Pos, (trkF1_cut N (x - y)) ^ 2 ∂νm) ≤ K1 ∧
      (∫ y : Pos, (trkF1_cut N (x - y)) ^ 4 ∂νm)
        ≤ trkF1_cutK4 Cρ m * (N : ℝ) := by
    intro N' hN' x
    exact hmom N' hN' x
  have hc_le : ∀ x : Pos, (∫ y : Pos, trkF1_cut N (x - y) ∂νm) ≤ K1 := by
    intro x
    exact (hmomK N hNpos x).1
  -- near-pair bound
  have hnear_bound : Pn {X : Fin (d + 1) → Pos |
      ∃ i j : Fin (d + 1), i ≠ j ∧ ‖X i - X j‖ ≤ (N : ℝ)⁻¹}
      ≤ ENNReal.ofReal (Cρ * V / (N : ℝ)) := by
    have h := trkF1_near_pi_bound hfm hCρ hm hρ N (d + 1) hNpos hnhi
    simpa [Pn, νm, V] using h
  -- far-centre bound
  let tN : ℝ := (N : ℝ) * (M0 - K1)
  have htNpos : 0 < tN := by
    dsimp [tN]
    exact mul_pos hNposR (by linarith)
  let Acent : ℝ := Kfar / ((N : ℝ) ^ 2 * (K1 + 1) ^ 4)
  have hAcent_nn : 0 ≤ Acent := by
    dsimp [Acent]
    positivity
  have harg : trkF1_centerKfar Cρ m * (N : ℝ) ^ 2 / tN ^ 4 = Acent := by
    dsimp [Acent, tN, M0]
    have h1 : (2 * K1 + 1 - K1) = K1 + 1 := by ring
    rw [h1]
    field_simp [hNne]
    ring
  let Far : Fin (d + 1) → Set (Fin (d + 1) → Pos) := fun i =>
    {X | tN ≤ ∑ j ∈ Finset.univ.erase i,
      (trkF1_cut N (X i - X j) - ∫ y : Pos, trkF1_cut N (X i - y) ∂νm)}
  have hfar_each : ∀ i : Fin (d + 1), Pn (Far i) ≤ ENNReal.ofReal Acent := by
    intro i
    have h := hfar_all d N hNpos hd_le i (t := tN) htNpos
    -- h : Pn {X | tN ≤ sum} ≤ ofReal(trkF1_centerKfar Cρ m * N^2 / tN^4)
    rwa [harg] at h
  have hfar_union : Pn (⋃ i : Fin (d + 1), Far i)
      ≤ ENNReal.ofReal (Kfar / ((K1 + 1) ^ 4 * (N : ℝ))) := by
    have hunion_eq : (⋃ i : Fin (d + 1), Far i)
        = ⋃ i ∈ (Finset.univ : Finset (Fin (d + 1))), Far i := by
      ext X; simp
    rw [hunion_eq]
    calc Pn (⋃ i ∈ (Finset.univ : Finset (Fin (d + 1))), Far i)
        ≤ ∑ i ∈ (Finset.univ : Finset (Fin (d + 1))), Pn (Far i) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin (d + 1))), ENNReal.ofReal Acent :=
          Finset.sum_le_sum fun i _ => hfar_each i
      _ = ((d + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal Acent := by
          rw [Finset.sum_const]
          simp [nsmul_eq_mul]
      _ ≤ (N : ℝ≥0∞) * ENNReal.ofReal Acent := by
          have hcast_le : ((d + 1 : ℕ) : ℝ≥0∞) ≤ (N : ℝ≥0∞) := by
            exact_mod_cast hnhi
          exact mul_le_mul_of_nonneg_right hcast_le bot_le
      _ = ENNReal.ofReal (Kfar / ((K1 + 1) ^ 4 * (N : ℝ))) := by
          have hNcast : (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) :=
            (ENNReal.ofReal_natCast N).symm
          rw [hNcast, ← ENNReal.ofReal_mul hNposR.le]
          congr 1
          dsimp [Acent]
          field_simp [hNne]
  -- subset decomposition of the failure event
  have hsubset : S ⊆ {X : Fin (d + 1) → Pos |
        ∃ i j : Fin (d + 1), i ≠ j ∧ ‖X i - X j‖ ≤ (N : ℝ)⁻¹}
      ∪ ⋃ i : Fin (d + 1), Far i := by
    intro X hX
    by_cases hnear : ∃ i j : Fin (d + 1), i ≠ j ∧ ‖X i - X j‖ ≤ (N : ℝ)⁻¹
    · exact Or.inl hnear
    · right
      have hX' : ∃ i : Fin (d + 1), ¬ ((N : ℝ≥0∞)⁻¹ *
          ∑ j ∈ Finset.univ.erase i, trkF1_invLen (X i - X j)
            ≤ ENNReal.ofReal M0) := by
        have hnot : ¬ trkF1_initOK N M0 X := hX
        simpa [trkF1_initOK] using hnot
      obtain ⟨i, hbad⟩ := hX'
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      have hno : ∀ j ∈ Finset.univ.erase i, (N : ℝ)⁻¹ < ‖X i - X j‖ := by
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hij : i ≠ j := Ne.symm hji
        exact lt_of_not_ge (fun hle => hnear ⟨i, j, hij, hle⟩)
      have hineq := trkF1_center_bad_subset_far (fIn := fIn) hNpos hM0nn hK1nn
        hM0K1 i hd_le X hno hbad hc_le
      exact hineq
  calc Pn S
      ≤ Pn ({X : Fin (d + 1) → Pos |
          ∃ i j : Fin (d + 1), i ≠ j ∧ ‖X i - X j‖ ≤ (N : ℝ)⁻¹}
        ∪ ⋃ i : Fin (d + 1), Far i) := measure_mono hsubset
    _ ≤ Pn {X : Fin (d + 1) → Pos |
          ∃ i j : Fin (d + 1), i ≠ j ∧ ‖X i - X j‖ ≤ (N : ℝ)⁻¹}
        + Pn (⋃ i : Fin (d + 1), Far i) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Cρ * V / (N : ℝ))
        + ENNReal.ofReal (Kfar / ((K1 + 1) ^ 4 * (N : ℝ))) :=
        add_le_add hnear_bound hfar_union
    _ ≤ ENNReal.ofReal (C / (N : ℝ)) := by
        have h1 : 0 ≤ Cρ * V / (N : ℝ) := by positivity
        have h2 : 0 ≤ Kfar / ((K1 + 1) ^ 4 * (N : ℝ)) := by positivity
        rw [← ENNReal.ofReal_add h1 h2]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsum_eq : Cρ * V / (N : ℝ) + Kfar / ((K1 + 1) ^ 4 * (N : ℝ))
            = (Cρ * V + Kfar / (K1 + 1) ^ 4) / (N : ℝ) := by
          field_simp [hNne]
        rw [hsum_eq]
        have hleC : Cρ * V + Kfar / (K1 + 1) ^ 4 ≤ C := le_max_right _ _
        exact div_le_div_of_nonneg_right hleC hNposR.le


end VPFPChaos.Tracking.F1

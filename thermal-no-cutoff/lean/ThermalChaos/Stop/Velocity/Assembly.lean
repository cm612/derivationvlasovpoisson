module
public import ThermalChaos.Stop.Velocity.Gaussian
public import ThermalChaos.Stop.Velocity.Integral
public import ThermalChaos.Stop.Shared.PairMeasurable
public import ThermalChaos.Stop.Transfer
public import ThermalChaos.Stop.Shared.LawSplit
public import ThermalChaos.Stop.Shared.MarkPair
public import ThermalChaos.Partition.Marks.Fixed

/-! Velocity integration (A5b): `vi_velocity_integral` (plan lemma, one pair at most within 2q) and
`velocity_integration_proof`.  The Gaussian lemmas `vel_attract_zero`, `vel_attract_one` of
`Stop/Velocity/Gaussian.lean` have their constant hidden inside an existential after the state
variables, so they do not give the constant uniform in `N`, `X`, `d`.  The copies `vi_attract_zero_K`,
`vi_attract_one_K` below are the same proofs with the constant brought outside the quantifiers
(correction of the interface, proof bodies unchanged).  Helpers are prefixed `vi_`. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

theorem vi_attract_zero_K (β : ℝ) (hβ : 0 < β) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ) (q : ℝ) (R : Fin N → Fin N → ℝ) (S : ℝ) (hS1 : 1 < S)
      (hSdef : S = max 1 (⨆ i : Fin N, ⨆ j : Fin N, if i < j then q / R i j else 0)),
      ENNReal.ofReal (Real.exp (β * (S - 1))) *
        ∫⁻ V : Fin N → Pos,
          Set.indicator {V : Fin N → Pos | ∀ i j, i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j}
            (fun _ => (1 : ENNReal)) V
          ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
      ≤ ENNReal.ofReal (K * S ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hmC⟩ := maxwell_integral_proof β hβ
  refine ⟨C, hC, fun N q R S hS1 hSdef => ?_⟩
  haveI := maxwell_prob β hβ
  have hT1 : 1 < ⨆ i : Fin N, ⨆ j : Fin N, (if i < j then q / R i j else 0) := by
    have h := hS1
    rw [hSdef] at h
    exact (lt_max_iff.1 h).resolve_left (lt_irrefl 1)
  haveI : Nonempty (Fin N) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      exfalso
      rw [Real.iSup_of_isEmpty] at hT1
      linarith
    · exact ⟨⟨0, h⟩⟩
  obtain ⟨i0, hi0⟩ := exists_eq_ciSup_of_finite
    (f := fun i : Fin N => ⨆ j : Fin N, (if i < j then q / R i j else 0))
  obtain ⟨j0, hj0⟩ := exists_eq_ciSup_of_finite
    (f := fun j : Fin N => (if i0 < j then q / R i0 j else 0))
  have hval : (if i0 < j0 then q / R i0 j0 else 0)
      = ⨆ i : Fin N, ⨆ j : Fin N, (if i < j then q / R i j else 0) := by
    rw [hj0]
    exact hi0
  have hlt : i0 < j0 := by
    by_contra h
    rw [if_neg h] at hval
    linarith
  rw [if_pos hlt] at hval
  have hSeq : S = q / R i0 j0 := by
    rw [hSdef, max_eq_right hT1.le, hval]
  have hpt : ∀ V : Fin N → Pos,
      Set.indicator {V : Fin N → Pos | ∀ i j, i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j}
        (fun _ => (1 : ENNReal)) V ≤
      Set.indicator {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} (fun _ => (1 : ENNReal)) (V i0 - V j0) := by
    intro V
    by_cases hV : ∀ i j, i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j
    · have hw : V i0 - V j0 ∈ {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} := by
        have h := hV i0 j0 (ne_of_lt hlt)
        show S - 1 < ‖V i0 - V j0‖ ^ 2 / 4
        rw [hSeq]
        linarith
      rw [Set.indicator_of_mem (show V ∈ {V : Fin N → Pos | ∀ i j, i ≠ j →
        -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j} from hV), Set.indicator_of_mem hw]
    · rw [Set.indicator_of_notMem (show V ∉ {V : Fin N → Pos | ∀ i j, i ≠ j →
        -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j} from hV)]
      exact zero_le
  have hAm : MeasurableSet {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hφm : Measurable (Set.indicator {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} (fun _ => (1 : ENNReal))) :=
    measurable_const.indicator hAm
  have hfm : Measurable fun p : Pos × Pos =>
      Set.indicator {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} (fun _ => (1 : ENNReal)) (p.1 - p.2) :=
    hφm.comp (measurable_fst.sub measurable_snd)
  have hpair := pi_pair_lintegral
    (fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)) i0 j0
    (ne_of_lt hlt)
    (fun p => Set.indicator {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} (fun _ => (1 : ENNReal)) (p.1 - p.2)) hfm
  dsimp only at hpair
  have hTB := two_body β hβ (Set.indicator {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} (fun _ => (1 : ENNReal)))
    (fun _ => (1 : ENNReal)) hφm measurable_const
  beta_reduce at hTB
  rw [centre_mass β hβ] at hTB
  simp only [mul_one] at hTB
  have hfinal : ∫⁻ V : Fin N → Pos,
      Set.indicator {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} (fun _ => (1 : ENNReal)) (V i0 - V j0)
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
      = ∫⁻ w, Set.indicator {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} (fun _ => (1 : ENNReal)) w
          * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)) := by
    rw [hpair, lintegral_prod _ hfm.aemeasurable]
    exact hTB
  have hI : ∀ w : Pos,
      Set.indicator {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} (fun _ => (1 : ENNReal)) w
          * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4))
        = Set.indicator {w : Pos | S - 1 < ‖w‖ ^ 2 / 4}
          (fun w => ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4))) w := by
    intro w
    by_cases hw : w ∈ {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} <;> simp [hw]
  have hm := hmC Sign.attract S hS1.le 0 (by norm_num)
  simp only [Sign.val, one_mul, pow_zero, Nat.cast_zero, add_zero] at hm
  calc ENNReal.ofReal (Real.exp (β * (S - 1))) *
        ∫⁻ V : Fin N → Pos,
          Set.indicator {V : Fin N → Pos | ∀ i j, i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j}
            (fun _ => (1 : ENNReal)) V
          ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
      ≤ ENNReal.ofReal (Real.exp (β * (S - 1))) *
        ∫⁻ V : Fin N → Pos,
          Set.indicator {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} (fun _ => (1 : ENNReal)) (V i0 - V j0)
          ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)) :=
        mul_le_mul_of_nonneg_left (lintegral_mono hpt) zero_le
    _ = ENNReal.ofReal (Real.exp (β * (S - 1))) *
        ∫⁻ w in {w : Pos | S - 1 < ‖w‖ ^ 2 / 4},
          ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)) := by
        rw [hfinal, lintegral_congr hI, lintegral_indicator hAm]
    _ ≤ ENNReal.ofReal (C * S ^ (1 / 2 : ℝ)) := hm

theorem vi_attract_one_K (β : ℝ) (hβ : 0 < β) :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ} (q : ℝ) (R : Fin N → Fin N → ℝ) (S : ℝ) (hS1 : 1 < S)
      (hSdef : S = max 1 (⨆ i : Fin N, ⨆ j : Fin N, if i < j then q / R i j else 0)) (d : Fin N → Pos),
      ENNReal.ofReal (Real.exp (β * (S - 1))) *
        ∫⁻ V : Fin N → Pos,
          Set.indicator {V : Fin N → Pos | ∀ i j, i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j}
            (fun _ => (1 : ENNReal)) V * ENNReal.ofReal |∑ k, inner ℝ (d k) (V k)|
          ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
      ≤ ENNReal.ofReal (K * S * Real.sqrt (∑ k, ‖d k‖ ^ 2)) := by
  obtain ⟨C0, hC0, hm⟩ := ThermalChaos.StopProofs.maxwell_integral_proof β hβ
  have hK := moment_finite β hβ
  obtain ⟨Kr, hKr⟩ : ∃ Kr : ℝ, Kr = (∫⁻ u : Pos, ENNReal.ofReal ‖(2 : ℝ) • u‖
      * ENNReal.ofReal ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2))).toReal := ⟨_, rfl⟩
  have hKr0 : 0 ≤ Kr := by
    rw [hKr]
    exact ENNReal.toReal_nonneg
  have hKof : (∫⁻ u : Pos, ENNReal.ofReal ‖(2 : ℝ) • u‖
      * ENNReal.ofReal ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2)))
      = ENNReal.ofReal Kr := by
    rw [hKr, ENNReal.ofReal_toReal hK]
  refine ⟨C0 * (2 * Real.exp (1 / (2 * β)) + Kr + 1),
    mul_pos hC0 (by linarith [Real.exp_pos (1 / (2 * β))]), fun {N} q R S hS1 hSdef d => ?_⟩
  obtain ⟨i0, j0, hlt, hSeq⟩ := attain_pair q R S hS1 hSdef
  have hne : i0 ≠ j0 := ne_of_lt hlt
  haveI := maxwell_prob β hβ
  obtain ⟨A, hA⟩ : ∃ A : Set Pos, A = {w : Pos | S - 1 < ‖w‖ ^ 2 / 4} := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Real.sqrt (∑ k, ‖d k‖ ^ 2) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ Real.sqrt_nonneg _
  have hAm : MeasurableSet A := by
    rw [hA]
    exact measurableSet_lt measurable_const (by fun_prop)
  have hφ : Measurable (A.indicator (fun _ => (1 : ENNReal))) := measurable_const.indicator hAm
  -- the pair-free part of the functional
  have hrealb : ∀ V : Fin N → Pos,
      |∑ k, inner ℝ (d k) (V k)| ≤
        |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
          + D * ‖V i0 + V j0‖ + D * ‖V i0 - V j0‖ := by
    intro V
    rw [sum_inner_split d i0 j0 hne V]
    have h1 : |inner ℝ (d i0) (V i0)| ≤ D * ‖V i0‖ := by
      have := abs_real_inner_le_norm (d i0) (V i0)
      have hn : ‖d i0‖ ≤ D := hD ▸ norm_le_sqrt_sum d i0
      nlinarith [norm_nonneg (V i0), norm_nonneg (d i0)]
    have h2 : |inner ℝ (d j0) (V j0)| ≤ D * ‖V j0‖ := by
      have := abs_real_inner_le_norm (d j0) (V j0)
      have hn : ‖d j0‖ ≤ D := hD ▸ norm_le_sqrt_sum d j0
      nlinarith [norm_nonneg (V j0), norm_nonneg (d j0)]
    have h3 := norm_sum_le_pair (V i0) (V j0)
    have h4 : D * (‖V i0‖ + ‖V j0‖) ≤ D * (‖V i0 + V j0‖ + ‖V i0 - V j0‖) :=
      mul_le_mul_of_nonneg_left h3 hD0
    have h5 := abs_add_three (∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k))
      (inner ℝ (d i0) (V i0)) (inner ℝ (d j0) (V j0))
    nlinarith
  -- pointwise bound on the integrand
  have hpt : ∀ V : Fin N → Pos,
      Set.indicator {V : Fin N → Pos | ∀ i j, i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j}
        (fun _ => (1 : ENNReal)) V * ENNReal.ofReal |∑ k, inner ℝ (d k) (V k)|
      ≤ A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0)
          * ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
        + A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 + V j0‖)
        + A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 - V j0‖) := by
    intro V
    by_cases hV : ∀ i j, i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j
    · have hw : V i0 - V j0 ∈ A := by
        rw [hA]
        have h := hV i0 j0 hne
        show S - 1 < ‖V i0 - V j0‖ ^ 2 / 4
        rw [hSeq]
        linarith
      rw [Set.indicator_of_mem (show V ∈ {V : Fin N → Pos | ∀ i j, i ≠ j →
        -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j} from hV), Set.indicator_of_mem hw]
      simp only [one_mul]
      rw [← ENNReal.ofReal_add (abs_nonneg _) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      exact hrealb V
    · rw [Set.indicator_of_notMem (show V ∉ {V : Fin N → Pos | ∀ i j, i ≠ j →
        -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j} from hV), zero_mul]
      exact zero_le
  -- measurability of the three pieces
  have hrest_meas : Measurable fun V : Fin N → Pos =>
      |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)| :=
    (by fun_prop : Continuous fun V : Fin N → Pos =>
      |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|).measurable
  have hpair_meas : Measurable fun V : Fin N → Pos => (V i0 - V j0) := by
    fun_prop
  have hφV : Measurable fun V : Fin N → Pos => A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) :=
    hφ.comp hpair_meas
  have m1 : Measurable fun V : Fin N → Pos =>
      A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0)
        * ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)| :=
    hφV.mul hrest_meas.ennreal_ofReal
  have m2 : Measurable fun V : Fin N → Pos =>
      A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 + V j0‖) :=
    hφV.mul (by fun_prop : Continuous fun V : Fin N → Pos => D * ‖V i0 + V j0‖).measurable.ennreal_ofReal
  have hsplit : ∫⁻ V, Set.indicator {V : Fin N → Pos | ∀ i j, i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j}
        (fun _ => (1 : ENNReal)) V * ENNReal.ofReal |∑ k, inner ℝ (d k) (V k)|
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
      ≤ ∫⁻ V, A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0)
          * ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
        + ∫⁻ V, A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 + V j0‖)
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
        + ∫⁻ V, A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 - V j0‖)
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)) := by
    calc _ ≤ ∫⁻ V, (A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0)
          * ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
          + A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 + V j0‖)
          + A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 - V j0‖))
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)) :=
          lintegral_mono hpt
      _ = _ := by
          have hm12 : Measurable fun V : Fin N → Pos =>
              A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0)
                * ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
              + A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 + V j0‖) :=
            m1.add m2
          rw [lintegral_add_left hm12, lintegral_add_left m1]
  -- the rest term: independence from the pair
  have hdep : ∀ V W : Fin N → Pos, (∀ k, k ≠ i0 → k ≠ j0 → V k = W k) →
      ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
        = ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (W k)| := by
    intro V W hVW
    have hs : ∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)
        = ∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (W k) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k = i0 ∨ k = j0
      · simp [hk]
      · push_neg at hk
        rw [if_neg (not_or.2 hk), hVW k hk.1 hk.2]
    rw [hs]
  have E1 : ∫⁻ V, A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0)
          * ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
      = (∫⁻ p, A.indicator (fun _ => (1 : ENNReal)) (p.1 - p.2)
          ∂((volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)).prod
            (volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))))
        * ∫⁻ V, ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
          ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)) :=
    lintegral_pair_mul_rest (volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)) i0 j0 hne
      (fun p => A.indicator (fun _ => (1 : ENNReal)) (p.1 - p.2))
      (hφ.comp (measurable_fst.sub measurable_snd))
      (fun V => ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|)
      hrest_meas.ennreal_ofReal hdep
  have hF2 : Measurable fun p : Pos × Pos => A.indicator (fun _ => (1 : ENNReal)) (p.1 - p.2) :=
    hφ.comp (measurable_fst.sub measurable_snd)
  have hφ' : Measurable fun w : Pos => A.indicator (fun _ => (1 : ENNReal)) w * ENNReal.ofReal ‖w‖ :=
    hφ.mul (measurable_norm.ennreal_ofReal)
  -- pair identity for the indicator
  have J0eq : ∫⁻ p, A.indicator (fun _ => (1 : ENNReal)) (p.1 - p.2)
        ∂((volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)).prod
          (volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)))
      = ∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
          * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)) := by
    rw [lintegral_prod _ hF2.aemeasurable]
    have h2 := two_body β hβ (A.indicator fun _ => (1 : ENNReal)) (fun _ => (1 : ENNReal)) hφ
      measurable_const
    simp only [mul_one] at h2
    rw [centre_mass β hβ, mul_one] at h2
    exact h2
  -- the centre moment is finite
  -- pair-norm term (T2)
  have E2 : ∫⁻ V, A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 + V j0‖)
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
      = ENNReal.ofReal D * ((∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
          * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)))
        * ∫⁻ u : Pos, ENNReal.ofReal ‖(2 : ℝ) • u‖
          * ENNReal.ofReal ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2))) := by
    have hpt2 : ∀ V : Fin N → Pos,
        A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 + V j0‖)
          = ENNReal.ofReal D * (A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0)
              * ENNReal.ofReal ‖V i0 + V j0‖) := by
      intro V
      rw [ENNReal.ofReal_mul hD0]
      ring
    simp_rw [hpt2]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have h3 := pair_velocity_two_body β hβ i0 j0 hne (A.indicator fun _ => (1 : ENNReal))
      (fun s => ENNReal.ofReal ‖s‖) hφ measurable_norm.ennreal_ofReal
    exact h3
  -- pair-norm term (T3)
  have E3 : ∫⁻ V, A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 - V j0‖)
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
      = ENNReal.ofReal D * ∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w * ENNReal.ofReal ‖w‖
          * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)) := by
    have hpt3 : ∀ V : Fin N → Pos,
        A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 - V j0‖)
          = ENNReal.ofReal D * (A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0)
              * ENNReal.ofReal ‖V i0 - V j0‖) := by
      intro V
      rw [ENNReal.ofReal_mul hD0]
      ring
    simp_rw [hpt3]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have h4 := pair_velocity_two_body β hβ i0 j0 hne
      (fun w => A.indicator (fun _ => (1 : ENNReal)) w * ENNReal.ofReal ‖w‖) (fun _ => (1 : ENNReal)) hφ'
      measurable_const
    simp only [mul_one] at h4
    rw [centre_mass β hβ, mul_one] at h4
    exact h4
  -- the maxwell bounds at p = 0 and p = 1 (attractive sign)
  have hJ0 : ENNReal.ofReal (Real.exp (β * (S - 1))) * (∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
        * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)))
      ≤ ENNReal.ofReal (C0 * S ^ (1 / 2 : ℝ)) := by
    have hm0 := hm Sign.attract S hS1.le 0 (by norm_num)
    simp only [Sign.val, one_mul, pow_zero, Nat.cast_zero, add_zero] at hm0
    rw [← hA] at hm0
    have hI0 : ∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
          * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4))
        = ∫⁻ w, A.indicator (fun w : Pos => ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ)
            * Real.exp (-β * ‖w‖ ^ 2 / 4))) w := by
      apply lintegral_congr
      intro w
      by_cases hw : w ∈ A
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, one_mul]
      · simp [hw]
    rw [hI0, lintegral_indicator hAm]
    exact hm0
  have hJ1 : ENNReal.ofReal (Real.exp (β * (S - 1))) * (∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
        * ENNReal.ofReal ‖w‖
          * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)))
      ≤ ENNReal.ofReal (C0 * S) := by
    have hm1 := hm Sign.attract S hS1.le 1 (by norm_num)
    simp only [Sign.val, one_mul, pow_one, Nat.cast_one] at hm1
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.rpow_one] at hm1
    rw [← hA] at hm1
    have hI1 : ∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w * ENNReal.ofReal ‖w‖
          * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4))
        = ∫⁻ w, A.indicator (fun w : Pos => ENNReal.ofReal (‖w‖ * ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ)
            * Real.exp (-β * ‖w‖ ^ 2 / 4)))) w := by
      apply lintegral_congr
      intro w
      by_cases hw : w ∈ A
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, one_mul,
          ← ENNReal.ofReal_mul (norm_nonneg w)]
      · simp [hw]
    rw [hI1, lintegral_indicator hAm]
    have hcongr : ∫⁻ w in A, ENNReal.ofReal (‖w‖ * ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ)
          * Real.exp (-β * ‖w‖ ^ 2 / 4)))
        = ∫⁻ w in A, ENNReal.ofReal (‖w‖ * (β / (4 * Real.pi)) ^ (3 / 2 : ℝ)
          * Real.exp (-β * ‖w‖ ^ 2 / 4)) := by
      apply lintegral_congr
      intro w
      congr 1
      ring
    rw [hcongr]
    exact hm1
  have hIr : ∫⁻ V, ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
        ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
      ≤ ENNReal.ofReal (2 * Real.exp (1 / (2 * β)) * D) := by
    have hsq : Real.sqrt (∑ k, ‖(if k = i0 ∨ k = j0 then (0 : Pos) else d k)‖ ^ 2) ≤ D := by
      rw [hD]
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : k = i0 ∨ k = j0
      · simp [hk]
      · simp [hk]
    have hg := gauss_abs β hβ (fun k => if k = i0 ∨ k = j0 then (0 : Pos) else d k)
    exact le_trans hg (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsq (by positivity)))
  have hs : S ^ (1 / 2 : ℝ) ≤ S := by
    calc S ^ (1 / 2 : ℝ) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1.le (by norm_num)
      _ = S := Real.rpow_one S
  rw [← hD]
  have hS0 : 0 ≤ S := by linarith
  have hpos1 : 0 ≤ C0 * S ^ (1 / 2 : ℝ) := mul_nonneg hC0.le (Real.rpow_nonneg hS0 _)
  have hpos2 : 0 ≤ C0 * S := mul_nonneg hC0.le hS0
  have hexp0 : 0 ≤ ENNReal.ofReal (Real.exp (β * (S - 1))) := by positivity
  have hfin : ENNReal.ofReal (Real.exp (β * (S - 1))) *
        (∫⁻ V, A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0)
          * ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
          ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
        + ∫⁻ V, A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 + V j0‖)
          ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v))
        + ∫⁻ V, A.indicator (fun _ => (1 : ENNReal)) (V i0 - V j0) * ENNReal.ofReal (D * ‖V i0 - V j0‖)
          ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)))
      = ENNReal.ofReal (Real.exp (β * (S - 1))) *
          ((∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
            * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)))
            * ∫⁻ V, ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
              ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)))
        + ENNReal.ofReal (Real.exp (β * (S - 1))) *
          (ENNReal.ofReal D * ((∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
            * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)))
            * ∫⁻ u : Pos, ENNReal.ofReal ‖(2 : ℝ) • u‖
              * ENNReal.ofReal ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2))))
        + ENNReal.ofReal (Real.exp (β * (S - 1))) * (ENNReal.ofReal D * ∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
            * ENNReal.ofReal ‖w‖
            * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4))) := by
    rw [E1, E2, E3, J0eq]
    ring
  have b1 : ENNReal.ofReal (Real.exp (β * (S - 1))) *
      ((∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
        * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)))
        * ∫⁻ V, ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
          ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)))
      ≤ ENNReal.ofReal (C0 * S ^ (1 / 2 : ℝ)) * ENNReal.ofReal (2 * Real.exp (1 / (2 * β)) * D) := by
    calc _ = (ENNReal.ofReal (Real.exp (β * (S - 1))) *
            (∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
              * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)))) *
            ∫⁻ V, ENNReal.ofReal |∑ k, inner ℝ (if k = i0 ∨ k = j0 then 0 else d k) (V k)|
              ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)) := by
          ring
      _ ≤ _ := mul_le_mul' hJ0 hIr
  have b2 : ENNReal.ofReal (Real.exp (β * (S - 1))) *
      (ENNReal.ofReal D * ((∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
        * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)))
        * ∫⁻ u : Pos, ENNReal.ofReal ‖(2 : ℝ) • u‖
          * ENNReal.ofReal ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2))))
      ≤ ENNReal.ofReal (C0 * S ^ (1 / 2 : ℝ)) * (ENNReal.ofReal D * ENNReal.ofReal Kr) := by
    rw [← hKof]
    calc _ = (ENNReal.ofReal (Real.exp (β * (S - 1))) *
            (∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
              * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4))))
            * (ENNReal.ofReal D * ∫⁻ u : Pos, ENNReal.ofReal ‖(2 : ℝ) • u‖
              * ENNReal.ofReal ((β / Real.pi) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖u‖ ^ 2))) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hJ0 (by positivity)
  have b3 : ENNReal.ofReal (Real.exp (β * (S - 1))) * (ENNReal.ofReal D * ∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
            * ENNReal.ofReal ‖w‖
            * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4)))
      ≤ ENNReal.ofReal D * ENNReal.ofReal (C0 * S) := by
    calc _ = ENNReal.ofReal D * (ENNReal.ofReal (Real.exp (β * (S - 1))) *
            ∫⁻ w, A.indicator (fun _ => (1 : ENNReal)) w
              * ENNReal.ofReal ‖w‖
              * ENNReal.ofReal ((β / (4 * Real.pi)) ^ (3 / 2 : ℝ) * Real.exp (-β * ‖w‖ ^ 2 / 4))) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hJ1 (by positivity)
  have hsplit2 : ENNReal.ofReal (Real.exp (β * (S - 1))) * (∫⁻ V, Set.indicator {V : Fin N → Pos | ∀ i j, i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - q / R i j}
          (fun _ => (1 : ENNReal)) V * ENNReal.ofReal |∑ k, inner ℝ (d k) (V k)|
          ∂(Measure.pi fun _ : Fin N => volume.withDensity fun v : Pos => ENNReal.ofReal (maxwell β v)))
      ≤ ENNReal.ofReal (C0 * S ^ (1 / 2 : ℝ)) * ENNReal.ofReal (2 * Real.exp (1 / (2 * β)) * D)
        + ENNReal.ofReal (C0 * S ^ (1 / 2 : ℝ)) * (ENNReal.ofReal D * ENNReal.ofReal Kr)
        + ENNReal.ofReal D * ENNReal.ofReal (C0 * S) := by
    refine le_trans (mul_le_mul_of_nonneg_left hsplit hexp0) ?_
    rw [hfin]
    exact add_le_add (add_le_add b1 b2) b3
  refine le_trans hsplit2 ?_
  have t1 : ENNReal.ofReal (C0 * S ^ (1 / 2 : ℝ)) * ENNReal.ofReal (2 * Real.exp (1 / (2 * β)) * D)
      = ENNReal.ofReal (C0 * S ^ (1 / 2 : ℝ) * (2 * Real.exp (1 / (2 * β)) * D)) :=
    (ENNReal.ofReal_mul hpos1).symm
  have t2 : ENNReal.ofReal (C0 * S ^ (1 / 2 : ℝ)) * (ENNReal.ofReal D * ENNReal.ofReal Kr)
      = ENNReal.ofReal (C0 * S ^ (1 / 2 : ℝ) * (D * Kr)) := by
    rw [← ENNReal.ofReal_mul hD0, ← ENNReal.ofReal_mul hpos1]
  have t3 : ENNReal.ofReal D * ENNReal.ofReal (C0 * S) = ENNReal.ofReal (D * (C0 * S)) :=
    (ENNReal.ofReal_mul hD0).symm
  have n1 : 0 ≤ C0 * S ^ (1 / 2 : ℝ) * (2 * Real.exp (1 / (2 * β)) * D) :=
    mul_nonneg hpos1 (by positivity)
  have n2 : 0 ≤ C0 * S ^ (1 / 2 : ℝ) * (D * Kr) := mul_nonneg hpos1 (mul_nonneg hD0 hKr0)
  have n3 : 0 ≤ D * (C0 * S) := mul_nonneg hD0 hpos2
  rw [t1, t2, t3, ← ENNReal.ofReal_add n1 n2, ← ENNReal.ofReal_add (add_nonneg n1 n2) n3]
  apply ENNReal.ofReal_le_ofReal
  have k1 : C0 * S ^ (1 / 2 : ℝ) * (2 * Real.exp (1 / (2 * β)) * D)
      ≤ C0 * S * (2 * Real.exp (1 / (2 * β)) * D) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC0.le) (by positivity)
  have k2 : C0 * S ^ (1 / 2 : ℝ) * (D * Kr) ≤ C0 * S * (D * Kr) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC0.le) (mul_nonneg hD0 hKr0)
  linarith

/-- The relative-energy restriction at the attractive sign is the `q / r` restriction of the Gaussian lemmas. -/
theorem vi_restr_eq (g : Geometry) {N : ℕ} (X : Fin N → Position g) :
    {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j → -1 < relEnergy g Sign.attract (fun k => (X k, V k)) i j}
      = {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - q N / pairDist g X i j} := by
  ext V
  simp [relEnergy, configPos, pairDist, Sign.val]

/-- Pointwise identity for the integrand of `p = 0`. -/
theorem vi_pow_zero {N : ℕ} (E : Set (Fin N → Pos)) (d : Fin N → Pos) (V : Fin N → Pos) :
    E.indicator (fun V => ENNReal.ofReal (|∑ i, inner ℝ (d i) (V i)| ^ (0:ℕ))) V
      = E.indicator (fun _ => (1 : ENNReal)) V := by
  unfold Set.indicator
  split_ifs <;> simp

/-- Pointwise identity for the integrand of `p = 1`. -/
theorem vi_pow_one {N : ℕ} (E : Set (Fin N → Pos)) (d : Fin N → Pos) (V : Fin N → Pos) :
    E.indicator (fun V => ENNReal.ofReal (|∑ i, inner ℝ (d i) (V i)| ^ (1:ℕ))) V
      = E.indicator (fun _ => (1 : ENNReal)) V * ENNReal.ofReal |∑ i, inner ℝ (d i) (V i)| := by
  unfold Set.indicator
  split_ifs <;> simp

/-- `vi_velocity_integral` (plan lemma of `harness/blueprint/lean/StopProofs.lean`, A5b core): the Gaussian velocity
integral on a state, with the restriction `e_ij > -1` for all pairs.  Repulsive sign or `S = 1`: the restriction
is dropped (`vel_easy_*`); attractive with `S > 1`: `vi_attract_*_K` (uniform constants). -/
theorem vi_velocity_integral (g : Geometry) (s : Sign) (β : ℝ) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (X : Fin N → Position g), PosDistinct g X → ¬ TwoClosePairs g X →
      ∀ (d : Fin N → Pos) (p : ℕ), p ≤ 1 →
        ENNReal.ofReal (Real.exp (s.val * β * (Sfun g X - 1))) *
          ∫⁻ V, Set.indicator {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j →
              -1 < relEnergy g s (fun k => (X k, V k)) i j}
            (fun V => ENNReal.ofReal (|∑ i, inner ℝ (d i) (V i)|^p)) V
          ∂(Measure.pi fun _ : Fin N => volume.withDensity
            (fun v : Pos => ENNReal.ofReal (maxwell β v))) ≤
        ENNReal.ofReal (C * (Sfun g X)^(((1:ℝ) + p) / 2) * (Real.sqrt (∑ i, ‖d i‖^2))^p) := by
  obtain ⟨K0, hK0, h0⟩ := vi_attract_zero_K β hβ
  obtain ⟨K1, hK1, h1⟩ := vi_attract_one_K β hβ
  have hE2 : 0 < 2 * Real.exp (1 / (2 * β)) := by positivity
  set C : ℝ := max (max K0 K1) (max 1 (2 * Real.exp (1 / (2 * β)))) with hCdef
  have hCpos : 0 < C := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) (le_max_right _ _))
  have hCK0 : K0 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCK1 : K1 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCE : 2 * Real.exp (1 / (2 * β)) ≤ C :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hC1 : 1 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  refine ⟨C, hCpos, fun N X _ _ d p hp => ?_⟩
  have hS1 : 1 ≤ Sfun g X := by unfold Sfun; exact le_max_left _ _
  have hSdef : Sfun g X = max 1 (⨆ i : Fin N, ⨆ j : Fin N, if i < j then q N / pairDist g X i j else 0) :=
    rfl
  have hS0 : 0 ≤ Sfun g X := by linarith
  have hsq0 : 0 ≤ Real.sqrt (∑ i, ‖d i‖^2) := Real.sqrt_nonneg _
  set E : Set (Fin N → Pos) := {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j →
    -1 < relEnergy g s (fun k => (X k, V k)) i j} with hEdef
  by_cases hE : s = Sign.repel ∨ Sfun g X = 1
  · -- the restriction is void or irrelevant
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
    · have hI := vel_easy_zero β hβ s (Sfun g X) hS1 hE E
      simp only [vi_pow_zero]
      refine le_trans hI ?_
      apply ENNReal.ofReal_le_ofReal
      have e0 : ((1:ℝ) + ((0:ℕ):ℝ)) / 2 = 1 / 2 := by norm_num
      rw [e0, pow_zero, mul_one, one_mul]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hS0 _) hC1
    · have hI := vel_easy_one β hβ s (Sfun g X) hS1 hE E d
      simp only [vi_pow_one]
      refine le_trans hI ?_
      apply ENNReal.ofReal_le_ofReal
      have e1 : ((1:ℝ) + ((1:ℕ):ℝ)) / 2 = 1 := by norm_num
      rw [e1, Real.rpow_one, pow_one]
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hCE) hS0) hsq0]
  · -- attractive sign and `S > 1`
    have hsa : s = Sign.attract := by
      cases s with
      | attract => rfl
      | repel => exact absurd (Or.inl rfl) hE
    subst hsa
    have hS1' : 1 < Sfun g X := lt_of_le_of_ne hS1 (fun h => hE (Or.inr h.symm))
    rw [hEdef, vi_restr_eq g X]
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
    · have h := h0 N (q N) (fun i j => pairDist g X i j) (Sfun g X) hS1' hSdef
      simp only [vi_pow_zero, Sign.val, one_mul]
      refine le_trans h ?_
      apply ENNReal.ofReal_le_ofReal
      have e0 : ((1:ℝ) + ((0:ℕ):ℝ)) / 2 = 1 / 2 := by norm_num
      rw [e0, pow_zero, mul_one]
      exact mul_le_mul_of_nonneg_right hCK0 (Real.rpow_nonneg hS0 _)
    · have h := h1 (q N) (fun i j => pairDist g X i j) (Sfun g X) hS1' hSdef d
      simp only [vi_pow_one, Sign.val, one_mul]
      refine le_trans h ?_
      apply ENNReal.ofReal_le_ofReal
      have e1 : ((1:ℝ) + ((1:ℕ):ℝ)) / 2 = 1 := by norm_num
      rw [e1, Real.rpow_one, pow_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK1 hS0) hsq0


/-- The velocity restriction `e_ij > -1` of `InstRestr` written with the position array `X` (any sign). -/
theorem vi_E_eq (g : Geometry) (s : Sign) {N : ℕ} (X : Fin N → Position g) :
    {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j → -1 < relEnergy g s (fun k => (X k, V k)) i j}
      = {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j →
          -1 < ‖V i - V j‖ ^ 2 / 4 - s.val * q N / pairDist g X i j} := by
  ext V
  simp [relEnergy, configPos, pairDist]

/-- Pair restrictions in the velocities are Borel. -/
theorem vi_meas_pairset {N : ℕ} (c : Fin N → Fin N → ℝ) :
    MeasurableSet {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - c i j} := by
  have key : {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - c i j} =
      ⋂ i, ⋂ j, {V : Fin N → Pos | i ≠ j → -1 < ‖V i - V j‖ ^ 2 / 4 - c i j} := by
    ext V; simp
  rw [key]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  have hm : Measurable (fun V : Fin N → Pos => ‖V i - V j‖ ^ 2 / 4 - c i j) :=
    ((((measurable_pi_apply i).sub (measurable_pi_apply j)).norm.pow_const 2).div_const 4).sub_const _
  exact pmz_imp_set _ (measurableSet_lt measurable_const hm)

/-- The velocity restriction is Borel (in `V`, for fixed positions `X`). -/
theorem vi_E_meas (g : Geometry) (s : Sign) {N : ℕ} (X : Fin N → Position g) :
    MeasurableSet {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j → -1 < relEnergy g s (fun k => (X k, V k)) i j} := by
  rw [vi_E_eq g s X]
  exact vi_meas_pairset _

/-- Almost every array of the product law `mu^{⊗N}` has pairwise distinct positions. -/
theorem vi_ae_posDistinct (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g Cρ ρ) (N : ℕ) :
    ∀ᵐ X ∂(Measure.pi fun _ : Fin N => mu g ρ), PosDistinct g X := by
  haveI := mu_probability g Cρ ρ hρ
  obtain ⟨x0⟩ := nonempty_of_isProbabilityMeasure (mu g ρ)
  have h := PartitionProofs.fm_ae_posDistinct g hg Cρ ρ hρ (N := N) 0 (fun _ => x0)
    (fun i j _ hi _ => absurd hi (Nat.not_lt_zero _))
  have e : markedLaw g ρ 0 (fun _ : Fin N => x0) = Measure.pi fun _ : Fin N => mu g ρ := by
    unfold markedLaw
    congr 1
  rw [e] at h
  exact h

/-- Indicator pulled out of a constant: `∫ 1_E (c · w) = c ∫ 1_E w`. -/
theorem vi_fiber_gen {N : ℕ} (E : Set (Fin N → Pos)) (hE : MeasurableSet E)
    (w : (Fin N → Pos) → ℝ≥0∞) (hw : Measurable w) (c : ℝ≥0∞) (ν : Measure (Fin N → Pos)) :
    ∫⁻ V, E.indicator (fun V => c * w V) V ∂ν = c * ∫⁻ V, E.indicator w V ∂ν := by
  have hpt : ∀ V, E.indicator (fun V => c * w V) V = c * E.indicator w V := by
    intro V
    unfold Set.indicator
    split_ifs <;> simp
  rw [lintegral_congr hpt, lintegral_const_mul _ (hw.indicator hE)]

/-- Evaluation of the instantaneous restriction on the fibre over `X` with `¬TwoClosePairs X`. -/
theorem vi_fiber_eval (g : Geometry) (s : Sign) (β a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (Φ : Config g N → ℝ≥0∞) (X : Fin N → Position g) (hT : ¬ TwoClosePairs g X) (V : Fin N → Pos) :
    Set.indicator {Z : Config g N | InstRestr g s Z}
        (fun Z => ENNReal.ofReal (Pfun g s β a ρ (configPos Z) * Real.exp (s.val * β * Jlive g Z)) * Φ Z)
        (fun i => (X i, V i))
      = Set.indicator {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j →
            -1 < relEnergy g s (fun k => (X k, V k)) i j}
          (fun V' => ENNReal.ofReal (Pfun g s β a ρ X * Real.exp (s.val * β * (Sfun g X - 1))) *
            Φ (fun i => (X i, V' i))) V := by
  have hJ : Jlive g (fun i => (X i, V i)) = Sfun g X - 1 := by
    unfold Jlive
    exact jval_eq_sfun_sub_one g X hT
  have hI : InstRestr g s (fun i => (X i, V i)) ↔
      (∀ i j : Fin N, i ≠ j → -1 < relEnergy g s (fun k => (X k, V k)) i j) := by
    unfold InstRestr
    exact ⟨fun h => h.2, fun h => ⟨hT, h⟩⟩
  by_cases h : ∀ i j : Fin N, i ≠ j → -1 < relEnergy g s (fun k => (X k, V k)) i j
  · rw [Set.indicator_of_mem (show (fun i => (X i, V i)) ∈ {Z : Config g N | InstRestr g s Z} from hI.2 h),
      Set.indicator_of_mem (show V ∈ {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j →
        -1 < relEnergy g s (fun k => (X k, V k)) i j} from h), hJ]
    rfl
  · rw [Set.indicator_of_notMem (show (fun i => (X i, V i)) ∉ {Z : Config g N | InstRestr g s Z} from
        fun h' => h (hI.1 h')),
      Set.indicator_of_notMem (show V ∉ {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j →
        -1 < relEnergy g s (fun k => (X k, V k)) i j} from h)]

/-- Pointwise bound, first clause, fixed `X` with `¬TwoClosePairs X`: the velocity integral with the
prefactor `P e^{sβ(S-1)} y` is at most `C_v P S^{1/2} y`. -/
theorem vi_fiber1 (g : Geometry) (s : Sign) (β Cv : ℝ) (hCv : 0 < Cv) {N : ℕ} (X : Fin N → Position g)
    (P : ℝ) (hP : 0 ≤ P) (y : ℝ≥0∞)
    (hI : ENNReal.ofReal (Real.exp (s.val * β * (Sfun g X - 1))) *
        ∫⁻ V, Set.indicator {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j →
            -1 < relEnergy g s (fun k => (X k, V k)) i j} (fun _ => (1 : ℝ≥0∞)) V
          ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v)))
      ≤ ENNReal.ofReal (Cv * (Sfun g X)^(1/2 : ℝ))) :
    ∫⁻ V, Set.indicator {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j →
          -1 < relEnergy g s (fun k => (X k, V k)) i j}
        (fun _ => ENNReal.ofReal (P * Real.exp (s.val * β * (Sfun g X - 1))) * y) V
      ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v)))
      ≤ ENNReal.ofReal Cv * ENNReal.ofReal (P * (Sfun g X)^(1/2 : ℝ)) * y := by
  have hE := vi_E_meas g s X
  have hfun : (fun _ : Fin N → Pos => ENNReal.ofReal (P * Real.exp (s.val * β * (Sfun g X - 1))) * y)
      = fun V => (ENNReal.ofReal (P * Real.exp (s.val * β * (Sfun g X - 1))) * y) * (fun _ => (1 : ℝ≥0∞)) V := by
    funext V; simp
  rw [hfun, vi_fiber_gen _ hE (fun _ => (1 : ℝ≥0∞)) measurable_const]
  calc ENNReal.ofReal (P * Real.exp (s.val * β * (Sfun g X - 1))) * y *
        ∫⁻ V, Set.indicator {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j →
            -1 < relEnergy g s (fun k => (X k, V k)) i j} (fun _ => (1 : ℝ≥0∞)) V
          ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v)))
      = ENNReal.ofReal P * (ENNReal.ofReal (Real.exp (s.val * β * (Sfun g X - 1))) *
        ∫⁻ V, Set.indicator {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j →
            -1 < relEnergy g s (fun k => (X k, V k)) i j} (fun _ => (1 : ℝ≥0∞)) V
          ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v)))) * y := by
        rw [ENNReal.ofReal_mul hP]; ring
    _ ≤ ENNReal.ofReal P * ENNReal.ofReal (Cv * (Sfun g X)^(1/2 : ℝ)) * y :=
        by gcongr
    _ = ENNReal.ofReal Cv * ENNReal.ofReal (P * (Sfun g X)^(1/2 : ℝ)) * y := by
        rw [ENNReal.ofReal_mul hCv.le, ENNReal.ofReal_mul hP]; ring

/-- Pointwise bound, second clause, fixed `X` with `¬TwoClosePairs X`. -/
theorem vi_fiber2 (g : Geometry) (s : Sign) (β Cv : ℝ) (hCv : 0 < Cv) {N : ℕ} (X : Fin N → Position g)
    (P : ℝ) (hP : 0 ≤ P) (y : ℝ≥0∞) (d : Fin N → Pos) (hS0 : 0 ≤ Sfun g X)
    (hsq : 0 ≤ Real.sqrt (∑ i, ‖d i‖^2))
    (hI : ENNReal.ofReal (Real.exp (s.val * β * (Sfun g X - 1))) *
        ∫⁻ V, Set.indicator {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j →
            -1 < relEnergy g s (fun k => (X k, V k)) i j}
          (fun V => ENNReal.ofReal |∑ i, inner ℝ (d i) (V i)|)  V
          ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v)))
      ≤ ENNReal.ofReal (Cv * Sfun g X * Real.sqrt (∑ i, ‖d i‖^2))) :
    ∫⁻ V, Set.indicator {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j →
          -1 < relEnergy g s (fun k => (X k, V k)) i j}
        (fun V => ENNReal.ofReal (P * Real.exp (s.val * β * (Sfun g X - 1))) *
          (ENNReal.ofReal |∑ i, inner ℝ (d i) (V i)| * y)) V
      ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v)))
      ≤ ENNReal.ofReal Cv * ENNReal.ofReal (P * Sfun g X * Real.sqrt (∑ i, ‖d i‖^2)) * y := by
  have hE := vi_E_meas g s X
  have hc : Measurable (fun V : Fin N → Pos => ∑ i, inner ℝ (d i) (V i)) :=
    Finset.measurable_sum _ (fun i _ => (continuous_const.inner (continuous_apply i)).measurable)
  have hw : Measurable (fun V : Fin N → Pos => ENNReal.ofReal |∑ i, inner ℝ (d i) (V i)|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hc)
  have hfun : (fun V : Fin N → Pos => ENNReal.ofReal (P * Real.exp (s.val * β * (Sfun g X - 1))) *
        (ENNReal.ofReal |∑ i, inner ℝ (d i) (V i)| * y))
      = fun V => (ENNReal.ofReal (P * Real.exp (s.val * β * (Sfun g X - 1))) * y) *
        (fun V : Fin N → Pos => ENNReal.ofReal |∑ i, inner ℝ (d i) (V i)|) V := by
    funext V; ring
  rw [hfun, vi_fiber_gen _ hE _ hw]
  calc ENNReal.ofReal (P * Real.exp (s.val * β * (Sfun g X - 1))) * y *
        ∫⁻ V, Set.indicator {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j →
            -1 < relEnergy g s (fun k => (X k, V k)) i j}
          (fun V => ENNReal.ofReal |∑ i, inner ℝ (d i) (V i)|) V
          ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v)))
      = ENNReal.ofReal P * (ENNReal.ofReal (Real.exp (s.val * β * (Sfun g X - 1))) *
        ∫⁻ V, Set.indicator {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j →
            -1 < relEnergy g s (fun k => (X k, V k)) i j}
          (fun V => ENNReal.ofReal |∑ i, inner ℝ (d i) (V i)|) V
          ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v)))) * y := by
        rw [ENNReal.ofReal_mul hP]; ring
    _ ≤ ENNReal.ofReal P * ENNReal.ofReal (Cv * Sfun g X * Real.sqrt (∑ i, ‖d i‖^2)) * y :=
        by gcongr
    _ = ENNReal.ofReal Cv * ENNReal.ofReal (P * Sfun g X * Real.sqrt (∑ i, ‖d i‖^2)) * y := by
        rw [ENNReal.ofReal_mul (mul_nonneg hCv.le hS0), ENNReal.ofReal_mul (mul_nonneg hP hS0),
          ENNReal.ofReal_mul hCv.le, ENNReal.ofReal_mul hP]
        ring


/-- `velocity_integration` (frozen statement in `Stop/Maxwell.lean`), proof.  Uses `transfer_estimate`
(open library statement of `Stop/Transfer.lean`, used as a theorem) and the Gaussian velocity lemma
`vi_velocity_integral`; the fibres over `X` are `vi_fiber1`, `vi_fiber2`.  `N₀ = 2`. -/
theorem velocity_integration_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A →
      ∀ t : ℝ, 0 ≤ t →
      (∀ Y : (Fin N → Position g) → ℝ≥0∞, Measurable Y →
        stoppedExpect g s β a ρ M A N t (fun Z => Y (configPos Z)) ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t))) *
            ∫⁻ X, Set.indicator {X | ¬ TwoClosePairs g X}
              (fun X => ENNReal.ofReal (Pfun g s β a ρ X * (Sfun g X)^(1/2 : ℝ)) * Y X) X
              ∂(Measure.pi fun _ : Fin N => mu g ρ)) ∧
      (∀ (Y : (Fin N → Position g) → ℝ≥0∞) (d : (Fin N → Position g) → Fin N → Pos),
        Measurable Y → Measurable d →
        stoppedExpect g s β a ρ M A N t
            (fun Z => ENNReal.ofReal |∑ i, inner ℝ (d (configPos Z) i) (Z i).2| *
              Y (configPos Z)) ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t))) *
            ∫⁻ X, Set.indicator {X | ¬ TwoClosePairs g X}
              (fun X => ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X *
                Real.sqrt (∑ i, ‖d X i‖^2)) * Y X) X
              ∂(Measure.pi fun _ : Fin N => mu g ρ)) := by
  obtain ⟨Ct, hCt, ht⟩ := transfer_estimate g hg s β Cρ hβ hCρ
  obtain ⟨Cv, hCv, hv⟩ := vi_velocity_integral g s β hβ
  refine ⟨Ct * Cv, mul_pos hCt hCv, fun a ha ha' => ⟨2, fun ρ heq N hN hN2 M A hM hA t ht0 => ⟨fun Y hY => ?_, fun Y d hY hd => ?_⟩⟩⟩
  · -- first clause: positions only
    have hρ := heq.density
    have hK : Measurable (hKernel g a N) := (hKernel_meas_even g hg a ha ha' N).1
    have hP : Measurable (Pfun g s β a ρ : (Fin N → Position g) → ℝ) := Pfun_meas_of g s β Cρ a ρ hρ N hK
    have hPD := vi_ae_posDistinct g hg Cρ ρ hρ N
    have hΦ : Measurable (fun Z : Config g N => Y (configPos Z)) := hY.comp (pmz_configPos g N)
    refine le_trans (ht a ha ha' ρ heq N hN2 M A hM hA t ht0 _ hΦ) ?_
    have h1 : Measurable (fun Z : Config g N => Pfun g s β a ρ (configPos Z) *
        Real.exp (s.val * β * Jlive g Z)) :=
      (hP.comp (pmz_configPos g N)).mul (Real.measurable_exp.comp (measurable_const.mul (pmz_Jlive g N)))
    have hF : Measurable (fun Z : Config g N => Set.indicator {Z : Config g N | InstRestr g s Z}
        (fun Z => ENNReal.ofReal (Pfun g s β a ρ (configPos Z) * Real.exp (s.val * β * Jlive g Z)) *
          Y (configPos Z)) Z) :=
      ((ENNReal.measurable_ofReal.comp h1).mul hΦ).indicator (pmz_instRestr g s N)
    beta_reduce
    rw [initialLaw_split g hg s β Cρ hβ hCρ ρ heq N hN2 _ hF]
    have hnn : 0 ≤ Ct * Real.exp (β * (M + Kfun M A t)) := (mul_pos hCt (Real.exp_pos _)).le
    have hPnn : ∀ X : Fin N → Position g, 0 ≤ Pfun g s β a ρ X := fun X => by
      unfold Pfun; split_ifs <;> positivity
    have hcp : ∀ (X : Fin N → Position g) (V : Fin N → Pos), configPos (fun i => (X i, V i)) = X :=
      fun X V => rfl
    have hpt : ∀ X : Fin N → Position g, PosDistinct g X →
        ∫⁻ V, Set.indicator {Z : Config g N | InstRestr g s Z}
          (fun Z => ENNReal.ofReal (Pfun g s β a ρ (configPos Z) * Real.exp (s.val * β * Jlive g Z)) *
            Y (configPos Z)) (fun i => (X i, V i))
          ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v)))
        ≤ ENNReal.ofReal Cv * Set.indicator {X | ¬ TwoClosePairs g X}
          (fun X => ENNReal.ofReal (Pfun g s β a ρ X * (Sfun g X)^(1/2 : ℝ)) * Y X) X := by
      intro X hX
      by_cases hT : TwoClosePairs g X
      · have h0 : ∀ V : Fin N → Pos, Set.indicator {Z : Config g N | InstRestr g s Z}
            (fun Z => ENNReal.ofReal (Pfun g s β a ρ (configPos Z) * Real.exp (s.val * β * Jlive g Z)) *
              Y (configPos Z)) (fun i => (X i, V i)) = 0 := fun V =>
          Set.indicator_of_notMem (fun h => (h : InstRestr g s (fun i => (X i, V i))).1 hT) _
        simp only [h0, lintegral_zero]
        exact zero_le
      · have hI : ENNReal.ofReal (Real.exp (s.val * β * (Sfun g X - 1))) *
            ∫⁻ V, Set.indicator {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j →
                -1 < relEnergy g s (fun k => (X k, V k)) i j} (fun _ => (1 : ℝ≥0∞)) V
              ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v)))
            ≤ ENNReal.ofReal (Cv * (Sfun g X)^(1/2 : ℝ)) := by
          have h := hv N X hX hT (fun _ => 0) 0 (Nat.zero_le _)
          simp only [vi_pow_zero] at h
          refine h.trans (le_of_eq ?_)
          congr 1
          norm_num
        rw [lintegral_congr (fun V => vi_fiber_eval g s β a ρ (fun Z => Y (configPos Z)) X hT V)]
        simp only [hcp]
        refine (vi_fiber1 g s β Cv hCv X (Pfun g s β a ρ X) (hPnn X) (Y X) hI).trans (le_of_eq ?_)
        rw [Set.indicator_of_mem (show X ∈ {X | ¬ TwoClosePairs g X} from hT)]
        exact mul_assoc _ _ _
    calc ENNReal.ofReal (Ct * Real.exp (β * (M + Kfun M A t))) *
          ∫⁻ X, ∫⁻ V, Set.indicator {Z : Config g N | InstRestr g s Z}
            (fun Z => ENNReal.ofReal (Pfun g s β a ρ (configPos Z) * Real.exp (s.val * β * Jlive g Z)) *
              Y (configPos Z)) (fun i => (X i, V i))
            ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v)))
            ∂(Measure.pi fun _ : Fin N => mu g ρ)
        = ∫⁻ X, ENNReal.ofReal (Ct * Real.exp (β * (M + Kfun M A t))) *
          ∫⁻ V, Set.indicator {Z : Config g N | InstRestr g s Z}
            (fun Z => ENNReal.ofReal (Pfun g s β a ρ (configPos Z) * Real.exp (s.val * β * Jlive g Z)) *
              Y (configPos Z)) (fun i => (X i, V i))
            ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v)))
            ∂(Measure.pi fun _ : Fin N => mu g ρ) := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ X, ENNReal.ofReal (Ct * Real.exp (β * (M + Kfun M A t))) *
          (ENNReal.ofReal Cv * Set.indicator {X | ¬ TwoClosePairs g X}
            (fun X => ENNReal.ofReal (Pfun g s β a ρ X * (Sfun g X)^(1/2 : ℝ)) * Y X) X)
            ∂(Measure.pi fun _ : Fin N => mu g ρ) :=
          lintegral_mono_ae (hPD.mono fun X hX => by gcongr; exact hpt X hX)
      _ = ∫⁻ X, ENNReal.ofReal (Ct * Cv * Real.exp (β * (M + Kfun M A t))) *
          Set.indicator {X | ¬ TwoClosePairs g X}
            (fun X => ENNReal.ofReal (Pfun g s β a ρ X * (Sfun g X)^(1/2 : ℝ)) * Y X) X
            ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
          refine lintegral_congr fun X => ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul hnn,
            show Ct * Real.exp (β * (M + Kfun M A t)) * Cv = Ct * Cv * Real.exp (β * (M + Kfun M A t)) by ring]
      _ = ENNReal.ofReal (Ct * Cv * Real.exp (β * (M + Kfun M A t))) * ∫⁻ X, Set.indicator {X | ¬ TwoClosePairs g X}
            (fun X => ENNReal.ofReal (Pfun g s β a ρ X * (Sfun g X)^(1/2 : ℝ)) * Y X) X
            ∂(Measure.pi fun _ : Fin N => mu g ρ) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  · -- second clause: velocity-weighted
    have hρ := heq.density
    have hK : Measurable (hKernel g a N) := (hKernel_meas_even g hg a ha ha' N).1
    have hP : Measurable (Pfun g s β a ρ : (Fin N → Position g) → ℝ) := Pfun_meas_of g s β Cρ a ρ hρ N hK
    have hPD := vi_ae_posDistinct g hg Cρ ρ hρ N
    have hPnn : ∀ X : Fin N → Position g, 0 ≤ Pfun g s β a ρ X := fun X => by
      unfold Pfun; split_ifs <;> positivity
    have hS0 : ∀ X : Fin N → Position g, 0 ≤ Sfun g X := fun X => by
      unfold Sfun; exact le_trans zero_le_one (le_max_left _ _)
    have hcp : ∀ (X : Fin N → Position g) (V : Fin N → Pos), configPos (fun i => (X i, V i)) = X :=
      fun X V => rfl
    have hc : Measurable (fun Z : Config g N => d (configPos Z)) := hd.comp (pmz_configPos g N)
    have hsum : Measurable (fun Z : Config g N => ∑ i, inner ℝ (d (configPos Z) i) (Z i).2) :=
      Finset.measurable_sum _ (fun i _ => Measurable.inner ((measurable_pi_apply i).comp hc) (pmz_cfg_vel g i))
    have hΦ2 : Measurable (fun Z : Config g N =>
        ENNReal.ofReal |∑ i, inner ℝ (d (configPos Z) i) (Z i).2| * Y (configPos Z)) :=
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hsum)).mul (hY.comp (pmz_configPos g N))
    refine le_trans (ht a ha ha' ρ heq N hN2 M A hM hA t ht0 _ hΦ2) ?_
    have h1 : Measurable (fun Z : Config g N => Pfun g s β a ρ (configPos Z) *
        Real.exp (s.val * β * Jlive g Z)) :=
      (hP.comp (pmz_configPos g N)).mul (Real.measurable_exp.comp (measurable_const.mul (pmz_Jlive g N)))
    have hF2 : Measurable (fun Z : Config g N => Set.indicator {Z : Config g N | InstRestr g s Z}
        (fun Z => ENNReal.ofReal (Pfun g s β a ρ (configPos Z) * Real.exp (s.val * β * Jlive g Z)) *
          (ENNReal.ofReal |∑ i, inner ℝ (d (configPos Z) i) (Z i).2| * Y (configPos Z))) Z) :=
      ((ENNReal.measurable_ofReal.comp h1).mul hΦ2).indicator (pmz_instRestr g s N)
    beta_reduce
    rw [initialLaw_split g hg s β Cρ hβ hCρ ρ heq N hN2 _ hF2]
    have hnn : 0 ≤ Ct * Real.exp (β * (M + Kfun M A t)) := (mul_pos hCt (Real.exp_pos _)).le
    have hpt : ∀ X : Fin N → Position g, PosDistinct g X →
        ∫⁻ V, Set.indicator {Z : Config g N | InstRestr g s Z}
          (fun Z => ENNReal.ofReal (Pfun g s β a ρ (configPos Z) * Real.exp (s.val * β * Jlive g Z)) *
            (ENNReal.ofReal |∑ i, inner ℝ (d (configPos Z) i) (Z i).2| * Y (configPos Z)))
            (fun i => (X i, V i))
          ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v)))
        ≤ ENNReal.ofReal Cv * Set.indicator {X | ¬ TwoClosePairs g X}
          (fun X => ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X *
            Real.sqrt (∑ i, ‖d X i‖^2)) * Y X) X := by
      intro X hX
      by_cases hT : TwoClosePairs g X
      · have h0 : ∀ V : Fin N → Pos, Set.indicator {Z : Config g N | InstRestr g s Z}
            (fun Z => ENNReal.ofReal (Pfun g s β a ρ (configPos Z) * Real.exp (s.val * β * Jlive g Z)) *
              (ENNReal.ofReal |∑ i, inner ℝ (d (configPos Z) i) (Z i).2| * Y (configPos Z)))
            (fun i => (X i, V i)) = 0 := fun V =>
          Set.indicator_of_notMem (fun h => (h : InstRestr g s (fun i => (X i, V i))).1 hT) _
        simp only [h0, lintegral_zero]
        exact zero_le
      · have hI : ENNReal.ofReal (Real.exp (s.val * β * (Sfun g X - 1))) *
            ∫⁻ V, Set.indicator {V : Fin N → Pos | ∀ i j : Fin N, i ≠ j →
                -1 < relEnergy g s (fun k => (X k, V k)) i j}
              (fun V => ENNReal.ofReal |∑ i, inner ℝ (d X i) (V i)|) V
              ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v)))
            ≤ ENNReal.ofReal (Cv * Sfun g X * Real.sqrt (∑ i, ‖d X i‖^2)) := by
          have h := hv N X hX hT (d X) 1 (le_refl 1)
          simp only [pow_one] at h
          have e : ((1:ℝ) + ((1:ℕ):ℝ)) / 2 = 1 := by norm_num
          refine h.trans (le_of_eq ?_)
          rw [e, Real.rpow_one]
        rw [lintegral_congr (fun V => vi_fiber_eval g s β a ρ
          (fun Z => ENNReal.ofReal |∑ i, inner ℝ (d (configPos Z) i) (Z i).2| * Y (configPos Z)) X hT V)]
        simp only [hcp]
        refine (vi_fiber2 g s β Cv hCv X (Pfun g s β a ρ X) (hPnn X) (Y X) (d X) (hS0 X)
          (Real.sqrt_nonneg _) hI).trans (le_of_eq ?_)
        rw [Set.indicator_of_mem (show X ∈ {X | ¬ TwoClosePairs g X} from hT)]
        exact mul_assoc _ _ _
    calc ENNReal.ofReal (Ct * Real.exp (β * (M + Kfun M A t))) *
          ∫⁻ X, ∫⁻ V, Set.indicator {Z : Config g N | InstRestr g s Z}
            (fun Z => ENNReal.ofReal (Pfun g s β a ρ (configPos Z) * Real.exp (s.val * β * Jlive g Z)) *
              (ENNReal.ofReal |∑ i, inner ℝ (d (configPos Z) i) (Z i).2| * Y (configPos Z)))
              (fun i => (X i, V i))
            ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v)))
            ∂(Measure.pi fun _ : Fin N => mu g ρ)
        = ∫⁻ X, ENNReal.ofReal (Ct * Real.exp (β * (M + Kfun M A t))) *
          ∫⁻ V, Set.indicator {Z : Config g N | InstRestr g s Z}
            (fun Z => ENNReal.ofReal (Pfun g s β a ρ (configPos Z) * Real.exp (s.val * β * Jlive g Z)) *
              (ENNReal.ofReal |∑ i, inner ℝ (d (configPos Z) i) (Z i).2| * Y (configPos Z)))
              (fun i => (X i, V i))
            ∂(Measure.pi fun _ : Fin N => volume.withDensity (fun v : Pos => ENNReal.ofReal (maxwell β v)))
            ∂(Measure.pi fun _ : Fin N => mu g ρ) := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ X, ENNReal.ofReal (Ct * Real.exp (β * (M + Kfun M A t))) *
          (ENNReal.ofReal Cv * Set.indicator {X | ¬ TwoClosePairs g X}
            (fun X => ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X *
              Real.sqrt (∑ i, ‖d X i‖^2)) * Y X) X)
            ∂(Measure.pi fun _ : Fin N => mu g ρ) :=
          lintegral_mono_ae (hPD.mono fun X hX => by gcongr; exact hpt X hX)
      _ = ∫⁻ X, ENNReal.ofReal (Ct * Cv * Real.exp (β * (M + Kfun M A t))) *
          Set.indicator {X | ¬ TwoClosePairs g X}
            (fun X => ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X *
              Real.sqrt (∑ i, ‖d X i‖^2)) * Y X) X
            ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
          refine lintegral_congr fun X => ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul hnn,
            show Ct * Real.exp (β * (M + Kfun M A t)) * Cv = Ct * Cv * Real.exp (β * (M + Kfun M A t)) by ring]
      _ = ENNReal.ofReal (Ct * Cv * Real.exp (β * (M + Kfun M A t))) * ∫⁻ X, Set.indicator {X | ¬ TwoClosePairs g X}
            (fun X => ENNReal.ofReal (Pfun g s β a ρ X * Sfun g X *
              Real.sqrt (∑ i, ‖d X i‖^2)) * Y X) X
            ∂(Measure.pi fun _ : Fin N => mu g ρ) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end ThermalChaos.StopProofs

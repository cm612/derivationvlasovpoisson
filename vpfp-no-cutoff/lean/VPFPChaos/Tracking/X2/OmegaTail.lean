module

public import VPFPChaos.Tracking.X2.OmegaEstimates

/-!
# X2: pair collision probability and the initial-component union bound

This file proves the pair collision estimate and the first conjunct of `trkX2Shared`:
the tail bound `P(omega > w) <= C N^{-1} w^{-3}` for `w > 1`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- **Pair collision bound.** Under two independent samples of `initialMeasure fIn`, with the
polynomial/Gaussian bound of `IsData`, the probability that their positions are within `δ` is
at most `trkX2_pairConst C0 m κ * δ³`. -/
theorem trkX2_pair_bound {fIn : Phase → ℝ} {C0 m κ : ℝ}
    (hfm : Measurable fIn) (hnn : ∀ z, 0 ≤ fIn z) (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (initialMeasure fIn).prod (initialMeasure fIn)
        {p : Phase × Phase | ‖p.1.1 - p.2.1‖ ≤ δ}
      ≤ ENNReal.ofReal (trkX2_pairConst C0 m κ * δ ^ 3) := by
  classical
  set A : Pos → ℝ≥0∞ := fun x => ENNReal.ofReal (C0 * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) with hA
  set E : Pos → ℝ≥0∞ := fun v => ENNReal.ofReal (Real.exp (-(κ * ‖v‖ ^ 2))) with hE
  set S : Set (Phase × Phase) := {p | ‖p.1.1 - p.2.1‖ ≤ δ} with hS
  have hSm : MeasurableSet S := by
    have hcont : Continuous fun p : Phase × Phase => ‖p.1.1 - p.2.1‖ := by fun_prop
    exact (isClosed_le hcont continuous_const).measurableSet
  have hfm' : Measurable fun z : Phase => ENNReal.ofReal (fIn z) :=
    ENNReal.measurable_ofReal.comp hfm
  have hprod : (initialMeasure fIn).prod (initialMeasure fIn)
      = (volume : Measure (Phase × Phase)).withDensity
          (fun p : Phase × Phase => ENNReal.ofReal (fIn p.1) * ENNReal.ofReal (fIn p.2)) := by
    unfold initialMeasure
    rw [prod_withDensity hfm' hfm']
    rfl
  have hmajor : S.indicator (fun p : Phase × Phase =>
      ENNReal.ofReal (fIn p.1) * ENNReal.ofReal (fIn p.2)) ≤
      fun p : Phase × Phase => if ‖p.1.1 - p.2.1‖ ≤ δ then
        A p.1.1 * E p.1.2 * (A p.2.1 * E p.2.2) else 0 := by
    intro p
    by_cases hp : p ∈ S
    · have hp' : ‖p.1.1 - p.2.1‖ ≤ δ := hp
      simp only [Set.indicator_of_mem hp, hp', if_true]
      have h1 : ENNReal.ofReal (fIn p.1) ≤ A p.1.1 * E p.1.2 := by
        have hle := hbound p.1
        have hpos0 : 0 ≤ C0 * (1 + ‖p.1.1‖ ^ 2) ^ (-(m / 2)) := by positivity
        calc ENNReal.ofReal (fIn p.1)
            ≤ ENNReal.ofReal (C0 * (1 + ‖p.1.1‖ ^ 2) ^ (-(m / 2)) *
                Real.exp (-(κ * ‖p.1.2‖ ^ 2))) := ENNReal.ofReal_le_ofReal hle
          _ = ENNReal.ofReal (C0 * (1 + ‖p.1.1‖ ^ 2) ^ (-(m / 2))) *
                ENNReal.ofReal (Real.exp (-(κ * ‖p.1.2‖ ^ 2))) :=
              ENNReal.ofReal_mul hpos0
          _ = A p.1.1 * E p.1.2 := rfl
      have h2 : ENNReal.ofReal (fIn p.2) ≤ A p.2.1 * E p.2.2 := by
        have hle := hbound p.2
        have hpos0 : 0 ≤ C0 * (1 + ‖p.2.1‖ ^ 2) ^ (-(m / 2)) := by positivity
        calc ENNReal.ofReal (fIn p.2)
            ≤ ENNReal.ofReal (C0 * (1 + ‖p.2.1‖ ^ 2) ^ (-(m / 2)) *
                Real.exp (-(κ * ‖p.2.2‖ ^ 2))) := ENNReal.ofReal_le_ofReal hle
          _ = ENNReal.ofReal (C0 * (1 + ‖p.2.1‖ ^ 2) ^ (-(m / 2))) *
                ENNReal.ofReal (Real.exp (-(κ * ‖p.2.2‖ ^ 2))) :=
              ENNReal.ofReal_mul hpos0
          _ = A p.2.1 * E p.2.2 := rfl
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    · have hp' : ¬ ‖p.1.1 - p.2.1‖ ≤ δ := hp
      simp [Set.indicator_of_notMem hp, hp']
  have hbound_int : (initialMeasure fIn).prod (initialMeasure fIn) S
      ≤ ∫⁻ p : Phase × Phase, (if ‖p.1.1 - p.2.1‖ ≤ δ then
          A p.1.1 * E p.1.2 * (A p.2.1 * E p.2.2) else 0)
          ∂(volume : Measure (Phase × Phase)) := by
    calc (initialMeasure fIn).prod (initialMeasure fIn) S
        = ∫⁻ p in S, ENNReal.ofReal (fIn p.1) * ENNReal.ofReal (fIn p.2)
            ∂(volume : Measure (Phase × Phase)) := by
          rw [hprod, withDensity_apply _ hSm]
      _ ≤ ∫⁻ p : Phase × Phase, S.indicator
            (fun p : Phase × Phase => ENNReal.ofReal (fIn p.1) * ENNReal.ofReal (fIn p.2)) p
            ∂(volume : Measure (Phase × Phase)) := by
          rw [← lintegral_indicator hSm]
      _ ≤ _ := lintegral_mono hmajor
  set M : ℝ≥0∞ := ENNReal.ofReal C0 with hM
  set G : ℝ≥0∞ := ENNReal.ofReal (trkX2_velInt κ) with hG
  have hMtop : M ≠ ⊤ := ENNReal.ofReal_ne_top
  have hGtop : G ≠ ⊤ := ENNReal.ofReal_ne_top
  have hEne : ∀ v : Pos, E v ≠ ⊤ := fun v => ENNReal.ofReal_ne_top
  have hAle : ∀ x : Pos, A x ≤ M := by
    intro x
    have hq : (1 + ‖x‖ ^ 2) ^ (-(m / 2)) ≤ 1 := trkX2_poly_le_one m (by linarith) x
    have h1 : C0 * (1 + ‖x‖ ^ 2) ^ (-(m / 2)) ≤ C0 * 1 :=
      mul_le_mul_of_nonneg_left hq hC0.le
    simpa [A, M] using ENNReal.ofReal_le_ofReal (by linarith)
  have hEint : ∫⁻ v : Pos, E v ∂(volume : Measure Pos) = G := trkX2_velInt_eq_lintegral κ hκ
  have hAint : ∫⁻ x : Pos, A x ∂(volume : Measure Pos)
      = ENNReal.ofReal (C0 * trkX2_posInt m) := by
    have hAeq : A = fun x : Pos => ENNReal.ofReal C0 *
        ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) := by
      funext x
      unfold A
      exact ENNReal.ofReal_mul (by positivity)
    calc ∫⁻ x : Pos, A x ∂(volume : Measure Pos)
        = ∫⁻ x : Pos, ENNReal.ofReal C0 *
            ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) ∂(volume : Measure Pos) := by
          rw [hAeq]
      _ = ENNReal.ofReal C0 *
            ∫⁻ x : Pos, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2)))
              ∂(volume : Measure Pos) :=
          lintegral_const_mul'' _
            ((ENNReal.measurable_ofReal.comp (by fun_prop : Measurable fun x : Pos =>
              (1 + ‖x‖ ^ 2) ^ (-(m / 2)))).aemeasurable)
      _ = ENNReal.ofReal C0 * ENNReal.ofReal (trkX2_posInt m) :=
          congrArg _ (trkX2_posInt_eq_lintegral m hm)
      _ = ENNReal.ofReal (C0 * trkX2_posInt m) :=
          (ENNReal.ofReal_mul (by linarith)).symm
  have hmain := trkX2_lintegral_pair_majorant (A := A) (E := E) (M := M) (G := G) (δ := δ)
    hAle hMtop hEne hEint hGtop
  refine hbound_int.trans (hmain.trans ?_)
  have hvolunit : ENNReal.ofReal ((4 * Real.pi / 3) * δ ^ 3)
      = ENNReal.ofReal (4 * Real.pi / 3) * ENNReal.ofReal (δ ^ 3) :=
    ENNReal.ofReal_mul (by positivity)
  rw [hAint, hvolunit]
  have hrewrite : ENNReal.ofReal (C0 * trkX2_posInt m) *
        (M * G * G * (ENNReal.ofReal (4 * Real.pi / 3) * ENNReal.ofReal (δ ^ 3)))
      = ENNReal.ofReal (trkX2_pairConst C0 m κ * δ ^ 3) := by
    have hC0nn : 0 ≤ C0 := hC0.le
    have hposnn : 0 ≤ trkX2_posInt m := trkX2_posInt_nonneg m
    have hVnn : 0 ≤ 4 * Real.pi / 3 := by positivity
    have hδnn : 0 ≤ δ ^ 3 := by positivity
    have hvnn : 0 ≤ trkX2_velInt κ := trkX2_velInt_nonneg κ
    have hM' : M = ENNReal.ofReal C0 := rfl
    have hG' : G = ENNReal.ofReal (trkX2_velInt κ) := rfl
    have hr : (C0 * trkX2_posInt m) * (C0 * trkX2_velInt κ) * trkX2_velInt κ *
        (4 * Real.pi / 3) * (δ ^ 3) = trkX2_pairConst C0 m κ * δ ^ 3 := by
      unfold trkX2_pairConst
      ring
    rw [hM', hG']
    have hL : ENNReal.ofReal (C0 * trkX2_posInt m) *
        (ENNReal.ofReal C0 * ENNReal.ofReal (trkX2_velInt κ) * ENNReal.ofReal (trkX2_velInt κ) *
          (ENNReal.ofReal (4 * Real.pi / 3) * ENNReal.ofReal (δ ^ 3))) =
        ENNReal.ofReal ((C0 * trkX2_posInt m) * (C0 * trkX2_velInt κ) * trkX2_velInt κ *
          (4 * Real.pi / 3) * (δ ^ 3)) := by
      repeat rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1 <;> ring
    rw [hL, ← hr]
  rw [hrewrite]


/-- **The omega union bound** (first conjunct of `trkX2Shared`). -/
theorem trkX2_omega_tail_proved :
    ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
      ∃ c : ℝ, 0 < c ∧ ∃ L0 : ℝ, 0 < L0 ∧ ∃ C : ℝ, 0 < C ∧
        ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
          ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
            (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
            IsData T C0 m κ ν fIn W E γ →
            ∀ w : ℝ, 1 < w →
              (sampleLaw N fIn W)
                  {ω : Config N × Noise N |
                    ENNReal.ofReal w < trkX2_omega (trkX2_initX ω)}
                ≤ ENNReal.ofReal (C * (N : ℝ)⁻¹ * (w ^ 3)⁻¹) := by
  intro T C0 m κ hT hm hκ
  refine ⟨1, by norm_num, 1, by norm_num, |trkX2_pairConst C0 m κ| + 1, by positivity, ?_⟩
  intro N ν hN hRange fIn W E γ hData w hw
  have hdata_bound := hData.bound
  have hdata_nn := hData.nonneg
  have hdata_mass := hData.mass
  have hfm := hData.measurable
  have hC0 : 0 < C0 := trkX2_C0_pos hdata_nn hdata_mass hdata_bound
  set μ : Measure Phase := initialMeasure fIn with hμ
  haveI hμprob : IsProbabilityMeasure μ := trkX2_initialMeasure_isProb fIn hdata_mass
  haveI := hData.wiener.isProbabilityMeasure
  haveI hnoiseProb : IsProbabilityMeasure (Measure.pi fun _ : Fin N => W) := inferInstance
  set δ : ℝ := ((N : ℝ) * w)⁻¹ with hδ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hwpos : 0 < w := by linarith
  have hδpos : 0 < δ := by unfold δ; positivity
  have hsample : (sampleLaw N fIn W)
      {ω : Config N × Noise N | ENNReal.ofReal w < trkX2_omega (trkX2_initX ω)}
      = (Measure.pi fun _ : Fin N => μ)
          {X : Config N | ENNReal.ofReal w < trkX2_omega (fun i => (X i).1)} := by
    unfold sampleLaw
    have hset : {ω : Config N × Noise N |
          ENNReal.ofReal w < trkX2_omega (trkX2_initX ω)}
        = {X : Config N | ENNReal.ofReal w < trkX2_omega (fun i => (X i).1)}
          ×ˢ Set.univ := by
      ext ω
      constructor
      · intro h
        exact ⟨h, trivial⟩
      · intro h
        exact h.1
    rw [hset, Measure.prod_prod, measure_univ, mul_one]
  rw [hsample]
  set S : Fin N × Fin N → Set (Config N) := fun p =>
    {X : Config N | p.1 < p.2 ∧
      trkX2_dist (fun i => (X i).1) p.1 p.2 ≤ δ} with hS
  have hsubset : {X : Config N | ENNReal.ofReal w < trkX2_omega (fun i => (X i).1)}
      ⊆ ⋃ p : Fin N × Fin N, S p := by
    intro X hX
    have hSlt : ENNReal.ofReal w <
        ⨆ i : Fin N, ⨆ j : Fin N,
          (if i < j then
            (if trkX2_dist (fun i => (X i).1) i j = 0 then ⊤
             else ENNReal.ofReal (((N : ℝ) * trkX2_dist (fun i => (X i).1) i j)⁻¹))
           else 0) := by
      have hw1 : (1 : ℝ≥0∞) < ENNReal.ofReal w := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff hwpos).2 hw
      change ENNReal.ofReal w < trkX2_omega (fun i => (X i).1) at hX
      unfold trkX2_omega at hX
      have hmax := lt_max_iff.mp hX
      rcases hmax with h1 | h2
      · exact absurd h1 (not_lt_of_ge hw1.le)
      · exact h2
    rw [lt_iSup_iff] at hSlt
    obtain ⟨i, hi⟩ := hSlt
    rw [lt_iSup_iff] at hi
    obtain ⟨j, hj⟩ := hi
    by_cases hij : i < j
    · simp only [hij, if_true] at hj
      have hdistpos : trkX2_dist (fun i => (X i).1) i j < δ := by
        by_cases hzero : trkX2_dist (fun i => (X i).1) i j = 0
        · exact lt_of_le_of_lt (le_of_eq hzero) hδpos
        · have hvalpos : 0 < ((N : ℝ) * trkX2_dist (fun i => (X i).1) i j)⁻¹ := by
            have hd : 0 < trkX2_dist (fun i => (X i).1) i j :=
              lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
            positivity
          rw [if_neg hzero] at hj
          have hwlt : w < ((N : ℝ) * trkX2_dist (fun i => (X i).1) i j)⁻¹ :=
            (ENNReal.ofReal_lt_ofReal_iff hvalpos).1 hj
          have hposNd : 0 < (N : ℝ) * trkX2_dist (fun i => (X i).1) i j := by
            have hd : 0 < trkX2_dist (fun i => (X i).1) i j :=
              lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
            exact mul_pos hNpos hd
          have hprod : w * ((N : ℝ) * trkX2_dist (fun i => (X i).1) i j) < 1 := by
            have hmul := mul_lt_mul_of_pos_right hwlt hposNd
            rwa [inv_mul_cancel₀ hposNd.ne'] at hmul
          have hwd : w * (N : ℝ) * trkX2_dist (fun i => (X i).1) i j < 1 := by nlinarith
          have hwd' : trkX2_dist (fun i => (X i).1) i j * ((N : ℝ) * w) < 1 := by
            nlinarith
          show trkX2_dist (fun i => (X i).1) i j < ((N : ℝ) * w)⁻¹
          have hposNw : 0 < (N : ℝ) * w := by positivity
          calc trkX2_dist (fun i => (X i).1) i j
              = trkX2_dist (fun i => (X i).1) i j * ((N : ℝ) * w) * ((N : ℝ) * w)⁻¹ := by
                field_simp [hposNw.ne']
            _ < 1 * ((N : ℝ) * w)⁻¹ :=
                mul_lt_mul_of_pos_right hwd' (inv_pos.mpr hposNw)
            _ = ((N : ℝ) * w)⁻¹ := by ring
      refine Set.mem_iUnion.2 ⟨(i, j), ?_⟩
      exact ⟨hij, hdistpos.le⟩
    · simp [hij] at hj
  calc (Measure.pi fun _ : Fin N => μ)
        {X : Config N | ENNReal.ofReal w < trkX2_omega (fun i => (X i).1)}
      ≤ (Measure.pi fun _ : Fin N => μ) (⋃ p : Fin N × Fin N, S p) := measure_mono hsubset
    _ ≤ ∑ p : Fin N × Fin N, (Measure.pi fun _ : Fin N => μ) (S p) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _p : Fin N × Fin N,
          ENNReal.ofReal (trkX2_pairConst C0 m κ * δ ^ 3) := by
        apply Finset.sum_le_sum
        intro p hp
        by_cases hij : p.1 < p.2
        · have hne : p.1 ≠ p.2 := ne_of_lt hij
          have hmeas : MeasurableSet {q : Phase × Phase | ‖q.1.1 - q.2.1‖ ≤ δ} := by
            have hcont : Continuous fun q : Phase × Phase => ‖q.1.1 - q.2.1‖ := by fun_prop
            exact (isClosed_le hcont continuous_const).measurableSet
          have hpeq : S p = {X : Config N |
              (X p.1, X p.2) ∈ {q : Phase × Phase | ‖q.1.1 - q.2.1‖ ≤ δ}} := by
            ext X
            simp only [hS, Set.mem_setOf_eq, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨_, hd⟩
              simpa [trkX2_dist] using hd
            · intro hd
              refine ⟨hij, ?_⟩
              simpa [trkX2_dist] using hd
          rw [hpeq, trkX2_pi_pair_measure μ hne hmeas]
          exact trkX2_pair_bound hfm hdata_nn hC0 hm hκ hdata_bound hδpos.le
        · have hSe : S p = ∅ := by
            ext X
            simp [hS, hij]
          rw [hSe, measure_empty]
          positivity
    _ = (Fintype.card (Fin N × Fin N) : ℝ≥0∞) *
          ENNReal.ofReal (trkX2_pairConst C0 m κ * δ ^ 3) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ENNReal.ofReal (((N : ℝ) * (N : ℝ)) *
          (trkX2_pairConst C0 m κ * δ ^ 3)) := by
        simp only [Fintype.card_prod, Fintype.card_fin]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        push_cast
        ring_nf
    _ ≤ ENNReal.ofReal ((|trkX2_pairConst C0 m κ| + 1) * (N : ℝ)⁻¹ * (w ^ 3)⁻¹) := by
        apply ENNReal.ofReal_le_ofReal
        have hA : 0 ≤ trkX2_pairConst C0 m κ :=
          trkX2_pairConst_nonneg (C0 := C0) (m := m) (κ := κ) hC0.le
        have hAabs : |trkX2_pairConst C0 m κ| = trkX2_pairConst C0 m κ := abs_of_nonneg hA
        have hNpos' : 0 ≤ (N : ℝ)⁻¹ := by positivity
        have hwpos' : 0 ≤ (w ^ 3)⁻¹ := by positivity
        have hδcube : δ ^ 3 = ((N : ℝ) ^ 3)⁻¹ * (w ^ 3)⁻¹ := by
          unfold δ
          field_simp [hNpos.ne', hwpos.ne'] <;> ring
        have hN3 : (N : ℝ) * (N : ℝ) * (((N : ℝ) ^ 3)⁻¹ * (w ^ 3)⁻¹)
            = (N : ℝ)⁻¹ * (w ^ 3)⁻¹ := by
          field_simp [hNpos.ne']
        calc ((N : ℝ) * (N : ℝ)) * (trkX2_pairConst C0 m κ * δ ^ 3)
            = trkX2_pairConst C0 m κ *
                ((N : ℝ) * (N : ℝ) * (((N : ℝ) ^ 3)⁻¹ * (w ^ 3)⁻¹)) := by
              rw [hδcube]; ring
          _ = trkX2_pairConst C0 m κ * ((N : ℝ)⁻¹ * (w ^ 3)⁻¹) := by rw [hN3]
          _ ≤ (|trkX2_pairConst C0 m κ| + 1) * ((N : ℝ)⁻¹ * (w ^ 3)⁻¹) := by
              rw [hAabs]
              gcongr
              linarith
          _ = (|trkX2_pairConst C0 m κ| + 1) * (N : ℝ)⁻¹ * (w ^ 3)⁻¹ := by ring

end VPFPChaos.Tracking.X2

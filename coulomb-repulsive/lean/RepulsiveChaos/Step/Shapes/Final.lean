module
public import RepulsiveChaos.Step.Shapes.Union
public import RepulsiveChaos.Likelihood.Stop

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set Finset
open Classical
open scoped ENNReal

/-- The bad set of one channel is measurable. -/
lemma chanBad_measurable {d : ℝ} {N : ℕ} (ψ : Phase → ℝ) (hψm : Measurable ψ)
    (lamN lamM L Q : ℝ) : MeasurableSet (chanBad d ψ N lamN lamM L Q) := by
  have hcoord : ∀ (i : Fin N) (U : Finset GridCell),
      MeasurableSet {Z : Config N | inCubes d U (Z i).1} := by
    intro i U
    have hset : {Z : Config N | inCubes d U (Z i).1} =
        (fun Z : Config N => (Z i).1) ⁻¹' Ucube d U := by
      ext Z
      simp only [Set.mem_setOf_eq, Set.mem_preimage, mem_Ucube_iff]
    rw [hset]
    exact (Ucube_measurableSet d U).preimage
      (measurable_fst.comp (measurable_pi_apply i))
  have hocc : ∀ (S : Finset GridCell),
      MeasurableSet {Z : Config N | (occupiedLabels d S Z).Nonempty} := by
    intro S
    have hset : {Z : Config N | (occupiedLabels d S Z).Nonempty} =
        ⋃ i : Fin N, {Z : Config N | inCubes d S (Z i).1} := by
      ext Z
      simp [occupiedLabels, Finset.Nonempty]
    rw [hset]
    exact MeasurableSet.iUnion fun i => hcoord i S
  have hsum : ∀ (U : Finset GridCell),
      Measurable (fun Z : Config N => ∑ j ∈ univ.filter (fun j => inCubes d U (Z j).1), ψ (Z j)) := by
    intro U
    simp only [Finset.sum_filter]
    refine Finset.measurable_sum _ fun j _ => ?_
    exact Measurable.ite (hcoord j U) (hψm.comp (measurable_pi_apply j)) measurable_const
  have key : chanBad d ψ N lamN lamM L Q =
      ⋃ (m : ℕ) (cells : Fin m → Finset GridCell),
        {Z : Config N | (∀ l, CubeConnected d (cells l) ∧ (occupiedLabels d (cells l) Z).Nonempty) ∧
          (∀ l l', l ≠ l' → Disjoint (cells l) (cells l')) ∧
          thetaC lamN lamM L Q cells <
            ∑ j ∈ univ.filter (fun j => inCubes d (univ.biUnion cells) (Z j).1), ψ (Z j)} := by
    ext Z
    simp only [chanBad, Set.mem_setOf_eq, Set.mem_iUnion]
  rw [key]
  refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun cells => ?_
  have hA : MeasurableSet {Z : Config N |
      ∀ l, CubeConnected d (cells l) ∧ (occupiedLabels d (cells l) Z).Nonempty} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun l => (MeasurableSet.const _).inter (hocc (cells l))
  have hB : MeasurableSet {Z : Config N | ∀ l l', l ≠ l' → Disjoint (cells l) (cells l')} :=
    MeasurableSet.const _
  have hC : MeasurableSet {Z : Config N | thetaC lamN lamM L Q cells <
      ∑ j ∈ univ.filter (fun j => inCubes d (univ.biUnion cells) (Z j).1), ψ (Z j)} :=
    measurableSet_lt measurable_const (hsum (univ.biUnion cells))
  exact hA.inter (hB.inter hC)

/-- An exponential bound with a linear exponent. -/
lemma exp_bound_of {M lam : ℝ} (hM0 : 0 ≤ M) (h : 2 * M ≤ lam) :
    4 * M ≤ 3 * Real.exp (lam * Real.log 2) := by
  have hl : (2:ℝ) / 3 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hlam0 : 0 ≤ lam := by linarith
  have he : lam * Real.log 2 + 1 ≤ Real.exp (lam * Real.log 2) := by
    have := Real.add_one_le_exp (lam * Real.log 2)
    linarith
  have h2 : lam * (2 / 3) ≤ lam * Real.log 2 := mul_le_mul_of_nonneg_left hl hlam0
  linarith

/-- A small-constant bound. -/
lemma small_c3 {K c : ℝ} (hK : 0 ≤ K) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h : K * c ≤ 1) :
    K * c ^ 3 ≤ 1 := by
  have h2 : c ^ 2 ≤ 1 := by nlinarith
  have h3 : c ^ 3 ≤ c := by
    have : c ^ 3 = c * c ^ 2 := by ring
    nlinarith
  calc K * c ^ 3 ≤ K * c := mul_le_mul_of_nonneg_left h3 hK
    _ ≤ 1 := h

/-- The exponential factor of the count bound at a large exponent. -/
lemma exp_small {x : ℝ} (hx : 1 + Real.log 72900 ≤ x) : 729 * Real.exp (1 - x) ≤ 1 / 100 := by
  have h1 : Real.exp (1 - x) ≤ Real.exp (-Real.log 72900) := Real.exp_le_exp.2 (by linarith)
  rw [Real.exp_neg, Real.exp_log (by norm_num)] at h1
  calc 729 * Real.exp (1 - x) ≤ 729 * (72900:ℝ)⁻¹ := by gcongr
    _ = 1 / 100 := by norm_num


/-- The good-set statement of `cube_shape_test`, proved from the channel bounds. -/
theorem cube_shape_main (δ T pad Cdata cdata η : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hη : 0 < η) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < C ∧
    ∀ a : ℝ, 1 ≤ a → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t N) G ∧
      ∀ Z ∈ G, ∀ m : ℕ, ∀ cells : Fin m → Finset GridCell,
        (∀ l, CubeConnected (c₀*spacingD N) (cells l) ∧
          (occupiedLabels (c₀*spacingD N) (cells l) Z).Nonempty) →
        (∀ l l', l ≠ l' → Disjoint (cells l) (cells l')) →
        let n := ∑ l, (cells l).card
        let S := Finset.univ.filter (fun i : Fin N =>
          ∃ l : Fin m, inCubes (c₀*spacingD N) (cells l) (Z i).1)
        (S.card:ℝ) ≤ η*n + C*(m*logScale N+a*likelihoodScale δ N) ∧
        (∑ i ∈ S, ‖(Z i).2‖) ≤ C*(n+m*logScale N+a*likelihoodScale δ N) := by
  by_cases hpos : 0 < Cdata ∧ 0 < cdata
  swap
  · exact ⟨1, 1, one_pos, le_rfl, one_pos, fun a _ => ⟨0, fun f hf => absurd ⟨hf.C_pos, hf.c_pos⟩ hpos⟩⟩
  obtain ⟨hC, hc⟩ := hpos
  obtain ⟨Ix, hIx⟩ : ∃ r : ℝ, r = ∫ x : Pos, Real.exp (-cdata * ‖x‖) := ⟨_, rfl⟩
  obtain ⟨Iv, hIv⟩ : ∃ r : ℝ, r = ∫ v : Pos, Real.exp (-(cdata / 2) * ‖v‖) := ⟨_, rfl⟩
  have hIx0 : 0 ≤ Ix := by rw [hIx]; exact integral_nonneg fun x => (Real.exp_pos _).le
  have hIv0 : 0 ≤ Iv := by rw [hIv]; exact integral_nonneg fun v => (Real.exp_pos _).le
  obtain ⟨l, hl⟩ : ∃ r : ℝ, r = (1 + Real.log 72900) / η := ⟨_, rfl⟩
  have hlog0 : 0 < Real.log 72900 := Real.log_pos (by norm_num)
  have hl0 : 0 < l := by rw [hl]; exact div_pos (by linarith) hη
  have hlη : l * η = 1 + Real.log 72900 := by rw [hl]; field_simp
  obtain ⟨Kc, hKc⟩ : ∃ r : ℝ, r = Cdata * Real.exp l * Iv := ⟨_, rfl⟩
  obtain ⟨Ks, hKs⟩ : ∃ r : ℝ, r = Cdata * Real.exp 0 * Iv := ⟨_, rfl⟩
  obtain ⟨Mc, hMc⟩ : ∃ r : ℝ, r = Cdata * Real.exp l * (Ix * Iv) := ⟨_, rfl⟩
  obtain ⟨Ms, hMs⟩ : ∃ r : ℝ, r = Cdata * Real.exp 0 * (Ix * Iv) := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by
    rw [hKc]; exact mul_nonneg (mul_nonneg hC.le (Real.exp_pos _).le) hIv0
  have hKs0 : 0 ≤ Ks := by
    rw [hKs]; exact mul_nonneg (mul_nonneg hC.le (Real.exp_pos _).le) hIv0
  have hMc0 : 0 ≤ Mc := by
    rw [hMc]; exact mul_nonneg (mul_nonneg hC.le (Real.exp_pos _).le) (mul_nonneg hIx0 hIv0)
  have hMs0 : 0 ≤ Ms := by
    rw [hMs]; exact mul_nonneg (mul_nonneg hC.le (Real.exp_pos _).le) (mul_nonneg hIx0 hIv0)
  obtain ⟨c₀, hc₀⟩ : ∃ r : ℝ, r = 1 / (1 + Kc + Ks) := ⟨_, rfl⟩
  have hden : 0 < 1 + Kc + Ks := by linarith
  have hc0pos : 0 < c₀ := by rw [hc₀]; exact div_pos one_pos hden
  have hc0le : c₀ ≤ 1 := by
    rw [hc₀, div_le_one hden]; linarith
  have hKc_c0 : Kc * c₀ ≤ 1 := by
    rw [hc₀, mul_one_div, div_le_one hden]; linarith
  have hKs_c0 : Ks * c₀ ≤ 1 := by
    rw [hc₀, mul_one_div, div_le_one hden]; linarith
  obtain ⟨C, hCdef⟩ : ∃ r : ℝ, r = (2 * Mc + 1) / l +
      (2 * Ms + 1 + Real.log 72900) / (cdata / 2) + 1 := ⟨_, rfl⟩
  have hX0 : 0 ≤ (2 * Mc + 1) / l := div_nonneg (by linarith) hl0.le
  have hY0 : 0 ≤ (2 * Ms + 1 + Real.log 72900) / (cdata / 2) :=
    div_nonneg (by linarith) (by linarith)
  have hCpos : 0 < C := by rw [hCdef]; linarith
  have hC1 : (2 * Mc + 1) / l ≤ C := by rw [hCdef]; linarith
  have hC2 : (2 * Ms + 1 + Real.log 72900) / (cdata / 2) ≤ C := by rw [hCdef]; linarith
  have hCl : 2 * Mc + 1 ≤ C * l := (div_le_iff₀ hl0).1 hC1
  have hCs : 2 * Ms + 1 + Real.log 72900 ≤ C * (cdata / 2) :=
    (div_le_iff₀ (by linarith : (0:ℝ) < cdata / 2)).1 hC2
  refine ⟨c₀, C, hc0pos, hc0le, hCpos, fun a ha => ⟨0, ?_⟩⟩
  intro f hf N _ hN2 t ht
  have htP : t ∈ paddedWindow T pad := stop_padded hf ht
  have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : 1 ≤ N := by omega
  have hspace : 0 < spacingD N := by
    unfold spacingD; exact Real.rpow_pos_of_pos hN0 _
  have hdpos : 0 < c₀ * spacingD N := mul_pos hc0pos hspace
  have hD3 : (spacingD N) ^ 3 = 1 / (N:ℝ) := by
    unfold spacingD
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
    rw [Real.rpow_neg_one]
  have hNd : (N:ℝ) * (c₀ * spacingD N) ^ 3 = c₀ ^ 3 := by
    rw [mul_pow, hD3]; field_simp
  have hFex : ∀ (c : GridCell) (n : ℕ), ∃ F : Finset (Finset GridCell),
      F.card ≤ 27 ^ (2 * n + 1) ∧
        ∀ S : Finset GridCell, CubeConnected (c₀ * spacingD N) S → c ∈ S → S.card = n → S ∈ F :=
    fun c n => cube_shapes_count hdpos c n
  choose F hFcard hFmem using hFex
  have hp0 : 0 < likelihoodScale δ N := by
    unfold likelihoodScale; exact Real.rpow_pos_of_pos hN0 _
  have hQ : 0 ≤ a * likelihoodScale δ N := mul_nonneg (by linarith) hp0.le
  have hLog : Real.log (2 * (N:ℝ)) = logScale N := rfl
  -- count channel
  have hψc : ∀ z : Phase, (fun _ : Phase => l) z ≤ l + cdata / 2 * ‖z.2‖ := fun z => by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ cdata / 2) (norm_nonneg z.2)
    show l ≤ l + cdata / 2 * ‖z.2‖
    linarith
  have hMc_le : ∫ z, Real.exp ((fun _ : Phase => l) z) ∂(oneLaw f t) ≤ Mc := by
    rw [oneLaw_integral (density_continuous hf htP).measurable (fun z => (hf.positive t htP z).le)]
    have h := weight_moment hf htP (L₀ := l) (ψ := fun _ : Phase => l) measurable_const hψc
    rw [← hIx, ← hIv] at h
    calc ∫ z, f t z * Real.exp ((fun _ : Phase => l) z)
        = ∫ z, Real.exp ((fun _ : Phase => l) z) * f t z :=
          integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
      _ ≤ Cdata * Real.exp l * (Ix * Iv) := h
      _ = Mc := hMc.symm
  have hMc_hyp : 4 * (∫ z, Real.exp ((fun _ : Phase => l) z) ∂(oneLaw f t)) ≤
      3 * Real.exp (l * C * Real.log 2) :=
    exp_bound_of (integral_nonneg fun z => (Real.exp_pos _).le)
      (by linarith [hMc_le, hCl, mul_comm C l])
  have hcount := channel_bound (ψ := fun _ : Phase => l) (L₀ := l) hf htP measurable_const hψc
    hdpos hN1 F hFmem hFcard c₀ Kc
    (by rw [hKc, hIv]) (small_c3 hKc0 hc0pos.le hc0le hKc_c0) (hNd) (l * η) (l * C) (a * likelihoodScale δ N)
    (exp_small (le_of_eq hlη.symm)) (by linarith [hCl, mul_comm C l]) hQ hMc_hyp
  -- speed channel
  have hψs_m : Measurable (fun z : Phase => cdata / 2 * ‖z.2‖) :=
    (continuous_const.mul continuous_snd.norm).measurable
  have hψs : ∀ z : Phase, (fun z : Phase => cdata / 2 * ‖z.2‖) z ≤ 0 + cdata / 2 * ‖z.2‖ :=
    fun z => by rw [zero_add]
  have hMs_le : ∫ z, Real.exp ((fun z : Phase => cdata / 2 * ‖z.2‖) z) ∂(oneLaw f t) ≤ Ms := by
    rw [oneLaw_integral (density_continuous hf htP).measurable (fun z => (hf.positive t htP z).le)]
    have h := weight_moment hf htP (L₀ := 0) (ψ := fun z : Phase => cdata / 2 * ‖z.2‖) hψs_m hψs
    rw [← hIx, ← hIv] at h
    calc ∫ z, f t z * Real.exp ((fun z : Phase => cdata / 2 * ‖z.2‖) z)
        = ∫ z, Real.exp ((fun z : Phase => cdata / 2 * ‖z.2‖) z) * f t z :=
          integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
      _ ≤ Cdata * Real.exp 0 * (Ix * Iv) := h
      _ = Ms := hMs.symm
  have hMs_hyp : 4 * (∫ z, Real.exp ((fun z : Phase => cdata / 2 * ‖z.2‖) z) ∂(oneLaw f t)) ≤
      3 * Real.exp (cdata / 2 * C * Real.log 2) :=
    exp_bound_of (integral_nonneg fun z => (Real.exp_pos _).le)
      (by linarith [hMs_le, hCs, mul_comm C (cdata / 2)])
  have hspeed := channel_bound (ψ := fun z : Phase => cdata / 2 * ‖z.2‖) (L₀ := 0) hf htP hψs_m hψs
    hdpos hN1 F hFmem hFcard c₀ Ks
    (by rw [hKs, hIv]) (small_c3 hKs0 hc0pos.le hc0le hKs_c0) hNd (cdata / 2 * C) (cdata / 2 * C)
    (a * likelihoodScale δ N)
    (exp_small (by linarith [hCs, mul_comm C (cdata / 2)])) (by linarith [hCs, mul_comm C (cdata / 2)]) hQ
    hMs_hyp
  obtain ⟨A, hA⟩ : ∃ A : Set (Config N), A = chanBad (c₀ * spacingD N) (fun _ : Phase => l) N
      (l * η) (l * C) (Real.log (2 * N)) (a * likelihoodScale δ N) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Set (Config N), B = chanBad (c₀ * spacingD N)
      (fun z : Phase => cdata / 2 * ‖z.2‖) N (cdata / 2 * C) (cdata / 2 * C)
      (Real.log (2 * N)) (a * likelihoodScale δ N) := ⟨_, rfl⟩
  have hAm : MeasurableSet A := by
    rw [hA]; exact chanBad_measurable (d := c₀ * spacingD N) (N := N) _ measurable_const _ _ _ _
  have hBm : MeasurableSet B := by
    rw [hB]; exact chanBad_measurable (d := c₀ * spacingD N) (N := N) _ hψs_m _ _ _ _
  have hAμ : (Measure.pi fun _ : Fin N => oneLaw f t) A ≤
      ENNReal.ofReal (Real.exp (-(a * likelihoodScale δ N)) / 3) := by
    rw [hA]; exact hcount
  have hBμ : (Measure.pi fun _ : Fin N => oneLaw f t) B ≤
      ENNReal.ofReal (Real.exp (-(a * likelihoodScale δ N)) / 3) := by
    rw [hB]; exact hspeed
  refine ⟨{Z : Config N | Z ∉ A ∧ Z ∉ B}, ?_, ?_⟩
  · unfold SampleGood
    refine ⟨hAm.compl.inter hBm.compl, ?_⟩
    show (Measure.pi fun _ : Fin N => oneLaw f t) {Z : Config N | Z ∉ A ∧ Z ∉ B}ᶜ ≤ _
    have hsub : {Z : Config N | Z ∉ A ∧ Z ∉ B}ᶜ ⊆ A ∪ B := by
      intro Z hZ
      by_contra h
      exact hZ (show Z ∉ A ∧ Z ∉ B from ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩)
    calc (Measure.pi fun _ : Fin N => oneLaw f t) {Z : Config N | Z ∉ A ∧ Z ∉ B}ᶜ
        ≤ (Measure.pi fun _ : Fin N => oneLaw f t) (A ∪ B) := measure_mono hsub
      _ ≤ (Measure.pi fun _ : Fin N => oneLaw f t) A + (Measure.pi fun _ : Fin N => oneLaw f t) B :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-(a * likelihoodScale δ N)) / 3) +
          ENNReal.ofReal (Real.exp (-(a * likelihoodScale δ N)) / 3) := add_le_add hAμ hBμ
      _ = ENNReal.ofReal (Real.exp (-(a * likelihoodScale δ N)) / 3 +
          Real.exp (-(a * likelihoodScale δ N)) / 3) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (1 * Real.exp (-a * likelihoodScale δ N)) :=
          ENNReal.ofReal_le_ofReal (by
            rw [one_mul, neg_mul]
            linarith [Real.exp_pos (-(a * likelihoodScale δ N))])
  · intro Z hZ m cells hcells hdisj
    intro n S
    obtain ⟨hZA, hZB⟩ := hZ
    rw [hA] at hZA
    rw [hB] at hZB
    have hSS : S = Finset.univ.filter (fun j : Fin N =>
        inCubes (c₀ * spacingD N) (Finset.univ.biUnion cells) (Z j).1) := by
      have hpred : ∀ i : Fin N, (∃ l' : Fin m, inCubes (c₀ * spacingD N) (cells l') (Z i).1) ↔
          inCubes (c₀ * spacingD N) (Finset.univ.biUnion cells) (Z i).1 := by
        intro i
        simp only [inCubes, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨l', c, hc, hx⟩
          exact ⟨c, ⟨l', hc⟩, hx⟩
        · rintro ⟨c, ⟨l', hc⟩, hx⟩
          exact ⟨l', c, hc, hx⟩
      rw [show S = Finset.univ.filter (fun i : Fin N =>
        ∃ l' : Fin m, inCubes (c₀ * spacingD N) (cells l') (Z i).1) from rfl]
      exact Finset.filter_congr fun i _ => hpred i
    have hn : (n : ℝ) = ∑ l' : Fin m, ((cells l').card : ℝ) := by
      show ((∑ l' : Fin m, (cells l').card : ℕ) : ℝ) = _
      rw [Nat.cast_sum]
    have hcountNB : ∑ j ∈ Finset.univ.filter (fun j : Fin N =>
          inCubes (c₀ * spacingD N) (Finset.univ.biUnion cells) (Z j).1), (fun _ : Phase => l) (Z j)
        ≤ thetaC (l * η) (l * C) (Real.log (2 * N)) (a * likelihoodScale δ N) cells := by
      by_contra hlt
      push_neg at hlt
      exact hZA ⟨m, cells, hcells, hdisj, hlt⟩
    have hspeedNB : ∑ j ∈ Finset.univ.filter (fun j : Fin N =>
          inCubes (c₀ * spacingD N) (Finset.univ.biUnion cells) (Z j).1),
          (fun z : Phase => cdata / 2 * ‖z.2‖) (Z j)
        ≤ thetaC (cdata / 2 * C) (cdata / 2 * C) (Real.log (2 * N)) (a * likelihoodScale δ N) cells := by
      by_contra hlt
      push_neg at hlt
      exact hZB ⟨m, cells, hcells, hdisj, hlt⟩
    simp only [Finset.sum_const, nsmul_eq_mul, thetaC] at hcountNB
    simp only [thetaC] at hspeedNB
    rw [← Finset.mul_sum] at hspeedNB
    rw [hSS, show logScale N = Real.log (2 * N) from rfl]
    constructor
    · refine le_of_mul_le_mul_right ?_ hl0
      rw [hn]
      linear_combination hcountNB
    · rw [hn]
      refine le_of_mul_le_mul_left ?_ (by linarith : (0:ℝ) < cdata / 2)
      linear_combination hspeedNB

end RepulsiveChaos

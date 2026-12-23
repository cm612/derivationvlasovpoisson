module

public import VPFPChaos.Remark3.Defs

/-! # R3.1 The initial trace in `L¹` (Remark 3)

Local `L¹` convergence of `h_t → f_in` (the `trace` field of `IsSmoothProbSolution`) together with equal unit masses
gives global `L¹` convergence. The proof: on `Ω ∩ {|z| ≤ R}` use the trace; on the complement bound `|h - f| ≤ h + f`
and use the masses. The statement `trace_L1` of `Remark3.lean` has no positivity hypothesis on `T`; for `T = 0` the
hypothesis `IsSmoothProbSolution` constrains `h` only through `trace`, and the conclusion fails (see the report), so
the proof is given under `0 < T`, which is the only case in which the Remark is used (`trace_L1`). -/

@[expose] public section

namespace VPFPChaos.Remark3

open CoulombCutoff MeasureTheory Set Filter Topology
open VPFPChaos
open scoped NNReal ENNReal

/-- The phase-space domain `Ω` is measurable (the cell is `ℝ³`, or the box `[0,1)³` on the torus). -/
lemma measurableSet_domain' (G : Geometry) : MeasurableSet G.domain := by
  refine MeasurableSet.prod ?_ MeasurableSet.univ
  cases G with
  | whole => exact MeasurableSet.univ
  | torus =>
    have e : Geometry.cell Geometry.torus = ⋂ i : Fin 3, (fun z : Pos => z i) ⁻¹' Set.Ico 0 1 := by
      ext z
      simp [Geometry.cell, Set.mem_Ico]
    rw [e]
    exact MeasurableSet.iInter fun i => (by fun_prop : Measurable fun z : Pos => z i) measurableSet_Ico

/-- The closed ball `{‖z‖ ≤ R}` of phase space is measurable. -/
lemma measurableSet_ball_R (R : ℝ) : MeasurableSet {z : Phase | ‖z‖ ≤ R} :=
  measurableSet_le continuous_norm.measurable measurable_const

/-- An initial density has total mass one on the domain. -/
lemma initial_domain_mass {G : Geometry} {α Mα Λ : ℝ} {fIn : Phase → ℝ} (hfI : IsInitialDensity G α Mα Λ fIn) :
    ∫⁻ z in G.domain, ENNReal.ofReal (fIn z) = 1 := by
  rw [setLIntegral_eq_of_support_subset]
  · exact hfI.2.2.2.2.1
  · intro z hz
    by_contra hd
    exact (Function.mem_support.1 hz) (by simp [hfI.2.2.2.1 z hd])

/-- The tail `∫_{Ω \ {|z| ≤ n}} f_in → 0` (dominated convergence along `n ∈ ℕ`). -/
lemma initial_tail_tendsto {G : Geometry} {α Mα Λ : ℝ} {fIn : Phase → ℝ} (hfI : IsInitialDensity G α Mα Λ fIn) :
    Tendsto (fun n : ℕ => ∫⁻ z in G.domain \ {z : Phase | ‖z‖ ≤ (n : ℝ)}, ENNReal.ofReal (fIn z))
      atTop (𝓝 0) := by
  have hmeas : ∀ n : ℕ, MeasurableSet (G.domain \ {z : Phase | ‖z‖ ≤ (n : ℝ)}) :=
    fun n => (measurableSet_domain' G).diff (measurableSet_ball_R _)
  have hfm : Measurable fun z => ENNReal.ofReal (fIn z) :=
    ENNReal.measurable_ofReal.comp hfI.1
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := volume)
    (F := fun (n : ℕ) (z : Phase) => (G.domain \ {z : Phase | ‖z‖ ≤ (n : ℝ)}).indicator
      (fun z => ENNReal.ofReal (fIn z)) z)
    (f := fun _ => 0) (fun z => ENNReal.ofReal (fIn z))
    (fun n => hfm.indicator (hmeas n))
    (fun n => Eventually.of_forall fun z => Set.indicator_le_self _ _ z)
    (by rw [hfI.2.2.2.2.1]; exact ENNReal.one_ne_top) ?_
  · simp only [lintegral_zero] at hlim
    refine hlim.congr fun n => ?_
    rw [lintegral_indicator (hmeas n)]
  · refine Eventually.of_forall fun z => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    symm
    apply Set.indicator_of_notMem
    intro hz
    exact hz.2 (le_trans hN (by exact_mod_cast hn))

/-- The three-term algebra of the splitting, in `ℝ≥0∞`: `c ≤ A + d`, hence `A + G' ≤ 2A + 2d`. -/
lemma enn_split_alg {a b c d A G' : ℝ≥0∞} (ha : a ≠ ⊤) (h1 : a + c = 1) (h2 : b + d = 1)
    (h3 : b ≤ a + A) (hG : G' ≤ c + d) : A + G' ≤ A + A + d + d := by
  have hc : c ≤ A + d := by
    apply ENNReal.le_of_add_le_add_left ha
    rw [h1, ← h2]
    calc b + d ≤ (a + A) + d := add_le_add h3 le_rfl
      _ = a + (A + d) := add_assoc _ _ _
  calc A + G' ≤ A + (c + d) := add_le_add le_rfl hG
    _ ≤ A + ((A + d) + d) := add_le_add le_rfl (add_le_add hc le_rfl)
    _ = A + A + d + d := by ring

/-- The pointwise split of the `L¹` error on `Ω`: the part in `{|z| ≤ R}` is bounded by the trace, and the part
outside by `h + f`, with the masses. -/
lemma trace_split_key {I : Interaction} {T : ℝ≥0} {α Mα Λ : ℝ} {fIn : Phase → ℝ} {h : ℝ → Phase → ℝ}
    (hfI : IsInitialDensity I.geom α Mα Λ fIn) (hS : IsSmoothProbSolution I T fIn h)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (R : ℝ) :
    ∫⁻ z in I.geom.domain, ENNReal.ofReal |h t z - fIn z| ≤
      (∫⁻ z in I.geom.domain ∩ {z : Phase | ‖z‖ ≤ R}, ENNReal.ofReal |h t z - fIn z|) +
      (∫⁻ z in I.geom.domain ∩ {z : Phase | ‖z‖ ≤ R}, ENNReal.ofReal |h t z - fIn z|) +
      (∫⁻ z in I.geom.domain \ {z : Phase | ‖z‖ ≤ R}, ENNReal.ofReal (fIn z)) +
      (∫⁻ z in I.geom.domain \ {z : Phase | ‖z‖ ≤ R}, ENNReal.ofReal (fIn z)) := by
  have hcont : Continuous (h t) := by
    rw [← continuousOn_univ]
    exact hS.smooth.continuousOn.comp (by fun_prop : Continuous fun z : Phase => (t, z)).continuousOn
      (fun z _ => ⟨ht, mem_univ z⟩)
  have hmh : Measurable (h t) := hcont.measurable
  have hmh' : Measurable fun z => ENNReal.ofReal (h t z) := ENNReal.measurable_ofReal.comp hmh
  have hnn : ∀ z, 0 ≤ h t z := fun z => hS.nonneg t ht z
  have hf0 : ∀ z, 0 ≤ fIn z := fun z => hfI.2.1 z
  have hB := measurableSet_ball_R R
  -- split of the error integral and of the masses
  have hsplit_g : ∫⁻ z in I.geom.domain, ENNReal.ofReal |h t z - fIn z| =
      (∫⁻ z in I.geom.domain ∩ {z : Phase | ‖z‖ ≤ R}, ENNReal.ofReal |h t z - fIn z|) +
        ∫⁻ z in I.geom.domain \ {z : Phase | ‖z‖ ≤ R}, ENNReal.ofReal |h t z - fIn z| :=
    (lintegral_inter_add_sdiff _ _ hB).symm
  have hmassh : (∫⁻ z in I.geom.domain ∩ {z : Phase | ‖z‖ ≤ R}, ENNReal.ofReal (h t z)) +
      ∫⁻ z in I.geom.domain \ {z : Phase | ‖z‖ ≤ R}, ENNReal.ofReal (h t z) = 1 := by
    rw [lintegral_inter_add_sdiff _ _ hB]
    exact hS.mass t ht
  have hmassf : (∫⁻ z in I.geom.domain ∩ {z : Phase | ‖z‖ ≤ R}, ENNReal.ofReal (fIn z)) +
      ∫⁻ z in I.geom.domain \ {z : Phase | ‖z‖ ≤ R}, ENNReal.ofReal (fIn z) = 1 := by
    rw [lintegral_inter_add_sdiff _ _ hB]
    exact initial_domain_mass hfI
  -- the outside error is at most `h + f`
  have hG' : ∫⁻ z in I.geom.domain \ {z : Phase | ‖z‖ ≤ R}, ENNReal.ofReal |h t z - fIn z| ≤
      (∫⁻ z in I.geom.domain \ {z : Phase | ‖z‖ ≤ R}, ENNReal.ofReal (h t z)) +
        ∫⁻ z in I.geom.domain \ {z : Phase | ‖z‖ ≤ R}, ENNReal.ofReal (fIn z) := by
    rw [← lintegral_add_left hmh']
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_add (hnn z) (hf0 z)]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.2 ⟨by linarith [hnn z, hf0 z], by linarith [hnn z, hf0 z]⟩)
  -- the inside: `f ≤ h + |h - f|`
  have hb_le : (∫⁻ z in I.geom.domain ∩ {z : Phase | ‖z‖ ≤ R}, ENNReal.ofReal (fIn z)) ≤
      (∫⁻ z in I.geom.domain ∩ {z : Phase | ‖z‖ ≤ R}, ENNReal.ofReal (h t z)) +
        ∫⁻ z in I.geom.domain ∩ {z : Phase | ‖z‖ ≤ R}, ENNReal.ofReal |h t z - fIn z| := by
    rw [← lintegral_add_left hmh']
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_add (hnn z) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : fIn z - h t z ≤ |h t z - fIn z| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  have ha : (∫⁻ z in I.geom.domain ∩ {z : Phase | ‖z‖ ≤ R}, ENNReal.ofReal (h t z)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← hmassh]; exact le_self_add)
  rw [hsplit_g]
  exact enn_split_alg ha hmassh hmassf hb_le hG'

/-- **The initial trace in `L¹`** (R3.1, under `0 < T`): local `L¹` convergence plus equal unit masses give global
`L¹` convergence at `t → 0`. -/
theorem trace_L1 {I : Interaction} {T : ℝ≥0} (hT : 0 < T) {α Mα Λ : ℝ} {fIn : Phase → ℝ}
    (hfI : IsInitialDensity I.geom α Mα Λ fIn) {h : ℝ → Phase → ℝ} (hS : IsSmoothProbSolution I T fIn h) :
    Tendsto (fun t => ∫⁻ z in I.geom.domain, ENNReal.ofReal |h t z - fIn z|) (𝓝[>] 0) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  set η : ℝ≥0∞ := ε / 4 with hηdef
  have hη0 : 0 < η := ENNReal.div_pos hε.ne' (by norm_num)
  have h4 : η + η + η + η = ε := by
    have h4' : (4 : ℝ≥0∞) * η = ε :=
      ENNReal.mul_div_cancel' (fun h => absurd h (by norm_num)) (fun h => absurd h (by norm_num))
    rw [← h4']
    ring
  obtain ⟨n, hn⟩ := ((tendsto_order.1 (initial_tail_tendsto hfI)).2 η hη0).exists
  have hA := (tendsto_order.1 (hS.trace (n : ℝ))).2 η hη0
  have hTev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) T := Ioo_mem_nhdsGT (by exact_mod_cast hT)
  filter_upwards [hA, hTev] with t htA htT
  calc ∫⁻ z in I.geom.domain, ENNReal.ofReal |h t z - fIn z|
      ≤ _ := trace_split_key hfI hS htT (n : ℝ)
    _ ≤ η + η + η + η :=
        add_le_add (add_le_add (add_le_add htA.le htA.le) hn.le) hn.le
    _ = ε := h4

end VPFPChaos.Remark3

module
public import ThermalChaos.Stop.Shared.Crossing
public import ThermalChaos.Infra.Flow
public import ThermalChaos.Infra.Flow.Symmetry
public import ThermalChaos.Infra.Flow.Probability
public import ThermalChaos.Paths.Defs
public import CoulombCutoff.Infra.Probability.Entropy
public import ThermalChaos.Setting.Equilibrium.Potential
public import ThermalChaos.Stop.Shared.Positions

/-! Tagged crossing and exchangeability (plan lemmas `tp_crossing`, `tp_exchange`, TeX L856-886).
`tp_crossing`: a tagged bad event gives, for one pair `(i,j)`, a crossing of `b` (`pair_crossing`), hence the
time integral of the row sum `Σ_{j≠i} 1_{r_ij ≤ 2b}|w_ij|` is at least `b`.
`tp_exchange`: for symmetric `G`, the row sums of all labels have the same `G`-restricted integral (relabelling
by a transposition, `CoulombCutoff.pi_map_perm` for `initialLaw`, `tg_liveFlow_perm` for the flow), so the
row sum is `1/N` of the total, which is `(Nb)·encounterSpeed`.  Helpers carry the prefix `tg_`. -/

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set ProbabilityTheory
open scoped ENNReal

/-- Row sum of the tagged label `i`: `Σ_{j≠i} 1_{r_ij ≤ 2b} |w_ij|`. -/
noncomputable def tg_row (g : Geometry) (b : ℝ) {N : ℕ} (i : Fin N) (W : Config g N) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
    if pairDist g (configPos W) i j ≤ 2 * b then ‖(W i).2 - (W j).2‖ else 0

theorem tg_row_nonneg (g : Geometry) (b : ℝ) {N : ℕ} (i : Fin N) (W : Config g N) :
    0 ≤ tg_row g b i W := by
  unfold tg_row
  refine Finset.sum_nonneg (fun j _ => ?_)
  split_ifs
  · exact norm_nonneg _
  · exact le_rfl

/-- Tagged crossing (plan lemma `tp_crossing`). -/
theorem tp_crossing (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (hN : 2 ≤ N) (Z : Config g N)
    (i : Fin N) (T b : ℝ) (hb : 0 < b) (hs : survives g s T Z)
    (h0 : ∀ j : Fin N, j ≠ i → 2 * b < pairDist g (configPos Z) i j)
    (hbad : taggedBad g s i T b Z) :
    ENNReal.ofReal b ≤ ∫⁻ t in Icc 0 T, ENNReal.ofReal (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        if pairDist g (configPos (liveFlow g s t Z)) i j ≤ 2 * b then
          ‖(liveFlow g s t Z i).2 - (liveFlow g s t Z j).2‖ else 0) := by
  rcases hbad with hns | ⟨t, ht, j, hij, hdist⟩
  · exact absurd hs hns
  have hcross := StopProofs.pair_crossing g hg s hN Z t b ht.1 hb
    (FlowProofs.fe_survives_mono g s T t Z hs ht) i j (h0 j hij.symm) hdist
  calc ENNReal.ofReal b
      ≤ ∫⁻ u in Icc 0 t, if b ≤ pairDist g (configPos (liveFlow g s u Z)) i j ∧
          pairDist g (configPos (liveFlow g s u Z)) i j ≤ 2 * b then
          ENNReal.ofReal ‖(liveFlow g s u Z i).2 - (liveFlow g s u Z j).2‖ else 0 := hcross
    _ ≤ ∫⁻ u in Icc 0 T, if b ≤ pairDist g (configPos (liveFlow g s u Z)) i j ∧
          pairDist g (configPos (liveFlow g s u Z)) i j ≤ 2 * b then
          ENNReal.ofReal ‖(liveFlow g s u Z i).2 - (liveFlow g s u Z j).2‖ else 0 :=
        lintegral_mono_set (Icc_subset_Icc le_rfl ht.2)
    _ ≤ _ := by
        refine lintegral_mono (fun u => ?_)
        by_cases hc : b ≤ pairDist g (configPos (liveFlow g s u Z)) i j ∧
            pairDist g (configPos (liveFlow g s u Z)) i j ≤ 2 * b
        · rw [if_pos hc]
          apply ENNReal.ofReal_le_ofReal
          have hmem : j ∈ Finset.univ.filter (fun k : Fin N => k ≠ i) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ j, hij.symm⟩
          have hterm := Finset.single_le_sum (f := fun k : Fin N =>
              if pairDist g (configPos (liveFlow g s u Z)) i k ≤ 2 * b then
                ‖(liveFlow g s u Z i).2 - (liveFlow g s u Z k).2‖ else 0)
            (fun k _ => by
              split_ifs
              · exact norm_nonneg _
              · exact le_rfl)
            hmem
          rw [if_pos hc.2] at hterm
          exact hterm
        · rw [if_neg hc]
          exact zero_le

/-- Relabelling of the live flow: `liveFlow (Z ∘ π) = liveFlow Z ∘ π` (pointwise, all `Z`). -/
theorem tg_liveFlow_perm (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (t : ℝ)
    (π : Equiv.Perm (Fin N)) (Z : Config g N) :
    liveFlow g s t (fun i => Z (π i)) = fun i => liveFlow g s t Z (π i) := by
  have hs := FlowProofs.fd_perm_survives g s π t (FlowProofs.liftConfig g Z)
  by_cases h : survives g s t Z
  · have h' : survives g s t (fun i => Z (π i)) := hs.mpr h
    have he := FlowProofs.fd_perm_liftFlow g hg s π t (FlowProofs.liftConfig g Z) h
    funext i
    unfold liveFlow
    rw [FlowProofs.liveLift_eq_liftFlow, FlowProofs.liveLift_eq_liftFlow]
    exact congrArg (fun X => project g (X i)) he
  · have h' : ¬ survives g s t (fun i => Z (π i)) := fun hp => h (hs.mp hp)
    funext i
    unfold liveFlow liveLift
    rw [dif_neg h, dif_neg h']

/-- Reindexing: the row sum of `V ∘ π` at `i` is the row sum of `V` at `π i`. -/
theorem tg_row_perm (g : Geometry) (b : ℝ) {N : ℕ} (π : Equiv.Perm (Fin N)) (V : Config g N) (i : Fin N) :
    tg_row g b i (fun m => V (π m)) = tg_row g b (π i) V := by
  unfold tg_row
  set H : Fin N → ℝ := fun j => if j ≠ π i then
      (if pairDist g (configPos V) (π i) j ≤ 2 * b then ‖(V (π i)).2 - (V j).2‖ else 0) else 0 with hH
  have hL : ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
      (if pairDist g (configPos (fun m => V (π m))) i j ≤ 2 * b then ‖((fun m => V (π m)) i).2 - ((fun m => V (π m)) j).2‖ else 0)
      = ∑ j, H (π j) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hH]
    simp only [ne_eq, π.injective.eq_iff]
    rfl
  have hR : ∑ j ∈ Finset.univ.filter (fun j => j ≠ π i),
      (if pairDist g (configPos V) (π i) j ≤ 2 * b then ‖(V (π i)).2 - (V j).2‖ else 0) = ∑ j, H j := by
    simp only [Finset.sum_filter, hH]
  rw [hL, hR]
  exact Equiv.sum_comp π H

theorem tg_row_meas (g : Geometry) (b : ℝ) {N : ℕ} (i : Fin N) :
    Measurable (fun W : Config g N => tg_row g b i W) := by
  unfold tg_row
  refine Finset.measurable_sum _ (fun j _ => ?_)
  have hP : ∀ k : Fin N, Measurable (fun W : Config g N => (W k).1) := fun k =>
    measurable_fst.comp (measurable_pi_apply k)
  have hA : ∀ k : Fin N, Measurable (fun W : Config g N => (W k).1.val) := fun k =>
    measurable_subtypeVal.comp (hP k)
  have hD : Measurable (fun W : Config g N => pairDist g (configPos W) i j) := by
    have hdiff : Measurable (fun W : Config g N => (W i).1.val - (W j).1.val) :=
      (hA i).sub (hA j)
    have h2 := (EquilibriumProofs.eb_dist_meas g).comp hdiff
    convert h2 using 1
    funext W
    exact StopProofs.distance_eq_diff_zero g _ _
  have hN : Measurable (fun W : Config g N => ‖(W i).2 - (W j).2‖) :=
    ((measurable_snd.comp (measurable_pi_apply i)).sub
      (measurable_snd.comp (measurable_pi_apply j))).norm
  have hset : MeasurableSet {W : Config g N | pairDist g (configPos W) i j ≤ 2 * b} :=
    measurableSet_le hD measurable_const
  exact Measurable.ite hset hN measurable_const

/-- `initialLaw` is invariant under relabelling. -/
theorem tg_initial_perm (g : Geometry) (β : ℝ) (ρ : Position g → ℝ) (N : ℕ)
    (hph : IsProbabilityMeasure (phaseLaw g β ρ)) (π : Equiv.Perm (Fin N)) :
    (initialLaw g β ρ N).map (fun Z i => Z (π i)) = initialLaw g β ρ N :=
  CoulombCutoff.pi_map_perm (phaseLaw g β ρ) π

/-- Tagged exchangeability (plan lemma `tp_exchange`).
Correction: the statement needs `0 < b` (added as `hb`; for `b ≤ 0` the left side is not controlled by the
right side, which is `0`). Used only with `b > 0`. -/
theorem tp_exchange (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N)
    (G : Set (Config g N)) (hG : MeasurableSet G) (hs : SymmetricEvent g G) (i : Fin N) (t b : ℝ) (hb : 0 < b)
    (ht : ∀ Z ∈ G, survives g s t Z) :
    ∫⁻ Z in G, ENNReal.ofReal (∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        if pairDist g (configPos (liveFlow g s t Z)) i j ≤ 2 * b then
          ‖(liveFlow g s t Z i).2 - (liveFlow g s t Z j).2‖ else 0) ∂initialLaw g β ρ N =
      ENNReal.ofReal b * ∫⁻ Z in G, ENNReal.ofReal (encounterSpeed g b (liveFlow g s t Z))
        ∂initialLaw g β ρ N := by
  have hph : IsProbabilityMeasure (phaseLaw g β ρ) :=
    FlowProofs.fe_phase_probability g hg s β Cρ hβ hCρ ρ heq
  have hflowm : Measurable (fun Z : Config g N => liveFlow g s t Z) :=
    (flow_measurable g hg s N hN).2.1.comp (measurable_const.prodMk measurable_id)
  have hI : ∀ k : Fin N, Measurable (G.indicator
      (fun Z : Config g N => ENNReal.ofReal (tg_row g b k (liveFlow g s t Z)))) :=
    fun k => (ENNReal.measurable_ofReal.comp ((tg_row_meas g b k).comp hflowm)).indicator hG
  -- (a) all labels have the same restricted integral
  have hswap : ∀ k : Fin N, ∫⁻ Z, G.indicator
      (fun Z : Config g N => ENNReal.ofReal (tg_row g b k (liveFlow g s t Z))) Z ∂initialLaw g β ρ N =
      ∫⁻ Z, G.indicator (fun Z : Config g N => ENNReal.ofReal (tg_row g b i (liveFlow g s t Z))) Z
        ∂initialLaw g β ρ N := by
    intro k
    set π : Equiv.Perm (Fin N) := Equiv.swap i k with hπ
    have hσ : Measurable (fun (Z : Config g N) (m : Fin N) => Z (π m)) :=
      measurable_pi_iff.2 (fun m => measurable_pi_apply _)
    have hmap := lintegral_map (μ := initialLaw g β ρ N) (hI k) hσ
    rw [tg_initial_perm g β ρ N hph π] at hmap
    rw [hmap]
    refine lintegral_congr (fun Z => ?_)
    by_cases hZ : Z ∈ G
    · have hσG : (fun m => Z (π m)) ∈ G := (hs π Z).1 hZ
      rw [indicator_of_mem hσG, indicator_of_mem hZ]
      congr 1
      rw [tg_liveFlow_perm g hg s t π Z, tg_row_perm g b π, hπ, Equiv.swap_apply_right]
    · rw [indicator_of_notMem (fun h => hZ ((hs π Z).2 h)), indicator_of_notMem hZ]
  have hNpos : (0:ℝ) < N := by
    have h2 : (2:ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hNb : (N:ℝ) * b ≠ 0 := (mul_pos hNpos hb).ne'
  have hEq : ∀ W : Config g N, ∑ k, tg_row g b k W = ((N:ℝ) * b) * encounterSpeed g b W := by
    intro W
    show ∑ k, tg_row g b k W = ((N:ℝ) * b) * (((N:ℝ) * b)⁻¹ * ∑ k, tg_row g b k W)
    rw [mul_inv_cancel_left₀ hNb]
  have hpt : ∀ Z : Config g N,
      ∑ k, G.indicator (fun Z : Config g N => ENNReal.ofReal (tg_row g b k (liveFlow g s t Z))) Z
        = G.indicator (fun Z : Config g N =>
            ENNReal.ofReal (((N:ℝ) * b) * encounterSpeed g b (liveFlow g s t Z))) Z := by
    intro Z
    by_cases hZ : Z ∈ G
    · simp only [indicator_of_mem hZ]
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun k (_ : k ∈ Finset.univ) => tg_row_nonneg g b k (liveFlow g s t Z)), hEq]
    · simp only [indicator_of_notMem hZ, Finset.sum_const_zero]
  have hsumT : ∑ k : Fin N, ∫⁻ Z, G.indicator
      (fun Z : Config g N => ENNReal.ofReal (tg_row g b k (liveFlow g s t Z))) Z ∂initialLaw g β ρ N
      = ∫⁻ Z, G.indicator (fun Z : Config g N =>
          ENNReal.ofReal (((N:ℝ) * b) * encounterSpeed g b (liveFlow g s t Z))) Z ∂initialLaw g β ρ N := by
    rw [← lintegral_finsetSum Finset.univ (fun k _ => hI k)]
    exact lintegral_congr (fun Z => hpt Z)
  have hscale : ∀ Z : Config g N, G.indicator (fun Z : Config g N =>
      ENNReal.ofReal (((N:ℝ) * b) * encounterSpeed g b (liveFlow g s t Z))) Z
        = ENNReal.ofReal ((N:ℝ) * b) * G.indicator (fun Z : Config g N =>
            ENNReal.ofReal (encounterSpeed g b (liveFlow g s t Z))) Z := by
    intro Z
    by_cases hZ : Z ∈ G
    · simp only [indicator_of_mem hZ]
      rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg N) hb.le)]
    · simp only [indicator_of_notMem hZ, mul_zero]
  have hU : ∫⁻ Z, G.indicator (fun Z : Config g N =>
      ENNReal.ofReal (((N:ℝ) * b) * encounterSpeed g b (liveFlow g s t Z))) Z ∂initialLaw g β ρ N
        = ENNReal.ofReal ((N:ℝ) * b) * ∫⁻ Z, G.indicator (fun Z : Config g N =>
            ENNReal.ofReal (encounterSpeed g b (liveFlow g s t Z))) Z ∂initialLaw g β ρ N := by
    rw [lintegral_congr hscale]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hN0 : (N:ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hNtop : (N:ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hNT : (N:ℝ≥0∞) * ∫⁻ Z, G.indicator (fun Z : Config g N =>
      ENNReal.ofReal (tg_row g b i (liveFlow g s t Z))) Z ∂initialLaw g β ρ N
      = (N:ℝ≥0∞) * (ENNReal.ofReal b * ∫⁻ Z, G.indicator (fun Z : Config g N =>
          ENNReal.ofReal (encounterSpeed g b (liveFlow g s t Z))) Z ∂initialLaw g β ρ N) := by
    have h1 : ∑ k : Fin N, ∫⁻ Z, G.indicator
        (fun Z : Config g N => ENNReal.ofReal (tg_row g b k (liveFlow g s t Z))) Z ∂initialLaw g β ρ N
        = (N:ℝ≥0∞) * ∫⁻ Z, G.indicator
          (fun Z : Config g N => ENNReal.ofReal (tg_row g b i (liveFlow g s t Z))) Z
            ∂initialLaw g β ρ N := by
      simp only [hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← h1, hsumT, hU, ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast, mul_assoc]
  have key := (ENNReal.mul_right_inj hN0 hNtop).mp hNT
  rw [← lintegral_indicator hG, ← lintegral_indicator hG]
  exact key

end ThermalChaos.PathsProofs

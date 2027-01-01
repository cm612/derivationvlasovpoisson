module

public import VPFPChaos.Tracking.X2.MartingaleDyadic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.Basic

/-!
# X2: continuous supremum versus dyadic supremum

Under continuity of the path, the continuous supremum on `[0,T]` equals the dyadic
supremum.  This file proves that comparison, transfers the tail and moment bounds to
`trkX2_supOn`, and gives the resulting `L^r` moment bound for the continuous supremum.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory ProbabilityTheory Set Classical Filter Topology
open scoped NNReal ENNReal

/-- The continuous supremum of `ENNReal.ofReal |M t|` over `[0,T]`. -/
noncomputable def trkX2_supOn {Ω : Type*} (M : ℝ → Ω → ℝ) (T : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ t ∈ Icc (0 : ℝ) T, ENNReal.ofReal |M t ω|

/-- Density of dyadic grid points in `[0,T]`. -/
lemma trkX2_exists_dyadic_near {T : ℝ} (hTpos : 0 < T) {t δ : ℝ} (ht : t ∈ Icc 0 T)
    (hδ : 0 < δ) :
    ∃ (m k : ℕ), k ≤ 2 ^ m ∧
      |(k : ℝ) * T / ((2 : ℝ) ^ m) - t| < δ := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (T / δ) (one_lt_two : (1 : ℝ) < 2)
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hstep : T / (2 : ℝ) ^ m < δ := by
    rw [div_lt_iff₀ hpowpos]
    have := (div_lt_iff₀ hδ).mp hm
    linarith
  set x : ℝ := t * (2 : ℝ) ^ m / T with hx
  have hx0 : 0 ≤ x := by
    have ht0 : 0 ≤ t := ht.1
    positivity
  set k : ℕ := ⌊x⌋₊ with hk
  have hk_le : k ≤ 2 ^ m := by
    have hfloor : (k : ℝ) ≤ x := Nat.floor_le hx0
    have hxle : x ≤ (2 : ℝ) ^ m := by
      rw [hx, div_le_iff₀ hTpos]
      have htle : t ≤ T := ht.2
      have hpowpos' : 0 ≤ (2 : ℝ) ^ m := hpowpos.le
      nlinarith
    exact_mod_cast le_trans hfloor hxle
  refine ⟨m, k, hk_le, ?_⟩
  have hfloor : (k : ℝ) ≤ x := Nat.floor_le hx0
  have hfloor_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have hpos_div : 0 ≤ T / (2 : ℝ) ^ m := by positivity
  have hx_mul : x * (T / (2 : ℝ) ^ m) = t := by
    rw [hx]
    field_simp [hTpos.ne', hpowpos.ne']
  have hq_le : (k : ℝ) * T / (2 : ℝ) ^ m ≤ t := by
    have hmul := mul_le_mul_of_nonneg_right hfloor hpos_div
    calc (k : ℝ) * T / (2 : ℝ) ^ m = (k : ℝ) * (T / (2 : ℝ) ^ m) := by ring
      _ ≤ x * (T / (2 : ℝ) ^ m) := hmul
      _ = t := hx_mul
  have ht_lt : t < (k : ℝ) * T / (2 : ℝ) ^ m + T / (2 : ℝ) ^ m := by
    have hmul := mul_lt_mul_of_pos_right hfloor_lt (by positivity : 0 < T / (2 : ℝ) ^ m)
    calc t = x * (T / (2 : ℝ) ^ m) := hx_mul.symm
      _ < ((k : ℝ) + 1) * (T / (2 : ℝ) ^ m) := hmul
      _ = (k : ℝ) * T / (2 : ℝ) ^ m + T / (2 : ℝ) ^ m := by ring
  have hnonneg : 0 ≤ t - (k : ℝ) * T / (2 : ℝ) ^ m := by linarith
  have habs : |(k : ℝ) * T / (2 : ℝ) ^ m - t| < δ := by
    rw [abs_sub_comm, abs_of_nonneg hnonneg]
    linarith [ht_lt, hstep]
  exact habs

/-- The continuous supremum is bounded by the dyadic supremum under continuity. -/
lemma trkX2_supOn_le_dyadicSup {N : ℕ} (M : ℝ → (Config N × Noise N) → ℝ) {T : ℝ}
    (Tnn : ℝ≥0) (hTnn : (Tnn : ℝ) = T) (hT : 0 ≤ T) (ω : Config N × Noise N)
    (hcont : ContinuousOn (fun t => M t ω) (Icc 0 T)) :
    trkX2_supOn M T ω ≤ trkX2_dyadicSup N Tnn M ω := by
  set S : ℝ≥0∞ := trkX2_dyadicSup N Tnn M ω with hS
  by_cases hStop : S = ⊤
  · rw [hStop]
    exact le_top
  have hSne : S ≠ ∞ := hStop
  set A : ℝ := S.toReal with hA
  have hofA : ENNReal.ofReal A = S := ENNReal.ofReal_toReal hStop
  -- every dyadic grid value is at most `A`
  have hgrid_le : ∀ (m k : ℕ), k ≤ 2 ^ m →
      |M ((trkX2_meshTime Tnn (2 ^ m) k : ℝ≥0) : ℝ) ω| ≤ A := by
    intro m k hk
    have hofle : ENNReal.ofReal |M ((trkX2_meshTime Tnn (2 ^ m) k : ℝ≥0) : ℝ) ω| ≤ S := by
      have hle : |trkX2_meshSeq M Tnn (2 ^ m) k ω| ≤
          trkX2_maxAbs (trkX2_meshSeq M Tnn (2 ^ m)) (2 ^ m) ω :=
        (trkX2_maxAbs_eq_sup (trkX2_meshSeq M Tnn (2 ^ m)) (2 ^ m) ω
          (u := |trkX2_meshSeq M Tnn (2 ^ m) k ω|)).mpr ⟨k, hk, le_rfl⟩
      have h1 : ENNReal.ofReal |M ((trkX2_meshTime Tnn (2 ^ m) k : ℝ≥0) : ℝ) ω|
          ≤ ENNReal.ofReal (trkX2_maxAbs (trkX2_meshSeq M Tnn (2 ^ m)) (2 ^ m) ω) :=
        ENNReal.ofReal_le_ofReal hle
      exact h1.trans (le_iSup (fun m : ℕ => ENNReal.ofReal
        (trkX2_maxAbs (trkX2_meshSeq M Tnn (2 ^ m)) (2 ^ m) ω)) m)
    exact (ENNReal.ofReal_le_iff_le_toReal hSne).mp hofle
  -- continuity gives the bound at every time in `[0,T]`
  have hcont_abs : ContinuousOn (fun t => |M t ω|) (Icc 0 T) := hcont.abs
  have hpoint : ∀ t ∈ Icc (0 : ℝ) T, ENNReal.ofReal |M t ω| ≤ S := by
    intro t ht
    refine (ENNReal.ofReal_le_iff_le_toReal hSne).mpr ?_
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    rcases eq_or_lt_of_le hT with hT0 | hTpos
    · -- `T = 0`, so `t = 0`
      have ht0 : t = 0 := le_antisymm (by simpa [← hT0] using ht.2) ht.1
      rw [ht0]
      have h0 : |M 0 ω| ≤ A := by
        have h0' := hgrid_le 0 0 (by norm_num)
        simpa [trkX2_meshTime_zero] using h0'
      have h0'' : |M 0 ω| ≤ S.toReal := by simpa [hA] using h0
      linarith
    · -- `T > 0`
      obtain ⟨δ, hδpos, hδcont⟩ := Metric.continuousWithinAt_iff.mp
        (ContinuousOn.continuousWithinAt hcont_abs ht) ε hε
      obtain ⟨m, k, hk, hnear⟩ := trkX2_exists_dyadic_near hTpos ht hδpos
      have hqmem : (k : ℝ) * T / ((2 : ℝ) ^ m) ∈ Icc (0 : ℝ) T := by
        constructor
        · have : (0 : ℝ) ≤ (k : ℝ) * T / ((2 : ℝ) ^ m) := by positivity
          exact this
        · rw [div_le_iff₀ (by positivity)]
          have hk' : (k : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hk
          nlinarith
      have hclose : dist ((k : ℝ) * T / ((2 : ℝ) ^ m)) t < δ := by
        rw [Real.dist_eq]
        exact hnear
      have hcontq := hδcont hqmem hclose
      have habs_lt : |M t ω| < |M ((k : ℝ) * T / ((2 : ℝ) ^ m)) ω| + ε := by
        have hdist : dist |M t ω| |M ((k : ℝ) * T / ((2 : ℝ) ^ m)) ω| < ε := by
          rw [dist_comm]
          exact hcontq
        rw [Real.dist_eq] at hdist
        linarith [(abs_sub_lt_iff.mp hdist).1]
      have hqtime : trkX2_meshTime Tnn (2 ^ m) k
          = ((k : ℕ) : ℝ≥0) * Tnn / ((2 ^ m : ℕ) : ℝ≥0) := by
        unfold trkX2_meshTime
        rw [Nat.min_eq_left hk]
      have hqval : ((trkX2_meshTime Tnn (2 ^ m) k : ℝ≥0) : ℝ)
          = (k : ℝ) * T / ((2 : ℝ) ^ m) := by
        rw [hqtime]
        simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, hTnn]
        push_cast
        rfl
      have hgrid := hgrid_le m k hk
      rw [hqval] at hgrid
      have hgrid' : |M ((k : ℝ) * T / ((2 : ℝ) ^ m)) ω| ≤ S.toReal := by
        simpa [hA] using hgrid
      linarith
  change (⨆ t ∈ Icc (0 : ℝ) T, ENNReal.ofReal |M t ω|) ≤ S
  exact iSup_le fun t => iSup_le fun ht => hpoint t ht


/-- `ENNReal.ofReal` of a finite maximal value is the finite supremum over `Fin (n+1)`. -/
lemma trkX2_ofReal_maxAbs_eq_iSup {Ω : Type*} (Mseq : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ENNReal.ofReal (trkX2_maxAbs Mseq n ω) =
      ⨆ k : Fin (n + 1), ENNReal.ofReal |Mseq (k : ℕ) ω| := by
  obtain ⟨k, hk, hkmax⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (n + 1))
    Finset.nonempty_range_add_one (fun k => |Mseq k ω|)
  have hkmem : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hmax : trkX2_maxAbs Mseq n ω = |Mseq k ω| := by
    unfold trkX2_maxAbs
    exact hkmax
  rw [hmax]
  refine le_antisymm ?_ (iSup_le fun j => ?_)
  · exact le_iSup (fun j : Fin (n + 1) => ENNReal.ofReal |Mseq (j : ℕ) ω|)
      ⟨k, Nat.lt_succ_of_le hkmem⟩
  · have hjmem : (j : ℕ) ∈ Finset.range (n + 1) :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.lt_succ_iff.mp j.isLt))
    have hle : |Mseq (j : ℕ) ω| ≤ |Mseq k ω| := by
      rw [← hkmax]
      exact Finset.le_sup' (fun i => |Mseq i ω|) hjmem
    exact ENNReal.ofReal_le_ofReal hle

/-- Mesh times stay below `Tnn`. -/
lemma trkX2_meshTime_le_coe (Tnn : ℝ≥0) {n k : ℕ} (hk : k ≤ n) :
    ((trkX2_meshTime Tnn n k : ℝ≥0) : ℝ) ≤ (Tnn : ℝ) := by
  unfold trkX2_meshTime
  have hmin : min k n = k := Nat.min_eq_left hk
  rw [hmin]
  by_cases hn : n = 0
  · subst hn
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hk' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    have hTnn0 : (0 : ℝ) ≤ (Tnn : ℝ) := NNReal.coe_nonneg Tnn
    have hL : ((k : ℝ≥0) * Tnn / (n : ℝ≥0) : ℝ≥0) = (k : ℝ) * (Tnn : ℝ) / (n : ℝ) := by
      push_cast
      rfl
    rw [hL, div_le_iff₀ hnpos]
    have : (k : ℝ) * (Tnn : ℝ) ≤ (n : ℝ) * (Tnn : ℝ) :=
      mul_le_mul_of_nonneg_right hk' hTnn0
    linarith

/-- The dyadic supremum is bounded by the continuous supremum. -/
lemma trkX2_dyadicSup_le_supOn {N : ℕ} (M : ℝ → (Config N × Noise N) → ℝ) {T : ℝ}
    (Tnn : ℝ≥0) (hTnn : (Tnn : ℝ) = T) (ω : Config N × Noise N) :
    trkX2_dyadicSup N Tnn M ω ≤ trkX2_supOn M T ω := by
  unfold trkX2_dyadicSup trkX2_supOn
  refine iSup_le fun m => ?_
  rw [trkX2_ofReal_maxAbs_eq_iSup]
  refine iSup_le fun k => ?_
  have hk : (k : ℕ) ≤ 2 ^ m := Nat.lt_succ_iff.mp k.isLt
  have hmem : ((trkX2_meshTime Tnn (2 ^ m) (k : ℕ) : ℝ≥0) : ℝ) ∈ Icc (0 : ℝ) T := by
    constructor
    · exact NNReal.coe_nonneg _
    · rw [← hTnn]
      exact trkX2_meshTime_le_coe Tnn hk
  exact le_iSup₂ (f := fun t (_ : t ∈ Icc (0 : ℝ) T) =>
    ENNReal.ofReal |M t ω|) ((trkX2_meshTime Tnn (2 ^ m) (k : ℕ) : ℝ≥0) : ℝ) hmem

/-- Measurability of the dyadic supremum under `trkX2_MartMeshHyp`. -/
lemma trkX2_dyadicSup_measurable_of_hyp {N : ℕ} {Tnn : ℝ≥0}
    {P : Measure (Config N × Noise N)} {M : ℝ → (Config N × Noise N) → ℝ} {C : ℝ}
    (h : trkX2_MartMeshHyp N Tnn P M C) :
    Measurable (trkX2_dyadicSup N Tnn M) := by
  unfold trkX2_dyadicSup
  exact Measurable.iSup fun m =>
    ENNReal.continuous_ofReal.measurable.comp (trkX2_mesh_maxAbs_measurable_of_hyp h m)


/-- Finiteness of the continuous supremum for a continuous path on `[0,T]`. -/
lemma trkX2_supOn_ne_top_of_continuous {N : ℕ} {T : ℝ} (M : ℝ → (Config N × Noise N) → ℝ)
    (ω : Config N × Noise N) (hTpos : 0 < T)
    (hcont : ContinuousOn (fun t => M t ω) (Icc 0 T)) :
    trkX2_supOn M T ω ≠ ⊤ := by
  have hK : IsCompact ((fun t => |M t ω|) '' Icc (0 : ℝ) T) :=
    isCompact_Icc.image_of_continuousOn hcont.abs
  obtain ⟨B, hB⟩ := hK.bddAbove
  have hBnonneg : 0 ≤ max B 0 := le_max_right _ _
  have hle : trkX2_supOn M T ω ≤ ENNReal.ofReal (max B 0) := by
    unfold trkX2_supOn
    refine iSup_le fun t => iSup_le fun ht => ?_
    have hmem : |M t ω| ∈ (fun t => |M t ω|) '' Icc (0 : ℝ) T := ⟨t, ht, rfl⟩
    have hbound : |M t ω| ≤ B := hB hmem
    exact ENNReal.ofReal_le_ofReal (hbound.trans (le_max_left B 0))
  intro htop
  rw [htop] at hle
  have hlt : ENNReal.ofReal (max B 0) < ⊤ := ENNReal.ofReal_lt_top
  exact (not_le_of_gt hlt) hle

/-- Tail bound for the continuous supremum of `M` on `[0,T]`. -/
theorem trkX2_supOn_tail {N : ℕ} {Tnn : ℝ≥0} {P : Measure (Config N × Noise N)}
    [IsProbabilityMeasure P] {M : ℝ → (Config N × Noise N) → ℝ} {C : ℝ}
    (h : trkX2_MartMeshHyp N Tnn P M C) (hC : 0 ≤ C) {T : ℝ} (hTnn : (Tnn : ℝ) = T)
    (hTpos : 0 < T) (hCpos : 0 < C) {u : ℝ} (hu1 : 1 ≤ u)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t => M t ω) (Icc 0 T)) :
    P {ω | ENNReal.ofReal u ≤ trkX2_supOn M T ω} ≤
      ENNReal.ofReal (2 * Real.exp (-(u ^ 2) / (2 * C * T))) := by
  have hTnnpos : 0 < (Tnn : ℝ) := by rwa [hTnn]
  have hdy := trkX2_dyadicSup_tail h hC hu1 hTnnpos hCpos
  have hdy' : P {ω | ENNReal.ofReal u ≤ trkX2_dyadicSup N Tnn M ω} ≤
      ENNReal.ofReal (2 * Real.exp (-(u ^ 2) / (2 * C * T))) := by
    simpa [hTnn] using hdy
  have hsub_ae : {ω | ENNReal.ofReal u ≤ trkX2_supOn M T ω} ≤ᵐ[P]
      {ω | ENNReal.ofReal u ≤ trkX2_dyadicSup N Tnn M ω} := by
    filter_upwards [hcont] with ω hω hmem
    exact le_trans hmem (trkX2_supOn_le_dyadicSup M Tnn hTnn hTpos.le ω hω)
  exact (measure_mono_ae hsub_ae).trans hdy'

/-- Moment bound for the continuous supremum of `M` on `[0,T]`. -/
theorem trkX2_supOn_moment {N : ℕ} {Tnn : ℝ≥0} {P : Measure (Config N × Noise N)}
    [IsProbabilityMeasure P] {M : ℝ → (Config N × Noise N) → ℝ} {C : ℝ}
    (h : trkX2_MartMeshHyp N Tnn P M C) (hC : 0 ≤ C) {T : ℝ} (hTnn : (Tnn : ℝ) = T)
    (hTpos : 0 < T) (hCpos : 0 < C) {r : ℝ} (hr : 1 ≤ r)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (fun t => M t ω) (Icc 0 T)) :
    ∫⁻ ω, (trkX2_supOn M T ω) ^ r ∂P ≤
      ENNReal.ofReal (trkX2_gaussMaxMomentBound r (C * T)) := by
  have hTnnpos : 0 < (Tnn : ℝ) := by rwa [hTnn]
  have hCTpos : 0 < C * T := mul_pos hCpos hTpos
  -- a.e. equality of the continuous and dyadic suprema
  have hsup_eq : ∀ᵐ ω ∂P, trkX2_supOn M T ω = trkX2_dyadicSup N Tnn M ω := by
    filter_upwards [hcont] with ω hω
    exact le_antisymm (trkX2_supOn_le_dyadicSup M Tnn hTnn hTpos.le ω hω)
      (trkX2_dyadicSup_le_supOn M Tnn hTnn ω)
  have hfin : ∀ᵐ ω ∂P, trkX2_supOn M T ω ≠ ⊤ := by
    filter_upwards [hcont] with ω hω
    exact trkX2_supOn_ne_top_of_continuous M ω hTpos hω
  -- the real-valued supremum
  set X : Config N × Noise N → ℝ := fun ω => (trkX2_supOn M T ω).toReal with hXdef
  have hXmeas : AEMeasurable X P := by
    have hdyMeas := trkX2_dyadicSup_measurable_of_hyp h
    have hX_ae : X =ᵐ[P] fun ω => (trkX2_dyadicSup N Tnn M ω).toReal := by
      filter_upwards [hsup_eq] with ω hω
      simp [hXdef, hω]
    exact (ENNReal.measurable_toReal.comp hdyMeas).aemeasurable.congr hX_ae.symm
  have hXnn : ∀ ω, 0 ≤ X ω := fun ω => ENNReal.toReal_nonneg
  -- tail of `X` from the tail of the continuous supremum
  have htail : ∀ u : ℝ, (1 : ℝ) ≤ u →
      P {ω | u ≤ X ω} ≤ ENNReal.ofReal (2 * Real.exp (-(u ^ 2) / (2 * C * T))) := by
    intro u hu
    have hcongr : {ω | u ≤ X ω} =ᵐ[P] {ω | ENNReal.ofReal u ≤ trkX2_supOn M T ω} := by
      filter_upwards [hfin] with ω hω
      have hof : ENNReal.ofReal (X ω) = trkX2_supOn M T ω := by
        simpa [hXdef] using ENNReal.ofReal_toReal hω
      constructor
      · intro huX
        rw [← hof]
        exact ENNReal.ofReal_le_ofReal huX
      · intro huS
        rw [← hof] at huS
        exact (ENNReal.ofReal_le_ofReal_iff (by simp [hXnn ω])).mp huS
    calc P {ω | u ≤ X ω} = P {ω | ENNReal.ofReal u ≤ trkX2_supOn M T ω} := measure_congr hcongr
      _ ≤ ENNReal.ofReal (2 * Real.exp (-(u ^ 2) / (2 * C * T))) :=
        trkX2_supOn_tail h hC hTnn hTpos hCpos hu hcont
  -- layer-cake moment bound for `X`
  have hXmom := trkX2_moment_le_of_tail hXmeas hXnn hr
    (a := 1 / (2 * C * T)) (u0 := 1) (M := 2) (by positivity) le_rfl (by norm_num)
    (by
      intro u hu
      have htailu := htail u hu
      refine htailu.trans ?_
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.2
      have ha : 0 < 1 / (2 * C * T) := by positivity
      have hsq : 1 ≤ u ^ 2 := by nlinarith
      have hle : (1 / (2 * C * T)) * (u ^ 2 - 1) ≤ (1 / (2 * C * T)) * u ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ ha.le
        linarith
      calc -(u ^ 2) / (2 * C * T)
          = -((1 / (2 * C * T)) * u ^ 2) := by field_simp
        _ ≤ -((1 / (2 * C * T)) * (u ^ 2 - 1)) := by linarith
        _ = -((1 / (2 * C * T)) * (u ^ 2 - 1 ^ 2)) := by ring)
  -- transfer the bound from `ofReal X` back to the continuous supremum
  have hlin_eq : (∫⁻ ω, (trkX2_supOn M T ω) ^ r ∂P) =
      ∫⁻ ω, ENNReal.ofReal (X ω ^ r) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hfin] with ω hω
    have hof : ENNReal.ofReal (X ω) = trkX2_supOn M T ω := by
      simpa [hXdef] using ENNReal.ofReal_toReal hω
    rw [← hof]
    exact ENNReal.ofReal_rpow_of_nonneg (hXnn ω) (by linarith)
  rw [hlin_eq]
  convert hXmom using 1
  unfold trkX2_gaussMaxMomentBound
  congr 1
  ring_nf

end VPFPChaos.Tracking.X2

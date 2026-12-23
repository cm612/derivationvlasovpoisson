module

public import VPFPChaos.Endgame.Setting
public import VPFPChaos.Endgame.Arith
public import VPFPChaos.Endgame.Statements
public import VPFPChaos.Endgame.SolutionData
public import VPFPChaos.Stops.AngularDefs
public import VPFPChaos.Setting.MainStatement
public import VPFPChaos.Setting.SecondaryStatements
public import VPFPChaos.Setting.Sanity
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Hahn

/-! # The i.i.d. bound `iid_bound_part` from the statements of STOPS, LIMIT and the comparison -/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Hierarchy VPFPChaos.Stops VPFPChaos.Girsanov
open scoped NNReal ENNReal

/-! ## Elementary lemmas -/

/-- The constants of the stop stay admissible for a smaller horizon. -/
theorem StopConsts.Ok.mono {I : Interaction} {T T' : ℝ≥0} {c : StopConsts} (h : c.Ok I T) (hT : T' ≤ T) :
    c.Ok I T' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, ?_, h5, h6, h7⟩
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hT) h3) h4

/-- The failure rate is nonnegative for `N ≥ 3`. -/
theorem failureRate_nonneg (I : Interaction) {N : ℕ} (hN : 3 ≤ N) : 0 ≤ failureRate I N := by
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  unfold failureRate
  split_ifs
  · exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  · positivity

/-- `failureRate ≤ 5 / log N` for both signs (`log N ≤ 5 N^{1/5}`). -/
theorem failureRate_le (I : Interaction) {N : ℕ} (hN : 3 ≤ N) : failureRate I N ≤ 5 / Real.log N := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < Real.log N := Real.log_pos hN1
  have hN0 : (0 : ℝ) < N := by linarith
  unfold failureRate
  split_ifs
  · have h := Real.log_le_rpow_div hN0.le (show (0 : ℝ) < 1 / 5 by norm_num)
    have hpos : 0 < (N : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hN0 _
    rw [Real.rpow_neg hN0.le, inv_eq_one_div, div_le_div_iff₀ hpos hlog]
    have : (N : ℝ) ^ (1 / 5 : ℝ) / (1 / 5) = 5 * (N : ℝ) ^ (1 / 5 : ℝ) := by ring
    linarith
  · exact div_le_div_of_nonneg_right (by norm_num) hlog.le

/-! ### Total variation -/

/-- Two probability measures are at total variation distance at most `2`. -/
theorem tvDist_le_two' {γ : Type*} [MeasurableSpace γ] (μ ν : Measure γ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : tvDist μ ν ≤ 2 := by
  have := tvDist_le_add (μ := μ) (ν := ν)
  simp only [probReal_univ] at this
  linarith

/-- For probability measures `tvDist = 2 (ν s - μ s)` on a Hahn set `s`, and `2 (ν A - μ A) ≤ tvDist` for every measurable `A`. -/
theorem two_mul_sub_le_tvDist {γ : Type*} [MeasurableSpace γ] (μ ν : Measure γ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {A : Set γ} (hA : MeasurableSet A) :
    2 * (ν.real A - μ.real A) ≤ tvDist μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hv := hs.tvDist_eq
  rw [probReal_compl_eq_one_sub hs.measurableSet, probReal_compl_eq_one_sub hs.measurableSet] at hv
  have hle : ∀ B, MeasurableSet B → μ.real (B ∩ s) ≤ ν.real (B ∩ s) := by
    intro B hB
    have := Measure.le_iff'.1 hs.le_on B
    rw [Measure.restrict_apply hB, Measure.restrict_apply hB] at this
    exact ENNReal.toReal_mono (measure_ne_top _ _) this
  have hge : ∀ B, MeasurableSet B → ν.real (B ∩ sᶜ) ≤ μ.real (B ∩ sᶜ) := by
    intro B hB
    have := Measure.le_iff'.1 hs.ge_on_compl B
    rw [Measure.restrict_apply hB, Measure.restrict_apply hB] at this
    exact ENNReal.toReal_mono (measure_ne_top _ _) this
  have hsplit : ∀ (ρm : Measure γ) [IsFiniteMeasure ρm] (B : Set γ), MeasurableSet B →
      ρm.real B = ρm.real (B ∩ s) + ρm.real (B ∩ sᶜ) := by
    intro ρm _ B hB
    have := measureReal_inter_add_sdiff (μ := ρm) (s := B) hs.measurableSet
    rw [Set.sdiff_eq] at this
    linarith
  have h1 := hle A hA
  have h2 := hge A hA
  have h3 := hle (s \ A) (hs.measurableSet.diff hA)
  have h4 : (s \ A) ∩ s = s \ A := by ext; simp
  rw [h4] at h3
  have h5 : ∀ ρm : Measure γ, IsFiniteMeasure ρm → ρm.real s = ρm.real (A ∩ s) + ρm.real (s \ A) := by
    intro ρm _
    have := measureReal_inter_add_sdiff (μ := ρm) (s := s) hA
    rw [Set.inter_comm] at this
    linarith
  have h5μ := h5 μ inferInstance
  have h5ν := h5 ν inferInstance
  rw [hsplit μ A hA, hsplit ν A hA]
  linarith

/-- Data processing for the total variation distance under a measurable map (probability measures). -/
theorem tvDist_map_le {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ] {g : γ → δ} (hg : Measurable g)
    (μ ν : Measure γ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist (μ.map g) (ν.map g) ≤ tvDist μ ν := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition (μ.map g) (ν.map g)
  have hv := hs.tvDist_eq
  rw [probReal_compl_eq_one_sub hs.measurableSet, probReal_compl_eq_one_sub hs.measurableSet] at hv
  have h := two_mul_sub_le_tvDist μ ν (hg hs.measurableSet)
  have e1 : (ν.map g).real s = ν.real (g ⁻¹' s) := by
    rw [Measure.real, Measure.real, Measure.map_apply hg hs.measurableSet]
  have e2 : (μ.map g).real s = μ.real (g ⁻¹' s) := by
    rw [Measure.real, Measure.real, Measure.map_apply hg hs.measurableSet]
  rw [e1, e2] at hv
  linarith

/-! ## The sample space: from `particleLaw` to `S.P` -/

section sample

/-- `toSp` as a measurable equivalence. -/
def toSpEquiv (N : ℕ) : ((Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ) ≃ᵐ Sp N where
  toFun := toSp
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst)
  measurable_invFun :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst)

/-- The path map, as a function of the sample `((z_0, e), w)`, is a.e. measurable for `ℙ`. -/
theorem pathMapSp_aemeasurable (I : Interaction) (T : ℝ≥0) {N : ℕ} (fIn : Phase → ℝ)
    [IsProbabilityMeasure (initialMeasure fIn)] (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    AEMeasurable (fun p : Sp N => pathMap I T p.1.1 p.2) (PP fIn N W) := by
  have := hW.isProbabilityMeasure
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  rw [← (toSp_measurePreserving fIn N W).map_eq]
  have emb : MeasurableEmbedding (toSp (N := N)) := (toSpEquiv N).measurableEmbedding
  rw [emb.aemeasurable_map_iff]
  exact (pathMap_aemeasurable I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W hW).comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_fst

/-- **From `ℙ` to the particle law.** The image of `ℙ` under the path map is `particleLaw` for the i.i.d. initial law
(the threshold `e` is a spectator: `toSp_measurePreserving`). -/
theorem PP_map_pathMap (I : Interaction) (T : ℝ≥0) {N : ℕ} (fIn : Phase → ℝ)
    [IsProbabilityMeasure (initialMeasure fIn)] (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W) :
    (PP fIn N W).map (fun p : Sp N => pathMap I T p.1.1 p.2) =
      particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W := by
  have := hW.isProbabilityMeasure
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hg := pathMapSp_aemeasurable I T (N := N) fIn W hW
  have hh := pathMap_aemeasurable I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W hW
  have hmp := toSp_measurePreserving fIn N W
  have hts : Measurable (toSp (N := N)) := (toSpEquiv N).measurable
  rw [← hmp.map_eq] at hg ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hg hts.aemeasurable]
  have e : (fun p : Sp N => pathMap I T p.1.1 p.2) ∘ toSp =
      (fun q : Config N × (Fin N → C(ℝ≥0, Pos)) => pathMap I T q.1 q.2) ∘ Prod.fst := rfl
  rw [e, ← AEMeasurable.map_map_of_aemeasurable (by rwa [Measure.map_fst_prod, measure_univ, one_smul])
    measurable_fst.aemeasurable, Measure.map_fst_prod, measure_univ, one_smul]
  rfl

/-- The event that all labels are in the cemetery is measurable. -/
theorem dagger_measurable (N : ℕ) (T : ℝ≥0) :
    MeasurableSet {ω : Fin N → CemPath T | ∀ i, ω i = Sum.inr ()} := by
  have : {ω : Fin N → CemPath T | ∀ i, ω i = Sum.inr ()} =
      ⋂ i, (fun ω : Fin N → CemPath T => ω i) ⁻¹' (Set.range (Sum.inr : Unit → CemPath T)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_range]
    refine forall_congr' fun i => ⟨fun h => ⟨(), h.symm⟩, fun ⟨u, hu⟩ => ?_⟩
    rw [← hu]
  rw [this]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_range_inr

variable {I : Interaction} {α Mα Λ : ℝ} {T : ℝ≥0} {c : StopConsts} {Cρ Cℓ : ℝ}

/-- The sample space law `S.P` is a probability measure. -/
instance CompSetting.instProbP (S : CompSetting I α Mα Λ T c Cρ Cℓ) : IsProbabilityMeasure S.P := by
  have := S.hW.isProbabilityMeasure
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  unfold CompSetting.P PP Pr margin
  infer_instance

/-- **The cemetery event**: `{all †} = {lifetime ≤ T} ⊆ {ζ ≤ T}` (`pathMap_allCem_iff`, `le_life`), so its
law is at most `P(ζ ≤ T) ≤ C q_N`. -/
theorem particleLaw_dagger_le (S : CompSetting I α Mα Λ T c Cρ Cℓ) :
    particleLaw I T (Measure.pi fun _ : Fin S.N => initialMeasure S.fIn) S.W
        {ω | ∀ i : Fin S.N, ω i = Sum.inr ()} ≤ ENNReal.ofReal (c.C * failureRate I S.N) := by
  rw [← PP_map_pathMap I T S.fIn S.W S.hW,
    Measure.map_apply_of_aemeasurable (pathMapSp_aemeasurable I T S.fIn S.W S.hW) (dagger_measurable S.N T)]
  refine le_trans (measure_mono ?_) S.hstop.prob
  intro p hp
  have hN : 0 < S.N := by have := S.hN; omega
  have hl := (pathMap_allCem_iff I hN T p.1.1 p.2).1 hp
  exact (S.hstop.le_life p).trans hl

/-- **Triangle inequality**: `‖P_N^{(k)} - P^{⊗k}‖` is at most the switching cost plus the block bound.
`onePathLawCem = (onePathLaw).map inl`, `pi_map_pi`, and data processing for `inl^k` (`tvDist_map_le`). -/
theorem tv_split (S : CompSetting I α Mα Λ T c Cρ Cℓ) {k : ℕ} (hk : k ≤ S.N) :
    tvDist (firstMarginal hk (particleLaw I T (Measure.pi fun _ : Fin S.N => initialMeasure S.fIn) S.W))
        (Measure.pi fun _ : Fin k => onePathLawCem I T S.fIn (canonicalField I S.f) S.W)
      ≤ tvDist (firstMarginal hk (S.P.map (fun p => pathMap I T p.1.1 p.2)))
          ((firstMarginal hk (S.P.map (fun p => fun i => compPaths I T (canonicalField I S.f)
              (fun u : Config S.N × ℝ => u.1) S.delta p i))).map
            (fun Z : Fin k → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i => (Sum.inl (Z i) : CemPath T)))
        + tvDist (firstMarginal hk (S.P.map (fun p => fun i => compPaths I T (canonicalField I S.f)
              (fun u : Config S.N × ℝ => u.1) S.delta p i)))
            (Measure.pi fun _ : Fin k => onePathLaw I T S.fIn (canonicalField I S.f) S.W) := by
  have hWp := S.hW.isProbabilityMeasure
  have hPP : S.P.map (fun p => pathMap I T p.1.1 p.2) =
      particleLaw I T (Measure.pi fun _ : Fin S.N => initialMeasure S.fIn) S.W :=
    PP_map_pathMap I T S.fIn S.W S.hW
  rw [← hPP]
  set comp : Sp S.N → Fin S.N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) := fun p i =>
    compPaths I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1) S.delta p i with hcomp
  have hA : IsProbabilityMeasure (firstMarginal hk (S.P.map (fun p => pathMap I T p.1.1 p.2))) :=
    firstMarginal_isProbabilityMeasure hk _
  have hB : IsProbabilityMeasure (firstMarginal hk (S.P.map comp)) := firstMarginal_isProbabilityMeasure hk _
  have hgk : Measurable (fun Z : Fin k → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i => (Sum.inl (Z i) : CemPath T)) :=
    Measurable.of_eval fun i => measurable_inl.comp (measurable_pi_apply i)
  have hC : (Measure.pi fun _ : Fin k => onePathLawCem I T S.fIn (canonicalField I S.f) S.W) =
      (Measure.pi fun _ : Fin k => onePathLaw I T S.fIn (canonicalField I S.f) S.W).map
        (fun Z : Fin k → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i => (Sum.inl (Z i) : CemPath T)) := by
    have := onePathLaw_isProbabilityMeasure I T S.fIn (canonicalField I S.f) S.W
    exact (Measure.pi_map_pi (f := fun _ : Fin k => (Sum.inl : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) → CemPath T))
      (fun _ => measurable_inl.aemeasurable)).symm
  have := onePathLaw_isProbabilityMeasure I T S.fIn (canonicalField I S.f) S.W
  refine le_trans (tvDist_triangle _ ((firstMarginal hk (S.P.map comp)).map
    (fun Z : Fin k → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i => (Sum.inl (Z i) : CemPath T))) _) ?_
  rw [hC]
  gcongr
  exact tvDist_map_le hgk _ _

end sample

/-! ## The arithmetic of the exponents -/

section numerics

/-- `√(k / N^{8/25}) = √k N^{-4/25}`. -/
theorem sqrt_div_rpow {N : ℕ} (hN : 1 ≤ N) (k : ℝ) (hk : 0 ≤ k) :
    Real.sqrt (k / (N : ℝ) ^ (8 / 25 : ℝ)) = Real.sqrt k * (N : ℝ) ^ (-(4 / 25 : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.sqrt_div hk, Real.sqrt_eq_rpow ((N : ℝ) ^ (8 / 25 : ℝ)), ← Real.rpow_mul hN0.le,
    Real.rpow_neg hN0.le]
  norm_num
  rw [div_eq_mul_inv]

/-- `k N^{-125/384} ≤ √k N^{-4/25}` for `k ≤ N^{8/25}` (`125/384 - 4/25 ≥ 4/25`, i.e. `3125 ≥ 3072`). -/
theorem switch_exponent {N : ℕ} (hN : 1 ≤ N) {k : ℕ} (hk : (k : ℝ) ≤ (N : ℝ) ^ (8 / 25 : ℝ)) :
    (k : ℝ) * (N : ℝ) ^ (-(125 / 384 : ℝ)) ≤ Real.sqrt k * (N : ℝ) ^ (-(4 / 25 : ℝ)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hsq : Real.sqrt k ≤ (N : ℝ) ^ (4 / 25 : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨Real.rpow_nonneg hN0.le _, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
    exact hk
  have h1 : (N : ℝ) ^ (4 / 25 : ℝ) * (N : ℝ) ^ (-(125 / 384 : ℝ)) ≤ (N : ℝ) ^ (-(4 / 25 : ℝ)) := by
    rw [← Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hk0 : (0 : ℝ) ≤ Real.sqrt k := Real.sqrt_nonneg _
  calc (k : ℝ) * (N : ℝ) ^ (-(125 / 384 : ℝ))
      = Real.sqrt k * (Real.sqrt k * (N : ℝ) ^ (-(125 / 384 : ℝ))) := by
          rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg k)]
    _ ≤ Real.sqrt k * ((N : ℝ) ^ (4 / 25 : ℝ) * (N : ℝ) ^ (-(125 / 384 : ℝ))) := by
        gcongr
    _ ≤ Real.sqrt k * (N : ℝ) ^ (-(4 / 25 : ℝ)) := by gcongr

/-- **The two regimes of `k`** (point 5): `tv ≤ tvA + tvB` with the switching cost and the block bound gives
`tv ≤ C (q_N + √k N^{-4/25})` for `k ≤ N^{8/25}`; for `k > N^{8/25}` use `tv ≤ 2 ≤ 2 √k N^{-4/25}`. -/
theorem iid_numerics {N k : ℕ} (hN : 3 ≤ N) {fr C1 Cl Cb P Em tvA tvB tv : ℝ}
    (hfr : 0 ≤ fr) (hC1 : 0 ≤ C1) (hCl : 0 ≤ Cl) (hCb : 0 ≤ Cb) (hP : P ≤ C1 * fr)
    (hEm : Em ≤ Cl * (N : ℝ) ^ 2 * bR N ^ (d0 - 1))
    (hsw : tvA ≤ 2 * (P + k * Em / N)) (hcb : tvB ≤ Cb * Real.sqrt ((k : ℝ) / (N : ℝ) ^ (8 / 25 : ℝ)))
    (htot : tv ≤ tvA + tvB) (htv : tv ≤ 2) :
    tv ≤ (2 * C1 + 2 * Cl + Cb + 2) * (fr + Real.sqrt k * (N : ℝ) ^ (-(4 / 25 : ℝ))) := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set r := Real.sqrt k * (N : ℝ) ^ (-(4 / 25 : ℝ)) with hr
  have hr0 : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hN0.le _)
  rw [sqrt_div_rpow hN1 k (Nat.cast_nonneg k)] at hcb
  have hCm : 0 ≤ 2 * C1 + 2 * Cl + Cb + 2 := by linarith
  by_cases hkN : (k : ℝ) ≤ (N : ℝ) ^ (8 / 25 : ℝ)
  · have hs := switch_exponent hN1 hkN
    have hexp := (exponents N hN1).2.2.2.2.2
    have hEmN : Em / N ≤ Cl * ((N : ℝ) * bR N ^ (d0 - 1)) := by
      rw [div_le_iff₀ hN0]
      calc Em ≤ Cl * (N : ℝ) ^ 2 * bR N ^ (d0 - 1) := hEm
        _ = Cl * ((N : ℝ) * bR N ^ (d0 - 1)) * N := by ring
    rw [hexp] at hEmN
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h2 : (k : ℝ) * Em / N ≤ Cl * r := by
      calc (k : ℝ) * Em / N = k * (Em / N) := by ring
        _ ≤ k * (Cl * (N : ℝ) ^ (-(125 / 384 : ℝ))) := mul_le_mul_of_nonneg_left hEmN hk0
        _ = Cl * (k * (N : ℝ) ^ (-(125 / 384 : ℝ))) := by ring
        _ ≤ Cl * r := mul_le_mul_of_nonneg_left hs hCl
    have hfin : tv ≤ 2 * (C1 * fr) + (2 * Cl + Cb) * r := by nlinarith
    nlinarith [mul_nonneg hC1 hfr, mul_nonneg hCl hr0, mul_nonneg hCb hr0, mul_nonneg hfr hr0]
  · push Not at hkN
    have hr2 : r ^ 2 = k * (N : ℝ) ^ (-(8 / 25 : ℝ)) := by
      rw [hr, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k), ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      norm_num
    have h1 : 1 < r ^ 2 := by
      rw [hr2, Real.rpow_neg hN0.le, ← div_eq_mul_inv, lt_div_iff₀ (Real.rpow_pos_of_pos hN0 _)]
      simpa using hkN
    have hr1 : 1 ≤ r := by nlinarith
    nlinarith [mul_nonneg hfr hCm, hr1, mul_nonneg hCm hr0]

end numerics

/-! ## Probability measures and trivial bounds -/

section prob

/-- An admissible initial density gives a probability measure. -/
theorem initialMeasure_isProb {I : Interaction} {α Mα Λ : ℝ} {fIn : Phase → ℝ}
    (hfIn : IsInitialDensity I.geom α Mα Λ fIn) : IsProbabilityMeasure (initialMeasure fIn) := by
  refine ⟨?_⟩
  rw [initialMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact hfIn.2.2.2.2.1

/-- The one-path law with cemetery is a probability measure. -/
theorem onePathLawCem_isProb (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) (E : ℝ → Pos → Pos)
    (W : Measure C(ℝ≥0, Pos)) [IsProbabilityMeasure (initialMeasure fIn)] [IsProbabilityMeasure W] :
    IsProbabilityMeasure (onePathLawCem I T fIn E W) := by
  have := onePathLaw_isProbabilityMeasure I T fIn E W
  unfold onePathLawCem
  infer_instance

/-- The trivial total variation bound for the two laws compared in `IIDBoundPart`. -/
theorem tv_le_two_particle (I : Interaction) (T : ℝ≥0) {N k : ℕ} (hk : k ≤ N) (fIn : Phase → ℝ)
    (E : ℝ → Pos → Pos) (W : Measure C(ℝ≥0, Pos)) [IsProbabilityMeasure (initialMeasure fIn)]
    [IsProbabilityMeasure W] :
    tvDist (firstMarginal hk (particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W))
      (Measure.pi fun _ : Fin k => onePathLawCem I T fIn E W) ≤ 2 := by
  have := particleLaw_isProbabilityMeasure I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W
  have := firstMarginal_isProbabilityMeasure hk (particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W)
  have := onePathLawCem_isProb I T fIn E W
  exact tvDist_le_two' _ _

end prob

/-! ## The bounds for one setting -/

section core

variable {I : Interaction} {α Mα Λ : ℝ} {T : ℝ≥0} {c : StopConsts} {Cρ Cℓ : ℝ}

/-- **The two bounds for a fixed setting** (steps (1) and (2) of the proof of `iid_bound_part`), in terms of the
failure rate `q_N`: the cemetery event has mass `≤ C_1 q_N`, and the `k`-tuple bound is
`(2C_1 + 2C_ℓ + C_b + 2) (q_N + √k N^{-4/25})`. -/
theorem core_bounds (S : CompSetting I α Mα Λ T c Cρ Cℓ) {C1 Cl Cb : ℝ} (hC1 : 0 ≤ C1) (hcC : c.C ≤ C1)
    (hCl : 0 ≤ Cl) (hCb : 0 ≤ Cb)
    (hl : ∫⁻ p, (S.mAct T p : ℝ≥0∞) ∂S.P ≤ ENNReal.ofReal (Cl * (S.N : ℝ) ^ 2 * bR S.N ^ (d0 - 1)))
    (hb : ∀ (k : ℕ) (hk : k ≤ S.N), 1 ≤ k →
      tvDist (firstMarginal hk (S.P.map (fun p => fun i => compPaths I T (canonicalField I S.f)
          (fun u : Config S.N × ℝ => u.1) S.delta p i)))
        (Measure.pi fun _ : Fin k => onePathLaw I T S.fIn (canonicalField I S.f) S.W)
      ≤ Cb * Real.sqrt ((k : ℝ) / (S.N : ℝ) ^ (8 / 25 : ℝ)))
    (hs : ∀ (k : ℕ) (hk : k ≤ S.N),
      tvDist (firstMarginal hk (S.P.map (fun p => pathMap I T p.1.1 p.2)))
        ((firstMarginal hk (S.P.map (fun p => fun i => compPaths I T (canonicalField I S.f)
            (fun u : Config S.N × ℝ => u.1) S.delta p i))).map
          (fun Z : Fin k → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i => (Sum.inl (Z i) : CemPath T)))
      ≤ 2 * ((S.P {p | S.ζ p ≤ (T : ℝ≥0∞)}).toReal + k * (∫⁻ p, (S.mAct T p : ℝ≥0∞) ∂S.P).toReal / S.N))
    {k : ℕ} (hk : k ≤ S.N) (hk1 : 1 ≤ k) :
    particleLaw I T (Measure.pi fun _ : Fin S.N => initialMeasure S.fIn) S.W
        {ω | ∀ i : Fin S.N, ω i = Sum.inr ()} ≤ ENNReal.ofReal (C1 * failureRate I S.N) ∧
    tvDist (firstMarginal hk (particleLaw I T (Measure.pi fun _ : Fin S.N => initialMeasure S.fIn) S.W))
        (Measure.pi fun _ : Fin k => onePathLawCem I T S.fIn (canonicalField I S.f) S.W)
      ≤ (2 * C1 + 2 * Cl + Cb + 2) * (failureRate I S.N + Real.sqrt k * (S.N : ℝ) ^ (-(4 / 25 : ℝ))) := by
  have hWp := S.hW.isProbabilityMeasure
  have hfr := failureRate_nonneg I S.hN
  have hdag := particleLaw_dagger_le S
  refine ⟨hdag.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcC hfr)), ?_⟩
  have hP : (S.P {p | S.ζ p ≤ (T : ℝ≥0∞)}).toReal ≤ C1 * failureRate I S.N := by
    have h1 : S.P {p | S.ζ p ≤ (T : ℝ≥0∞)} ≤ ENNReal.ofReal (c.C * failureRate I S.N) := S.hstop.prob
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans ?_
    rw [ENNReal.toReal_ofReal']
    exact max_le (mul_le_mul_of_nonneg_right hcC hfr) (mul_nonneg hC1 hfr)
  have hEm : (∫⁻ p, (S.mAct T p : ℝ≥0∞) ∂S.P).toReal ≤ Cl * (S.N : ℝ) ^ 2 * bR S.N ^ (d0 - 1) := by
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans ?_
    rw [ENNReal.toReal_ofReal]
    refine mul_nonneg (mul_nonneg hCl (sq_nonneg _)) (Real.rpow_nonneg ?_ _)
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have := tv_le_two_particle I T hk S.fIn (canonicalField I S.f) S.W
  exact iid_numerics S.hN hfr hC1 hCl hCb hP hEm (hs k hk) (hb k hk hk1) (tv_split S hk) this

end core

/-! ## Final assembly -/

section final

/-- Elementary comparison of constants. -/
theorem tv_arith {K C fr u r : ℝ} (hK : 0 ≤ K) (hKC : 5 * K ≤ C) (hu : 0 ≤ u) (hr : 0 ≤ r) (hfr : fr ≤ 5 * u) :
    K * (fr + r) ≤ C * (u + r) := by
  have h1 := mul_le_mul_of_nonneg_left hfr hK
  have h2 := mul_le_mul_of_nonneg_right hKC hu
  have h3 := mul_le_mul_of_nonneg_right (show K ≤ C by linarith) hr
  nlinarith

/-- Positivity of the constant. -/
theorem const_pos_of_two {K : ℝ} (hK : 2 ≤ K) : 0 < 5 * K := by linarith

/-- The case `N < N_0` of `IIDBoundPart` (`log N ≤ log N_0 ≤ C / 2`): everything is trivial. -/
theorem small_N_log {C : ℝ} {N N0 : ℕ} (hN : 3 ≤ N) (hNN : N < N0) (hC : 2 * Real.log N0 ≤ C) :
    2 ≤ C / Real.log N := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < Real.log N := Real.log_pos hN1
  have hle : Real.log N ≤ Real.log N0 :=
    Real.log_le_log (by linarith) (by exact_mod_cast hNN.le)
  rw [le_div_iff₀ hlog]
  nlinarith

/-- The case `N < N_0` of `RepulsiveIIDBoundPart`. -/
theorem small_N_rpow {C : ℝ} {N N0 : ℕ} (hN : 3 ≤ N) (hNN : N < N0) (hC : 2 * (N0 : ℝ) ^ (1 / 5 : ℝ) ≤ C) :
    2 ≤ C * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h1 : (N : ℝ) ^ (1 / 5 : ℝ) ≤ (N0 : ℝ) ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow hN0.le (by exact_mod_cast hNN.le) (by norm_num)
  have h2 : (N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) = 1 := by
    rw [← Real.rpow_add hN0]; simp
  have hpos : 0 ≤ (N : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_nonneg hN0.le _
  nlinarith

end final

section main

variable (I : Interaction)

/-- **Part (b) of the main theorem** (`eq:claim`), for every `T ≤ T_0`, with a constant depending on `T`, from the stop, the bound of the
active labels, the block bound and the switching cost. The threshold and the constant are chosen before `f_in`, `W`, `N`, `k`. -/
theorem iid_bound_part_of (I : Interaction) (α Mα Λ : ℝ) (hα : 0 < α) (hstopEx : StopExistsStatement I α Mα Λ)
    (hlab : ∀ (T : ℝ≥0) (c : StopConsts) (Cρ Cℓ : ℝ), LabelsBoundStatement I α Mα Λ T c Cρ Cℓ)
    (hblock : ∀ (T : ℝ≥0) (c : StopConsts) (Cρ Cℓ : ℝ), CompBlockStatement I α Mα Λ T c Cρ Cℓ)
    (hswitch : ∀ (T : ℝ≥0) (c : StopConsts) (Cρ Cℓ : ℝ), SwitchCostStatement I α Mα Λ T c Cρ Cℓ) :
    IidBoundStatement I α Mα Λ := by
  obtain ⟨Ts, c, hTs0, hTs1, hcOk, hstop⟩ := hstopEx
  obtain ⟨T1, Cρ, Cℓ, hT10, hT11, hsd⟩ := solution_data I α Mα Λ hα
  refine ⟨min Ts T1, lt_min hTs0 hT10, fun T hT hT0 => ?_⟩
  obtain ⟨Cl, Nl, hl⟩ := hlab T c Cρ Cℓ
  obtain ⟨Cb, Nb, hb⟩ := hblock T c Cρ Cℓ
  obtain ⟨-, Ns, hs⟩ := hswitch T c Cρ Cℓ
  set C1 : ℝ := max c.C 0 with hC1def
  set Cl' : ℝ := max Cl 0 with hCl'def
  set Cb' : ℝ := max Cb 0 with hCb'def
  set N0 : ℕ := max 3 (max Nl (max Nb Ns)) with hN0def
  set K : ℝ := 2 * C1 + 2 * Cl' + Cb' + 2 with hKdef
  have hC1 : 0 ≤ C1 := le_max_right _ _
  have hCl' : 0 ≤ Cl' := le_max_right _ _
  have hCb' : 0 ≤ Cb' := le_max_right _ _
  have hK2 : 2 ≤ K := by rw [hKdef]; linarith
  set C : ℝ := max (5 * K) (max (2 * Real.log N0) (2 * (N0 : ℝ) ^ (1 / 5 : ℝ))) with hCdef
  have hC5 : 5 * K ≤ C := le_max_left _ _
  have hClog : 2 * Real.log N0 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCrpow : 2 * (N0 : ℝ) ^ (1 / 5 : ℝ) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, lt_of_lt_of_le (const_pos_of_two hK2) hC5, ?_⟩
  intro fIn hfIn
  have hTs : T ≤ Ts := hT0.trans (min_le_left _ _)
  have hT1' : T ≤ T1 := hT0.trans (min_le_right _ _)
  have hprob : IsProbabilityMeasure (initialMeasure fIn) := initialMeasure_isProb hfIn
  -- the two bounds for `N ≥ N_0`
  have key : ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E →
      ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W → ∀ N : ℕ, 3 ≤ N → N0 ≤ N → ∀ (k : ℕ) (hk : k ≤ N), 1 ≤ k →
      particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W
          {ω | ∀ i : Fin N, ω i = Sum.inr ()} ≤ ENNReal.ofReal (C1 * failureRate I N) ∧
      tvDist (firstMarginal hk (particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W))
          (Measure.pi fun _ : Fin k => onePathLawCem I T fIn (canonicalField I f) W)
        ≤ K * (failureRate I N + Real.sqrt k * (N : ℝ) ^ (-(4 / 25 : ℝ))) := by
    intro f E hsolp W hW N hN hNN k hk hk1
    obtain ⟨ζ, hζ⟩ := hstop fIn hfIn W hW N hN
    obtain ⟨hF, hE, hρ, -, hmarg⟩ := hsd T hT hT1' fIn hfIn f E hsolp
    let S : CompSetting I α Mα Λ T c Cρ Cℓ :=
      { N := N, hN := hN, fIn := fIn, f := f, W := W, ζ := ζ, hα := hα, hT := hT,
        hT1 := hTs.trans hTs1,
        hc := hcOk.mono hTs, hfIn := hfIn, hW := hW, hsol := ⟨E, hsolp⟩, hstop := hζ.mono hTs,
        hρ := hρ, hF := hF, hE := hE, hmarg := fun t ht => hmarg W hW t ht }
    have hNl : Nl ≤ S.N := by show Nl ≤ N; omega
    have hNb : Nb ≤ S.N := by show Nb ≤ N; omega
    have hNs : Ns ≤ S.N := by show Ns ≤ N; omega
    have h := core_bounds S hC1 (le_max_left _ _) hCl' hCb'
      ((hl S hNl T le_rfl).trans (ENNReal.ofReal_le_ofReal (by
        have hnn : 0 ≤ (S.N : ℝ) ^ 2 * bR S.N ^ (d0 - 1) :=
          mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)
        nlinarith [le_max_left Cl 0])))
      (fun k hk hk1 => by
        have := hb S hNb k hk hk1
        refine this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
      (fun k hk => hs S hNs k hk) hk hk1
    exact h
  have hC0 : 0 ≤ C := (const_pos_of_two hK2).le.trans hC5
  have hC1K : C1 ≤ K := by rw [hKdef]; linarith
  have hr0 : ∀ (N k : ℕ), 0 ≤ Real.sqrt k * (N : ℝ) ^ (-(4 / 25 : ℝ)) := fun N k =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hlogpos : ∀ N : ℕ, 3 ≤ N → 0 < Real.log N := fun N hN =>
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hfr5 : ∀ N : ℕ, 3 ≤ N → failureRate I N ≤ 5 * (1 / Real.log N) := fun N hN => by
    have := failureRate_le I hN
    rwa [mul_one_div]
  have hone : ∀ (N : ℕ) (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W
        {ω | ∀ i : Fin N, ω i = Sum.inr ()} ≤ 1 := fun N W hW => by
    have := hW.isProbabilityMeasure
    have := particleLaw_isProbabilityMeasure I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W
    exact prob_le_one
  refine ⟨?_, fun hε => ?_⟩
  · intro f E hsolp W hW N hN k hk hk1
    have hlog := hlogpos N hN
    have hu : 0 ≤ 1 / Real.log N := by positivity
    by_cases hNN : N0 ≤ N
    · obtain ⟨h1, h2⟩ := key f E hsolp W hW N hN hNN k hk hk1
      refine ⟨h1.trans (ENNReal.ofReal_le_ofReal ?_), h2.trans (tv_arith (by linarith) hC5 hu (hr0 N k) (hfr5 N hN))⟩
      rw [div_eq_mul_one_div]
      have := hfr5 N hN
      nlinarith [mul_le_mul_of_nonneg_left this hC1, mul_nonneg hC1 hu, mul_le_mul_of_nonneg_right hC5 hu]
    · have hNN' : N < N0 := not_le.1 hNN
      have h2 := small_N_log hN hNN' hClog
      have hW' := hW.isProbabilityMeasure
      refine ⟨(hone N W hW).trans ?_, ?_⟩
      · rw [ENNReal.one_le_ofReal]; linarith
      · have := tv_le_two_particle I T hk fIn (canonicalField I f) W
        rw [div_eq_mul_one_div] at h2
        nlinarith [mul_nonneg hC0 (hr0 N k)]
  · intro f E hsolp W hW N hN k hk hk1
    have hfr : failureRate I N = (N : ℝ) ^ (-(1 / 5 : ℝ)) := by simp [failureRate, hε]
    have hpos : 0 ≤ (N : ℝ) ^ (-(1 / 5 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    by_cases hNN : N0 ≤ N
    · obtain ⟨h1, h2⟩ := key f E hsolp W hW N hN hNN k hk hk1
      rw [hfr] at h1 h2
      refine ⟨h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hpos)),
        h2.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg hpos (hr0 N k)))⟩
      · linarith
      · linarith
    · have hNN' : N < N0 := not_le.1 hNN
      have h2 := small_N_rpow hN hNN' hCrpow
      have hW' := hW.isProbabilityMeasure
      refine ⟨(hone N W hW).trans ?_, ?_⟩
      · rw [ENNReal.one_le_ofReal]; linarith
      · have := tv_le_two_particle I T hk fIn (canonicalField I f) W
        nlinarith [mul_nonneg hC0 (hr0 N k)]

end main

end VPFPChaos.Endgame

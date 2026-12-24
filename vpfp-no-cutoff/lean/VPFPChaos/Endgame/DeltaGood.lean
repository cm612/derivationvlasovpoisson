module

public import VPFPChaos.Endgame.Setting
public import VPFPChaos.Infra.Girsanov.Prog

/-!
# Helper lemmas for `delta_good` (ENDGAME FILE 3)

Continuity of the stopped particle configuration `t ↦ solAt (min t ζ)` in time, from the
solution on `[0, r]` for `r` below the lifetime.
-/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Girsanov
open scoped NNReal ENNReal

variable {I : Interaction} {α Mα Λ : ℝ} {T : ℝ≥0} {c : StopConsts} {Cρ Cℓ : ℝ}

/-- `solAt` is continuous at every time strictly below the lifetime. -/
theorem solAt_continuousAt_of_lt (I : Interaction) {N : ℕ} (w : Fin N → C(ℝ≥0, Pos))
    (z0 : Config N) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < lifetime I w z0) :
    ContinuousAt (fun t : ℝ≥0 => solAt I w z0 t) s := by
  obtain ⟨r, hsr, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs
  have hsol := (solOf_spec I hr).continuousOn
  have hcont : ContinuousOn (fun t : ℝ≥0 => solOf I hr (t : ℝ)) (Iio r) := by
    refine ContinuousOn.comp (f := fun t : ℝ≥0 => (t : ℝ)) (g := solOf I hr) hsol
      (Continuous.continuousOn NNReal.continuous_coe) ?_
    intro t ht
    exact ⟨t.2, (NNReal.coe_le_coe.mpr (le_of_lt ht))⟩
  have hsr' : s ∈ Iio r := ENNReal.coe_lt_coe.mp hsr
  have hc := hcont.continuousAt (isOpen_Iio.mem_nhds hsr')
  refine hc.congr ?_
  filter_upwards [isOpen_Iio.mem_nhds hsr'] with t ht
  exact (solAt_eq_solOf I hr (le_of_lt ht)).symm

/-- The stopped configuration is continuous in time, provided the stopping value `z` is
below the lifetime (or `z = 0`). -/
theorem solAt_min_continuous (I : Interaction) {N : ℕ} (w : Fin N → C(ℝ≥0, Pos))
    (z0 : Config N) (z : ℝ≥0) (hz : z = 0 ∨ (z : ℝ≥0∞) < lifetime I w z0) :
    Continuous fun t : ℝ≥0 => solAt I w z0 (min t z) := by
  rcases hz with hz | hz
  · subst hz
    simp only [min_zero]
    exact continuous_const
  · refine continuous_iff_continuousAt.2 fun t => ?_
    have hmin : (min t z : ℝ≥0∞) < lifetime I w z0 := by
      refine lt_of_le_of_lt ?_ hz
      exact_mod_cast min_le_right t z
    have hc : ContinuousAt (fun t : ℝ≥0 => min t z) t :=
      (continuous_id.min continuous_const).continuousAt
    exact ContinuousAt.comp (g := fun t : ℝ≥0 => solAt I w z0 t)
      (solAt_continuousAt_of_lt I w z0 hmin) hc

/-- The stopped process `t ↦ solAt (min t ζ)` is continuous in time for every path, under the
properties `ζ ≤ lifetime` and `ζ = 0 ∨ ζ = ⊤ ∨ ζ < lifetime` of `IsGoodStop`. -/
theorem stopped_sol_continuous (I : Interaction) {N : ℕ} (w : Fin N → C(ℝ≥0, Pos))
    (z0 : Config N) (ζ : ℝ≥0∞) (hle : ζ ≤ lifetime I w z0)
    (hlt : ζ = 0 ∨ ζ = ⊤ ∨ ζ < lifetime I w z0) :
    Continuous fun t : ℝ≥0 => solAt I w z0 (min (t : ℝ≥0∞) ζ).toNNReal := by
  rcases hlt with h0 | htop | hfin
  · subst h0
    simp only [min_zero, ENNReal.toNNReal_zero]
    exact continuous_const
  · subst htop
    have hL : lifetime I w z0 = ⊤ := top_le_iff.mp hle
    have hid : (fun t : ℝ≥0 => solAt I w z0 (min (t : ℝ≥0∞) ⊤).toNNReal)
        = fun t : ℝ≥0 => solAt I w z0 t := by
      funext t
      simp
    rw [hid]
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact solAt_continuousAt_of_lt I w z0 (by rw [hL]; exact ENNReal.coe_lt_top)
  · have hfin' : ζ ≠ ⊤ := ne_top_of_lt hfin
    lift ζ to ℝ≥0 using hfin' with z
    have hzL : (z : ℝ≥0∞) < lifetime I w z0 := hfin
    have hid : (fun t : ℝ≥0 => solAt I w z0 (min (t : ℝ≥0∞) (z : ℝ≥0∞)).toNNReal)
        = fun t : ℝ≥0 => solAt I w z0 (min t z) := by
      funext t
      rw [← ENNReal.coe_min, ENNReal.toNNReal_coe]
    rw [hid]
    exact solAt_min_continuous I w z0 z (Or.inr hzL)

/-- The stopped configuration is progressive for the filtration `filt`. -/
theorem stopped_isProg (I : Interaction) {N : ℕ} {ζ : Samp (Config N × ℝ) N → ℝ≥0∞}
    (hle : ∀ p, ζ p ≤ lifetime I p.2 p.1.1)
    (hlt : ∀ p, ζ p = 0 ∨ ζ p = ⊤ ∨ ζ p < lifetime I p.2 p.1.1)
    (hadapt : ∀ t : ℝ≥0, Measurable[filt t]
      (fun p : Samp (Config N × ℝ) N => solAt I p.2 p.1.1 (min (t : ℝ≥0∞) (ζ p)).toNNReal)) :
    IsProg (fun (u : ℝ≥0) (p : Samp (Config N × ℝ) N) =>
      solAt I p.2 p.1.1 (min (u : ℝ≥0∞) (ζ p)).toNNReal) := by
  refine isProg_of_continuous_adapted _ (fun p => ?_) hadapt
  exact stopped_sol_continuous I p.2 p.1.1 (ζ p) (hle p) (hlt p)

/-- The stopped configuration is jointly measurable in time and path. -/
theorem stopped_measurable (I : Interaction) {N : ℕ} {ζ : Samp (Config N × ℝ) N → ℝ≥0∞}
    (hle : ∀ p, ζ p ≤ lifetime I p.2 p.1.1)
    (hlt : ∀ p, ζ p = 0 ∨ ζ p = ⊤ ∨ ζ p < lifetime I p.2 p.1.1)
    (hadapt : ∀ t : ℝ≥0, Measurable[filt t]
      (fun p : Samp (Config N × ℝ) N => solAt I p.2 p.1.1 (min (t : ℝ≥0∞) (ζ p)).toNNReal)) :
    Measurable (fun q : ℝ≥0 × Samp (Config N × ℝ) N =>
      solAt I q.2.2 q.2.1.1 (min (q.1 : ℝ≥0∞) (ζ q.2)).toNNReal) := by
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun (t : ℝ≥0) (p : Samp (Config N × ℝ) N) =>
      solAt I p.2 p.1.1 (min (t : ℝ≥0∞) (ζ p)).toNNReal)
    (fun p => stopped_sol_continuous I p.2 p.1.1 (ζ p) (hle p) (hlt p))
    (fun t => (hadapt t).mono (filt_le t) le_rfl)
  exact h

/-- The force on particle `j` together with the reference field, as a function of time and
configuration (the reference field is evaluated at the clamped time `min u T`). -/
theorem force_measurable (I : Interaction) {N : ℕ} (j : Fin N) :
    Measurable (fun z : Config N => force I N z j) := by
  have hsum : Measurable (fun z : Config N =>
      ∑ k ∈ Finset.univ.erase j, I.K ((z j).1 - (z k).1)) :=
    Finset.measurable_sum _ fun k _ =>
      (kernel_measurable I).comp ((measurable_fst.comp (measurable_pi_apply j)).sub
        (measurable_fst.comp (measurable_pi_apply k)))
  unfold force
  exact hsum.const_smul ((N : ℝ)⁻¹)

/-- The per-particle drift `(F_j(z) - E(min u T, z_j))` scaled by `c`, jointly measurable in
time and configuration. -/
theorem drift_comp_measurable (I : Interaction) {N : ℕ} (j : Fin N) (Cf : ℝ → Pos → Pos)
    (T : ℝ≥0) (hcont : ContinuousOn (fun p : ℝ × Pos => Cf p.1 p.2) (Icc (0 : ℝ) T ×ˢ univ))
    (c : ℝ) :
    Measurable (fun q : ℝ≥0 × Config N =>
      c • (force I N q.2 j - Cf (min (q.1 : ℝ) (T : ℝ)) (q.2 j).1)) := by
  have hφ : Continuous fun q : ℝ≥0 × Config N => (min (q.1 : ℝ) (T : ℝ), (q.2 j).1) := by
    refine Continuous.prodMk ?_ ?_
    · exact (NNReal.continuous_coe.comp continuous_fst).min continuous_const
    · exact continuous_fst.comp ((continuous_apply j).comp continuous_snd)
  have hmaps : ∀ q : ℝ≥0 × Config N, (min (q.1 : ℝ) (T : ℝ), (q.2 j).1) ∈ Icc (0 : ℝ) T ×ˢ univ :=
    fun q => ⟨⟨le_min q.1.2 T.2, min_le_right _ _⟩, mem_univ _⟩
  have hc : Continuous fun q : ℝ≥0 × Config N => Cf (min (q.1 : ℝ) (T : ℝ)) (q.2 j).1 :=
    hcont.comp_continuous hφ hmaps
  have hsub : Measurable (fun q : ℝ≥0 × Config N =>
      force I N q.2 j - Cf (min (q.1 : ℝ) (T : ℝ)) (q.2 j).1) :=
    ((force_measurable I j).comp measurable_snd).sub hc.measurable
  exact hsub.const_smul c

/-- Multiplying a progressive process by the deterministic indicator `1{u ≤ T}` keeps it
progressive. -/
theorem isProg_ite_le {N : ℕ} (T : ℝ≥0) {f : ℝ≥0 → Samp (Config N × ℝ) N → Pos}
    (hf : IsProg f) : IsProg (fun (u : ℝ≥0) (p : Samp (Config N × ℝ) N) => if u ≤ T then f u p else 0) := by
  intro t
  have hs : MeasurableSet[(inferInstance : MeasurableSpace (Set.Iic t)).prod (filt t)]
      {q : Set.Iic t × Samp (Config N × ℝ) N | (q.1 : ℝ≥0) ≤ T} :=
    measurableSet_le (measurable_subtypeVal.comp measurable_fst) measurable_const
  exact Measurable.ite hs (hf t) measurable_const

/-- A family of progressive real-valued components gives a progressive vector. -/
theorem isProg_pi_of {N : ℕ} {F : Fin N → ℝ≥0 → Samp (Config N × ℝ) N → Pos}
    (h : ∀ j, IsProg (F j)) : IsProg (fun (u : ℝ≥0) (p : Samp (Config N × ℝ) N) (j : Fin N) => F j u p) := by
  intro t
  letI : MeasurableSpace (Samp (Config N × ℝ) N) := filt t
  exact measurable_pi_iff.mpr fun j => h j t

/-- A stopping time is measurable. -/
theorem isStopTime_measurable {N : ℕ} {ζ : Samp (Config N × ℝ) N → ℝ≥0∞}
    (h : IsStopTime ζ) : Measurable ζ := by
  refine measurable_of_Iic fun x => ?_
  induction x using ENNReal.recTopCoe with
  | top => simp
  | coe t =>
    have hset : ζ ⁻¹' Set.Iic (t : ℝ≥0∞) = {p | ζ p ≤ (t : ℝ≥0∞)} := rfl
    rw [hset]
    exact (filt_le t) _ (h t)

/-- The stopping time `τ_i` of the comparison: the minimum of `ζ` and the hitting time of
`{min_{k ≠ i} r_ik ≤ b}` by the stopped configuration. -/
theorem tau_isStopTime (S : CompSetting I α Mα Λ T c Cρ Cℓ) (j : Fin S.N) :
    IsStopTime (S.tau j) := by
  have hadapt : ∀ t : ℝ≥0, Measurable[filt t]
      (fun p : Sp S.N => solAt I p.2 p.1.1 (min (t : ℝ≥0∞) (S.ζ p)).toNNReal) :=
    fun t => S.hstop.adapted t
  have hcont : ∀ p : Sp S.N, Continuous fun t : ℝ≥0 => S.Z t p := fun p =>
    stopped_sol_continuous I p.2 p.1.1 (S.ζ p) (S.hstop.le_life p) (S.hstop.lt_life p)
  let Bad : Set (Config S.N) := ⋃ k : Fin S.N, {z : Config S.N | k ≠ j ∧ Hierarchy.rd I.geom (z j).1 (z k).1 ≤ bR S.N}
  have hBad : IsClosed Bad := by
    refine isClosed_iUnion_of_finite fun k => ?_
    by_cases hk : k = j
    · simp [hk]
    · have hc : Continuous fun z : Config S.N => Hierarchy.rd I.geom (z j).1 (z k).1 := by
        unfold Hierarchy.rd
        exact (Metric.continuous_infDist_pt _).comp
          (((continuous_fst.comp (continuous_apply j)).sub (continuous_fst.comp (continuous_apply k))))
      simp only [hk, ne_eq, not_false_eq_true, true_and]
      exact isClosed_le hc continuous_const
  have hhit := isStopTime_hitting (U := Config S.N × ℝ) (N := S.N) (E := Config S.N)
    (fun t p => S.Z t p) (fun t => hadapt t) hcont
    (fun _ => Bad) (fun _ => hBad) (fun _ => measurable_const)
  have hmin : IsStopTime (fun p : Sp S.N => min (S.ζ p) (⨅ (t : ℝ≥0) (_ : S.Z t p ∈ Bad), (t : ℝ≥0∞))) := by
    intro t
    have hsub : {p : Sp S.N | min (S.ζ p) (⨅ (t : ℝ≥0) (_ : S.Z t p ∈ Bad), (t : ℝ≥0∞)) ≤ (t : ℝ≥0∞)}
        = {p | S.ζ p ≤ (t : ℝ≥0∞)} ∪ {p | (⨅ (t' : ℝ≥0) (_ : S.Z t' p ∈ Bad), (t' : ℝ≥0∞)) ≤ (t : ℝ≥0∞)} := by
      ext p
      simp [min_le_iff]
    rw [hsub]
    exact (S.hstop.stop t).union (hhit t)
  have hcongr : (fun p : Sp S.N => min (S.ζ p) (⨅ (t : ℝ≥0) (_ : S.Z t p ∈ Bad), (t : ℝ≥0∞)))
      = S.tau j := by
    funext p
    simp only [CompSetting.tau, Bad, Set.mem_iUnion, Set.mem_setOf_eq]
  rw [← hcongr]
  exact hmin

/-- On `{u < τ_i}` every other particle is at distance larger than `b = bR N`. -/
theorem tau_active_dist (S : CompSetting I α Mα Λ T c Cρ Cℓ) {j : Fin S.N} {u : ℝ≥0}
    {p : Sp S.N} (hu : (u : ℝ≥0∞) < S.tau j p) {k : Fin S.N} (hk : k ≠ j) :
    bR S.N < Hierarchy.rd I.geom (S.Z u p j).1 (S.Z u p k).1 := by
  by_contra h
  push_neg at h
  have hle : S.tau j p ≤ (u : ℝ≥0∞) :=
    min_le_of_right_le (iInf₂_le (f := fun (t : ℝ≥0) (_ : ∃ l, l ≠ j ∧
      Hierarchy.rd I.geom (S.Z t p j).1 (S.Z t p l).1 ≤ bR S.N) => (t : ℝ≥0∞)) u ⟨k, hk, h⟩)
  exact absurd hu (not_lt.mpr hle)

/-- The force on particle `j` is bounded, for fixed `N`, on the set where all other particles are
farther than `b`. -/
theorem force_bound_active (S : CompSetting I α Mα Λ T c Cρ Cℓ) {C : ℝ} (hC0 : 0 ≤ C)
    (hK : ∀ x ∉ I.geom.periods, ‖I.K x‖ ≤ C * dper I.geom x ^ (-2 : ℝ))
    {j : Fin S.N} {u : ℝ≥0} {p : Sp S.N} (hu : (u : ℝ≥0∞) < S.tau j p) :
    ‖force I S.N (S.Z u p) j‖ ≤ C * bR S.N ^ (-2 : ℝ) := by
  have hbR : 0 < bR S.N := by
    unfold bR
    have hN : (0 : ℝ) < (S.N : ℝ) := by exact_mod_cast (by have := S.hN; omega : 0 < S.N)
    exact Real.rpow_pos_of_pos hN _
  have hterm : ∀ k ∈ Finset.univ.erase j, ‖I.K ((S.Z u p j).1 - (S.Z u p k).1)‖ ≤ C * bR S.N ^ (-2 : ℝ) := by
    intro k hk
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hd := tau_active_dist S hu hkj
    have hdper : Hierarchy.rd I.geom (S.Z u p j).1 (S.Z u p k).1 = dper I.geom ((S.Z u p j).1 - (S.Z u p k).1) := rfl
    rw [hdper] at hd
    have hnot : ((S.Z u p j).1 - (S.Z u p k).1) ∉ I.geom.periods := by
      intro hmem
      have h0 := Metric.infDist_zero_of_mem (x := (S.Z u p j).1 - (S.Z u p k).1) hmem
      unfold dper at hd
      linarith
    have h1 := hK _ hnot
    have h2 : dper I.geom ((S.Z u p j).1 - (S.Z u p k).1) ^ (-2 : ℝ) ≤ bR S.N ^ (-2 : ℝ) := by
      apply Real.rpow_le_rpow_of_nonpos hbR (le_of_lt (by simpa [dper, Hierarchy.rd] using hd))
      norm_num
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC0)
  have hsum : ‖∑ k ∈ Finset.univ.erase j, I.K ((S.Z u p j).1 - (S.Z u p k).1)‖
      ≤ (Finset.univ.erase j).card • (C * bR S.N ^ (-2 : ℝ)) :=
    (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ hterm)
  unfold force
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hcard : ((Finset.univ.erase j).card : ℝ) ≤ (S.N : ℝ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.sub_le _ _
  have hN : (0 : ℝ) < (S.N : ℝ) := by exact_mod_cast (by have := S.hN; omega : 0 < S.N)
  calc (S.N : ℝ)⁻¹ * ‖∑ k ∈ Finset.univ.erase j, I.K ((S.Z u p j).1 - (S.Z u p k).1)‖
      ≤ (S.N : ℝ)⁻¹ * (((Finset.univ.erase j).card : ℝ) * (C * bR S.N ^ (-2 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (hsum.trans ?_) (by positivity)
        rw [nsmul_eq_mul]
      _ ≤ (S.N : ℝ)⁻¹ * ((S.N : ℝ) * (C * bR S.N ^ (-2 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard ?_) (by positivity)
        exact mul_nonneg hC0 (Real.rpow_nonneg hbR.le _)
      _ = C * bR S.N ^ (-2 : ℝ) := by
        field_simp

/-- `δ` is bounded (for fixed `N`): `|δ_i| ≤ (√(2σ))⁻¹ (C b^{-2} + ME)`. -/
theorem delta_bounded (S : CompSetting I α Mα Λ T c Cρ Cℓ) :
    ∃ Cδ : ℝ, ∀ u p i, ‖S.delta u p i‖ ≤ Cδ := by
  obtain ⟨C, hC0, hK⟩ := kernel_bounds I
  obtain ⟨ME, hME⟩ := S.hE
  have hbR : 0 < bR S.N := by
    unfold bR
    have hN : (0 : ℝ) < (S.N : ℝ) := by exact_mod_cast (by have := S.hN; omega : 0 < S.N)
    exact Real.rpow_pos_of_pos hN _
  have hs : 0 < Real.sqrt (2 * I.σ) := Real.sqrt_pos.mpr (by linarith [I.σ_pos])
  refine ⟨(Real.sqrt (2 * I.σ))⁻¹ * (C * bR S.N ^ (-2 : ℝ) + max ME 0), fun u p i => ?_⟩
  have hnn : 0 ≤ (Real.sqrt (2 * I.σ))⁻¹ * (C * bR S.N ^ (-2 : ℝ) + max ME 0) := by
    refine mul_nonneg (inv_nonneg.mpr hs.le) (add_nonneg (mul_nonneg hC0 (Real.rpow_nonneg hbR.le _)) (le_max_right _ _))
  unfold CompSetting.delta
  split_ifs with h
  · obtain ⟨hule, hu⟩ := h
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    have hF := force_bound_active S hC0 (fun x hx => (hK x hx).1) hu
    have hE : ‖canonicalField I S.f (u : ℝ) (S.Z u p i).1‖ ≤ max ME 0 :=
      (hME (u : ℝ) ⟨u.2, NNReal.coe_le_coe.mpr hule⟩ _).trans (le_max_left _ _)
    have hsub := norm_sub_le (force I S.N (S.Z u p) i) (canonicalField I S.f (u : ℝ) (S.Z u p i).1)
    exact mul_le_mul_of_nonneg_left (hsub.trans (add_le_add hF hE)) (inv_nonneg.mpr hs.le)
  · simpa using hnn

/-- The progressive form of `δ`: each component is the product of the indicators `1{u ≤ T}`
and `1{u < τ_i}` with the progressive drift `(F_i(Z) - E(u, Z_i))/√(2σ)`. -/
theorem delta_isProg (S : CompSetting I α Mα Λ T c Cρ Cℓ) :
    IsProg S.delta := by
  have hZ : IsProg (fun (u : ℝ≥0) (p : Sp S.N) => S.Z u p) :=
    stopped_isProg I S.hstop.le_life S.hstop.lt_life (fun t => S.hstop.adapted t)
  have hcomp : ∀ j : Fin S.N, IsProg (fun (u : ℝ≥0) (p : Sp S.N) =>
      (Real.sqrt (2 * I.σ))⁻¹ • (force I S.N (S.Z u p) j
        - canonicalField I S.f (min (u : ℝ) (T : ℝ)) (S.Z u p j).1)) := by
    intro j
    refine isProg_comp hZ (g := fun (u : ℝ≥0) (z : Config S.N) =>
      (Real.sqrt (2 * I.σ))⁻¹ • (force I S.N z j - canonicalField I S.f (min (u : ℝ) (T : ℝ)) (z j).1))
      ?_
    exact drift_comp_measurable I j (canonicalField I S.f) T S.hF.cont _
  let F : Fin S.N → ℝ≥0 → Sp S.N → Pos := fun j u p =>
    if (u : ℝ≥0∞) < S.tau j p then
      (if u ≤ T then (Real.sqrt (2 * I.σ))⁻¹ • (force I S.N (S.Z u p) j
        - canonicalField I S.f (min (u : ℝ) (T : ℝ)) (S.Z u p j).1) else 0)
    else 0
  have hF : ∀ j, IsProg (F j) := fun j =>
    isProg_indicator_lt (S.tau j) (tau_isStopTime S j) _ (isProg_ite_le T (hcomp j))
  have key : S.delta = fun u p j => F j u p := by
    funext u p j
    unfold CompSetting.delta
    by_cases h1 : u ≤ T
    · have hmin : min (u : ℝ) (T : ℝ) = (u : ℝ) := min_eq_left (NNReal.coe_le_coe.mpr h1)
      by_cases h2 : (u : ℝ≥0∞) < S.tau j p
      · simp [F, h1, h2, hmin]
      · simp [F, h1, h2]
    · simp [F, h1]
  rw [key]
  exact isProg_pi_of hF

/-- The joint measurability of `δ` in time and path. -/
theorem delta_measurable (S : CompSetting I α Mα Λ T c Cρ Cℓ) :
    Measurable (fun q : ℝ≥0 × Sp S.N => S.delta q.1 q.2) := by
  refine measurable_pi_iff.mpr fun j => ?_
  have hZjoint : Measurable (fun q : ℝ≥0 × Sp S.N => S.Z q.1 q.2) :=
    stopped_measurable (ζ := S.ζ) I S.hstop.le_life S.hstop.lt_life (fun t => S.hstop.adapted t)
  have hpair : Measurable (fun q : ℝ≥0 × Sp S.N => (q.1, S.Z q.1 q.2)) :=
    measurable_fst.prodMk hZjoint
  have hdrift := drift_comp_measurable I j (canonicalField I S.f) T S.hF.cont (Real.sqrt (2 * I.σ))⁻¹
  have hG := hdrift.comp hpair
  have hset : MeasurableSet {q : ℝ≥0 × Sp S.N | q.1 ≤ T ∧ (q.1 : ℝ≥0∞) < S.tau j q.2} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst)
        ((isStopTime_measurable (tau_isStopTime S j)).comp measurable_snd))
  have key : ∀ q : ℝ≥0 × Sp S.N, S.delta q.1 q.2 j = if (q.1 ≤ T ∧ (q.1 : ℝ≥0∞) < S.tau j q.2) then
      (Real.sqrt (2 * I.σ))⁻¹ • (force I S.N (S.Z q.1 q.2) j
        - canonicalField I S.f (min (q.1 : ℝ) (T : ℝ)) (S.Z q.1 q.2 j).1)
      else 0 := by
    intro q
    by_cases h : q.1 ≤ T ∧ (q.1 : ℝ≥0∞) < S.tau j q.2
    · rw [if_pos h]
      unfold CompSetting.delta
      rw [if_pos h, min_eq_left (NNReal.coe_le_coe.mpr h.1)]
    · rw [if_neg h]
      unfold CompSetting.delta
      rw [if_neg h]
  have hfun : (fun q : ℝ≥0 × Sp S.N => S.delta q.1 q.2 j) = fun q : ℝ≥0 × Sp S.N =>
      if (q.1 ≤ T ∧ (q.1 : ℝ≥0∞) < S.tau j q.2) then
        (Real.sqrt (2 * I.σ))⁻¹ • (force I S.N (S.Z q.1 q.2) j
          - canonicalField I S.f (min (q.1 : ℝ) (T : ℝ)) (S.Z q.1 q.2 j).1)
      else 0 := funext key
  rw [hfun]
  exact Measurable.ite hset hG measurable_const

end VPFPChaos.Endgame

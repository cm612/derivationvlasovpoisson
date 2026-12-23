module

public import VPFPChaos.Stops.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # Section 1 of `STOPS`: reductions (group Q)

Decomposition of the exit mass, the clock mass as a rate integral, the support of the
first `k`-marginal in `𝒜_k`, and the identification of `E` with the marginal measures.
The dual bounds `dual_relabel`, `dual_free_bound` are in the same file (below). -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace VPFPChaos.Stops

section reductions
variable {I : Interaction} (D : ExitData I)

/-- **`Good` is the complement of the four bad sets.** -/
theorem good_iff_not_bad (ε : ℝ) (G : Geometry) (N : ℕ) (M A : ℝ) (B0 : Pos) (z : Config N) :
    Good ε G N M A B0 z ↔
      ¬ (BadR G N (rStarE N ε) z ∨ BadV G N M B0 z ∨ BadQ G N A z ∨ BadM G N z) := by
  unfold Good BadR BadV BadQ BadM
  push_neg
  tauto

/-- A nonnegative weight, used for the partial row sums. -/
theorem Qf_nonneg (N : ℕ) [NeZero N] (r : ℝ) : 0 ≤ Qf N r :=
  Real.rpow_nonneg (le_trans (Dd_pos N).le (le_max_right _ _)) _

/-- The first `k` labels of a good configuration lie in `𝒜_k`. -/
theorem Aset_of_good (ε : ℝ) (G : Geometry) (N : ℕ) [NeZero N] (M A : ℝ) (B0 : Pos) {k : ℕ} (hk : k ≤ N)
    (z : Config N) (hz : Good ε G N M A B0 z) :
    (fun i : Fin k => z (Fin.castLE hk i)) ∈ Aset ε G N A k := by
  obtain ⟨h1, _, h3, h4⟩ := hz
  have hinj : Function.Injective (Fin.castLE hk) := Fin.castLE_injective hk
  refine ⟨fun i j hij => h1 _ _ (fun h => hij (hinj h)),
    fun i j j' hji hj'i hjj' => h4 _ _ _ (fun h => hji (hinj h)) (fun h => hj'i (hinj h))
      (fun h => hjj' (hinj h)), fun i => ?_⟩
  set g : Fin N → ℝ := fun j => Qf N (rd G (z (Fin.castLE hk i)).1 (z j).1) with hg
  have hsub : ∑ j : Fin k, Qf N (rd G (z (Fin.castLE hk i)).1 (z (Fin.castLE hk j)).1) ≤ ∑ j : Fin N, g j := by
    have hmap : ∑ j : Fin k, Qf N (rd G (z (Fin.castLE hk i)).1 (z (Fin.castLE hk j)).1)
        = ∑ j ∈ (Finset.univ : Finset (Fin k)).map ⟨Fin.castLE hk, hinj⟩, g j := by
      rw [Finset.sum_map]
      rfl
    rw [hmap]
    exact Finset.sum_le_univ_sum_of_nonneg fun j => Qf_nonneg N _
  have hN : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  calc (N : ℝ)⁻¹ * ∑ j : Fin k, Qf N (rd G (z (Fin.castLE hk i)).1 (z (Fin.castLE hk j)).1)
      ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, g j := mul_le_mul_of_nonneg_left hsub hN
    _ = Qi G N z (Fin.castLE hk i) := rfl
    _ < A := h3 _

/-- Before `ζ_1` the stopped configuration is the unstopped one on the first `k` labels. -/
theorem Zk_eq_of_lt {k : ℕ} (hk : k ≤ D.N) {t : ℝ≥0} (p : Samp (UH D.N) D.N)
    (ht : (t : ℝ≥0∞) < D.z1 p) :
    Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr hk t p = fun i => D.Zr t p (Fin.castLE hk i) := by
  funext i
  have ht' : (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p := ht
  have hst : stopT (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p) t = t := by
    unfold stopT
    rw [min_eq_left ht'.le, ENNReal.toNNReal_coe]
  unfold Zk
  rw [hst]

/-- **Support.** The measure `μ^{(k)}_t` is carried by `𝒜_k` (before `ζ_1` the whole configuration is `Good`). -/
theorem mu_supported {k : ℕ} (hk : k ≤ D.N) {t : ℝ≥0} (ht : t ≤ D.T) :
    D.mu hk t (Aset I.ε I.geom D.N D.A k)ᶜ = 0 := by
  have hAc : MeasurableSet (Aset I.ε I.geom D.N D.A k)ᶜ := (measurableSet_Aset _ _ _ _ _).compl
  have hZkm := Zk_measurable (N := D.N) (ε := I.ε) (A0 := D.A0) (A := D.A) (M := D.M) (G := I.geom) (Zr := D.Zr) D.hZ.cont D.hZ.adapted hk t
  unfold ExitData.mu muK survMeasure
  rw [Measure.map_apply hZkm hAc, withDensity_apply _ (hZkm hAc)]
  have hzero : ∀ p ∈ (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr hk t) ⁻¹' (Aset I.ε I.geom D.N D.A k)ᶜ,
      ENNReal.ofReal (if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p
        then Real.exp (-Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t p) else 0) = 0 := by
    intro p hp
    have hnot : ¬ ((t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p) := by
      intro hlt
      apply hp
      have hG := good_of_lt_zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p t hlt
      rw [Zk_eq_of_lt D hk p hlt]
      exact Aset_of_good I.ε I.geom D.N D.M D.A p.1.2 hk (D.Zr t p) hG
    simp [hnot]
  rw [setLIntegral_congr_fun (hZkm hAc) hzero]
  simp

/-- `E` for a function of the first `k` labels is the integral against `μ^{(k)}_t`. -/
theorem E_eq_mu {k : ℕ} (hk : k ≤ D.N) (t : ℝ≥0) {h : (Fin k → Phase) → ℝ≥0∞} (hm : Measurable h) :
    ∫⁻ z, h z ∂(D.mu hk t) = D.E t (fun z => h (fun i => z (Fin.castLE hk i))) := by
  have hZkm := Zk_measurable (N := D.N) (ε := I.ε) (A0 := D.A0) (A := D.A) (M := D.M) (G := I.geom)
    (Zr := D.Zr) D.hZ.cont D.hZ.adapted hk t
  have hζ : Measurable (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr) := D.measurable_z1
  have hAt : Measurable (Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t) := by
    have hstop := isStopTime_zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr D.hZ.cont D.hZ.adapted
    exact (Aint_adapted D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.hZ.cont D.hZ.adapted hstop t).mono
      (filt_le t) le_rfl
  have hdens : Measurable fun p : Samp (UH D.N) D.N => ENNReal.ofReal
      (if (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p then
        Real.exp (-Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t p) else 0) :=
    ENNReal.measurable_ofReal.comp (Measurable.ite (measurableSet_lt measurable_const hζ)
      (Real.continuous_exp.measurable.comp hAt.neg) measurable_const)
  have hg : Measurable fun p : Samp (UH D.N) D.N =>
      h (Zk D.N I.ε D.A0 D.A D.M I.geom D.Zr hk t p) := hm.comp hZkm
  unfold ExitData.E ExitData.P ExitData.mu ExitData.z1 muK survMeasure
  rw [lintegral_map hm hZkm, lintegral_withDensity_eq_lintegral_mul _ hdens hg]
  refine lintegral_congr fun p => ?_
  by_cases hlt : (t : ℝ≥0∞) < zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p
  · simp only [Pi.mul_apply, hlt, if_true, ExitData.surv]
    rw [Zk_eq_of_lt D hk p hlt]
  · simp [hlt]

end reductions

/-! ## Exit decomposition (Q2) -/

section exitdec
variable {I : Interaction} (D : ExitData I)

/-- The set `{z | Disc G N A0 z}` is measurable. -/
theorem measurableSet_Disc (G : Geometry) (N : ℕ) (A0 : ℝ) :
    MeasurableSet {z : Config N | Disc G N A0 z} := by
  have : {z : Config N | Disc G N A0 z} =
      (⋃ i : Fin N, {z : Config N | A0 ≤ Qi G N z i}) ∪
        ⋃ i : Fin N, ⋃ j : Fin N, {z : Config N | i ≠ j ∧ rd G (z i).1 (z j).1 ≤ Dd N ^ 2} := by
    ext z; simp [Disc]
  rw [this]
  refine MeasurableSet.union (MeasurableSet.iUnion fun i => measurableSet_le measurable_const ?_)
    (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_)
  · unfold Qi
    exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      (measurable_Qf N).comp (measurable_rd_coord G i j))
  · exact (MeasurableSet.const _).inter (measurableSet_le (measurable_rd_coord G i j) measurable_const)

/-- The set `{(B, z) | BadV G N M B z}` is measurable in the mark and the configuration. -/
theorem measurableSet_BadV_joint (G : Geometry) (N : ℕ) (M : ℝ) :
    MeasurableSet {q : Pos × Config N | BadV G N M q.1 q.2} := by
  have : {q : Pos × Config N | BadV G N M q.1 q.2} =
      ⋃ i : Fin N, {q : Pos × Config N | M * Real.sqrt (Lg N) ≤ ‖(q.2 i).2 - B0eff G q.1‖} := by
    ext q; simp [BadV]
  rw [this]
  refine MeasurableSet.iUnion fun i => measurableSet_le measurable_const ?_
  exact ((measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)).sub
    ((measurable_B0eff G).comp measurable_fst)).norm

/-- `Aint` is nonnegative. -/
theorem Aint_nonneg' (N : ℕ) [NeZero N] (ε A0 A M Cs : ℝ) (hCs : 0 ≤ Cs) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (t : ℝ≥0) (p : Samp (UH N) N) :
    0 ≤ Aint N ε A0 A M Cs G Zr t p := by
  unfold Aint
  refine intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) fun u _ => ?_
  split_ifs
  · unfold cW
    refine le_min (Wk_nonneg N G Cs hCs _) ?_
    exact mul_nonneg (mul_nonneg hCs (sq_nonneg _))
      (Real.log_nonneg (Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne N))))
  · exact le_rfl

open Classical in
/-- The clock integrand `u ↦ 1_{u<ζ} W_N(Z_u)` is measurable, and lies in `[0, c]`. -/
theorem clockInt_measurable (N : ℕ) (ε A0 A M Cs : ℝ) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (hZc : ∀ p, Continuous fun t => Zr t p)
    (p : Samp (UH N) N) (ζ : ℝ≥0∞) :
    Measurable fun u : ℝ => if live ζ u then cW N Cs G Zr u.toNNReal p else 0 := by
  have hc : Continuous fun u : ℝ => Zr u.toNNReal p :=
    (hZc p).comp continuous_real_toNNReal
  have hW : Measurable fun u : ℝ => cW N Cs G Zr u.toNNReal p := by
    unfold cW
    exact ((measurable_Wk N G Cs).comp hc.measurable).min measurable_const
  have hs : MeasurableSet {u : ℝ | live ζ u} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  exact Measurable.ite hs hW measurable_const

open Classical in
/-- Bounds `0 ≤ 1_{u<ζ} W_N ≤ Cs N² L` for the clock integrand. -/
theorem clockInt_bound (N : ℕ) [NeZero N] (ε A0 A M Cs : ℝ) (hCs : 0 ≤ Cs) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (p : Samp (UH N) N) (ζ : ℝ≥0∞) (u : ℝ) :
    ‖(if live ζ u then cW N Cs G Zr u.toNNReal p else 0)‖ ≤ Cs * (N : ℝ) ^ 2 * Lg N := by
  have hL : 0 ≤ Lg N :=
    Real.log_nonneg (Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne N)))
  have hc : 0 ≤ Cs * (N : ℝ) ^ 2 * Lg N := mul_nonneg (mul_nonneg hCs (sq_nonneg _)) hL
  split_ifs
  · rw [Real.norm_eq_abs, abs_of_nonneg]
    · unfold cW; exact min_le_right _ _
    · unfold cW; exact le_min (Wk_nonneg N G Cs hCs _) hc
  · rw [norm_zero]; exact hc

/-- A bounded measurable function on the time axis is interval integrable. -/
theorem intervalIntegrable_of_bdd {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ}
    (hb : ∀ u, ‖f u‖ ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  refine IntegrableOn.intervalIntegrable ?_
  exact Measure.integrableOn_of_bounded (M := C) (isCompact_uIcc.measure_lt_top).ne
    hm.aestronglyMeasurable (ae_of_all _ hb)

/-- If the integrand vanishes after `ζ`, the integral up to `t ≥ ζ` equals the one up to `ζ`. -/
theorem integral_eq_of_zero_after (f : ℝ → ℝ) (ζ : ℝ≥0∞) (hfin : ζ ≠ ⊤) {t : ℝ≥0}
    (ht : ζ ≤ (t : ℝ≥0∞)) (hf : ∀ x : ℝ, IntervalIntegrable f volume 0 x)
    (h0 : ∀ u : ℝ, 0 ≤ u → ζ ≤ (u.toNNReal : ℝ≥0∞) → f u = 0) :
    ∫ u in (0 : ℝ)..(t : ℝ), f u = ∫ u in (0 : ℝ)..((ζ.toNNReal : ℝ≥0) : ℝ), f u := by
  have hζa : ζ = ((ζ.toNNReal : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
  have hat : ((ζ.toNNReal : ℝ≥0) : ℝ) ≤ (t : ℝ) := by
    have h : ((ζ.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ (t : ℝ≥0∞) := by rw [← hζa]; exact ht
    exact_mod_cast h
  have ha0 : (0 : ℝ) ≤ ((ζ.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hsub : Set.uIcc ((ζ.toNNReal : ℝ≥0) : ℝ) (t : ℝ) ⊆ Set.uIcc 0 (t : ℝ) :=
    Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le ha0 hat) (Set.right_mem_uIcc)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hf _) (((hf (t : ℝ)).mono_set hsub))
  have hzero : ∫ u in ((ζ.toNNReal : ℝ≥0) : ℝ)..(t : ℝ), f u = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · exact intervalIntegral.integral_zero
    · intro u hu
      rw [Set.uIcc_of_le hat] at hu
      have hu0 : (0 : ℝ) ≤ u := ha0.trans hu.1
      have hle : ζ ≤ (u.toNNReal : ℝ≥0∞) := by
        rw [hζa]
        have : ζ.toNNReal ≤ u.toNNReal := by
          calc ζ.toNNReal = (((ζ.toNNReal : ℝ≥0) : ℝ)).toNNReal := (Real.toNNReal_coe).symm
            _ ≤ u.toNNReal := Real.toNNReal_le_toNNReal hu.1
        exact_mod_cast this
      exact h0 u hu0 hle
  rw [← hsplit, hzero, add_zero]

/-- The clock survival is frozen after `ζ_1`: `A_t = A_{ζ_1 ∧ t}` when `ζ_1 ≤ t`. -/
theorem Aint_eq_stop (N : ℕ) [NeZero N] (ε A0 A M Cs : ℝ) (hCs : 0 ≤ Cs) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (hZc : ∀ p, Continuous fun t => Zr t p)
    (p : Samp (UH N) N) {t : ℝ≥0} (ht : zeta1 N ε A0 A M G Zr p ≤ (t : ℝ≥0∞)) :
    Aint N ε A0 A M Cs G Zr t p = Aint N ε A0 A M Cs G Zr (zeta1 N ε A0 A M G Zr p).toNNReal p := by
  have hfin : zeta1 N ε A0 A M G Zr p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
  unfold Aint
  refine integral_eq_of_zero_after _ _ hfin ht
    (fun x => intervalIntegrable_of_bdd (clockInt_measurable N ε A0 A M Cs G Zr hZc p _)
      (fun u => clockInt_bound N ε A0 A M Cs hCs G Zr p _ u) 0 x) ?_
  intro u _ hle
  have hnl : ¬ live (zeta1 N ε A0 A M G Zr p) u := not_lt.2 hle
  simp only [hnl, if_false]

/-- At `ζ_1` (when `ζ_1 ≤ t`, no initial discard and `|B_0| ≤ 1`) the configuration is not `Good`. -/
theorem not_good_at_zeta (N : ℕ) (ε A0 A M : ℝ) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (hZc : ∀ p, Continuous fun t => Zr t p)
    (p : Samp (UH N) N) (hD : ¬ Disc G N A0 (Zr 0 p)) (hB : ‖B0eff G p.1.2‖ ≤ 1) {t : ℝ≥0}
    (ht : zeta1 N ε A0 A M G Zr p ≤ (t : ℝ≥0∞)) :
    ¬ Good ε G N M A p.1.2 (Zr (zeta1 N ε A0 A M G Zr p).toNNReal p) := by
  have hdef : zeta1 N ε A0 A M G Zr p =
      ⨅ (s : ℝ≥0) (_ : ¬ Good ε G N M A p.1.2 (Zr s p)), (s : ℝ≥0∞) := by
    unfold zeta1
    rw [if_neg (fun h => h.elim hD (fun h1 => absurd hB (not_le.2 h1)))]
  have hfin : zeta1 N ε A0 A M G Zr p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
  generalize hζ : zeta1 N ε A0 A M G Zr p = ζ at hdef hfin ht ⊢
  have hζa : ζ = ((ζ.toNNReal : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
  intro hgood
  have hopen : IsOpen {s : ℝ≥0 | Good ε G N M A p.1.2 (Zr s p)} :=
    (good_isOpen ε G N M A p.1.2).preimage (hZc p)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen _ hgood
  obtain ⟨d, hdR⟩ : ∃ d : ℝ≥0, (d : ℝ) = δ / 2 := ⟨Real.toNNReal (δ / 2), Real.coe_toNNReal _ (by linarith)⟩
  have hdpos : 0 < d := by
    have : (0 : ℝ) < d := by rw [hdR]; linarith
    exact_mod_cast this
  have hlt : ζ < ((ζ.toNNReal + d : ℝ≥0) : ℝ≥0∞) := by
    calc ζ = ((ζ.toNNReal : ℝ≥0) : ℝ≥0∞) := hζa
      _ < ((ζ.toNNReal + d : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast lt_add_of_pos_right _ hdpos
  have hlt2 : (⨅ (s : ℝ≥0) (_ : ¬ Good ε G N M A p.1.2 (Zr s p)), (s : ℝ≥0∞))
      < ((ζ.toNNReal + d : ℝ≥0) : ℝ≥0∞) := by
    rw [← hdef]; exact hlt
  obtain ⟨s, hs⟩ := iInf_lt_iff.1 hlt2
  obtain ⟨hns, hs'⟩ := iInf_lt_iff.1 hs
  have hsa : ζ ≤ (s : ℝ≥0∞) := by
    rw [hdef]; exact iInf₂_le s hns
  have hA : ζ.toNNReal ≤ s := by
    have h : ((ζ.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ (s : ℝ≥0∞) := by rw [← hζa]; exact hsa
    exact_mod_cast h
  have hS : s < ζ.toNNReal + d := by exact_mod_cast hs'
  apply hns
  apply hball
  rw [Metric.mem_ball, NNReal.dist_eq, abs_lt]
  have h1 : ((ζ.toNNReal : ℝ≥0) : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.2 hA
  have h2 : (s : ℝ) < ((ζ.toNNReal : ℝ≥0) : ℝ) + (d : ℝ) := by exact_mod_cast hS
  constructor <;> linarith

end exitdec

section exitdec2
variable {I : Interaction} (D : ExitData I)

open Classical in
/-- Integrand of the exit mass of the frozen configuration `Ex`, with the weight `e^{-A_T}` (equal to the
weight `e^{-A_{ζ_1}}` of `exitMass` on the event, by `Aint_eq_stop`). -/
noncomputable def exitInt (Ex : UH D.N → Config D.N → Prop) (p : Samp (UH D.N) D.N) : ℝ≥0∞ :=
  if D.z1 p ≤ (D.T : ℝ≥0∞) ∧ ¬ Disc I.geom D.N D.A0 (D.Zr 0 p) ∧ Ex p.1 (D.Zr (D.z1 p).toNNReal p)
  then ENNReal.ofReal (D.surv D.T p) else 0

open Classical in
/-- Integrand of the survival mass `μ^{(N)}_T(univ)`. -/
noncomputable def muInt (p : Samp (UH D.N) D.N) : ℝ≥0∞ :=
  ENNReal.ofReal (if (D.T : ℝ≥0∞) < D.z1 p then D.surv D.T p else 0)

/-- The marks satisfy `|B_0| ≤ 1` almost surely (`nuH_B0_le`). -/
theorem ae_B0 : ∀ᵐ p ∂D.P, ‖B0eff I.geom p.1.2‖ ≤ 1 := by
  haveI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
  have h0 : D.ν {u : UH D.N | ¬ ‖B0eff I.geom u.2‖ ≤ 1} = 0 := by
    unfold ExitData.ν; exact ae_iff.1 (nuH_B0_le I D.N _ D.ρ0)
  rw [ae_iff]
  refine measure_mono_null (t := {u : UH D.N | ¬ ‖B0eff I.geom u.2‖ ≤ 1} ×ˢ
    (Set.univ : Set (Fin D.N → C(ℝ≥0, Pos)))) ?_ ?_
  · intro p hp; exact ⟨hp, Set.mem_univ _⟩
  · unfold ExitData.P Pr
    rw [Measure.prod_prod, h0, zero_mul]

/-- Pointwise exit decomposition (for marks with `‖B_0‖ ≤ 1`). -/
theorem exit_pointwise (p : Samp (UH D.N) D.N) (hB : ‖B0eff I.geom p.1.2‖ ≤ 1) :
    1 ≤ Set.indicator {q : Samp (UH D.N) D.N | Disc I.geom D.N D.A0 q.1.1} 1 p
      + ENNReal.ofReal (1 - D.surv D.T p)
      + (exitInt D (fun _ z => BadR I.geom D.N (rStarE D.N I.ε) z) p
        + exitInt D (fun u z => BadV I.geom D.N D.M u.2 z) p
        + exitInt D (fun _ z => BadQ I.geom D.N D.A z) p
        + exitInt D (fun _ z => BadM I.geom D.N z) p)
      + muInt D p := by
  classical
  have hs0 : 0 ≤ D.surv D.T p := (Real.exp_pos _).le
  have hs1 : D.surv D.T p ≤ 1 := by
    have := Aint_nonneg' D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr D.T p
    unfold ExitData.surv
    exact Real.exp_le_one_iff.2 (by linarith)
  have hcl : ENNReal.ofReal (1 - D.surv D.T p) + ENNReal.ofReal (D.surv D.T p) = 1 := by
    rw [← ENNReal.ofReal_add (by linarith) hs0, sub_add_cancel, ENNReal.ofReal_one]
  by_cases hDisc : Disc I.geom D.N D.A0 p.1.1
  · rw [Set.indicator_of_mem (show p ∈ {q : Samp (UH D.N) D.N | Disc I.geom D.N D.A0 q.1.1} from hDisc)]
    simp only [add_assoc]
    exact le_self_add
  · rw [Set.indicator_of_notMem (show p ∉ {q : Samp (UH D.N) D.N | Disc I.geom D.N D.A0 q.1.1} from hDisc)]
    have hZ0 : ¬ Disc I.geom D.N D.A0 (D.Zr 0 p) := by
      rw [D.hZ.start p]; exact hDisc
    by_cases hz : D.z1 p ≤ (D.T : ℝ≥0∞)
    · have hA := Aint_eq_stop D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr D.hZ.cont p hz
      have hmu0 : muInt D p = 0 := by
        unfold muInt; rw [if_neg (not_lt.2 hz), ENNReal.ofReal_zero]
      have hng := not_good_at_zeta D.N I.ε D.A0 D.A D.M I.geom D.Zr D.hZ.cont p hZ0 hB hz
      have hbad : BadR I.geom D.N (rStarE D.N I.ε) (D.Zr (D.z1 p).toNNReal p) ∨
          BadV I.geom D.N D.M p.1.2 (D.Zr (D.z1 p).toNNReal p) ∨
          BadQ I.geom D.N D.A (D.Zr (D.z1 p).toNNReal p) ∨
          BadM I.geom D.N (D.Zr (D.z1 p).toNNReal p) := by
        by_contra h
        exact hng ((good_iff_not_bad _ _ _ _ _ _ _).2 h)
      have hex : ∀ Ex : UH D.N → Config D.N → Prop, Ex p.1 (D.Zr (D.z1 p).toNNReal p) →
          exitInt D Ex p = ENNReal.ofReal (D.surv D.T p) := by
        intro Ex h
        unfold exitInt
        rw [if_pos ⟨hz, hZ0, h⟩]
      have key : ENNReal.ofReal (D.surv D.T p) ≤
          (exitInt D (fun _ z => BadR I.geom D.N (rStarE D.N I.ε) z) p
            + exitInt D (fun u z => BadV I.geom D.N D.M u.2 z) p
            + exitInt D (fun _ z => BadQ I.geom D.N D.A z) p
            + exitInt D (fun _ z => BadM I.geom D.N z) p) := by
        rcases hbad with h | h | h | h
        · rw [← hex (fun _ z => BadR I.geom D.N (rStarE D.N I.ε) z) h]
          exact le_add_right (le_add_right (le_add_right le_rfl))
        · rw [← hex (fun u z => BadV I.geom D.N D.M u.2 z) h]
          exact le_add_right (le_add_right (le_add_left le_rfl))
        · rw [← hex (fun _ z => BadQ I.geom D.N D.A z) h]
          exact le_add_right (le_add_left le_rfl)
        · rw [← hex (fun _ z => BadM I.geom D.N z) h]
          exact le_add_left le_rfl
      rw [hmu0, add_zero, zero_add]
      exact (le_of_eq hcl.symm).trans (add_le_add le_rfl key)
    · have hT : (D.T : ℝ≥0∞) < D.z1 p := not_le.1 hz
      have he : ∀ Ex, exitInt D Ex p = 0 := fun Ex => by
        unfold exitInt; rw [if_neg (fun h => hz h.1)]
      have hmu : muInt D p = ENNReal.ofReal (D.surv D.T p) := by
        unfold muInt; rw [if_pos hT]
      rw [hmu, he, he, he, he, zero_add, add_zero, add_zero, add_zero, add_zero]
      exact le_of_eq hcl.symm

end exitdec2

section exitdec3
variable {I : Interaction} (D : ExitData I)

/-- The exit integrand is measurable (its event is measurable, `ζ_1` is measurable). -/
theorem measurable_exitInt (Ex : UH D.N → Config D.N → Prop)
    (hEx : MeasurableSet {p : Samp (UH D.N) D.N | Ex p.1 (D.Zr (D.z1 p).toNNReal p)}) :
    Measurable (exitInt D Ex) := by
  classical
  have hZ0 : Measurable (D.Zr 0) := (D.hZ.adapted 0).mono (filt_le 0) le_rfl
  have hS : MeasurableSet {p : Samp (UH D.N) D.N | D.z1 p ≤ (D.T : ℝ≥0∞) ∧
      ¬ Disc I.geom D.N D.A0 (D.Zr 0 p) ∧ Ex p.1 (D.Zr (D.z1 p).toNNReal p)} :=
    (measurableSet_le D.measurable_z1 measurable_const).inter
      ((hZ0 (measurableSet_Disc I.geom D.N D.A0).compl).inter hEx)
  unfold exitInt
  exact Measurable.ite hS (ENNReal.measurable_ofReal.comp (D.measurable_surv D.T)) measurable_const

/-- The survival integrand is measurable. -/
theorem measurable_muInt : Measurable (muInt D) := by
  classical
  unfold muInt
  exact ENNReal.measurable_ofReal.comp (Measurable.ite
    (measurableSet_lt measurable_const D.measurable_z1) (D.measurable_surv D.T) measurable_const)

/-- **Exit decomposition (Q2).** The total exit mass is bounded by the initial discard, the clock
mass and the four exit masses of the bad sets. -/
theorem exit_decomposition :
    D.totalExit ≤ D.discMass + D.clockMass +
      (D.exitMass (fun _ z => BadR I.geom D.N (rStarE D.N I.ε) z) + D.exitMass (fun u z => BadV I.geom D.N D.M u.2 z)
        + D.exitMass (fun _ z => BadQ I.geom D.N D.A z) + D.exitMass (fun _ z => BadM I.geom D.N z)) := by
  classical
  have hZj : Measurable fun q : ℝ≥0 × Samp (UH D.N) D.N => D.Zr q.1 q.2 :=
    measurable_zr_joint D.N D.Zr D.hZ.cont D.hZ.adapted
  have hZζ : Measurable fun p : Samp (UH D.N) D.N => D.Zr (D.z1 p).toNNReal p :=
    hZj.comp ((ENNReal.measurable_toNNReal.comp D.measurable_z1).prodMk measurable_id)
  have hm1 := measurable_exitInt D (fun _ z => BadR I.geom D.N (rStarE D.N I.ε) z)
    (hZζ (measurableSet_BadR I.geom D.N (rStarE D.N I.ε)))
  have hm2 := measurable_exitInt D (fun u z => BadV I.geom D.N D.M u.2 z)
    (((measurable_snd.comp measurable_fst).prodMk hZζ) (measurableSet_BadV_joint I.geom D.N D.M))
  have hm3 := measurable_exitInt D (fun _ z => BadQ I.geom D.N D.A z)
    (hZζ (measurableSet_BadQ I.geom D.N D.A))
  have hm4 := measurable_exitInt D (fun _ z => BadM I.geom D.N z)
    (hZζ (measurableSet_BadM I.geom D.N))
  have hmuM := measurable_muInt D
  have hSD : MeasurableSet {q : Samp (UH D.N) D.N | Disc I.geom D.N D.A0 q.1.1} :=
    (measurableSet_Disc I.geom D.N D.A0).preimage (measurable_fst.comp measurable_fst)
  have hindM : Measurable (Set.indicator {q : Samp (UH D.N) D.N | Disc I.geom D.N D.A0 q.1.1}
      (1 : Samp (UH D.N) D.N → ℝ≥0∞)) :=
    measurable_const.indicator hSD
  have hclM : Measurable fun p : Samp (UH D.N) D.N => ENNReal.ofReal (1 - D.surv D.T p) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub (D.measurable_surv D.T))
  have hA1M : Measurable fun p : Samp (UH D.N) D.N =>
      Set.indicator {q : Samp (UH D.N) D.N | Disc I.geom D.N D.A0 q.1.1}
        (1 : Samp (UH D.N) D.N → ℝ≥0∞) p + ENNReal.ofReal (1 - D.surv D.T p) :=
    hindM.add hclM
  have hP1 : D.P Set.univ = D.ν Set.univ := by
    haveI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
    have hpi : (Measure.pi fun _ : Fin D.N => D.W) Set.univ = 1 := measure_univ
    unfold ExitData.P Pr
    rw [← Set.univ_prod_univ, Measure.prod_prod, hpi, mul_one]
  have hone : D.ν Set.univ = ∫⁻ _, (1 : ℝ≥0∞) ∂D.P := by rw [lintegral_one, hP1]
  have hmu : D.mu (le_refl D.N) D.T Set.univ = ∫⁻ p, muInt D p ∂D.P := by
    have hZkm := Zk_measurable (N := D.N) (ε := I.ε) (A0 := D.A0) (A := D.A) (M := D.M)
      (G := I.geom) (Zr := D.Zr) D.hZ.cont D.hZ.adapted (le_refl D.N) D.T
    unfold ExitData.mu muK survMeasure
    rw [Measure.map_apply hZkm MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rfl
  have hdisc : D.discMass = ∫⁻ p, Set.indicator {q : Samp (UH D.N) D.N | Disc I.geom D.N D.A0 q.1.1}
      (1 : Samp (UH D.N) D.N → ℝ≥0∞) p ∂D.P := by
    rw [lintegral_indicator_one hSD]
    have hset : {q : Samp (UH D.N) D.N | Disc I.geom D.N D.A0 q.1.1} =
        {u : UH D.N | Disc I.geom D.N D.A0 u.1} ×ˢ (Set.univ : Set (Fin D.N → C(ℝ≥0, Pos))) := by
      ext q; simp
    haveI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
    have hpi : (Measure.pi fun _ : Fin D.N => D.W) Set.univ = 1 := measure_univ
    rw [hset]
    unfold ExitData.P Pr ExitData.discMass
    rw [Measure.prod_prod, hpi, mul_one]
  have hex : ∀ Ex : UH D.N → Config D.N → Prop,
      D.exitMass Ex = ∫⁻ p, exitInt D Ex p ∂D.P := by
    intro Ex
    unfold ExitData.exitMass
    refine lintegral_congr fun p => ?_
    unfold exitInt
    by_cases h : D.z1 p ≤ (D.T : ℝ≥0∞) ∧ ¬ Disc I.geom D.N D.A0 (D.Zr 0 p) ∧
        Ex p.1 (D.Zr (D.z1 p).toNNReal p)
    · rw [if_pos h, if_pos h]
      unfold ExitData.surv
      rw [Aint_eq_stop D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr D.hZ.cont p h.1]
      rfl
    · rw [if_neg h, if_neg h]
  have hae : ∀ᵐ p ∂D.P, 1 ≤ Set.indicator {q : Samp (UH D.N) D.N | Disc I.geom D.N D.A0 q.1.1}
      (1 : Samp (UH D.N) D.N → ℝ≥0∞) p + ENNReal.ofReal (1 - D.surv D.T p)
      + (exitInt D (fun _ z => BadR I.geom D.N (rStarE D.N I.ε) z) p
        + exitInt D (fun u z => BadV I.geom D.N D.M u.2 z) p
        + exitInt D (fun _ z => BadQ I.geom D.N D.A z) p
        + exitInt D (fun _ z => BadM I.geom D.N z) p)
      + muInt D p :=
    (ae_B0 D).mono fun p hp => exit_pointwise D p hp
  have hint := lintegral_mono_ae hae
  have hsplit : ∫⁻ p, (Set.indicator {q : Samp (UH D.N) D.N | Disc I.geom D.N D.A0 q.1.1}
      (1 : Samp (UH D.N) D.N → ℝ≥0∞) p + ENNReal.ofReal (1 - D.surv D.T p)
      + (exitInt D (fun _ z => BadR I.geom D.N (rStarE D.N I.ε) z) p
        + exitInt D (fun u z => BadV I.geom D.N D.M u.2 z) p
        + exitInt D (fun _ z => BadQ I.geom D.N D.A z) p
        + exitInt D (fun _ z => BadM I.geom D.N z) p)
      + muInt D p) ∂D.P
      = ∫⁻ p, Set.indicator {q : Samp (UH D.N) D.N | Disc I.geom D.N D.A0 q.1.1}
          (1 : Samp (UH D.N) D.N → ℝ≥0∞) p ∂D.P + ∫⁻ p, ENNReal.ofReal (1 - D.surv D.T p) ∂D.P
        + (∫⁻ p, exitInt D (fun _ z => BadR I.geom D.N (rStarE D.N I.ε) z) p ∂D.P
          + ∫⁻ p, exitInt D (fun u z => BadV I.geom D.N D.M u.2 z) p ∂D.P
          + ∫⁻ p, exitInt D (fun _ z => BadQ I.geom D.N D.A z) p ∂D.P
          + ∫⁻ p, exitInt D (fun _ z => BadM I.geom D.N z) p ∂D.P)
        + ∫⁻ p, muInt D p ∂D.P := by
    rw [lintegral_add_right _ hmuM, lintegral_add_left hA1M, lintegral_add_left hindM,
      lintegral_add_right _ hm4, lintegral_add_right _ hm3, lintegral_add_right _ hm2]
  unfold ExitData.totalExit
  rw [hone, hmu, tsub_le_iff_right, hdisc, ExitData.clockMass, hex, hex, hex, hex]
  exact hint.trans hsplit.le

end exitdec3

section clockFTC

/-- Pathwise survival identity: for measurable `0 ≤ g ≤ K` and `G(u) = ∫_0^u g`,
`∫_0^T g(u) e^{-G(u)} du = 1 - e^{-G(T)}` (the function `e^{-G}` is absolutely continuous). -/
theorem ftc_exp_primitive (g : ℝ → ℝ) (hgm : Measurable g) {K : ℝ} (hg0 : ∀ u, 0 ≤ g u)
    (hgK : ∀ u, g u ≤ K) {T : ℝ} (hT : 0 ≤ T) :
    ∫ u in (0 : ℝ)..T, g u * Real.exp (-∫ x in (0 : ℝ)..u, g x)
      = 1 - Real.exp (-∫ x in (0 : ℝ)..T, g x) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b =>
    intervalIntegrable_of_bdd hgm (C := K) (fun u => by
      rw [Real.norm_of_nonneg (hg0 u)]; exact hgK u) a b
  set G : ℝ → ℝ := fun u => ∫ x in (0 : ℝ)..u, g x with hGdef
  have hK0 : 0 ≤ K := (hg0 0).trans (hgK 0)
  have hGnn : ∀ u, 0 ≤ u → 0 ≤ G u := fun u hu =>
    intervalIntegral.integral_nonneg hu fun x _ => hg0 x
  have hGle : ∀ u, 0 ≤ u → u ≤ T → G u ≤ K * T := by
    intro u hu huT
    have h1 : ∫ x in (0 : ℝ)..u, g x ≤ ∫ x in (0 : ℝ)..u, K :=
      intervalIntegral.integral_mono_on hu (hint 0 u) intervalIntegrable_const
        fun x _ => hgK x
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    nlinarith
  have hGac : AbsolutelyContinuousOnInterval G 0 T :=
    (hint 0 T).absolutelyContinuousOnInterval_intervalIntegral (c := 0)
      (Set.left_mem_uIcc)
  have hL : LipschitzOnWith 1 Real.exp (Set.Icc (-(K * T)) 0) := by
    refine (convex_Icc _ _).lipschitzOnWith_of_nnNorm_deriv_le (fun x _ => ?_) (fun x hx => ?_)
    · exact Real.differentiableAt_exp
    · rw [Real.deriv_exp]
      have : Real.exp x ≤ 1 := Real.exp_le_one_iff.2 hx.2
      rw [← NNReal.coe_le_coe]
      simpa using this
  have hmaps : Set.MapsTo (fun u => -G u) (Set.uIcc 0 T) (Set.Icc (-(K * T)) 0) := by
    intro u hu
    rw [Set.uIcc_of_le hT] at hu
    constructor
    · have := hGle u hu.1 hu.2; linarith
    · have := hGnn u hu.1; linarith
  have hφ : AbsolutelyContinuousOnInterval (fun u => Real.exp (-G u)) 0 T :=
    hL.comp_absolutelyContinuousOnInterval hmaps hGac.neg
  have hderiv : ∫ x in (0 : ℝ)..T, deriv (fun u => Real.exp (-G u)) x
      = ∫ x in (0 : ℝ)..T, -(g x * Real.exp (-G x)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral (hint 0 T)] with x hx hxI
    have hxI' : x ∈ Set.uIcc (0 : ℝ) T := Set.uIoc_subset_uIcc hxI
    have hG' : HasDerivAt G (g x) x := hx hxI' 0 Set.left_mem_uIcc
    have hd : HasDerivAt (fun u => Real.exp (-G u)) (Real.exp (-G x) * (-g x)) x := hG'.neg.exp
    rw [hd.deriv]; ring
  rw [hφ.integral_deriv_eq_sub, intervalIntegral.integral_neg] at hderiv
  have hG0 : G 0 = 0 := by simp [hGdef]
  simp only [hG0, neg_zero, Real.exp_zero] at hderiv
  have hGd : G T = ∫ x in (0 : ℝ)..T, g x := rfl
  rw [← hGd]
  linarith

end clockFTC

section clockMass

open Classical in
/-- The clock rate along a path: `1_{u<ζ_1} W_N(Z_u)` (the integrand of `Aint`). -/
noncomputable def clockG (N : ℕ) (ε A0 A M Cs : ℝ) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (p : Samp (UH N) N) (u : ℝ) : ℝ :=
  if live (zeta1 N ε A0 A M G Zr p) u then cW N Cs G Zr u.toNNReal p else 0

theorem clockG_nonneg (N : ℕ) [NeZero N] (ε A0 A M Cs : ℝ) (hCs : 0 ≤ Cs) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (p : Samp (UH N) N) (u : ℝ) :
    0 ≤ clockG N ε A0 A M Cs G Zr p u := by
  unfold clockG
  split_ifs
  · unfold cW; exact le_min (Wk_nonneg N G Cs hCs _) (by
      exact mul_nonneg (mul_nonneg hCs (sq_nonneg _))
        (Real.log_nonneg (Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne N)))))
  · exact le_rfl

theorem clockG_le (N : ℕ) [NeZero N] (ε A0 A M Cs : ℝ) (hCs : 0 ≤ Cs) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (p : Samp (UH N) N) (u : ℝ) :
    clockG N ε A0 A M Cs G Zr p u ≤ Cs * (N : ℝ) ^ 2 * Lg N := by
  have h := clockInt_bound N ε A0 A M Cs hCs G Zr p (zeta1 N ε A0 A M G Zr p) u
  have hn := clockG_nonneg N ε A0 A M Cs hCs G Zr p u
  unfold clockG at hn ⊢
  rw [Real.norm_of_nonneg hn] at h
  exact h

theorem clockG_measurable (N : ℕ) (ε A0 A M Cs : ℝ) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (hZc : ∀ p, Continuous fun t => Zr t p)
    (p : Samp (UH N) N) : Measurable (clockG N ε A0 A M Cs G Zr p) :=
  clockInt_measurable N ε A0 A M Cs G Zr hZc p _

/-- `Aint` is the primitive of the clock rate. -/
theorem Aint_eq_primitive (N : ℕ) (ε A0 A M Cs : ℝ) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (t : ℝ≥0) (p : Samp (UH N) N) :
    Aint N ε A0 A M Cs G Zr t p = ∫ u in (0 : ℝ)..(t : ℝ), clockG N ε A0 A M Cs G Zr p u := rfl

theorem Aint_continuous_u (N : ℕ) [NeZero N] (ε A0 A M Cs : ℝ) (hCs : 0 ≤ Cs) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (hZc : ∀ p, Continuous fun t => Zr t p)
    (p : Samp (UH N) N) :
    Continuous fun u : ℝ => Aint N ε A0 A M Cs G Zr (u.toNNReal) p := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (clockG N ε A0 A M Cs G Zr p) volume a b := fun a b =>
    intervalIntegrable_of_bdd (clockG_measurable N ε A0 A M Cs G Zr hZc p)
      (C := Cs * (N : ℝ) ^ 2 * Lg N) (fun u => by
        rw [Real.norm_of_nonneg (clockG_nonneg N ε A0 A M Cs hCs G Zr p u)]
        exact clockG_le N ε A0 A M Cs hCs G Zr p u) a b
  have hc := intervalIntegral.continuous_primitive hint 0
  exact hc.comp (NNReal.continuous_coe.comp continuous_real_toNNReal)

theorem Aint_measurable_joint (N : ℕ) (ε A0 A M Cs : ℝ) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (hZc : ∀ p, Continuous fun t => Zr t p)
    (hZa : ∀ t, Measurable[filt t] (Zr t)) [NeZero N] (hCs : 0 ≤ Cs) :
    Measurable fun q : Samp (UH N) N × ℝ => Aint N ε A0 A M Cs G Zr (q.2.toNNReal) q.1 := by
  have hstop := isStopTime_zeta1 N ε A0 A M G Zr hZc hZa
  have hu : ∀ u : ℝ, Measurable fun p : Samp (UH N) N => Aint N ε A0 A M Cs G Zr (u.toNNReal) p :=
    fun u => ((Aint_adapted N ε A0 A M Cs G Zr hZc hZa hstop (u.toNNReal)).mono (filt_le _) le_rfl)
  have hJ := measurable_uncurry_of_continuous_of_measurable
    (fun p => Aint_continuous_u N ε A0 A M Cs hCs G Zr hZc p) hu
  exact hJ.comp measurable_swap

end clockMass

section clockMass2

/-- The clock survival integrand `e^{-A_u}` times the rate, as a function of the path and the time. -/
noncomputable def clockF (N : ℕ) (ε A0 A M Cs : ℝ) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (p : Samp (UH N) N) (u : ℝ) : ℝ :=
  clockG N ε A0 A M Cs G Zr p u * Real.exp (-Aint N ε A0 A M Cs G Zr (u.toNNReal) p)

open Classical in
theorem clockG_joint (N : ℕ) [NeZero N] (ε A0 A M Cs : ℝ) (hCs : 0 ≤ Cs) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (hZc : ∀ p, Continuous fun t => Zr t p)
    (hZa : ∀ t, Measurable[filt t] (Zr t)) :
    Measurable fun q : Samp (UH N) N × ℝ => clockG N ε A0 A M Cs G Zr q.1 q.2 := by
  have hz : Measurable (zeta1 N ε A0 A M G Zr) :=
    measurable_stopTime' (isStopTime_zeta1 N ε A0 A M G Zr hZc hZa)
  have hZj : Measurable fun r : ℝ≥0 × Samp (UH N) N => Zr r.1 r.2 :=
    measurable_zr_joint N Zr hZc hZa
  have hZq : Measurable fun q : Samp (UH N) N × ℝ => Zr (q.2.toNNReal) q.1 :=
    hZj.comp ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)
  have hW : Measurable fun q : Samp (UH N) N × ℝ => cW N Cs G Zr q.2.toNNReal q.1 := by
    unfold cW
    exact ((measurable_Wk N G Cs).comp hZq).min measurable_const
  have hs : MeasurableSet {q : Samp (UH N) N × ℝ | live (zeta1 N ε A0 A M G Zr q.1) q.2} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hz.comp measurable_fst)
  unfold clockG
  exact Measurable.ite hs hW measurable_const

open Classical in
theorem clockF_joint (N : ℕ) [NeZero N] (ε A0 A M Cs : ℝ) (hCs : 0 ≤ Cs) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (hZc : ∀ p, Continuous fun t => Zr t p)
    (hZa : ∀ t, Measurable[filt t] (Zr t)) :
    Measurable fun q : Samp (UH N) N × ℝ => clockF N ε A0 A M Cs G Zr q.1 q.2 := by
  unfold clockF
  exact (clockG_joint N ε A0 A M Cs hCs G Zr hZc hZa).mul
    (Real.continuous_exp.measurable.comp
      (Aint_measurable_joint N ε A0 A M Cs G Zr hZc hZa hCs).neg)

theorem clockF_bound (N : ℕ) [NeZero N] (ε A0 A M Cs : ℝ) (hCs : 0 ≤ Cs) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (p : Samp (UH N) N) (u : ℝ) :
    0 ≤ clockF N ε A0 A M Cs G Zr p u ∧ clockF N ε A0 A M Cs G Zr p u ≤ Cs * (N : ℝ) ^ 2 * Lg N := by
  have hA := Aint_nonneg' N ε A0 A M Cs hCs G Zr (u.toNNReal) p
  have he1 : Real.exp (-Aint N ε A0 A M Cs G Zr (u.toNNReal) p) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith)
  have he0 : 0 ≤ Real.exp (-Aint N ε A0 A M Cs G Zr (u.toNNReal) p) := (Real.exp_pos _).le
  have hg0 := clockG_nonneg N ε A0 A M Cs hCs G Zr p u
  have hg1 := clockG_le N ε A0 A M Cs hCs G Zr p u
  unfold clockF
  refine ⟨mul_nonneg hg0 he0, ?_⟩
  calc clockG N ε A0 A M Cs G Zr p u * Real.exp (-Aint N ε A0 A M Cs G Zr (u.toNNReal) p)
      ≤ clockG N ε A0 A M Cs G Zr p u * 1 := mul_le_mul_of_nonneg_left he1 hg0
    _ ≤ Cs * (N : ℝ) ^ 2 * Lg N := by rw [mul_one]; exact hg1

/-- Pathwise clock identity: `1 - e^{-A_T} = ∫_{[0,T]} c_u 1_{u<ζ} e^{-A_u} du`. -/
theorem clock_pathwise (I : Interaction) (D : ExitData I) (p : Samp (UH D.N) D.N) :
    ENNReal.ofReal (1 - D.surv D.T p) = ∫⁻ u in Set.Icc (0 : ℝ) (D.T : ℝ),
      ENNReal.ofReal (clockF D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p u) := by
  have hT : (0 : ℝ) ≤ (D.T : ℝ) := NNReal.coe_nonneg _
  have hg : Measurable (clockG D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p) :=
    clockG_measurable D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.hZ.cont p
  have hftc := ftc_exp_primitive (clockG D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p) hg
    (K := D.Cs * (D.N : ℝ) ^ 2 * Lg D.N)
    (fun u => clockG_nonneg D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr p u)
    (fun u => clockG_le D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr p u) hT
  have hcongr : ∫ u in (0 : ℝ)..(D.T : ℝ), clockF D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p u
      = ∫ u in (0 : ℝ)..(D.T : ℝ), clockG D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p u
          * Real.exp (-∫ x in (0 : ℝ)..u, clockG D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p x) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hT] at hu
    show clockG D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p u * Real.exp (-Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr (u.toNNReal) p) = _
    rw [Aint_eq_primitive, Real.coe_toNNReal _ hu.1]
  have hI : ∫ u in (0 : ℝ)..(D.T : ℝ), clockF D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p u
      = 1 - D.surv D.T p := by
    rw [hcongr, hftc, ExitData.surv, Aint_eq_primitive]
  have hJ := clockF_joint D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr D.hZ.cont D.hZ.adapted
  have hmF : Measurable (fun u : ℝ => clockF D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p u) :=
    Measurable.of_uncurry_left (f := fun (q : Samp (UH D.N) D.N) (u : ℝ) =>
      clockF D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr q u) (x := p) hJ
  have hbF : ∀ u : ℝ, ‖clockF D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p u‖
      ≤ D.Cs * (D.N : ℝ) ^ 2 * Lg D.N := by
    intro u
    obtain ⟨h0, h1⟩ := clockF_bound D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr p u
    rw [Real.norm_of_nonneg h0]
    exact h1
  have hint : IntegrableOn (fun u => clockF D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p u)
      (Set.Ioc (0 : ℝ) (D.T : ℝ)) :=
    (intervalIntegrable_of_bdd hmF hbF 0 (D.T : ℝ)).1
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) (D.T : ℝ))]
      (fun u => clockF D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p u) :=
    ae_of_all _ fun u => (clockF_bound D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr p u).1
  calc ENNReal.ofReal (1 - D.surv D.T p)
      = ENNReal.ofReal (∫ u in (0 : ℝ)..(D.T : ℝ), clockF D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p u) := by
        rw [hI]
    _ = ∫⁻ u in Set.Ioc (0 : ℝ) (D.T : ℝ), ENNReal.ofReal
          (clockF D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p u) := by
        rw [intervalIntegral.integral_of_le hT]
        exact ofReal_integral_eq_lintegral_ofReal hint hnn
    _ = ∫⁻ u in Set.Icc (0 : ℝ) (D.T : ℝ), ENNReal.ofReal
          (clockF D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p u) :=
        setLIntegral_congr Ioc_ae_eq_Icc

end clockMass2

section clockMass3
variable {I : Interaction} (D : ExitData I)

/-- Fibre of the clock integrand over the path: `∫ ofReal(clockF) dP = E_u[W_N]`. -/
theorem clock_fiber (u : ℝ) :
    ∫⁻ p, ENNReal.ofReal (clockF D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p u) ∂D.P
      = D.E (u.toNNReal) (fun z => ENNReal.ofReal
          (min (Wk I.geom D.N D.N D.Cs z) (D.Cs * (D.N : ℝ) ^ 2 * Lg D.N))) := by
  unfold ExitData.E
  refine lintegral_congr fun p => ?_
  have hc : 0 ≤ D.Cs * (D.N : ℝ) ^ 2 * Lg D.N :=
    mul_nonneg (mul_nonneg D.hCs (sq_nonneg _))
      (Real.log_nonneg (Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne D.N))))
  by_cases hlt : ((u.toNNReal : ℝ≥0) : ℝ≥0∞) < D.z1 p
  · have hlive : live (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p) u := hlt
    have hnn : 0 ≤ min (Wk I.geom D.N D.N D.Cs (D.Zr u.toNNReal p)) (D.Cs * (D.N : ℝ) ^ 2 * Lg D.N) :=
      le_min (Wk_nonneg D.N I.geom D.Cs D.hCs _) hc
    unfold clockF clockG cW
    rw [if_pos hlive, if_pos hlt, ExitData.surv, ENNReal.ofReal_mul hnn, mul_comm]
  · have hlive : ¬ live (zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p) u := hlt
    unfold clockF clockG
    rw [if_neg hlive, zero_mul, ENNReal.ofReal_zero, if_neg hlt]

end clockMass3

section clockMass4
variable {I : Interaction} (D : ExitData I)

/-- **Clock mass as a rate integral (Q3).** `1 - e^{-A_T} = ∫_0^T c_u 1_{u<ζ_1} e^{-A_u} du` pathwise,
then Tonelli and `E_eq_mu`. -/
theorem clock_mass_eq :
    D.clockMass = ∫⁻ u in Set.Icc (0 : ℝ) D.T, ∫⁻ z, ENNReal.ofReal
      (min (Wk I.geom D.N D.N D.Cs z) (D.Cs * (D.N : ℝ) ^ 2 * Lg D.N)) ∂(D.mu (le_refl D.N) u.toNNReal) := by
  classical
  have hJ := clockF_joint D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr D.hZ.cont D.hZ.adapted
  have hFj : Measurable fun q : Samp (UH D.N) D.N × ℝ =>
      ENNReal.ofReal (clockF D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr q.1 q.2) :=
    ENNReal.measurable_ofReal.comp hJ
  have hh : Measurable fun z : Config D.N => ENNReal.ofReal
      (min (Wk I.geom D.N D.N D.Cs z) (D.Cs * (D.N : ℝ) ^ 2 * Lg D.N)) :=
    ENNReal.measurable_ofReal.comp ((measurable_Wk D.N I.geom D.Cs).min measurable_const)
  unfold ExitData.clockMass
  calc ∫⁻ p, ENNReal.ofReal (1 - D.surv D.T p) ∂D.P
      = ∫⁻ p, (∫⁻ u in Set.Icc (0 : ℝ) (D.T : ℝ),
          ENNReal.ofReal (clockF D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p u)) ∂D.P :=
        lintegral_congr fun p => clock_pathwise I D p
    _ = ∫⁻ u in Set.Icc (0 : ℝ) (D.T : ℝ), (∫⁻ p,
          ENNReal.ofReal (clockF D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p u) ∂D.P) :=
        lintegral_lintegral_swap hFj.aemeasurable
    _ = ∫⁻ u in Set.Icc (0 : ℝ) (D.T : ℝ), (∫⁻ z, ENNReal.ofReal
          (min (Wk I.geom D.N D.N D.Cs z) (D.Cs * (D.N : ℝ) ^ 2 * Lg D.N))
            ∂(D.mu (le_refl D.N) u.toNNReal)) := by
        refine lintegral_congr fun u => ?_
        rw [clock_fiber D u]
        exact (E_eq_mu D (le_refl D.N) u.toNNReal hh).symm

end clockMass4

section clockPair
variable {I : Interaction} (D : ExitData I)

open Classical in
/-- Measurability of a single pair term `ofReal(C_* 1_{r_ij ≤ R} U_ij)`. -/
theorem measurable_pairTerm (i j : Fin D.N) :
    Measurable fun z : Config D.N => ENNReal.ofReal (D.Cs *
      (if rd I.geom (z i).1 (z j).1 ≤ Rr D.N then Uij I.geom D.N (z i).1 (z j).1 else 0)) := by
  have hrd := (continuous_rd_config I.geom i j).measurable
  refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
  exact Measurable.ite (measurableSet_le hrd measurable_const)
    (measurable_const.mul hrd).inv measurable_const

open Classical in
/-- The pair decomposition of `W_N` (pointwise, with `ofReal`). -/
theorem ofReal_Wk_eq_pairs (z : Config D.N) :
    ENNReal.ofReal (Wk I.geom D.N D.N D.Cs z) = ∑ i : Fin D.N, ∑ j : Fin D.N,
      (if i < j then ENNReal.ofReal (D.Cs *
        (if rd I.geom (z i).1 (z j).1 ≤ Rr D.N then Uij I.geom D.N (z i).1 (z j).1 else 0)) else 0) := by
  have hc : ∀ i j : Fin D.N, 0 ≤ D.Cs * (if i < j ∧ rd I.geom (z i).1 (z j).1 ≤ Rr D.N
      then Uij I.geom D.N (z i).1 (z j).1 else 0) := by
    intro i j
    apply mul_nonneg D.hCs
    split_ifs
    · exact Uij_nonneg _ _ _ _
    · exact le_rfl
  have hsum : ∀ i : Fin D.N, 0 ≤ ∑ j : Fin D.N, D.Cs * (if i < j ∧ rd I.geom (z i).1 (z j).1 ≤ Rr D.N
      then Uij I.geom D.N (z i).1 (z j).1 else 0) := fun i => Finset.sum_nonneg fun j _ => hc i j
  unfold Wk
  simp only [Finset.mul_sum]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hsum i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hc i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij, true_and, if_true]
  · simp only [hij, false_and, if_false, mul_zero, ENNReal.ofReal_zero]

end clockPair

section clockPair2
variable {I : Interaction} (D : ExitData I)

/-- **Clock mass through the pair marginal (Q3).** -/
theorem clock_pair_reduction (hN2 : 2 ≤ D.N) :
    D.clockMass ≤ ∫⁻ u in Set.Icc (0 : ℝ) D.T, ∑ i : Fin D.N, ∑ j : Fin D.N,
      (if i < j then D.E u.toNNReal (fun z => ENNReal.ofReal (D.Cs *
          (if rd I.geom (z i).1 (z j).1 ≤ Rr D.N then Uij I.geom D.N (z i).1 (z j).1 else 0))) else 0) := by
  classical
  rw [clock_mass_eq D]
  refine lintegral_mono fun u => ?_
  have hpair : ∀ i j : Fin D.N, Measurable fun z : Config D.N => (if i < j then ENNReal.ofReal (D.Cs *
      (if rd I.geom (z i).1 (z j).1 ≤ Rr D.N then Uij I.geom D.N (z i).1 (z j).1 else 0)) else 0) := by
    intro i j
    by_cases hij : i < j
    · simp only [hij, if_true]; exact measurable_pairTerm D i j
    · simp only [hij, if_false]; exact measurable_const
  calc ∫⁻ z, ENNReal.ofReal (min (Wk I.geom D.N D.N D.Cs z) (D.Cs * (D.N : ℝ) ^ 2 * Lg D.N))
        ∂(D.mu (le_refl D.N) u.toNNReal)
      ≤ ∫⁻ z, ENNReal.ofReal (Wk I.geom D.N D.N D.Cs z) ∂(D.mu (le_refl D.N) u.toNNReal) :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (min_le_left _ _)
    _ = ∫⁻ z, ∑ i : Fin D.N, ∑ j : Fin D.N, (if i < j then ENNReal.ofReal (D.Cs *
          (if rd I.geom (z i).1 (z j).1 ≤ Rr D.N then Uij I.geom D.N (z i).1 (z j).1 else 0)) else 0)
          ∂(D.mu (le_refl D.N) u.toNNReal) :=
        lintegral_congr fun z => ofReal_Wk_eq_pairs D z
    _ = ∑ i : Fin D.N, ∑ j : Fin D.N, ∫⁻ z, (if i < j then ENNReal.ofReal (D.Cs *
          (if rd I.geom (z i).1 (z j).1 ≤ Rr D.N then Uij I.geom D.N (z i).1 (z j).1 else 0)) else 0)
          ∂(D.mu (le_refl D.N) u.toNNReal) := by
        rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ fun j _ => hpair i j)]
        exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum _ fun j _ => hpair i j
    _ = ∑ i : Fin D.N, ∑ j : Fin D.N, (if i < j then D.E u.toNNReal (fun z => ENNReal.ofReal (D.Cs *
          (if rd I.geom (z i).1 (z j).1 ≤ Rr D.N then Uij I.geom D.N (z i).1 (z j).1 else 0))) else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i < j
        · simp only [hij, if_true]
          exact E_eq_mu D (le_refl D.N) u.toNNReal (measurable_pairTerm D i j)
        · simp only [hij, if_false, lintegral_zero]

end clockPair2


/-! ## Dual bounds (Q5): the prefix case -/

section dualPrefix
variable {I : Interaction} (D : ExitData I)

/-- The product of `N` copies of the initial measure has density at most `Λ^N`. -/
theorem pi_initial_le (N : ℕ) (fIn : Phase → ℝ) {Λ : ℝ} (hfm : Measurable fIn)
    (hfΛ : ∀ z, fIn z ≤ Λ) (hΛ : 0 ≤ Λ) [IsProbabilityMeasure (initialMeasure fIn)] :
    Measure.pi (fun _ : Fin N => initialMeasure fIn) ≤
      ENNReal.ofReal (Λ ^ N) • (volume : Measure (Fin N → Phase)) := by
  have h1 := initialMeasure_le_smul fIn hfm Λ hfΛ
  rw [ENNReal.ofReal_pow hΛ]
  refine Measure.le_iff.2 fun s hs => ?_
  have h := lintegral_pi_le_pow_phase (initialMeasure fIn) (ENNReal.ofReal Λ)
    ENNReal.ofReal_ne_top h1 N (s.indicator 1) (measurable_const.indicator hs)
  rw [lintegral_indicator_one hs, lintegral_indicator_one hs] at h
  simpa [Measure.smul_apply, smul_eq_mul] using h

/-- The prefix case of the dual bound: the first `k` labels are `castLE`. -/
theorem dual_prefix {k : ℕ} (hk : 0 < k) (hkN : k ≤ D.N) {t : ℝ≥0} (ht : t ≤ D.T)
    {h : (Fin k → Phase) → ℝ≥0∞} (hm : Measurable h) :
    D.E t (fun z => h (fun l => z (Fin.castLE hkN l))) ≤ ENNReal.ofReal (D.C0 ^ k) ^ (1 / 256 : ℝ) *
      (∫⁻ z in Aset I.ε I.geom D.N D.A k, h z ^ (256 / 255 : ℝ) *
        ENNReal.ofReal (wk I D.N hk D.l0 D.κ t z) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ) := by
  classical
  haveI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (initialMeasure D.fIn) := initialMeasure_isProb D.fIn D.hf.2.2.2.2.1
  have hΛ : 0 ≤ D.Λ := le_trans (D.hf.2.1 0) (D.hf.2.2.1 0)
  have hμN := pi_initial_le D.N D.fIn D.hf.1 D.hf.2.2.1 hΛ
  obtain ⟨_, _, _, hden⟩ := muK_density D.N I D.A0 D.A D.M D.Cs D.hCs D.hK D.hW D.hZ hμN rfl hkN D.T
  have hac : D.mu hkN t ≪ volume := (hden t ht).1
  haveI : SFinite (D.mu hkN t) := muK_sfinite I D.N D.A0 D.A D.M D.Cs hkN D.ν (W := D.W) (Zr := D.Zr) t
  rw [← E_eq_mu D hkN t hm]
  have hsupp := mu_supported D hkN ht
  have hAm : MeasurableSet (Aset I.ε I.geom D.N D.A k) := measurableSet_Aset _ _ _ _ _
  set S := Aset I.ε I.geom D.N D.A k with hS
  set w : (Fin k → Phase) → ℝ≥0∞ := fun z => ENNReal.ofReal (wk I D.N hk D.l0 D.κ t z) ^ (-(1 / 255 : ℝ))
    with hw
  set h' : (Fin k → Phase) → ℝ≥0∞ := S.indicator h with hh'
  have hm' : Measurable h' := hm.indicator hAm
  have hae : ∀ᵐ z ∂(D.mu hkN t), z ∈ S := by
    rw [ae_iff]; exact hsupp
  have heq : ∫⁻ z, h z ∂(D.mu hkN t) = ∫⁻ z, h' z ∂(D.mu hkN t) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hh', Set.indicator_of_mem hz]
  have hp : (0 : ℝ) < 256 / 255 := by norm_num
  have hpt : ∀ z, h' z ^ (256 / 255 : ℝ) * w z = S.indicator (fun z => h z ^ (256 / 255 : ℝ) * w z) z := by
    intro z
    by_cases hz : z ∈ S
    · rw [hh', Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    · rw [hh', Set.indicator_of_notMem hz, Set.indicator_of_notMem hz,
        ENNReal.zero_rpow_of_pos hp, zero_mul]
  have hint : ∫⁻ z, h' z ^ (256 / 255 : ℝ) * w z = ∫⁻ z in S, h z ^ (256 / 255 : ℝ) * w z := by
    rw [lintegral_congr hpt, lintegral_indicator hAm]
  have hY := D.hY t ht k hk hkN
  have hYle : Ynorm I D.N hk D.l0 D.κ t (D.mu hkN t) ≤ ENNReal.ofReal (D.C0 ^ k) := hY
  have hdual := dual_estimate I D.N hk D.l0 D.κ t (D.mu hkN t) hac hm'
  rw [heq]
  refine hdual.trans ?_
  rw [← hint]
  gcongr
end dualPrefix

end VPFPChaos.Stops

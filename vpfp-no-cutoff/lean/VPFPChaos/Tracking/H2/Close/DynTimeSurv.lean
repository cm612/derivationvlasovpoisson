module

public import VPFPChaos.Tracking.H2.Close.DynTimeMain

/-!
# H2 closing, step A: time-dependent surviving Dynkin inequality

The time-dependent surviving inequality for the killed Dynkin functional with signed rate `c`:
the mesh telescoping of the autonomous inequality of `DynTimeTele`, followed by the limit of the
mesh step functions (`DynTimeMain`) by dominated convergence in the time variable and then in the
sample variable.

Differences from the plan statement `trkH2c_dynkin_surv_time` in `OpenTrkH2cPlan.lean`:
the hypothesis `0 ≤ Cc` is added (needed by the signed Dynkin identity), the velocity bound on
`Ψ'` is only required on bounded velocities, and the joint continuity `hGK` of `genK` in
`(time, test function argument)` on `Iic t × univ × univ` is added.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

variable {U : Type*} [MeasurableSpace U] {N : ℕ}

/-- Measurability of a slice of a jointly measurable function at a fixed sample point. -/
theorem trkH2c_meas_slice {F : ℝ × Samp U N → ℝ} (hF : Measurable F) (p : Samp U N) :
    Measurable fun q : ℝ => F (q, p) :=
  hF.comp (measurable_id.prodMk measurable_const)

/-- A bounded measurable function of the time variable is interval integrable. -/
theorem trkH2c_ii_of_bdd {F : ℝ → ℝ} (hF : Measurable F) {x y : ℝ} (hxy : x ≤ y) {B : ℝ}
    (hB : ∀ q ∈ Ioc x y, |F q| ≤ B) : IntervalIntegrable F volume x y := by
  refine (intervalIntegrable_const (c := B)).mono_fun hF.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with q hq
  rw [Set.uIoc_of_le hxy] at hq
  show ‖F q‖ ≤ ‖B‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (hB q hq).trans (le_abs_self B)

/-- The surviving inequality with a time-dependent test function, for the signed killed Dynkin
identity (the plan statement, with the corrections listed in the module docstring). -/
theorem trkH2c_dynkin_surv_time
    {k N : ℕ} {hk : k ≤ N} {σ : ℝ}
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W)
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M) (hσ : 0 ≤ σ)
    {c : ℝ≥0 → Samp U N → ℝ} {Cc : ℝ} (hCc : 0 ≤ Cc)
    (hcm : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2)
    (hcb : ∀ u p, |c u p| ≤ Cc)
    {A : ℝ≥0 → Samp U N → ℝ}
    (hAdef : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ),
      if live (ζ p) u then c u.toNNReal p else 0)
    (hAad : ∀ t, Measurable[filt (U := U) (N := N) t] (A t))
    {Ψ Ψ' : ℝ≥0 → (Fin k → Phase) → ℝ} {t : ℝ≥0} {K L : ℝ}
    (hΨ0 : ∀ u z, u ≤ t → 0 ≤ Ψ u z)
    (hΨK : ∀ u, u ≤ t → IsC3b (Ψ u) K)
    (hΨL : ∀ u : ℝ≥0, u ≤ t → ∀ z : Fin k → Phase, (∀ i, ‖(z i).2‖ ≤ M) → |Ψ' u z| ≤ L)
    (hΨ'c : ContinuousOn (fun p : ℝ≥0 × (Fin k → Phase) => Ψ' p.1 p.2) (Iic t ×ˢ univ))
    (hGK : ContinuousOn (fun p : ℝ≥0 × (Fin k → Phase) × (Fin k → Pos) =>
      genK σ (Ψ p.1) p.2.1 p.2.2) (Iic t ×ˢ univ ×ˢ univ))
    (hFTC : ∀ u v z, u ≤ v → v ≤ t →
      Ψ v z - Ψ u z = ∫ q in (u : ℝ)..(v : ℝ), Ψ' q.toNNReal z)
    {s r : ℝ≥0} (hsr : s ≤ r) (hrt : r ≤ t) :
    ∫ p : Samp U N, (if (r : ℝ≥0∞) < ζ p then Real.exp (-A r p) * Ψ r (Z r p) else 0)
        ∂(Pr ν W : Measure (Samp U N))
      ≤ ∫ p : Samp U N, (if (s : ℝ≥0∞) < ζ p then Real.exp (-A s p) * Ψ s (Z s p) else 0)
        ∂(Pr ν W : Measure (Samp U N))
        + ∫ p : Samp U N, (∫ q in (s : ℝ)..(r : ℝ), (if live (ζ p) q then
            Real.exp (-A q.toNNReal p) * (genK σ (Ψ q.toNNReal) (Z q.toNNReal p) (b q.toNNReal p)
              + Ψ' q.toNNReal (Z q.toNNReal p) - c q.toNNReal p * Ψ q.toNNReal (Z q.toNNReal p))
            else 0)) ∂(Pr ν W : Measure (Samp U N)) := by
  haveI := hW.isProbabilityMeasure
  have hA : Measurable fun x : ℝ × Samp U N => A x.1.toNNReal x.2 :=
    trkH2c_meas_A hCc hcm hcb hAdef hAad
  have hev : ∀ᶠ n in atTop, 0 < n := eventually_gt_atTop 0
  have hsr' : (s : ℝ) ≤ (r : ℝ) := NNReal.coe_le_coe.2 hsr
  have hmt : ∀ n, 0 < n → ∀ m < n, mesh s r n (m + 1) ≤ t := fun n hn m hm =>
    (trkH2c_mesh_mono s r hn hsr (Nat.succ_le_of_lt hm)).trans
      ((mesh_last s r hn hsr).le.trans hrt)
  have hΨm : ∀ n, ∀ m < n, IsC3b (Ψ (mesh s r n m)) K := fun n m hm =>
    hΨK _ (((trkH2c_mesh_mono s r (lt_of_le_of_lt (Nat.zero_le m) hm) hsr (Nat.le_succ m)).trans
      (hmt _ (lt_of_le_of_lt (Nat.zero_le m) hm) m hm)))
  have hHnm : ∀ n, Measurable fun x : ℝ × Samp U N => trkH2c_Hn σ Ψ ζ Z b c A s r n x.1 x.2 :=
    fun n => trkH2c_meas_Hn hS hcm hA s r n (hΨm n)
  have hKnm : ∀ n, Measurable fun x : ℝ × Samp U N => trkH2c_Kn t Ψ' ζ Z A s r n x.1 x.2 :=
    fun n => trkH2c_meas_Kn hS hΨ'c hAad s r n
  obtain ⟨B1, hHb⟩ : ∃ B1 : ℝ, ∀ n, 0 < n → ∀ q p,
      |trkH2c_Hn σ Ψ ζ Z b c A s r n q p| ≤ B1 :=
    ⟨_, fun n hn q p => trkH2c_Hn_bound hS hΨK hCc hcb hAdef s r n hn hsr (hmt n hn) q p⟩
  obtain ⟨B2, hKb⟩ : ∃ B2 : ℝ, ∀ n, 0 < n → ∀ q p,
      |trkH2c_Kn t Ψ' ζ Z A s r n q p| ≤ B2 :=
    ⟨_, fun n hn q p => trkH2c_Kn_bound hS hΨL hCc hcb hAdef s r n hn hsr (hmt n hn) q p⟩
  obtain ⟨B0, hG0⟩ : ∃ B0 : ℝ, ∀ n, 0 < n → ∀ j < n, ∀ q p,
      trkH2c_pt s r n j < q → q ≤ trkH2c_pt s r n (j + 1) →
        |trkH2c_cellG σ (Ψ (mesh s r n j)) ζ Z b c A q p| ≤ B0 :=
    ⟨_, fun n hn j hj q p h1 h2 => trkH2c_abs_cellG_le hS (hΨm n j hj) hCc hcb hAdef q
      (Real.toNNReal_le_iff_le_coe.2 (h2.trans (NNReal.coe_le_coe.2 (hmt n hn j hj)))) p⟩
  obtain ⟨B3, hK0⟩ : ∃ B3 : ℝ, ∀ n, 0 < n → ∀ j < n, ∀ q p,
      |trkH2c_cellK t Ψ' ζ Z A (mesh s r n (j + 1)) q p| ≤ B3 :=
    ⟨_, fun n hn j hj q p => trkH2c_abs_cellK_le hS hCc hcb hAdef hΨL (hmt n hn j hj) q p⟩
  -- one telescoping step for each mesh size
  have hstep : ∀ n, 0 < n →
      (∫ p : Samp U N, (if (r : ℝ≥0∞) < ζ p then Real.exp (-A r p) * Ψ r (Z r p) else 0)
          ∂(Pr ν W : Measure (Samp U N)))
        ≤ (∫ p : Samp U N, (if (s : ℝ≥0∞) < ζ p then Real.exp (-A s p) * Ψ s (Z s p) else 0)
          ∂(Pr ν W : Measure (Samp U N)))
          + ∫ p : Samp U N, (∫ q in (s : ℝ)..(r : ℝ),
              (trkH2c_Hn σ Ψ ζ Z b c A s r n q p + trkH2c_Kn t Ψ' ζ Z A s r n q p))
              ∂(Pr ν W : Measure (Samp U N)) := by
    intro n hn
    have hP := trkH2c_telescope
      (fun j => ∫ p, trkH2c_Fψ ζ Z A (mesh s r n j) (Ψ (mesh s r n j)) p ∂(Pr ν W))
      (fun j => ∫ p, (∫ q in trkH2c_pt s r n j..trkH2c_pt s r n (j + 1),
        trkH2c_cellG σ (Ψ (mesh s r n j)) ζ Z b c A q p) ∂(Pr ν W))
      (fun j => ∫ p, (∫ q in trkH2c_pt s r n j..trkH2c_pt s r n (j + 1),
        trkH2c_cellK t Ψ' ζ Z A (mesh s r n (j + 1)) q p) ∂(Pr ν W)) n
      (fun j hj => trkH2c_tele_step hW hS hσ hCc hcm hcb hAdef hAad hΨK hΨ0 (L := L) hFTC
        (trkH2c_mesh_mono s r hn hsr (Nat.le_succ j)) (hmt n hn j hj))
    rw [mesh_last s r hn hsr, mesh_zero] at hP
    have hXsum := trkH2c_cell_sum (Pr ν W : Measure (Samp U N)) (trkH2c_pt s r n)
      (trkH2c_pt_mono s r hn hsr) n (fun q p => trkH2c_Hn σ Ψ ζ Z b c A s r n q p)
      (fun j q p => trkH2c_cellG σ (Ψ (mesh s r n j)) ζ Z b c A q p)
      (fun p => trkH2c_ii_of_bdd (trkH2c_meas_slice (hHnm n) p)
        (trkH2c_pt_mono s r hn hsr (Nat.zero_le n)) (fun q _ => hHb n hn q p))
      (fun j hj q p h1 h2 => trkH2c_sum_ind (trkH2c_pt s r n) (trkH2c_pt_mono s r hn hsr)
        (fun m q p => trkH2c_cellG σ (Ψ (mesh s r n m)) ζ Z b c A q p) n j hj q p h1 h2)
      (fun j hj => trkH2c_integrable_cellint (Pr ν W : Measure (Samp U N))
        (trkH2c_meas_cellG hS (hΨm n j hj) hcm hA)
        (trkH2c_pt_mono s r hn hsr (Nat.le_succ j))
        (fun q p hq => hG0 n hn j hj q p hq.1 hq.2))
    have hYsum := trkH2c_cell_sum (Pr ν W : Measure (Samp U N)) (trkH2c_pt s r n)
      (trkH2c_pt_mono s r hn hsr) n (fun q p => trkH2c_Kn t Ψ' ζ Z A s r n q p)
      (fun j q p => trkH2c_cellK t Ψ' ζ Z A (mesh s r n (j + 1)) q p)
      (fun p => trkH2c_ii_of_bdd (trkH2c_meas_slice (hKnm n) p)
        (trkH2c_pt_mono s r hn hsr (Nat.zero_le n)) (fun q _ => hKb n hn q p))
      (fun j hj q p h1 h2 => trkH2c_sum_ind (trkH2c_pt s r n) (trkH2c_pt_mono s r hn hsr)
        (fun m q p => trkH2c_cellK t Ψ' ζ Z A (mesh s r n (m + 1)) q p) n j hj q p h1 h2)
      (fun j hj => trkH2c_integrable_cellint (Pr ν W : Measure (Samp U N))
        (trkH2c_meas_cellK hS hΨ'c hAad (mesh s r n (j + 1)))
        (trkH2c_pt_mono s r hn hsr (Nat.le_succ j))
        (fun q p hq => hK0 n hn j hj q p))
    rw [trkH2c_pt_zero, trkH2c_pt_last s r hn hsr] at hXsum hYsum
    have hI1 : Integrable (fun p : Samp U N => ∫ q in (s : ℝ)..(r : ℝ), trkH2c_Hn σ Ψ ζ Z b c A s r n q p)
        (Pr ν W : Measure (Samp U N)) :=
      trkH2c_integrable_cellint (Pr ν W : Measure (Samp U N)) (hHnm n) hsr'
        (fun q p _ => hHb n hn q p)
    have hI2 : Integrable (fun p : Samp U N => ∫ q in (s : ℝ)..(r : ℝ), trkH2c_Kn t Ψ' ζ Z A s r n q p)
        (Pr ν W : Measure (Samp U N)) :=
      trkH2c_integrable_cellint (Pr ν W : Measure (Samp U N)) (hKnm n) hsr'
        (fun q p _ => hKb n hn q p)
    have hsplit : (∫ p : Samp U N, (∫ q in (s : ℝ)..(r : ℝ), trkH2c_Hn σ Ψ ζ Z b c A s r n q p)
          ∂(Pr ν W : Measure (Samp U N)))
        + ∫ p : Samp U N, (∫ q in (s : ℝ)..(r : ℝ), trkH2c_Kn t Ψ' ζ Z A s r n q p)
          ∂(Pr ν W : Measure (Samp U N))
        = ∫ p : Samp U N, (∫ q in (s : ℝ)..(r : ℝ),
            (trkH2c_Hn σ Ψ ζ Z b c A s r n q p + trkH2c_Kn t Ψ' ζ Z A s r n q p))
            ∂(Pr ν W : Measure (Samp U N)) := by
      rw [← MeasureTheory.integral_add hI1 hI2]
      congr 1
      funext p
      exact (intervalIntegral.integral_add
        (trkH2c_ii_of_bdd (trkH2c_meas_slice (hHnm n) p) hsr' (fun q _ => hHb n hn q p))
        (trkH2c_ii_of_bdd (trkH2c_meas_slice (hKnm n) p) hsr' (fun q _ => hKb n hn q p))).symm
    rw [← hsplit]
    rw [hXsum, hYsum, add_assoc] at hP
    exact hP
  -- pointwise limit of the combined step integrand in the time variable
  have hlimQ : ∀ p : Samp U N,
      Tendsto (fun n => ∫ q in (s : ℝ)..(r : ℝ),
        (trkH2c_Hn σ Ψ ζ Z b c A s r n q p + trkH2c_Kn t Ψ' ζ Z A s r n q p)) atTop
        (𝓝 (∫ q in (s : ℝ)..(r : ℝ), (trkH2c_cellG σ (Ψ q.toNNReal) ζ Z b c A q p
          + trkH2c_cellK t Ψ' ζ Z A q.toNNReal q p))) := by
    intro p
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B1 + B2)
      (Eventually.of_forall fun n =>
        ((trkH2c_meas_slice (hHnm n) p).add (trkH2c_meas_slice (hKnm n) p)).aestronglyMeasurable)
      ?_ intervalIntegrable_const ?_
    · exact hev.mono fun n hn => Eventually.of_forall fun q _ => by
        rw [Real.norm_eq_abs]
        exact (abs_add_le _ _).trans (add_le_add (hHb n hn q p) (hKb n hn q p))
    · refine Eventually.of_forall fun q hq => ?_
      rw [Set.uIoc_of_le hsr'] at hq
      exact (trkH2c_Hn_tendsto (K := K) (c := c) (A := A) hS hGK hΨL hFTC p hsr hrt hq).add
        (trkH2c_Kn_tendsto hS hΨ'c hcm hcb hAdef p hsr hrt hq)
  have hJ : Tendsto (fun n => ∫ p : Samp U N, (∫ q in (s : ℝ)..(r : ℝ),
      (trkH2c_Hn σ Ψ ζ Z b c A s r n q p + trkH2c_Kn t Ψ' ζ Z A s r n q p))
      ∂(Pr ν W : Measure (Samp U N))) atTop
      (𝓝 (∫ p : Samp U N, (∫ q in (s : ℝ)..(r : ℝ), (trkH2c_cellG σ (Ψ q.toNNReal) ζ Z b c A q p
          + trkH2c_cellK t Ψ' ζ Z A q.toNNReal q p)) ∂(Pr ν W : Measure (Samp U N)))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (B1 + B2) * |(r : ℝ) - (s : ℝ)|)
      (Eventually.of_forall fun n =>
        (measurable_intervalIntegral_path ((hHnm n).add (hKnm n)) hsr').aestronglyMeasurable)
      ?_ (integrable_const _) (Eventually.of_forall fun p => hlimQ p)
    refine hev.mono fun n hn => Eventually.of_forall fun p => ?_
    refine intervalIntegral.norm_integral_le_of_norm_le_const (C := B1 + B2) (fun q _ => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add (hHb n hn q p) (hKb n hn q p))
  have hT := (tendsto_const_nhds (x := ∫ p : Samp U N,
    (if (s : ℝ≥0∞) < ζ p then Real.exp (-A s p) * Ψ s (Z s p) else 0)
      ∂(Pr ν W : Measure (Samp U N)))).add hJ
  have hle := ge_of_tendsto hT (hev.mono fun n hn => hstep n hn)
  have hpl : (∫ p : Samp U N, (∫ q in (s : ℝ)..(r : ℝ), (trkH2c_cellG σ (Ψ q.toNNReal) ζ Z b c A q p
          + trkH2c_cellK t Ψ' ζ Z A q.toNNReal q p)) ∂(Pr ν W : Measure (Samp U N)))
      = ∫ p : Samp U N, (∫ q in (s : ℝ)..(r : ℝ), (if live (ζ p) q then
            Real.exp (-A q.toNNReal p) * (genK σ (Ψ q.toNNReal) (Z q.toNNReal p) (b q.toNNReal p)
              + Ψ' q.toNNReal (Z q.toNNReal p) - c q.toNNReal p * Ψ q.toNNReal (Z q.toNNReal p))
            else 0)) ∂(Pr ν W : Measure (Samp U N)) := by
    congr 1
    funext p
    refine intervalIntegral.integral_congr (fun q hq => ?_)
    rw [Set.uIcc_of_le hsr'] at hq
    have hqt : q.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 (hq.2.trans (NNReal.coe_le_coe.2 hrt))
    unfold trkH2c_cellG trkH2c_cellK trkH2c_clamp
    rw [min_eq_left hqt]
    by_cases h : (q.toNNReal : ℝ≥0∞) < ζ p
    · have h' : live (ζ p) q := h
      simp only [h', h, ite_true]
      ring
    · have h' : ¬ live (ζ p) q := h
      simp only [h', h, ite_false]
      ring
  rw [hpl] at hle
  exact hle

end VPFPChaos.Tracking.H2.Close

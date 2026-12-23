module

public import VPFPChaos.Limit.DualDuhamel
public import VPFPChaos.Limit.GradEndpoint
public import VPFPChaos.Limit.MeshLemma

/-!
# Dual Duhamel formula: assembly (group M1)

Test-function case of `dual_duhamel`: for a phase test function `G` and a linear solution
`(f, E)` with `T ≤ 1`, `∫ G df_t = ∫ P_t G df_in + ∫_0^t ∫ E_s · ∇_v P_{t-s} G df_s ds`.
The proof applies the mesh lemma `mesh_limit` to `D s = ∫ P_{t-s} G df_s`,
`A s b = ∫ L_0-free part of E_s ψ_b df_s` and `B s a = ∫ κ_s df_a`, with `ψ_b = P_{t-b} G`.
Helpers are prefixed `dd_`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- The field `E_s` is measurable in the space variable, uniformly in the time `s`. -/
theorem dd_E_meas {E : ℝ → Pos → Pos} (hEb : Measurable (fun p : ℝ × Pos => E p.1 p.2)) (s : ℝ) :
    Measurable (fun z : Phase => E s z.1) :=
  hEb.comp (measurable_const.prodMk measurable_fst)

/-- A bounded function has a bounded integral against a probability measure. -/
theorem dd_int_abs {μ : Measure Phase} [IsProbabilityMeasure μ] {φ : Phase → ℝ} {C : ℝ}
    (hC : ∀ z, |φ z| ≤ C) : |∫ z, φ z ∂μ| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := φ) (C := C)
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hC z)
  simpa [Real.norm_eq_abs, probReal_univ] using h

/-- Bound for the full generator `pdeOp E φ` from the bounds on its two pieces. -/
theorem dd_pdeOp_abs_bound (I : Interaction) {E : Pos → Pos} {φ : Phase → ℝ} {K0 M : ℝ}
    (hM : 0 ≤ M) {z : Phase} (hk : |pdeOp I (fun _ => 0) φ z| ≤ K0)
    (hg : ‖gradient (fun v => φ (z.1, v)) z.2‖ ≤ K0) (hE : ‖E z.1‖ ≤ M) :
    |pdeOp I E φ z| ≤ K0 + M * K0 := by
  rw [dd_pdeOp_split I E φ z]
  have h1 : |inner ℝ (E z.1) (gradient (fun v => φ (z.1, v)) z.2)| ≤ M * K0 :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hE hg (norm_nonneg _) hM)
  exact (abs_add_le _ _).trans (by linarith)

/-- Continuity of the free-field generator `pdeOp 0 φ` for smooth `φ`. -/
theorem dd_pdeOp0_cont (I : Interaction) {φ : Phase → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Continuous (fun z : Phase => pdeOp I (fun _ => 0) φ z) := by
  have h1 : Continuous (fun z : Phase => inner ℝ z.2 (gradient (fun x => φ (x, z.2)) z.1)) :=
    continuous_snd.inner (dd_grad_x_cont hφ)
  have h2 : Continuous (fun z : Phase => I.σ * Laplacian.laplacian (fun v => φ (z.1, v)) z.2) :=
    continuous_const.mul (dd_lap_cont hφ)
  unfold pdeOp
  simp only [inner_zero_left, add_zero, zero_add]
  exact h1.add h2

/-- The free-field generator `pdeOp 0 φ` of a periodic function is periodic. -/
theorem dd_pdeOp0_periodic (I : Interaction) {φ : Phase → ℝ} (hper : IsPeriodicPhase I.geom φ) :
    IsPeriodicPhase I.geom (pdeOp I (fun _ => 0) φ) := by
  intro z y hy
  have hfun : (fun x => φ (x + y, z.2)) = (fun x => φ (x, z.2)) :=
    funext fun x => hper (x, z.2) y hy
  have hc : fderiv ℝ (fun x => φ (x, z.2)) (z.1 + y) = fderiv ℝ (fun x => φ (x, z.2)) z.1 :=
    calc fderiv ℝ (fun x => φ (x, z.2)) (z.1 + y)
        = fderiv ℝ (fun x => φ (x + y, z.2)) z.1 :=
          (fderiv_comp_add_right (f := fun x => φ (x, z.2)) (x := z.1) y).symm
      _ = fderiv ℝ (fun x => φ (x, z.2)) z.1 := by rw [hfun]
  have hfun2 : (fun v => φ (z.1 + y, v)) = (fun v => φ (z.1, v)) :=
    funext fun v => hper (z.1, v) y hy
  unfold pdeOp
  simp only [inner_zero_left, zero_add]
  unfold gradient
  rw [hc, hfun2]

/-- Measurability of the reversed-time generator `κ_s = pdeOp 0 (P_{t-s} G)`. -/
theorem dd_kapT_meas (I : Interaction) {G : Phase → ℝ} (hG : IsPhaseTest I.geom G) {t s : ℝ}
    (hτ : t - s ∈ Icc (0 : ℝ) 1) : Measurable (fun z => dd_kapT I G t s z) :=
  dd_pdeOp_meas I (E := fun _ => (0 : Pos)) measurable_const (Pfree_contDiff hG I.σ_pos hτ)

/-- `κ_s` is a phase-BCF test function (continuous, bounded, periodic). -/
theorem dd_kapT_bcf (I : Interaction) {G : Phase → ℝ} (hG : IsPhaseTest I.geom G) {t s : ℝ}
    (hτ : t - s ∈ Icc (0 : ℝ) 1) {K0 : ℝ} (hK : ∀ z, |dd_kapT I G t s z| ≤ K0) :
    IsPhaseBCF I.geom (dd_kapT I G t s) :=
  ⟨dd_pdeOp0_cont I (Pfree_contDiff hG I.σ_pos hτ), ⟨K0, hK⟩,
    dd_pdeOp0_periodic I (Pfree_periodic hG I.σ _ hτ.1)⟩

/-- Uniform Gaussian decay of `P_τ G` and its derivatives for `τ ∈ [0,1]`. -/
theorem dd_decay (I : Interaction) {G : Phase → ℝ} (hG : IsPhaseTest I.geom G) :
    ∃ K κ : ℝ, 0 ≤ K ∧ 0 < κ ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z : Phase,
      |Pfree I.σ τ G z| + ‖gradient (fun x => Pfree I.σ τ G (x, z.2)) z.1‖
        + ‖gradient (fun v => Pfree I.σ τ G (z.1, v)) z.2‖
        + |Laplacian.laplacian (fun v => Pfree I.σ τ G (z.1, v)) z.2|
        ≤ K * Real.exp (-κ * ‖z.2‖ ^ 2) := by
  obtain ⟨C, c, hc, hb⟩ := pfree_gauss_bound I hG
  exact ⟨|C|, c, abs_nonneg C, hc, fun τ hτ z =>
    (hb τ hτ z).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_nonneg _))⟩

/-- Dual Duhamel formula for phase test functions `G` (the test-function case of `dual_duhamel`). -/
theorem dd_dual_test (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {f : ℝ → Measure Phase}
    {E : ℝ → Pos → Pos} (hf : IsLinSol I T fIn f E) {G : Phase → ℝ} (hG : IsPhaseTest I.geom G)
    (hT : (T : ℝ) ≤ 1) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    ∫ z, G z ∂(f t) = ∫ z, Pfree I.σ t G z ∂(initialMeasure fIn)
      + ∫ s in (0 : ℝ)..t, ∫ z, inner ℝ (E s z.1)
          (gradient (fun v => Pfree I.σ (t - s) G (z.1, v)) z.2) ∂(f s) := by
  obtain ⟨K0, hK0, hKb⟩ := dd_kap_bound I hG
  obtain ⟨Kd, κ, hKd, hκ, hdec⟩ := dd_decay I hG
  obtain ⟨M0, hM0⟩ := hf.bdd
  set M : ℝ := max M0 0 with hMdef
  have hM : 0 ≤ M := le_max_right _ _
  have hEM : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E s x‖ ≤ M :=
    fun s hs x => (hM0 s hs x).trans (le_max_left _ _)
  have ht0 : 0 < t := ht.1
  have htT : t ≤ T := ht.2
  have ht1 : t ≤ 1 := htT.trans hT
  have hσ : 0 < I.σ := I.σ_pos
  have hEb : Measurable (fun p : ℝ × Pos => E p.1 p.2) := hf.borel
  have hτ_of : ∀ b ∈ Icc (0 : ℝ) t, t - b ∈ Icc (0 : ℝ) 1 :=
    fun b hb => ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hKM : 0 ≤ M * K0 := mul_nonneg hM hK0
  have hkapK : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z : Phase,
      |pdeOp I (fun _ => 0) (Pfree I.σ τ G) z| ≤ K0 := fun τ hτ z =>
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hKb τ hτ z)
  have hgK : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z : Phase,
      ‖gradient (fun v => Pfree I.σ τ G (z.1, v)) z.2‖ ≤ K0 := fun τ hτ z =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hKb τ hτ z)
  -- the two pieces of the mesh identity
  have hAint : ∀ b ∈ Icc (0 : ℝ) t, ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ t →
      IntervalIntegrable (fun s => ∫ z, pdeOp I (E s) (Pfree I.σ (t - b) G) z ∂(f s))
        volume c d := by
    intro b hb c d hc hcd hdt
    have hsub : uIcc c d ⊆ uIcc (0 : ℝ) t :=
      Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le ht0.le]; exact ⟨hc, hcd.trans hdt⟩)
        (by rw [Set.uIcc_of_le ht0.le]; exact ⟨hc.trans hcd, hdt⟩)
    exact (dd_weak_fixed I hf (Pfree_contDiff hG hσ (hτ_of b hb))
      (Pfree_periodic hG I.σ _ (hτ_of b hb).1) hKd hκ (fun z => hdec _ (hτ_of b hb) z)
      ⟨ht.1.le, htT⟩).1.mono_set hsub
  have hBint : ∀ a ∈ Icc (0 : ℝ) t, ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ t →
      IntervalIntegrable (fun s => ∫ z, dd_kapT I G t s z ∂(f a)) volume c d := by
    intro a ha c d hc hcd hdt
    have haT : a ∈ Icc (0 : ℝ) T := ⟨ha.1, ha.2.trans htT⟩
    haveI := hf.prob a haT
    have hcs : ContinuousOn (fun s => ∫ z, dd_kapT I G t s z ∂(f a)) (Icc 0 t) :=
      continuousOn_of_dominated (F := fun s z => dd_kapT I G t s z) (bound := fun _ => K0)
        (fun s hs => (dd_kapT_meas I hG (hτ_of s hs)).aestronglyMeasurable)
        (fun s hs => Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs]; exact hkapK _ (hτ_of s hs) z)
        (integrable_const _)
        (Eventually.of_forall fun z => dd_kapT_cont_on I hG t z)
    exact ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hcd]
      exact (hcs.mono (Icc_subset_Icc hc hdt)))
  have hA : ∀ s ∈ Icc (0 : ℝ) t, ∀ b ∈ Icc (0 : ℝ) t,
      |∫ z, pdeOp I (E s) (Pfree I.σ (t - b) G) z ∂(f s)| ≤ K0 + M * K0 := by
    intro s hs b hb
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans htT⟩
    haveI := hf.prob s hsT
    exact dd_int_abs (μ := f s) (φ := fun z => pdeOp I (E s) (Pfree I.σ (t - b) G) z)
      (fun z => dd_pdeOp_abs_bound I hM (hkapK _ (hτ_of b hb) z) (hgK _ (hτ_of b hb) z)
        (hEM s hsT z.1))
  have hB : ∀ s ∈ Icc (0 : ℝ) t, ∀ a ∈ Icc (0 : ℝ) t,
      |∫ z, dd_kapT I G t s z ∂(f a)| ≤ K0 + M * K0 := by
    intro s hs a ha
    have haT : a ∈ Icc (0 : ℝ) T := ⟨ha.1, ha.2.trans htT⟩
    haveI := hf.prob a haT
    have h := dd_int_abs (μ := f a) (φ := fun z => dd_kapT I G t s z) (C := K0)
      (fun z => hkapK _ (hτ_of s hs) z)
    linarith
  have hAc : ∀ s ∈ Icc (0 : ℝ) t, ContinuousOn
      (fun b => ∫ z, pdeOp I (E s) (Pfree I.σ (t - b) G) z ∂(f s)) (Icc 0 t) := by
    intro s hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans htT⟩
    haveI := hf.prob s hsT
    refine continuousOn_of_dominated (bound := fun _ => K0 + M * K0) ?_ ?_ (integrable_const _) ?_
    · intro b hb
      exact (dd_pdeOp_meas I (dd_E_meas hEb s) (Pfree_contDiff hG hσ (hτ_of b hb))).aestronglyMeasurable
    · intro b hb
      exact Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]
        exact dd_pdeOp_abs_bound I hM (hkapK _ (hτ_of b hb) z) (hgK _ (hτ_of b hb) z)
          (hEM s hsT z.1)
    · refine Eventually.of_forall fun z => ?_
      have hin := (dd_inner_e_continuousOn I hG z (E s z.1)).comp
        (continuous_const.sub continuous_id).continuousOn
        (fun b (hb : b ∈ Icc (0 : ℝ) t) => sub_nonneg.2 hb.2)
      have hsum : ContinuousOn (fun b => dd_kapT I G t b z
          + inner ℝ (E s z.1) (gradient (fun v => Pfree I.σ (t - b) G (z.1, v)) z.2))
          (Icc 0 t) := (dd_kapT_cont_on I hG t z).add hin
      exact hsum.congr (fun b _ => dd_pdeOp_split I (E s) _ z)
  have hBc : ∀ s ∈ Icc (0 : ℝ) t, ContinuousOn
      (fun a => ∫ z, dd_kapT I G t s z ∂(f a)) (Icc 0 t) := by
    intro s hs
    have hbcf := dd_kapT_bcf I hG (hτ_of s hs) (K0 := K0) (fun z => hkapK _ (hτ_of s hs) z)
    exact (hf.narrow _ hbcf).mono (Icc_subset_Icc le_rfl htT)
  -- the cell identity
  have hD : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t →
      (∫ z, Pfree I.σ (t - b) G z ∂(f b)) - (∫ z, Pfree I.σ (t - a) G z ∂(f a))
        = ∫ s in a..b, ((∫ z, pdeOp I (E s) (Pfree I.σ (t - b) G) z ∂(f s))
          - ∫ z, dd_kapT I G t s z ∂(f a)) := by
    intro a b ha hab hbt
    have haI : a ∈ Icc (0 : ℝ) t := ⟨ha, hab.trans hbt⟩
    have hbI : b ∈ Icc (0 : ℝ) t := ⟨ha.trans hab, hbt⟩
    have haT : a ∈ Icc (0 : ℝ) T := ⟨haI.1, haI.2.trans htT⟩
    have hbT : b ∈ Icc (0 : ℝ) T := ⟨hbI.1, hbI.2.trans htT⟩
    haveI := hf.prob a haT
    -- first piece: the weak form for the fixed test function `ψ_b = P_{t-b} G`
    have h1 := dd_weak_diff I hf (Pfree_contDiff hG hσ (hτ_of b hbI))
      (Pfree_periodic hG I.σ _ (hτ_of b hbI).1) hKd hκ (fun z => hdec _ (hτ_of b hbI) z) haT hbT
    -- second piece: the spatial change of the test function along the flow
    have hPint : ∀ c : ℝ, c ∈ Icc (0 : ℝ) t → Integrable (fun z => Pfree I.σ (t - c) G z) (f a) := by
      intro c hc
      obtain ⟨C, hC⟩ := dd_Pfree_bdd I hG (hτ_of c hc)
      exact dd_integrable_bdd (Pfree_contDiff hG hσ (hτ_of c hc)).continuous.measurable hC
    have h2 : (∫ z, Pfree I.σ (t - b) G z ∂(f a)) - (∫ z, Pfree I.σ (t - a) G z ∂(f a))
        = -∫ s in a..b, ∫ z, dd_kapT I G t s z ∂(f a) := by
      rw [← integral_sub (hPint b hbI) (hPint a haI)]
      have hpt : ∀ z, Pfree I.σ (t - b) G z - Pfree I.σ (t - a) G z
          = -∫ s in a..b, dd_kapT I G t s z := fun z => dd_psi_diff I hG ha hab hbt z
      simp_rw [hpt]
      rw [integral_neg]
      congr 1
      have hfub := fubini_interval_bounded (μ := f a) (F := fun s z => dd_kapC I G t s z)
        (dd_kapC_joint I hG ht0.le ht1) (K := K0)
        (fun s z => hkapK _ (dd_tau_mem ht0.le ht1 s) z) hab
      have e1 : ∀ z, ∫ s in a..b, dd_kapC I G t s z = ∫ s in a..b, dd_kapT I G t s z :=
        fun z => intervalIntegral.integral_congr (fun s hs => by
          rw [Set.uIcc_of_le hab] at hs
          exact dd_kapC_eq I G ⟨ha.trans hs.1, hs.2.trans hbt⟩ z)
      calc ∫ z, (∫ s in a..b, dd_kapT I G t s z) ∂(f a)
          = ∫ z, (∫ s in a..b, dd_kapC I G t s z) ∂(f a) := by
            congr 1; funext z; exact (e1 z).symm
        _ = ∫ s in a..b, ∫ z, dd_kapC I G t s z ∂(f a) := hfub
        _ = ∫ s in a..b, ∫ z, dd_kapT I G t s z ∂(f a) :=
            intervalIntegral.integral_congr (fun s hs => by
              rw [Set.uIcc_of_le hab] at hs
              congr 1
              funext z
              exact dd_kapC_eq I G ⟨ha.trans hs.1, hs.2.trans hbt⟩ z)
    rw [intervalIntegral.integral_sub (hAint b hbI a b ha hab hbt) (hBint a haI a b ha hab hbt)]
    linarith [h1, h2]
  have key := mesh_limit (D := fun s => ∫ z, Pfree I.σ (t - s) G z ∂(f s))
    (A := fun s b => ∫ z, pdeOp I (E s) (Pfree I.σ (t - b) G) z ∂(f s))
    (B := fun s a => ∫ z, dd_kapT I G t s z ∂(f a)) (K := K0 + M * K0) ht0 hA hB hAc hBc
    (fun a b ha hab hbt => (hAint b ⟨ha.trans hab, hbt⟩ a b ha hab hbt).sub
      (hBint a ⟨ha, hab.trans hbt⟩ a b ha hab hbt)) hD
  have hR : ∫ s in (0 : ℝ)..t, ((∫ z, pdeOp I (E s) (Pfree I.σ (t - s) G) z ∂(f s))
      - ∫ z, dd_kapT I G t s z ∂(f s))
      = ∫ s in (0 : ℝ)..t, ∫ z, inner ℝ (E s z.1)
          (gradient (fun v => Pfree I.σ (t - s) G (z.1, v)) z.2) ∂(f s) := by
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le ht0.le] at hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans htT⟩
    haveI := hf.prob s hsT
    have hτ : t - s ∈ Icc (0 : ℝ) 1 := hτ_of s hs
    have i1 : Integrable (fun z => pdeOp I (E s) (Pfree I.σ (t - s) G) z) (f s) :=
      dd_integrable_bdd (dd_pdeOp_meas I (dd_E_meas hEb s) (Pfree_contDiff hG hσ hτ))
        (C := K0 + M * K0)
        (fun z => dd_pdeOp_abs_bound I hM (hkapK _ hτ z) (hgK _ hτ z) (hEM s hsT z.1))
    have i2 : Integrable (fun z => dd_kapT I G t s z) (f s) :=
      dd_integrable_bdd (dd_kapT_meas I hG hτ) (C := K0) (fun z => hkapK _ hτ z)
    rw [← integral_sub i1 i2]
    congr 1
    funext z
    rw [dd_pdeOp_split I (E s) _ z]
    simp only [dd_kapT]
    ring
  have hDt : ∫ z, Pfree I.σ (t - t) G z ∂(f t) = ∫ z, G z ∂(f t) := by
    simp only [sub_self, dd_Pfree_zero]
  have hD0 : ∫ z, Pfree I.σ (t - 0) G z ∂(f 0) = ∫ z, Pfree I.σ t G z ∂(initialMeasure fIn) := by
    rw [sub_zero, hf.initial]
  rw [hDt, hD0, hR] at key
  linarith

end VPFPChaos

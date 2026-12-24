module

public import VPFPChaos.Limit.DualDuhamel
public import VPFPChaos.Limit.GradEndpoint
public import VPFPChaos.Limit.MeshLemma
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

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

/-- A bound on the norm of an integral against a probability measure. -/
theorem dd_int_norm_le {μ : Measure Phase} [IsProbabilityMeasure μ] {φ : Phase → ℝ} {C : ℝ}
    (hC : ∀ z, ‖φ z‖ ≤ C) : ‖∫ z, φ z ∂μ‖ ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := φ) (C := C) (Eventually.of_forall hC)
  simpa [probReal_univ] using h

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

/-- The dual identity at time `t` for a function `G` (as a proposition). -/
def dd_DualId (I : Interaction) (fIn : Phase → ℝ) (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos)
    (G : Phase → ℝ) (t : ℝ) : Prop :=
  ∫ z, G z ∂(f t) = ∫ z, Pfree I.σ t G z ∂(initialMeasure fIn)
    + ∫ s in (0 : ℝ)..t, ∫ z, inner ℝ (E s z.1)
        (gradient (fun v => Pfree I.σ (t - s) G (z.1, v)) z.2) ∂(f s)

/-- The dual identity together with integrability of its time integrand. -/
def dd_DualOK (I : Interaction) (fIn : Phase → ℝ) (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos)
    (G : Phase → ℝ) (t : ℝ) : Prop :=
  IntervalIntegrable (fun s => ∫ z, inner ℝ (E s z.1)
      (gradient (fun v => Pfree I.σ (t - s) G (z.1, v)) z.2) ∂(f s)) volume 0 t ∧
    dd_DualId I fIn f E G t

/-- Integrability and the dual identity for a smooth test function. -/
theorem dd_dual_test_ok (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {f : ℝ → Measure Phase}
    {E : ℝ → Pos → Pos} (hf : IsLinSol I T fIn f E) {G : Phase → ℝ} (hG : IsPhaseTest I.geom G)
    (hT : (T : ℝ) ≤ 1) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    dd_DualOK I fIn f E G t := by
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
  obtain ⟨hI, key⟩ := mesh_limit_int (D := fun s => ∫ z, Pfree I.σ (t - s) G z ∂(f s))
    (A := fun s b => ∫ z, pdeOp I (E s) (Pfree I.σ (t - b) G) z ∂(f s))
    (B := fun s a => ∫ z, dd_kapT I G t s z ∂(f a)) (K := K0 + M * K0) ht0 hA hB hAc hBc
    (fun a b ha hab hbt => (hAint b ⟨ha.trans hab, hbt⟩ a b ha hab hbt).sub
      (hBint a ⟨ha, hab.trans hbt⟩ a b ha hab hbt)) hD
  have hpt : ∀ s ∈ Set.uIcc (0 : ℝ) t, ((∫ z, pdeOp I (E s) (Pfree I.σ (t - s) G) z ∂(f s))
      - ∫ z, dd_kapT I G t s z ∂(f s))
      = ∫ z, inner ℝ (E s z.1)
          (gradient (fun v => Pfree I.σ (t - s) G (z.1, v)) z.2) ∂(f s) := by
    intro s hs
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
  have hR : ∫ s in (0 : ℝ)..t, ((∫ z, pdeOp I (E s) (Pfree I.σ (t - s) G) z ∂(f s))
      - ∫ z, dd_kapT I G t s z ∂(f s))
      = ∫ s in (0 : ℝ)..t, ∫ z, inner ℝ (E s z.1)
          (gradient (fun v => Pfree I.σ (t - s) G (z.1, v)) z.2) ∂(f s) := intervalIntegral.integral_congr hpt
  have hIint : IntervalIntegrable (fun s => ∫ z, inner ℝ (E s z.1)
      (gradient (fun v => Pfree I.σ (t - s) G (z.1, v)) z.2) ∂(f s)) volume 0 t :=
    (intervalIntegrable_congr (f := fun s => (∫ z, pdeOp I (E s) (Pfree I.σ (t - s) G) z ∂(f s))
        - ∫ z, dd_kapT I G t s z ∂(f s))
      (g := fun s => ∫ z, inner ℝ (E s z.1)
        (gradient (fun v => Pfree I.σ (t - s) G (z.1, v)) z.2) ∂(f s))
      (fun s hs => hpt s (Set.uIoc_subset_uIcc hs))).1 hI
  have hDt : ∫ z, Pfree I.σ (t - t) G z ∂(f t) = ∫ z, G z ∂(f t) := by
    simp only [sub_self, dd_Pfree_zero]
  have hD0 : ∫ z, Pfree I.σ (t - 0) G z ∂(f 0) = ∫ z, Pfree I.σ t G z ∂(initialMeasure fIn) := by
    rw [sub_zero, hf.initial]
  refine ⟨hIint, ?_⟩
  unfold dd_DualId
  rw [hDt, hD0, hR] at key
  linarith


/-- Pointwise bound of `Pfree` by the total mass of the kernel. -/
theorem dd_Pfree_abs (I : Interaction) {τ C : ℝ} (hτ : 0 < τ) {h : Phase → ℝ}
    (hC : ∀ w, |h w| ≤ C) (z : Phase) : |Pfree I.σ τ h z| ≤ C * ∫ q, gam I.σ τ q := by
  unfold Pfree
  rw [if_pos hτ]
  have hi := (gam_integrable_gen I.σ_pos hτ).const_mul C
  have hle : ∀ q : Pos × Pos, ‖gam I.σ τ q * h (z.1 + τ • z.2 + q.1, z.2 + q.2)‖
      ≤ C * gam I.σ τ q := fun q => by
    rw [norm_mul, Real.norm_of_nonneg (gam_nonneg I.σ τ I.σ_pos hτ q), Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hC _) (gam_nonneg I.σ τ I.σ_pos hτ q)).trans_eq (mul_comm _ _)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ hle)).trans (le_of_eq ?_)
  rw [integral_const_mul]

/-- Measurability in the phase variable of `Pfree` of a measurable function. -/
theorem dd_Pfree_meas (I : Interaction) {τ : ℝ} (hτ : 0 < τ) {h : Phase → ℝ} (hh : Measurable h) :
    Measurable (fun z : Phase => Pfree I.σ τ h z) := by
  have hm : Measurable (fun p : Phase × (Pos × Pos) =>
      (p.1.1 + τ • p.1.2 + p.2.1, p.1.2 + p.2.2)) := by fun_prop
  have hj : Measurable (fun p : Phase × (Pos × Pos) =>
      gam I.σ τ p.2 * h (p.1.1 + τ • p.1.2 + p.2.1, p.1.2 + p.2.2)) :=
    ((gam_measurable I.σ τ).comp measurable_snd).mul (hh.comp hm)
  have e : (fun z : Phase => Pfree I.σ τ h z)
      = fun z => ∫ q : Pos × Pos, gam I.σ τ q * h (z.1 + τ • z.2 + q.1, z.2 + q.2) := by
    funext z
    unfold Pfree
    simp only [if_pos hτ]
  rw [e]
  exact (hj.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

/-- The phase space carries a Haar measure (the product of Lebesgue measures). -/
instance dd_instHaarPhase : (volume : Measure Phase).IsAddHaarMeasure := by
  show (volume.prod volume : Measure Phase).IsAddHaarMeasure
  infer_instance

/-- A property which holds almost everywhere holds at `(x + τ v, v) + q` for almost every `q`. -/
theorem dd_ae_shift {P : Phase → Prop} (h : ∀ᵐ z ∂(volume : Measure Phase), P z) (τ : ℝ) (z : Phase) :
    ∀ᵐ q : Pos × Pos, P (z.1 + τ • z.2 + q.1, z.2 + q.2) :=
  (measurePreserving_add_left (volume : Measure Phase) (z.1 + τ • z.2, z.2)).quasiMeasurePreserving.ae h

/-- Pointwise convergence of `Pfree` under bounded pointwise convergence of the test functions. -/
theorem dd_Pfree_tendsto (I : Interaction) {τ C : ℝ} (hτ : 0 < τ) {Gn : ℕ → Phase → ℝ}
    {G : Phase → ℝ} (hGn : ∀ n, Measurable (Gn n)) (hbd : ∀ n z, |Gn n z| ≤ C)
    (hlim : ∀ᵐ z ∂(volume : Measure Phase), Tendsto (fun n => Gn n z) atTop (𝓝 (G z))) (z : Phase) :
    Tendsto (fun n => Pfree I.σ τ (Gn n) z) atTop (𝓝 (Pfree I.σ τ G z)) := by
  unfold Pfree
  simp only [if_pos hτ]
  refine tendsto_integral_of_dominated_convergence (fun q => C * gam I.σ τ q) ?_
    ((gam_integrable_gen I.σ_pos hτ).const_mul C) ?_ ?_
  · intro n
    exact ((gam_measurable I.σ τ).mul ((hGn n).comp (by fun_prop))).aestronglyMeasurable
  · intro n
    refine ae_of_all _ fun q => ?_
    rw [norm_mul, Real.norm_of_nonneg (gam_nonneg I.σ τ I.σ_pos hτ q), Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hbd n _) (gam_nonneg I.σ τ I.σ_pos hτ q)).trans_eq
      (mul_comm _ _)
  · filter_upwards [dd_ae_shift hlim τ z] with q hq
    exact hq.const_mul _

/-- The explicit velocity gradient of `Pfree` for a bounded measurable test function. -/
theorem dd_grad_formula (I : Interaction) {τ : ℝ} (hτ : 0 < τ) {h : Phase → ℝ} (hh : Measurable h)
    {C0 : ℝ} (hC0 : ∀ w, |h w| ≤ C0) (z : Phase) :
    gradient (fun v => Pfree I.σ τ h (z.1, v)) z.2
      = -∫ q : Pos × Pos, h (z.1 + τ • z.2 + q.1, z.2 + q.2) • gamD I.σ τ q :=
  (Pfree_hasGradientAt I.σ τ I.σ_pos hτ hh hC0 z.1 z.2).gradient

/-- Pointwise convergence of the velocity gradient of `Pfree`. -/
theorem dd_grad_tendsto (I : Interaction) {τ C : ℝ} (hτ : 0 < τ) {Gn : ℕ → Phase → ℝ}
    {G : Phase → ℝ} (hGn : ∀ n, Measurable (Gn n)) (hbd : ∀ n z, |Gn n z| ≤ C)
    (hlim : ∀ᵐ z ∂(volume : Measure Phase), Tendsto (fun n => Gn n z) atTop (𝓝 (G z)))
    (hG : Measurable G) (hGb : ∀ z, |G z| ≤ C) (z : Phase) :
    Tendsto (fun n => gradient (fun v => Pfree I.σ τ (Gn n) (z.1, v)) z.2) atTop
      (𝓝 (gradient (fun v => Pfree I.σ τ G (z.1, v)) z.2)) := by
  have e : ∀ n, gradient (fun v => Pfree I.σ τ (Gn n) (z.1, v)) z.2
      = -∫ q : Pos × Pos, Gn n (z.1 + τ • z.2 + q.1, z.2 + q.2) • gamD I.σ τ q :=
    fun n => dd_grad_formula I hτ (hGn n) (fun w => hbd n w) z
  rw [dd_grad_formula I hτ hG hGb z]
  simp_rw [e]
  refine Tendsto.neg ?_
  refine tendsto_integral_of_dominated_convergence (fun q => C * ‖gamD I.σ τ q‖) ?_
    ((gamD_norm_integrable I.σ_pos hτ).const_mul C) ?_ ?_
  · intro n
    exact (((hGn n).comp (by fun_prop)).smul (gamD_measurable I.σ τ)).aestronglyMeasurable
  · intro n
    refine ae_of_all _ fun q => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbd n _) (norm_nonneg _)
  · filter_upwards [dd_ae_shift hlim τ z] with q hq
    exact hq.smul_const _

/-- Measurability in the phase variable of the velocity gradient of `Pfree`. -/
theorem dd_grad_meas (I : Interaction) {τ : ℝ} (hτ : 0 < τ) {h : Phase → ℝ} (hh : Measurable h)
    {C0 : ℝ} (hC0 : ∀ w, |h w| ≤ C0) :
    Measurable (fun z : Phase => gradient (fun v => Pfree I.σ τ h (z.1, v)) z.2) := by
  have hm : Measurable (fun p : Phase × (Pos × Pos) =>
      (p.1.1 + τ • p.1.2 + p.2.1, p.1.2 + p.2.2)) := by fun_prop
  have hj : Measurable (fun p : Phase × (Pos × Pos) =>
      h (p.1.1 + τ • p.1.2 + p.2.1, p.1.2 + p.2.2) • gamD I.σ τ p.2) :=
    (hh.comp hm).smul ((gamD_measurable I.σ τ).comp measurable_snd)
  have e : (fun z : Phase => gradient (fun v => Pfree I.σ τ h (z.1, v)) z.2)
      = fun z => -∫ q : Pos × Pos, h (z.1 + τ • z.2 + q.1, z.2 + q.2) • gamD I.σ τ q :=
    funext fun z => dd_grad_formula I hτ hh hC0 z
  rw [e]
  exact (hj.stronglyMeasurable.integral_prod_right (ν := volume)).measurable.neg

/-- **Dual identity for a smooth test function** (the identity part of `dd_dual_test_ok`). -/
theorem dd_dual_test (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {f : ℝ → Measure Phase}
    {E : ℝ → Pos → Pos} (hf : IsLinSol I T fIn f E) {G : Phase → ℝ} (hG : IsPhaseTest I.geom G)
    (hT : (T : ℝ) ≤ 1) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    ∫ z, G z ∂(f t) = ∫ z, Pfree I.σ t G z ∂(initialMeasure fIn)
      + ∫ s in (0 : ℝ)..t, ∫ z, inner ℝ (E s z.1)
          (gradient (fun v => Pfree I.σ (t - s) G (z.1, v)) z.2) ∂(f s) :=
  (dd_dual_test_ok I hf hG hT ht).2

/-- **The dual identity passes to bounded limits almost everywhere**, for `f_t` and for the Lebesgue measure. -/
theorem dd_dual_limit_ae (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {f : ℝ → Measure Phase}
    {E : ℝ → Pos → Pos} (hf : IsLinSol I T fIn f E) (hT : (T : ℝ) ≤ 1) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) T) {Gn : ℕ → Phase → ℝ} {G : Phase → ℝ} {C : ℝ}
    (hGn : ∀ n, Measurable (Gn n)) (hbd : ∀ n z, |Gn n z| ≤ C)
    (hG : Measurable G) (hGb : ∀ z, |G z| ≤ C) (hlim : ∀ᵐ z ∂(volume : Measure Phase), Tendsto (fun n => Gn n z) atTop (𝓝 (G z)))
    (hlimf : ∀ᵐ z ∂(f t), Tendsto (fun n => Gn n z) atTop (𝓝 (G z)))
    (hok : ∀ n, dd_DualOK I fIn f E (Gn n) t) :
    dd_DualOK I fIn f E G t := by
  have hint : ∀ n, IntervalIntegrable (fun s => ∫ z, inner ℝ (E s z.1)
      (gradient (fun v => Pfree I.σ (t - s) (Gn n) (z.1, v)) z.2) ∂(f s)) volume 0 t :=
    fun n => (hok n).1
  have hid : ∀ n, dd_DualId I fIn f E (Gn n) t := fun n => (hok n).2
  have ht0 : 0 < t := ht.1
  have htT : t ≤ T := ht.2
  have ht1 : t ≤ 1 := htT.trans hT
  have hσ : 0 < I.σ := I.σ_pos
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hbd 0 0)
  haveI : IsProbabilityMeasure (f t) := hf.prob t ⟨ht0.le, htT⟩
  haveI : IsProbabilityMeasure (initialMeasure fIn) := by
    rw [← hf.initial]
    exact hf.prob 0 ⟨le_rfl, ht0.le.trans htT⟩
  obtain ⟨Cg, hCg0, hCg⟩ := Pfree_gradv_bound I.σ hσ
  -- the three limits
  have hL : Tendsto (fun n => ∫ z, Gn n z ∂(f t)) atTop (𝓝 (∫ z, G z ∂(f t))) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hGn n).aestronglyMeasurable) (integrable_const C)
      (fun n => ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hbd n z)
      hlimf
  have hP : Tendsto (fun n => ∫ z, Pfree I.σ t (Gn n) z ∂(initialMeasure fIn)) atTop
      (𝓝 (∫ z, Pfree I.σ t G z ∂(initialMeasure fIn))) :=
    tendsto_integral_of_dominated_convergence (fun _ => C * ∫ q, gam I.σ t q)
      (fun n => (dd_Pfree_meas I ht0 (hGn n)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; exact dd_Pfree_abs I ht0 (hbd n) z)
      (ae_of_all _ fun z => dd_Pfree_tendsto I ht0 hGn hbd hlim z)
  -- the time integral: dominated by `M Cg C (t-s)^{-1/2}`
  obtain ⟨M0, hM0⟩ := hf.bdd
  set M : ℝ := max M0 0 with hMdef
  have hM : 0 ≤ M := le_max_right _ _
  have hEM : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E s x‖ ≤ M :=
    fun s hs x => (hM0 s hs x).trans (le_max_left _ _)
  have hEb : Measurable (fun p : ℝ × Pos => E p.1 p.2) := hf.borel
  have hpow : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
    have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := t)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left t
    simpa [sub_self, sub_zero] using h0.symm
  have hpt : ∀ s ∈ Ioo (0 : ℝ) t, Tendsto (fun n => ∫ z, inner ℝ (E s z.1)
      (gradient (fun v => Pfree I.σ (t - s) (Gn n) (z.1, v)) z.2) ∂(f s)) atTop
      (𝓝 (∫ z, inner ℝ (E s z.1)
        (gradient (fun v => Pfree I.σ (t - s) G (z.1, v)) z.2) ∂(f s))) := by
    intro s hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans htT⟩
    haveI := hf.prob s hsT
    have hτ : (0 : ℝ) < t - s := sub_pos.2 hs.2
    have hτ1 : t - s ∈ Ioc (0 : ℝ) 1 := ⟨hτ, by linarith [hs.1]⟩
    have hbound_of : ∀ h : Phase → ℝ, Measurable h → (∀ w, |h w| ≤ C) → ∀ z : Phase,
        ‖inner ℝ (E s z.1) (gradient (fun v => Pfree I.σ (t - s) h (z.1, v)) z.2)‖
          ≤ M * (Cg * (t - s) ^ (-(1 / 2 : ℝ)) * C) := by
      intro h hh hhC z
      obtain ⟨g, hg, hgn⟩ := hCg (t - s) hτ1 h C hh hhC z
      rw [hg.gradient]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul (hEM s hsT z.1) hgn (norm_nonneg _) hM)
    refine tendsto_integral_of_dominated_convergence (fun _ => M * (Cg * (t - s) ^ (-(1 / 2 : ℝ)) * C))
      (fun n => ((dd_E_meas hEb s).inner (dd_grad_meas I hτ (hGn n) (hbd n))).aestronglyMeasurable)
      (integrable_const _)
      (fun n => ae_of_all _ fun z => hbound_of (Gn n) (hGn n) (hbd n) z)
      (ae_of_all _ fun z => tendsto_const_nhds.inner (dd_grad_tendsto I hτ hGn hbd hlim hG hGb z))
  have hRHS : Tendsto (fun n => ∫ s in (0 : ℝ)..t, ∫ z, inner ℝ (E s z.1)
      (gradient (fun v => Pfree I.σ (t - s) (Gn n) (z.1, v)) z.2) ∂(f s)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, ∫ z, inner ℝ (E s z.1)
        (gradient (fun v => Pfree I.σ (t - s) G (z.1, v)) z.2) ∂(f s))) := by
    have hae : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ t := by
      rw [MeasureTheory.ae_iff]
      simp
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun s => (M * Cg * C) * (t - s) ^ (-(1 / 2 : ℝ))) ?_ ?_ (hpow.const_mul (M * Cg * C)) ?_
    · refine Eventually.of_forall fun n => ?_
      rw [Set.uIoc_of_le ht0.le]
      exact (hint n).1.aestronglyMeasurable
    · refine Eventually.of_forall fun n => ?_
      filter_upwards [hae] with s hs hsI
      rw [Set.uIoc_of_le ht0.le] at hsI
      have hs' : s < t := lt_of_le_of_ne hsI.2 hs
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hsI.1.le, hs'.le.trans htT⟩
      haveI := hf.prob s hsT
      have hτ1 : t - s ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.2 hs', by linarith [hsI.1]⟩
      have hb := dd_int_norm_le (μ := f s) (C := M * (Cg * (t - s) ^ (-(1 / 2 : ℝ)) * C))
        (φ := fun z => inner ℝ (E s z.1)
          (gradient (fun v => Pfree I.σ (t - s) (Gn n) (z.1, v)) z.2))
        (fun z => by
          obtain ⟨g, hg, hgn⟩ := hCg (t - s) hτ1 (Gn n) C (hGn n) (hbd n) z
          rw [hg.gradient]
          exact (norm_inner_le_norm _ _).trans (mul_le_mul (hEM s hsT z.1) hgn (norm_nonneg _) hM))
      exact hb.trans (le_of_eq (by ring))
    · filter_upwards [hae] with s hs hsI
      rw [Set.uIoc_of_le ht0.le] at hsI
      exact hpt s ⟨hsI.1, lt_of_le_of_ne hsI.2 hs⟩
  have hlim2 : Tendsto (fun n => ∫ z, Gn n z ∂(f t)) atTop
      (𝓝 (∫ z, Pfree I.σ t G z ∂(initialMeasure fIn) + ∫ s in (0 : ℝ)..t, ∫ z, inner ℝ (E s z.1)
        (gradient (fun v => Pfree I.σ (t - s) G (z.1, v)) z.2) ∂(f s))) := by
    have e : (fun n => ∫ z, Gn n z ∂(f t)) = fun n => ∫ z, Pfree I.σ t (Gn n) z ∂(initialMeasure fIn)
        + ∫ s in (0 : ℝ)..t, ∫ z, inner ℝ (E s z.1)
          (gradient (fun v => Pfree I.σ (t - s) (Gn n) (z.1, v)) z.2) ∂(f s) := by
      funext n
      have h := hid n
      unfold dd_DualId at h
      exact h
    rw [e]
    exact hP.add hRHS
  have hidG : dd_DualId I fIn f E G t := by
    unfold dd_DualId
    exact tendsto_nhds_unique hL hlim2
  -- integrability of the limit of the time integrands, by domination
  have hbG : ∀ s ∈ Ioo (0 : ℝ) t, ‖∫ z, inner ℝ (E s z.1)
      (gradient (fun v => Pfree I.σ (t - s) G (z.1, v)) z.2) ∂(f s)‖
        ≤ (M * Cg * C) * (t - s) ^ (-(1 / 2 : ℝ)) := by
    intro s hs
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans htT⟩
    haveI := hf.prob s hsT
    have hτ1 : t - s ∈ Ioc (0 : ℝ) 1 := ⟨sub_pos.2 hs.2, by linarith [hs.1]⟩
    refine (dd_int_norm_le (μ := f s)
      (φ := fun z => inner ℝ (E s z.1) (gradient (fun v => Pfree I.σ (t - s) G (z.1, v)) z.2))
      (C := M * (Cg * (t - s) ^ (-(1 / 2 : ℝ)) * C)) (fun z => ?_)).trans (le_of_eq (by ring))
    obtain ⟨g, hg, hgn⟩ := hCg (t - s) hτ1 G C hG hGb z
    rw [hg.gradient]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hEM s hsT z.1) hgn (norm_nonneg _) hM)
  have hIG : IntegrableOn (fun s => ∫ z, inner ℝ (E s z.1)
      (gradient (fun v => Pfree I.σ (t - s) G (z.1, v)) z.2) ∂(f s)) (Ioo (0 : ℝ) t) := by
    refine Integrable.mono'
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).1 (hpow.const_mul (M * Cg * C)))
      ?_ ?_
    · refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
        (f := fun n s => ∫ z, inner ℝ (E s z.1)
          (gradient (fun v => Pfree I.σ (t - s) (Gn n) (z.1, v)) z.2) ∂(f s))
        (fun n => ((hint n).1.mono_set Set.Ioo_subset_Ioc_self).aestronglyMeasurable) ?_
      exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs => hpt s hs)
    · exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs => hbG s hs)
  refine ⟨?_, hidG⟩
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).2 hIG

/-- The dual identity passes to bounded pointwise limits. -/
theorem dd_dual_limit (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {f : ℝ → Measure Phase}
    {E : ℝ → Pos → Pos} (hf : IsLinSol I T fIn f E) (hT : (T : ℝ) ≤ 1) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) T) {Gn : ℕ → Phase → ℝ} {G : Phase → ℝ} {C : ℝ}
    (hGn : ∀ n, Measurable (Gn n)) (hbd : ∀ n z, |Gn n z| ≤ C)
    (hlim : ∀ z, Tendsto (fun n => Gn n z) atTop (𝓝 (G z)))
    (hok : ∀ n, dd_DualOK I fIn f E (Gn n) t) :
    dd_DualOK I fIn f E G t :=
  dd_dual_limit_ae I hf hT ht hGn hbd (measurable_of_tendsto_metrizable hGn (tendsto_pi_nhds.2 hlim))
    (fun z => le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hlim z)) (Eventually.of_forall fun n => hbd n z))
    (ae_of_all _ hlim) (ae_of_all _ hlim) hok

/-- The Lebesgue measure on phase space is invariant under negation. -/
instance dd_instNegPhase : (volume : Measure Phase).IsNegInvariant := by
  constructor
  have hP : Measure.map (fun x : Pos => -x) (volume : Measure Pos) = volume :=
    (inferInstance : (volume : Measure Pos).IsNegInvariant).neg_eq_self
  show Measure.map (fun p : Phase => -p) (volume.prod volume) = volume.prod volume
  rw [show (fun p : Phase => -p) = Prod.map (fun x : Pos => -x) (fun x : Pos => -x) from rfl,
    ← Measure.map_prod_map (μa := volume) (μc := volume) (f := fun x : Pos => -x)
      (g := fun x : Pos => -x) measurable_neg measurable_neg, hP]

/-- Bump on phase space with outer radius `1 / (n + 1)`, used for the approximate identity. -/
noncomputable def dd_bumpPh (n : ℕ) : ContDiffBump (0 : Phase) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := one_div_lt_one_div_of_lt (by positivity)
    (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)

/-- Cut-off at scale `n + 1`: the bump `χ` in the velocity, and also in the position on the
whole space. -/
noncomputable def dd_cut (G : Geometry) (χ : Pos → ℝ) (n : ℕ) (z : Phase) : ℝ :=
  χ (((n : ℝ) + 1)⁻¹ • z.2) * (if G = .whole then χ (((n : ℝ) + 1)⁻¹ • z.1) else 1)

/-- The cut-off times a function. -/
noncomputable def dd_H (G : Geometry) (χ : Pos → ℝ) (g : Phase → ℝ) (n : ℕ) (z : Phase) : ℝ :=
  dd_cut G χ n z * g z

/-- Rescaling a vector of norm at most `(n+1) a` gives norm at most `a`. -/
theorem dd_scale_norm_le (n : ℕ) (v : Pos) {a : ℝ} (h : ‖v‖ ≤ ((n : ℝ) + 1) * a) :
    ‖((n : ℝ) + 1)⁻¹ • v‖ ≤ a := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  exact h

/-- Rescaling a vector of norm at least `(n+1) b` gives norm at least `b`. -/
theorem dd_scale_norm_ge (n : ℕ) (v : Pos) {b : ℝ} (h : ((n : ℝ) + 1) * b ≤ ‖v‖) :
    b ≤ ‖((n : ℝ) + 1)⁻¹ • v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), le_inv_mul_iff₀ (by positivity)]
  exact h

/-- The cut-off is one on a large enough ball. -/
theorem dd_cut_eq_one (G : Geometry) {χ : Pos → ℝ} {a : ℝ} (hχ1 : ∀ v : Pos, ‖v‖ ≤ a → χ v = 1)
    (n : ℕ) (z : Phase) (h1 : ‖z.1‖ ≤ ((n : ℝ) + 1) * a) (h2 : ‖z.2‖ ≤ ((n : ℝ) + 1) * a) :
    dd_cut G χ n z = 1 := by
  unfold dd_cut
  rw [hχ1 _ (dd_scale_norm_le n z.2 h2)]
  split_ifs with hw
  · rw [hχ1 _ (dd_scale_norm_le n z.1 h1), mul_one]
  · rw [mul_one]

/-- The cut-off vanishes when the velocity is large. -/
theorem dd_cut_eq_zero_v (G : Geometry) {χ : Pos → ℝ} {b : ℝ}
    (hχ0 : ∀ v : Pos, b ≤ ‖v‖ → χ v = 0) (n : ℕ) (z : Phase)
    (h : ((n : ℝ) + 1) * b ≤ ‖z.2‖) : dd_cut G χ n z = 0 := by
  unfold dd_cut
  rw [hχ0 _ (dd_scale_norm_ge n z.2 h), zero_mul]

/-- On the whole space the cut-off vanishes when the position is large. -/
theorem dd_cut_eq_zero_x (G : Geometry) {χ : Pos → ℝ} {b : ℝ}
    (hχ0 : ∀ v : Pos, b ≤ ‖v‖ → χ v = 0) (n : ℕ) (z : Phase) (hw : G = .whole)
    (h : ((n : ℝ) + 1) * b ≤ ‖z.1‖) : dd_cut G χ n z = 0 := by
  unfold dd_cut
  rw [if_pos hw, hχ0 _ (dd_scale_norm_ge n z.1 h), mul_zero]

/-- The cut-off takes values in `[0, 1]`. -/
theorem dd_cut_mem (G : Geometry) {χ : Pos → ℝ} (hχ : ∀ v, 0 ≤ χ v ∧ χ v ≤ 1) (n : ℕ)
    (z : Phase) : 0 ≤ dd_cut G χ n z ∧ dd_cut G χ n z ≤ 1 := by
  unfold dd_cut
  have h1 := hχ (((n : ℝ) + 1)⁻¹ • z.2)
  split_ifs with hw
  · have h2 := hχ (((n : ℝ) + 1)⁻¹ • z.1)
    exact ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩
  · rw [mul_one]; exact h1

/-- The cut-off is continuous. -/
theorem dd_cut_continuous (G : Geometry) {χ : Pos → ℝ} (hχ : Continuous χ) (n : ℕ) :
    Continuous (dd_cut G χ n) := by
  have hv : Continuous fun z : Phase => χ (((n : ℝ) + 1)⁻¹ • z.2) := by fun_prop
  have hx : Continuous fun z : Phase => χ (((n : ℝ) + 1)⁻¹ • z.1) := by fun_prop
  unfold dd_cut
  split_ifs with hw
  · exact hv.mul hx
  · simp only [mul_one]
    exact hv

/-- The cut-off is invariant under the periods of the geometry. -/
theorem dd_cut_periodic (G : Geometry) {χ : Pos → ℝ} (n : ℕ) {y : Pos} (hy : y ∈ G.periods)
    (z : Phase) : dd_cut G χ n (z.1 + y, z.2) = dd_cut G χ n z := by
  cases G with
  | whole =>
    have hy0 : y = 0 := hy
    subst hy0
    unfold dd_cut
    simp
  | torus =>
    unfold dd_cut
    simp

/-- The cut-off times a periodic function is periodic. -/
theorem dd_H_periodic (G : Geometry) {χ : Pos → ℝ} {g : Phase → ℝ} (hg : IsPeriodicPhase G g)
    (n : ℕ) : IsPeriodicPhase G (dd_H G χ g n) := by
  unfold IsPeriodicPhase at hg ⊢
  intro z y hy
  unfold dd_H
  rw [dd_cut_periodic G n hy z, hg z y hy]

/-- The bump of radius `1/(n+1)` is nonnegative. -/
theorem dd_bumpPh_nonneg (n : ℕ) (t : Phase) : 0 ≤ (dd_bumpPh n).normed volume t :=
  ContDiffBump.nonneg_normed (f := dd_bumpPh n) (μ := volume) t

/-- The bump of radius `1/(n+1)` vanishes outside its ball. -/
theorem dd_bump_zero (n : ℕ) (t : Phase) (ht : 1 / ((n : ℝ) + 1) ≤ ‖t‖) :
    (dd_bumpPh n).normed volume t = 0 := by
  by_contra hne
  have hmem : t ∈ Function.support ((dd_bumpPh n).normed volume) := hne
  rw [ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
  change ‖t‖ < 1 / ((n : ℝ) + 1) at hmem
  linarith

/-- A nonzero value of the bump forces `‖t‖ ≤ 1`. -/
theorem dd_bump_le_one (n : ℕ) (t : Phase) (h : (dd_bumpPh n).normed volume t ≠ 0) :
    ‖t‖ ≤ 1 := by
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  by_contra hh
  exact h (dd_bump_zero n t (h1.trans (not_le.1 hh).le))

/-- The bump of radius `1/(n+1)` integrates to one. -/
theorem dd_bumpPh_integral (n : ℕ) : ∫ t, (dd_bumpPh n).normed volume t = 1 :=
  ContDiffBump.integral_normed (f := dd_bumpPh n) (μ := volume)

/-- The bump of radius `1/(n+1)` is integrable. -/
theorem dd_bumpPh_integrable (n : ℕ) : Integrable ((dd_bumpPh n).normed volume) volume :=
  ContDiffBump.integrable_normed (f := dd_bumpPh n) (μ := volume)

/-- The bump of radius `1/(n+1)` is smooth. -/
theorem dd_bumpPh_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) ((dd_bumpPh n).normed volume) :=
  ContDiffBump.contDiff_normed (f := dd_bumpPh n) (μ := volume)

/-- The bump of radius `1/(n+1)` has compact support. -/
theorem dd_bumpPh_compact (n : ℕ) : HasCompactSupport ((dd_bumpPh n).normed volume) :=
  ContDiffBump.hasCompactSupport_normed (f := dd_bumpPh n) (μ := volume)

/-- Convolution on phase space written as an integral. -/
theorem dd_conv_eq (ρ H : Phase → ℝ) (z : Phase) :
    convolution ρ H (ContinuousLinearMap.lsmul ℝ ℝ) volume z = ∫ t, ρ t * H (z - t) := by
  unfold convolution
  simp [ContinuousLinearMap.lsmul_apply]

/-- Two convolutions agree when the second factors agree on the support of the kernel. -/
theorem dd_conv_congr {ρ G H : Phase → ℝ} (z : Phase)
    (hG : ∀ t, ρ t ≠ 0 → G (z - t) = H (z - t)) :
    ∫ t, ρ t * G (z - t) = ∫ t, ρ t * H (z - t) := by
  congr 1
  funext t
  by_cases h : ρ t = 0
  · simp [h]
  · rw [hG t h]

/-- A convolution vanishes when the second factor vanishes on the unit ball. -/
theorem dd_conv_zero {ρ H : Phase → ℝ} (hρ : ∀ t, ρ t ≠ 0 → ‖t‖ ≤ 1) (z : Phase)
    (hz : ∀ t, ‖t‖ ≤ 1 → H (z - t) = 0) : ∫ t, ρ t * H (z - t) = 0 := by
  have h0 : ∀ t, ρ t * H (z - t) = 0 := fun t => by
    by_cases h : ρ t = 0
    · rw [h, zero_mul]
    · rw [hz t (hρ t h), mul_zero]
  simp [h0]

/-- A convolution with a nonnegative kernel of mass one is bounded by the bound of the
second factor. -/
theorem dd_conv_bound {ρ H : Phase → ℝ} (hρ0 : ∀ t, 0 ≤ ρ t) (hρi : Integrable ρ)
    (hρ1 : ∫ t, ρ t = 1) {C : ℝ} (hH : ∀ w, |H w| ≤ C) (z : Phase) :
    |∫ t, ρ t * H (z - t)| ≤ C := by
  rw [← Real.norm_eq_abs]
  calc ‖∫ t, ρ t * H (z - t)‖ ≤ ∫ t, C * ρ t := by
        refine norm_integral_le_of_norm_le (hρi.const_mul C) (ae_of_all _ fun t => ?_)
        rw [norm_mul, Real.norm_of_nonneg (hρ0 t), mul_comm C]
        exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact hH _) (hρ0 t)
    _ = C := by rw [integral_const_mul, hρ1, mul_one]

/-- **Approximation of continuous bounded periodic functions by smooth test functions.**
Each approximant is an `IsPhaseTest`, bounded by the same constant, and converges pointwise. -/
theorem dd_approx_cont (I : Interaction) {G : Phase → ℝ} (hGc : Continuous G) {C : ℝ}
    (hGb : ∀ z, |G z| ≤ C) (hper : IsPeriodicPhase I.geom G) :
    ∃ Gn : ℕ → Phase → ℝ, (∀ n, IsPhaseTest I.geom (Gn n)) ∧ (∀ n z, |Gn n z| ≤ C) ∧
      ∀ z, Tendsto (fun n => Gn n z) atTop (𝓝 (G z)) := by
  obtain ⟨χ, a, b, ha, hab, hχc, _, hχ01, hχ1, hχ0⟩ := dd_bump_exists
  have hHc : ∀ n, Continuous (dd_H I.geom χ G n) := fun n =>
    (dd_cut_continuous I.geom hχc.continuous n).mul hGc
  have hHb : ∀ n z, |dd_H I.geom χ G n z| ≤ C := by
    intro n z
    have h := dd_cut_mem I.geom hχ01 n z
    unfold dd_H
    rw [abs_mul, abs_of_nonneg h.1]
    calc dd_cut I.geom χ n z * |G z| ≤ 1 * |G z| :=
          mul_le_mul_of_nonneg_right h.2 (abs_nonneg _)
      _ ≤ C := by rw [one_mul]; exact hGb z
  have hr : Tendsto (fun n : ℕ => (dd_bumpPh n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n => convolution ((dd_bumpPh n).normed volume) (dd_H I.geom χ G n)
    (ContinuousLinearMap.lsmul ℝ ℝ) volume, ?_, ?_, ?_⟩
  · intro n
    dsimp only
    unfold IsPhaseTest
    refine ⟨?_, ?_, ⟨((n : ℝ) + 1) * b + 1, fun z hz => ?_⟩,
      fun hw => ⟨((n : ℝ) + 1) * b + 1, fun z hz => ?_⟩⟩
    · exact HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (dd_bumpPh_compact n)
        (dd_bumpPh_smooth n) (hHc n).locallyIntegrable
    · unfold IsPeriodicPhase
      intro z y hy
      rw [dd_conv_eq, dd_conv_eq]
      congr 1
      funext t
      rw [show (z.1 + y, z.2) - t = ((z - t).1 + y, (z - t).2) from
        Prod.ext (by simp only [Prod.fst_sub]; abel) (by simp)]
      rw [dd_H_periodic (χ := χ) I.geom hper n (z - t) y hy]
    · rw [dd_conv_eq]
      refine dd_conv_zero (fun t ht => dd_bump_le_one n t ht) z (fun t ht => ?_)
      have hle : ((n : ℝ) + 1) * b ≤ ‖(z - t).2‖ := by
        have h1 := norm_sub_norm_le z.2 t.2
        have h2 := norm_snd_le t
        show ((n : ℝ) + 1) * b ≤ ‖z.2 - t.2‖
        linarith
      unfold dd_H
      rw [dd_cut_eq_zero_v I.geom hχ0 n (z - t) hle, zero_mul]
    · rw [dd_conv_eq]
      refine dd_conv_zero (fun t ht => dd_bump_le_one n t ht) z (fun t ht => ?_)
      have hle : ((n : ℝ) + 1) * b ≤ ‖(z - t).1‖ := by
        have h1 := norm_sub_norm_le z.1 t.1
        have h2 := norm_fst_le t
        show ((n : ℝ) + 1) * b ≤ ‖z.1 - t.1‖
        linarith
      unfold dd_H
      rw [dd_cut_eq_zero_x I.geom hχ0 n (z - t) hw hle, zero_mul]
  · intro n z
    dsimp only
    rw [dd_conv_eq]
    exact dd_conv_bound (fun t => dd_bumpPh_nonneg n t) (dd_bumpPh_integrable n)
      (dd_bumpPh_integral n) (hHb n) z
  · intro z
    dsimp only
    have hconv := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
      (φ := fun n : ℕ => dd_bumpPh n) (l := atTop) hr hGc z
    obtain ⟨N, hN⟩ := exists_nat_gt ((‖z.1‖ + ‖z.2‖ + 1) / a)
    refine hconv.congr' (Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
    have hR : ‖z.1‖ + ‖z.2‖ + 1 < ((n : ℝ) + 1) * a := by
      have h1 : ‖z.1‖ + ‖z.2‖ + 1 < (N : ℝ) * a := (div_lt_iff₀ ha).1 hN
      have h2 : (N : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hn0 := norm_nonneg z.1
    have hn1 := norm_nonneg z.2
    dsimp only
    rw [dd_conv_eq, dd_conv_eq]
    refine dd_conv_congr z (fun t ht => ?_)
    have ht1 := dd_bump_le_one n t ht
    have hf1 := norm_fst_le t
    have hf2 := norm_snd_le t
    have h1 : ‖(z - t).1‖ ≤ ((n : ℝ) + 1) * a := by
      have := norm_sub_le z.1 t.1
      show ‖z.1 - t.1‖ ≤ _
      linarith
    have h2 : ‖(z - t).2‖ ≤ ((n : ℝ) + 1) * a := by
      have := norm_sub_le z.2 t.2
      show ‖z.2 - t.2‖ ≤ _
      linarith
    unfold dd_H
    rw [dd_cut_eq_one I.geom hχ1 n (z - t) h1 h2, one_mul]

/-- **Dual identity with integrability for continuous bounded periodic test functions.**
Approximating by smooth test functions and passing to the limit. -/
theorem dd_dual_cont (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {f : ℝ → Measure Phase}
    {E : ℝ → Pos → Pos} (hf : IsLinSol I T fIn f E) (hT : (T : ℝ) ≤ 1) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) T) {G : Phase → ℝ} (hGc : Continuous G) {C : ℝ}
    (hGb : ∀ z, |G z| ≤ C) (hper : IsPeriodicPhase I.geom G) :
    dd_DualOK I fIn f E G t := by
  obtain ⟨Gn, hG, hbd, hlim⟩ := dd_approx_cont I hGc hGb hper
  exact dd_dual_limit I hf hT ht (fun n => (hG n).1.continuous.measurable) hbd hlim
    (fun n => dd_dual_test_ok I hf (hG n) hT ht)

end VPFPChaos

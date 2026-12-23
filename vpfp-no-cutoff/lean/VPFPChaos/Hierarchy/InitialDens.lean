module

public import VPFPChaos.Hierarchy.InitMarg
public import VPFPChaos.Hierarchy.YnormLemmas

/-!
# Initial estimate, part A: interpolation, product marginals and the transformed law (blueprint I1)

This file proves the first four statements of the shorter proof of `initial_Y_bound`
(`harness/blueprint/HIERARCHY.md`, last section; statements in `harness/blueprint/lean/InitY.lean`):

* `Ynorm_le_of_le_smul`: if `μ ≤ S • dz` then `Y_k(μ) ≤ S^{255} ∫ w_k dμ` (interpolation, `p - 1 = 255`).
* `pi_map_castLE`: the first `k` factors of a product of `N` probability measures.
* `initMarg_le`: the initial marginal is dominated by the law of the transformed first `k` particles
  under `μ_1^{⊗k} ⊗ unif ⊗ unif`.
* `theta_law_le`: that law is `≤ S^k dz` with `S` independent of `k`, `μ_1` and `N`
  (`ℝ³`: the centre `Y` and the shift `B_0` are integrated against the unit balls, the first particle
  is a probability, the other `k - 1` particles are bounded by `Λ dz`; torus: `θ = id`).

Auxiliary declarations: the product lintegrals over `Measure.pi` (`lintegral_pi_cons_phase`,
`lintegral_pi_le_pow_phase`), the change of variables of the frame (`thetaInit_cons_whole`,
`thetaInit_castLE`), and the inner bound `key_inner_whole`.
-/

@[expose] public section

open CoulombCutoff MeasureTheory ProbabilityTheory Metric Set Filter Topology VPFPChaos.Dynkin VPFPChaos
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Hierarchy

/-- The product measure of `Phase` is translation invariant (`Phase = ℝ³ × ℝ³`). -/
instance instIsAddRightInvariantPhase : (volume : Measure Phase).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- Lebesgue measure on `Fin m → Phase` is sigma-finite. -/
instance instSigmaFiniteFinPhase (m : ℕ) : SigmaFinite (volume : Measure (Fin m → Phase)) := by
  rw [volume_pi]; exact Measure.pi.sigmaFinite _

/-- Lebesgue measure on `Fin m → Phase` is translation invariant. -/
instance instIsAddRightInvariantFinPhase (m : ℕ) :
    (volume : Measure (Fin m → Phase)).IsAddRightInvariant := by
  rw [volume_pi]; exact Measure.pi.isAddRightInvariant _

/-- A scalar multiple `c • μ` with `c ≠ ∞` of a sigma-finite measure is sigma-finite. -/
theorem sigmaFinite_smul_ne_top_phase {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (c : ℝ≥0∞) (hc : c ≠ ⊤) : SigmaFinite (c • μ) := by
  rw [← withDensity_const]
  have := SigmaFinite.withDensity (μ := μ) (fun _ : X => c.toNNReal)
  simpa [ENNReal.coe_toNNReal hc] using this

/-- **Interpolation** (blueprint I1 step 1): a measure with density `≤ S` satisfies
`Y_k(μ) ≤ S^{255} ∫ w_k dμ`, since `g^{256} = g^{255} g ≤ S^{255} g` and `∫ g w dz = ∫ w dμ`. -/
theorem Ynorm_le_of_le_smul (I : Interaction) (N : ℕ) {k : ℕ} (hk : 0 < k) (l0 κ t : ℝ) {μ : Measure (Fin k → Phase)}
    {S : ℝ≥0∞} (hS : S ≠ ⊤) (hμ : μ ≤ S • (volume : Measure (Fin k → Phase))) :
    Ynorm I N hk l0 κ t μ ≤ S ^ 255 * ∫⁻ z, ENNReal.ofReal (wk I N hk l0 κ t z) ∂μ := by
  have hμac : μ ≪ volume := Measure.absolutelyContinuous_of_le_smul hμ
  haveI : SigmaFinite (S • (volume : Measure (Fin k → Phase))) :=
    sigmaFinite_smul_ne_top_phase _ S hS
  haveI : SigmaFinite μ := Measure.sigmaFinite_of_le _ hμ
  have hdens : μ.rnDeriv volume ≤ᵐ[volume] fun _ => S := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      (fun s hs _ => ?_)
    rw [lintegral_rnDeriv_restrict μ hμac hs, setLIntegral_const]
    calc μ s ≤ (S • (volume : Measure (Fin k → Phase))) s := Measure.le_iff.1 hμ s hs
      _ = S * volume s := by rw [smul_apply, smul_eq_mul]
  have hpt : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)), (μ.rnDeriv volume z) ^ (256 : ℝ) *
      ENNReal.ofReal (wk I N hk l0 κ t z) ≤ S ^ 255 * (μ.rnDeriv volume z * ENNReal.ofReal (wk I N hk l0 κ t z)) := by
    filter_upwards [hdens] with z hz
    have h256 : (μ.rnDeriv volume z) ^ (256 : ℝ) = (μ.rnDeriv volume z) ^ 255 * μ.rnDeriv volume z := by
      rw [show (256 : ℝ) = ((256 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
      exact pow_succ _ 255
    calc (μ.rnDeriv volume z) ^ (256 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t z)
        = (μ.rnDeriv volume z) ^ 255 * (μ.rnDeriv volume z * ENNReal.ofReal (wk I N hk l0 κ t z)) := by
          rw [h256]; ring
      _ ≤ S ^ 255 * (μ.rnDeriv volume z * ENNReal.ofReal (wk I N hk l0 κ t z)) := by
          gcongr
  have hwm : Measurable (fun z : Fin k → Phase => ENNReal.ofReal (wk I N hk l0 κ t z)) :=
    ENNReal.measurable_ofReal.comp (measurable_wk I N hk l0 κ t)
  unfold Ynorm
  calc ∫⁻ z, (μ.rnDeriv volume z) ^ (256 : ℝ) * ENNReal.ofReal (wk I N hk l0 κ t z) ∂volume
      ≤ ∫⁻ z, S ^ 255 * (μ.rnDeriv volume z * ENNReal.ofReal (wk I N hk l0 κ t z)) ∂volume :=
        lintegral_mono_ae hpt
    _ = S ^ 255 * ∫⁻ z, μ.rnDeriv volume z * ENNReal.ofReal (wk I N hk l0 κ t z) ∂volume :=
        lintegral_const_mul' _ _ (ENNReal.pow_ne_top hS)
    _ = S ^ 255 * ∫⁻ z, ENNReal.ofReal (wk I N hk l0 κ t z) ∂μ := by
        rw [lintegral_rnDeriv_mul hμac hwm.aemeasurable]

/-- The first `k` factors of a product of `N` equal probability measures (coordinates `castLE`). -/
theorem pi_map_castLE (μ1 : Measure Phase) [IsProbabilityMeasure μ1] {k N : ℕ} (hk : k ≤ N) :
    (Measure.pi fun _ : Fin N => μ1).map (fun z (i : Fin k) => z (Fin.castLE hk i)) = Measure.pi fun _ : Fin k => μ1 := by
  have hF : Measurable (fun z : Fin N → Phase => fun (i : Fin k) => z (Fin.castLE hk i)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hF (MeasurableSet.univ_pi hs)]
  set t : Fin N → Set Phase := fun j => if h : (j : ℕ) < k then s ⟨j, h⟩ else Set.univ with ht
  have hpre : (fun z : Fin N → Phase => fun (i : Fin k) => z (Fin.castLE hk i)) ⁻¹' Set.univ.pi s
      = Set.univ.pi t := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, ht]
    constructor
    · intro h j
      by_cases hj : (j : ℕ) < k
      · rw [dif_pos hj]
        exact h ⟨j, hj⟩
      · rw [dif_neg hj]
        trivial
    · intro h i
      have := h (Fin.castLE hk i)
      rw [dif_pos (show ((Fin.castLE hk i : Fin N) : ℕ) < k from i.isLt)] at this
      exact this
  rw [hpre, Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hk)))]
  · rw [Finset.prod_image (fun a _ b _ h => Fin.castLE_injective hk h)]
    apply Finset.prod_congr rfl
    intro i _
    simp only [ht]
    rw [dif_pos (show ((Fin.castLE hk i : Fin N) : ℕ) < k from i.isLt)]
    rfl
  · intro j _ hj
    have htj : t j = Set.univ := by
      simp only [ht]
      rw [dif_neg]
      intro hjk
      apply hj
      exact Finset.mem_image.2 ⟨⟨j, hjk⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [htj, measure_univ]

/-- Measurability of `w ↦ Fin.cons x0 w`. -/
theorem measurable_finCons_phase {n : ℕ} (x0 : Phase) :
    Measurable (fun w : Fin n → Phase => (Fin.cons x0 w : Fin (n + 1) → Phase)) := by
  refine measurable_pi_iff.2 fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cons_zero]; exact measurable_const
  · simp only [Fin.cons_succ]; exact measurable_pi_apply i

/-- Measurability of `(x0, w) ↦ Fin.cons x0 w`. -/
theorem measurable_consPair_phase (m : ℕ) :
    Measurable (fun p : Phase × (Fin m → Phase) => (Fin.cons p.1 p.2 : Fin (m + 1) → Phase)) := by
  refine measurable_pi_iff.2 fun j => ?_
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [Fin.cons_zero]; exact measurable_fst
  · simp only [Fin.cons_succ]; exact (measurable_pi_apply i).comp measurable_snd

/-- Splitting off the first particle of a product measure: `∫ G dΠ_{n+1} μ = ∫ dμ(x0) ∫ G(x0, ·) dΠ_n μ`. -/
theorem lintegral_pi_cons_phase (μ : Measure Phase) [SigmaFinite μ] {n : ℕ}
    (G : (Fin (n + 1) → Phase) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z, G z ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫⁻ x0, ∫⁻ w, G (Fin.cons x0 w) ∂(Measure.pi fun _ : Fin n => μ) ∂μ := by
  have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  have hsymm : ∀ p : Phase × (Fin n → Phase),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Phase) 0).symm p = Fin.cons p.1 p.2 := by
    intro p
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact Fin.insertNth_zero' _ _
  rw [← hm.lintegral_comp hG, lintegral_prod]
  · simp only [hsymm]
  · exact (hG.comp (MeasurableEquiv.measurable _)).aemeasurable

/-- The product of `n` copies of `μ ≤ c • dz` is bounded by `c^n dz`, in the lintegral form. -/
theorem lintegral_pi_le_pow_phase (μ : Measure Phase) [SigmaFinite μ] (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hμ : μ ≤ c • (volume : Measure Phase)) (n : ℕ) (G : (Fin n → Phase) → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ z, G z ∂(Measure.pi fun _ : Fin n => μ) ≤ c ^ n * ∫⁻ z, G z ∂(volume : Measure (Fin n → Phase)) := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty (fun _ : Fin 0 => μ), volume_pi,
      Measure.pi_of_empty (fun _ : Fin 0 => (volume : Measure Phase))]
    simp
  | succ n ih =>
    rw [lintegral_pi_cons_phase μ G hG, volume_pi, lintegral_pi_cons_phase (volume : Measure Phase) G hG]
    have hI : ∀ x0 : Phase, ∫⁻ w, G (Fin.cons x0 w) ∂(Measure.pi fun _ : Fin n => μ) ≤
        c ^ n * ∫⁻ w, G (Fin.cons x0 w) ∂(volume : Measure (Fin n → Phase)) := fun x0 =>
      ih (fun w => G (Fin.cons x0 w)) (hG.comp (measurable_finCons_phase x0))
    calc ∫⁻ x0, ∫⁻ w, G (Fin.cons x0 w) ∂(Measure.pi fun _ : Fin n => μ) ∂μ
        ≤ ∫⁻ x0, c ^ n * ∫⁻ w, G (Fin.cons x0 w) ∂(volume : Measure (Fin n → Phase)) ∂μ :=
          lintegral_mono fun x0 => hI x0
      _ = c ^ n * ∫⁻ x0, ∫⁻ w, G (Fin.cons x0 w) ∂(volume : Measure (Fin n → Phase)) ∂μ :=
          lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc)
      _ ≤ c ^ n * ∫⁻ x0, ∫⁻ w, G (Fin.cons x0 w) ∂(volume : Measure (Fin n → Phase))
            ∂(c • (volume : Measure Phase)) := by
          gcongr
      _ = c ^ n * (c * ∫⁻ x0, ∫⁻ w, G (Fin.cons x0 w) ∂(volume : Measure (Fin n → Phase))
            ∂(volume : Measure Phase)) := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ = c ^ (n + 1) * ∫⁻ x0, ∫⁻ w, G (Fin.cons x0 w) ∂(volume : Measure (Fin n → Phase))
            ∂(volume : Measure Phase) := by
          ring

/-- `ν ≤ c • dz` in lintegral form gives the measure bound. -/
theorem le_smul_of_lintegral_le {α : Type*} [MeasurableSpace α] (M vol : Measure α) (c : ℝ≥0∞)
    (h : ∀ φ : α → ℝ≥0∞, Measurable φ → ∫⁻ x, φ x ∂M ≤ c * ∫⁻ x, φ x ∂vol) : M ≤ c • vol := by
  refine Measure.le_iff.2 fun s hs => ?_
  have := h (s.indicator 1) (measurable_one.indicator hs)
  rw [lintegral_indicator_one hs, lintegral_indicator_one hs] at this
  rw [smul_apply, smul_eq_mul]
  exact this

/-- Pushforward version of `le_smul_of_lintegral_le`. -/
theorem map_le_smul_of_lintegral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (M : Measure α)
    (vol : Measure β) (f : α → β) (hf : Measurable f) (c : ℝ≥0∞)
    (h : ∀ φ : β → ℝ≥0∞, Measurable φ → ∫⁻ x, φ (f x) ∂M ≤ c * ∫⁻ y, φ y ∂vol) :
    M.map f ≤ c • vol := by
  refine le_smul_of_lintegral_le _ _ _ fun φ hφ => ?_
  rw [lintegral_map hφ hf]
  exact h φ hφ

/-- The ball product `unif ⊗ unif` is dominated by `((vol B)^{-1})^2 • dz` on `Pos × Pos`. -/
theorem unifBall_prod_le_smul :
    unifBall.prod unifBall ≤ ((volume (Metric.ball (0 : Pos) 1))⁻¹ * (volume (Metric.ball (0 : Pos) 1))⁻¹) •
      (volume : Measure (Pos × Pos)) := by
  have h1 : unifBall ≤ (volume (Metric.ball (0 : Pos) 1))⁻¹ • (volume : Measure Pos) := by
    unfold unifBall
    gcongr
    exact Measure.restrict_le_self
  calc unifBall.prod unifBall ≤ ((volume (Metric.ball (0 : Pos) 1))⁻¹ • (volume : Measure Pos)).prod
        ((volume (Metric.ball (0 : Pos) 1))⁻¹ • (volume : Measure Pos)) := Measure.prod_mono h1 h1
    _ = _ := by
      rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.volume_eq_prod Pos Pos]

/-- **Frame of the first `k` particles on `ℝ³`.** With `z = (x_0, w)`, the transformed configuration is
`(Y, v_0 + B_0)` followed by `(x_i - x_0 + Y, v_i + B_0) = w_i + (Y - x_0, B_0)`. -/
theorem thetaInit_cons_whole (I : Interaction) (hT : I.geom ≠ .torus) (m : ℕ) (x0 : Phase)
    (w : Fin m → Phase) (Y B0 : Pos) :
    thetaInit I (m + 1) (Fin.cons x0 w) Y B0 =
      Fin.cons (Y, x0.2 + B0) (w + fun _ : Fin m => (Y - x0.1, B0)) := by
  unfold thetaInit
  rw [if_neg hT, dif_pos (Nat.succ_pos m)]
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · simp only [Fin.cons_succ, Pi.add_apply, Fin.zero_eta, Fin.cons_zero]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]
      abel
    · simp only [Prod.snd_add]

/-- The integral of `φ` over the last `m` particles, as a function of the first particle. -/
noncomputable def consInt (m : ℕ) (φ : (Fin (m + 1) → Phase) → ℝ≥0∞) (w0 : Phase) : ℝ≥0∞ :=
  ∫⁻ z', φ (Fin.cons w0 z') ∂(volume : Measure (Fin m → Phase))

theorem measurable_consInt {m : ℕ} {φ : (Fin (m + 1) → Phase) → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable (consInt m φ) :=
  Measurable.lintegral_prod_right' (ν := (volume : Measure (Fin m → Phase)))
    (hφ.comp (measurable_consPair_phase m))

/-- **Inner bound** (whole space): for fixed first particle `x0`, integrating the transformed law over
the shift marks and the last `m` particles gives at most `K ∫ φ dz`, `K = (vol B_1)^{-2}`. -/
theorem key_inner_whole (I : Interaction) (hT : I.geom ≠ .torus) (m : ℕ)
    (φ : (Fin (m + 1) → Phase) → ℝ≥0∞) (hφ : Measurable φ) (x0 : Phase) :
    ∫⁻ w, (∫⁻ yb, φ (thetaInit I (m + 1) (Fin.cons x0 w) yb.1 yb.2) ∂(unifBall.prod unifBall))
        ∂(volume : Measure (Fin m → Phase)) ≤
      ((volume (Metric.ball (0 : Pos) 1))⁻¹ * (volume (Metric.ball (0 : Pos) 1))⁻¹) * ∫⁻ z, φ z := by
  haveI : IsProbabilityMeasure unifBall := unifBall_isProbabilityMeasure
  have hmeas : AEMeasurable (Function.uncurry fun (w : Fin m → Phase) (yb : Pos × Pos) =>
      φ (thetaInit I (m + 1) (Fin.cons x0 w) yb.1 yb.2))
      ((volume : Measure (Fin m → Phase)).prod (unifBall.prod unifBall)) := by
    have hcons : Measurable (fun p : (Fin m → Phase) × (Pos × Pos) =>
        ((Fin.cons x0 p.1 : Fin (m + 1) → Phase), p.2)) :=
      ((measurable_finCons_phase x0).comp measurable_fst).prodMk measurable_snd
    have hθ' : Measurable (fun p : (Fin m → Phase) × (Pos × Pos) =>
        thetaInit I (m + 1) (Fin.cons x0 p.1) p.2.1 p.2.2) :=
      (measurable_thetaInit I (m + 1)).comp (f := fun p : (Fin m → Phase) × (Pos × Pos) =>
        ((Fin.cons x0 p.1 : Fin (m + 1) → Phase), p.2)) hcons
    have hcomp : Measurable (fun p : (Fin m → Phase) × (Pos × Pos) =>
        φ (thetaInit I (m + 1) (Fin.cons x0 p.1) p.2.1 p.2.2)) := hφ.comp hθ'
    exact hcomp.aemeasurable
  have hB : ∀ yb : Pos × Pos, ∫⁻ w, φ (thetaInit I (m + 1) (Fin.cons x0 w) yb.1 yb.2)
      ∂(volume : Measure (Fin m → Phase)) = consInt m φ (yb.1, x0.2 + yb.2) := by
    intro yb
    calc ∫⁻ w, φ (thetaInit I (m + 1) (Fin.cons x0 w) yb.1 yb.2) ∂(volume : Measure (Fin m → Phase))
        = ∫⁻ w, φ (Fin.cons (yb.1, x0.2 + yb.2) (w + fun _ : Fin m => (yb.1 - x0.1, yb.2)))
            ∂(volume : Measure (Fin m → Phase)) :=
          lintegral_congr fun w => by rw [thetaInit_cons_whole I hT m x0 w yb.1 yb.2]
      _ = ∫⁻ w, φ (Fin.cons (yb.1, x0.2 + yb.2) w) ∂(volume : Measure (Fin m → Phase)) :=
          lintegral_add_right_eq_self (fun w => φ (Fin.cons (yb.1, x0.2 + yb.2) w)) _
      _ = consInt m φ (yb.1, x0.2 + yb.2) := by simp only [consInt]
  have hHm := measurable_consInt hφ
  have hA : AEMeasurable (fun yb : Pos × Pos => consInt m φ (yb.1, x0.2 + yb.2))
      ((volume : Measure Pos).prod (volume : Measure Pos)) :=
    (hHm.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))).aemeasurable
  have hB' : AEMeasurable (fun yb : Pos × Pos => consInt m φ yb)
      ((volume : Measure Pos).prod (volume : Measure Pos)) :=
    (hHm.comp measurable_id).aemeasurable
  calc ∫⁻ w, (∫⁻ yb, φ (thetaInit I (m + 1) (Fin.cons x0 w) yb.1 yb.2) ∂(unifBall.prod unifBall))
        ∂(volume : Measure (Fin m → Phase))
      = ∫⁻ yb, (∫⁻ w, φ (thetaInit I (m + 1) (Fin.cons x0 w) yb.1 yb.2) ∂(volume : Measure (Fin m → Phase)))
          ∂(unifBall.prod unifBall) :=
        lintegral_lintegral_swap (μ := (volume : Measure (Fin m → Phase)))
          (ν := unifBall.prod unifBall) hmeas
    _ = ∫⁻ yb, consInt m φ (yb.1, x0.2 + yb.2) ∂(unifBall.prod unifBall) :=
        lintegral_congr fun yb => hB yb
    _ ≤ ∫⁻ yb, consInt m φ (yb.1, x0.2 + yb.2)
          ∂(((volume (Metric.ball (0 : Pos) 1))⁻¹ * (volume (Metric.ball (0 : Pos) 1))⁻¹) •
            (volume : Measure (Pos × Pos))) :=
        lintegral_mono' unifBall_prod_le_smul le_rfl
    _ = ((volume (Metric.ball (0 : Pos) 1))⁻¹ * (volume (Metric.ball (0 : Pos) 1))⁻¹) *
          ∫⁻ yb, consInt m φ (yb.1, x0.2 + yb.2) ∂(volume : Measure (Pos × Pos)) :=
        lintegral_smul_measure _ _
    _ = ((volume (Metric.ball (0 : Pos) 1))⁻¹ * (volume (Metric.ball (0 : Pos) 1))⁻¹) *
          ∫⁻ yb, consInt m φ yb ∂(volume : Measure (Pos × Pos)) := by
        congr 1
        rw [Measure.volume_eq_prod Pos Pos, lintegral_prod _ hA, lintegral_prod _ hB']
        congr 1
        funext Y
        exact lintegral_add_left_eq_self (fun B : Pos => consInt m φ (Y, B)) x0.2
    _ = ((volume (Metric.ball (0 : Pos) 1))⁻¹ * (volume (Metric.ball (0 : Pos) 1))⁻¹) *
          ∫⁻ z, φ z := by
        congr 1
        rw [volume_pi (ι := Fin (m + 1)), lintegral_pi_cons_phase (volume : Measure Phase) φ hφ]
        simp only [consInt, volume_pi]

/-- **Law of the transformed particles, whole space.** -/
theorem whole_lintegral_le (I : Interaction) (hT : I.geom ≠ .torus) (m : ℕ)
    (μ1 : Measure Phase) [IsProbabilityMeasure μ1] (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hμ : μ1 ≤ c • (volume : Measure Phase)) (φ : (Fin (m + 1) → Phase) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ q, φ (thetaInit I (m + 1) q.1 q.2.1 q.2.2)
        ∂((Measure.pi fun _ : Fin (m + 1) => μ1).prod (unifBall.prod unifBall)) ≤
      ((volume (Metric.ball (0 : Pos) 1))⁻¹ * (volume (Metric.ball (0 : Pos) 1))⁻¹) * c ^ m *
        ∫⁻ z, φ z := by
  haveI : IsProbabilityMeasure unifBall := unifBall_isProbabilityMeasure
  have hθ : Measurable (fun q : (Fin (m + 1) → Phase) × (Pos × Pos) =>
      thetaInit I (m + 1) q.1 q.2.1 q.2.2) := measurable_thetaInit I (m + 1)
  have hg : Measurable (fun q : (Fin (m + 1) → Phase) × (Pos × Pos) =>
      φ (thetaInit I (m + 1) q.1 q.2.1 q.2.2)) := hφ.comp hθ
  have hFm : Measurable (fun z : Fin (m + 1) → Phase =>
      ∫⁻ yb, φ (thetaInit I (m + 1) z yb.1 yb.2) ∂(unifBall.prod unifBall)) :=
    Measurable.lintegral_prod_right' (ν := unifBall.prod unifBall) hg
  rw [lintegral_prod _ hg.aemeasurable, lintegral_pi_cons_phase μ1 _ hFm]
  calc ∫⁻ x0, ∫⁻ w, (∫⁻ yb, φ (thetaInit I (m + 1) (Fin.cons x0 w) yb.1 yb.2)
            ∂(unifBall.prod unifBall)) ∂(Measure.pi fun _ : Fin m => μ1) ∂μ1
      ≤ ∫⁻ x0, c ^ m * (((volume (Metric.ball (0 : Pos) 1))⁻¹ * (volume (Metric.ball (0 : Pos) 1))⁻¹) *
            ∫⁻ z, φ z) ∂μ1 := by
        apply lintegral_mono
        intro x0
        refine le_trans (lintegral_pi_le_pow_phase μ1 c hc hμ m _
          (hFm.comp (measurable_finCons_phase x0))) ?_
        exact mul_le_mul_of_nonneg_left (key_inner_whole I hT m φ hφ x0) zero_le
    _ = c ^ m * (((volume (Metric.ball (0 : Pos) 1))⁻¹ * (volume (Metric.ball (0 : Pos) 1))⁻¹) *
            ∫⁻ z, φ z) := by
        rw [lintegral_const, measure_univ, mul_one]
    _ = ((volume (Metric.ball (0 : Pos) 1))⁻¹ * (volume (Metric.ball (0 : Pos) 1))⁻¹) * c ^ m *
            ∫⁻ z, φ z := by ring

/-- On the torus the transformed configuration is the original one: `θ` is the first projection. -/
theorem torus_law_eq_pi (I : Interaction) (hT : I.geom = .torus) (k : ℕ) (μ1 : Measure Phase)
    [IsProbabilityMeasure μ1] :
    ((Measure.pi fun _ : Fin k => μ1).prod (unifBall.prod unifBall)).map
        (fun q => thetaInit I k q.1 q.2.1 q.2.2) = Measure.pi fun _ : Fin k => μ1 := by
  haveI : IsProbabilityMeasure unifBall := unifBall_isProbabilityMeasure
  have hθ : (fun q : (Fin k → Phase) × (Pos × Pos) => thetaInit I k q.1 q.2.1 q.2.2) = Prod.fst := by
    funext q
    unfold thetaInit
    rw [if_pos hT]
  rw [hθ, Measure.map_fst_prod, measure_univ, one_smul]

/-- Positions of the first `k` particles of `θ_N` are `θ_k` of the first `k` particles. -/
theorem thetaInit_castLE (I : Interaction) (N k : ℕ) [NeZero N] [NeZero k] (hk : k ≤ N)
    (z : Config N) (Y B0 : Pos) :
    (fun (i : Fin k) => thetaInit I N z Y B0 (Fin.castLE hk i)) =
      thetaInit I k (fun i => z (Fin.castLE hk i)) Y B0 := by
  by_cases hT : I.geom = .torus
  · unfold thetaInit
    simp only [if_pos hT]
  · unfold thetaInit
    simp only [if_neg hT, dif_pos (Nat.pos_of_neZero N), dif_pos (Nat.pos_of_neZero k)]
    rfl

/-- **Initial marginal dominated by the transformed law** (blueprint I1 step 3). -/
theorem initMarg_le (I : Interaction) (N : ℕ) [NeZero N] (A0 : ℝ) {k : ℕ} [NeZero k] (hk : k ≤ N)
    (μ1 : Measure Phase) [IsProbabilityMeasure μ1] (ρ0 : ℝ) :
    initMarg I N A0 hk (Measure.pi fun _ : Fin N => μ1) ρ0
      ≤ ((Measure.pi fun _ : Fin k => μ1).prod (unifBall.prod unifBall)).map
          (fun q => thetaInit I k q.1 q.2.1 q.2.2) := by
  haveI : IsProbabilityMeasure unifBall := unifBall_isProbabilityMeasure
  have hΦm : Measurable (fun q : Config N × (Pos × Pos) =>
      (thetaInit I N q.1 q.2.1 q.2.2, B0eff I.geom q.2.2)) :=
    (measurable_thetaInit I N).prodMk ((measurable_B0eff I.geom).comp (measurable_snd.comp measurable_snd))
  have hPm : Measurable (fun u : UH N => fun i : Fin k => u.1 (Fin.castLE hk i)) :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply (Fin.castLE hk i)).comp measurable_fst
  have hP0m : Measurable (fun z : Config N => fun (i : Fin k) => z (Fin.castLE hk i)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hGm : Measurable (fun q : (Fin k → Phase) × (Pos × Pos) => thetaInit I k q.1 q.2.1 q.2.2) :=
    measurable_thetaInit I k
  have hQm : Measurable (fun q : Config N × (Pos × Pos) =>
      ((fun (i : Fin k) => q.1 (Fin.castLE hk i)), q.2)) :=
    (hP0m.comp measurable_fst).prodMk measurable_snd
  have hnu : nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0 =
      (((Measure.pi fun _ : Fin N => μ1).restrict {z | ∀ i, ‖(z i).1‖ ≤ ρ0}).prod
        (unifBall.prod unifBall)).map
        (fun q : Config N × (Pos × Pos) => (thetaInit I N q.1 q.2.1 q.2.2, B0eff I.geom q.2.2)) := rfl
  have hcomp : (fun u : UH N => fun (i : Fin k) => u.1 (Fin.castLE hk i)) ∘
      (fun q : Config N × (Pos × Pos) => (thetaInit I N q.1 q.2.1 q.2.2, B0eff I.geom q.2.2)) =
      (fun q : (Fin k → Phase) × (Pos × Pos) => thetaInit I k q.1 q.2.1 q.2.2) ∘
      (fun q : Config N × (Pos × Pos) => ((fun (i : Fin k) => q.1 (Fin.castLE hk i)), q.2)) := by
    funext q
    simp only [Function.comp]
    rw [thetaInit_castLE I N k hk q.1 q.2.1 q.2.2]
  have hQeq : ((Measure.pi fun _ : Fin N => μ1).prod (unifBall.prod unifBall)).map
      (fun q : Config N × (Pos × Pos) => ((fun (i : Fin k) => q.1 (Fin.castLE hk i)), q.2)) =
      ((Measure.pi fun _ : Fin N => μ1).map (fun z (i : Fin k) => z (Fin.castLE hk i))).prod
        ((unifBall.prod unifBall).map id) := by
    rw [Measure.map_prod_map _ _ hP0m measurable_id]
    rfl
  calc initMarg I N A0 hk (Measure.pi fun _ : Fin N => μ1) ρ0
      = ((nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0).restrict
          {u | ¬ Disc I.geom N A0 u.1}).map (fun u i => u.1 (Fin.castLE hk i)) := rfl
    _ ≤ (nuH I N (Measure.pi fun _ : Fin N => μ1) ρ0).map (fun u : UH N => fun (i : Fin k) => u.1 (Fin.castLE hk i)) :=
        Measure.map_mono Measure.restrict_le_self hPm
    _ = (((Measure.pi fun _ : Fin N => μ1).restrict {z | ∀ i, ‖(z i).1‖ ≤ ρ0}).prod
          (unifBall.prod unifBall)).map
          ((fun u : UH N => fun (i : Fin k) => u.1 (Fin.castLE hk i)) ∘
            (fun q : Config N × (Pos × Pos) => (thetaInit I N q.1 q.2.1 q.2.2, B0eff I.geom q.2.2))) := by
        rw [hnu, Measure.map_map hPm hΦm]
    _ ≤ ((Measure.pi fun _ : Fin N => μ1).prod (unifBall.prod unifBall)).map
          ((fun u : UH N => fun (i : Fin k) => u.1 (Fin.castLE hk i)) ∘
            (fun q : Config N × (Pos × Pos) => (thetaInit I N q.1 q.2.1 q.2.2, B0eff I.geom q.2.2))) :=
        Measure.map_mono (Measure.prod_mono Measure.restrict_le_self le_rfl) (hPm.comp hΦm)
    _ = (((Measure.pi fun _ : Fin N => μ1).prod (unifBall.prod unifBall)).map
          (fun q : Config N × (Pos × Pos) => ((fun (i : Fin k) => q.1 (Fin.castLE hk i)), q.2))).map
          (fun q : (Fin k → Phase) × (Pos × Pos) => thetaInit I k q.1 q.2.1 q.2.2) := by
        rw [Measure.map_map hGm hQm, hcomp]
    _ = (((Measure.pi fun _ : Fin N => μ1).map (fun z (i : Fin k) => z (Fin.castLE hk i))).prod
          ((unifBall.prod unifBall).map id)).map
          (fun q : (Fin k → Phase) × (Pos × Pos) => thetaInit I k q.1 q.2.1 q.2.2) := by
        rw [hQeq]
    _ = ((Measure.pi fun _ : Fin k => μ1).prod (unifBall.prod unifBall)).map
          (fun q : (Fin k → Phase) × (Pos × Pos) => thetaInit I k q.1 q.2.1 q.2.2) := by
        rw [pi_map_castLE μ1 hk, Measure.map_id]

/-- **Uniform density bound of the transformed law.** With `S = max(1, Λ, (vol B_1)^{-2})`, the law of the
transformed first `k` particles is at most `S^k dz`: on `ℝ³` the first particle is a probability and the
other `k - 1` particles contribute `Λ^{k-1}`, the marks contribute `(vol B_1)^{-2}`; on the torus `θ = id`
and `μ_1^{⊗k} ≤ Λ^k dz`. -/
theorem theta_law_le (I : Interaction) (Λ : ℝ) (hΛ : 0 ≤ Λ) : ∃ S : ℝ, 1 ≤ S ∧ ∀ (k : ℕ) [NeZero k] (μ1 : Measure Phase) [IsProbabilityMeasure μ1],
    μ1 ≤ ENNReal.ofReal Λ • volume →
    ((Measure.pi fun _ : Fin k => μ1).prod (unifBall.prod unifBall)).map (fun q => thetaInit I k q.1 q.2.1 q.2.2)
      ≤ ENNReal.ofReal (S ^ k) • volume := by
  set cB : ℝ := (volume (Metric.ball (0 : Pos) 1)).toReal with hcB_def
  have hvB : volume (Metric.ball (0 : Pos) 1) = ENNReal.ofReal cB :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hcB : 0 < cB := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  set S : ℝ := max 1 (max Λ (cB⁻¹ * cB⁻¹)) with hS
  have hS1 : 1 ≤ S := le_max_left _ _
  have hSΛ : Λ ≤ S := le_trans (le_max_left _ _) (le_max_right _ _)
  have hSK : cB⁻¹ * cB⁻¹ ≤ S := le_trans (le_max_right _ _) (le_max_right _ _)
  have hSpos : 0 ≤ S := by linarith
  have hinv : 0 ≤ cB⁻¹ := inv_nonneg.2 hcB.le
  refine ⟨S, hS1, fun k _ μ1 _ hμ => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := Nat.pos_of_neZero k; omega⟩
  have hK : (volume (Metric.ball (0 : Pos) 1))⁻¹ * (volume (Metric.ball (0 : Pos) 1))⁻¹ =
      ENNReal.ofReal (cB⁻¹ * cB⁻¹) := by
    rw [hvB, ← ENNReal.ofReal_inv_of_pos hcB, ← ENNReal.ofReal_mul hinv]
  have hKc : (volume (Metric.ball (0 : Pos) 1))⁻¹ * (volume (Metric.ball (0 : Pos) 1))⁻¹ *
      (ENNReal.ofReal Λ) ^ m ≤ ENNReal.ofReal (S ^ (m + 1)) := by
    rw [hK, ← ENNReal.ofReal_pow hΛ, ← ENNReal.ofReal_mul (mul_nonneg hinv hinv)]
    apply ENNReal.ofReal_le_ofReal
    calc cB⁻¹ * cB⁻¹ * Λ ^ m ≤ S * S ^ m :=
          mul_le_mul hSK (pow_le_pow_left₀ hΛ hSΛ m) (pow_nonneg hΛ m) hSpos
      _ = S ^ (m + 1) := (pow_succ' S m).symm
  by_cases hT : I.geom = .torus
  · rw [torus_law_eq_pi I hT (m + 1) μ1]
    refine le_smul_of_lintegral_le _ _ _ fun φ hφ => ?_
    have hpow : ENNReal.ofReal Λ ^ (m + 1) ≤ ENNReal.ofReal (S ^ (m + 1)) := by
      rw [← ENNReal.ofReal_pow hΛ]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hΛ hSΛ (m + 1))
    calc ∫⁻ x, φ x ∂(Measure.pi fun _ : Fin (m + 1) => μ1)
        ≤ ENNReal.ofReal Λ ^ (m + 1) * ∫⁻ x, φ x ∂(volume : Measure (Fin (m + 1) → Phase)) :=
          lintegral_pi_le_pow_phase μ1 _ ENNReal.ofReal_ne_top hμ (m + 1) φ hφ
      _ ≤ ENNReal.ofReal (S ^ (m + 1)) * ∫⁻ x, φ x ∂(volume : Measure (Fin (m + 1) → Phase)) :=
          mul_le_mul_of_nonneg_right hpow zero_le
  · refine map_le_smul_of_lintegral _ _ _ (measurable_thetaInit I (m + 1)) _ fun φ hφ => ?_
    refine le_trans (whole_lintegral_le I hT m μ1 _ ENNReal.ofReal_ne_top hμ φ hφ) ?_
    exact mul_le_mul_of_nonneg_right hKc zero_le

end VPFPChaos.Hierarchy

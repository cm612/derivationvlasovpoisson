module

public import VPFPChaos.Hierarchy.Stop
public import VPFPChaos.Infra.ODE.Antilip

/-!
# Density of the first `k` particles (blueprint B1, B2, `isRegProcess_eq_regSol`, `muK_measurable_coe`)

* `isRegProcess_eq_regSol`: the regularised process is the pathwise `regSol` (blueprint B1; the force is
  `forceKt Kt N`, the regularised force of `Infra/Dynkin/Glue.lean`; no `w 0 = 0` is needed since `regSol` subtracts
  the noise at time `0`).
* `nuH_fst_le`: the first marginal of `nuH` is `≤ C • volume` for `μ_N ≤ Λ • volume` (`C ≠ ⊤`). The proof uses the
  linear shear `Ψ(z,Y,B_0) = (θ(z,Y,B_0), x_1, B_0)` (bijective, so `|det|` is finite) and the box `B_{ρ0} × B_1 × B_1`.
* `muK_measurable_coe`: `t ↦ muK t s` is measurable (joint measurability of the frozen particles and the clock).

Main declarations: `isRegProcess_eq_regSol`, `nuH_fst_le`, `muK_measurable_coe`, `Aint_continuous_time`.
-/

@[expose] public section

namespace VPFPChaos.Hierarchy

open CoulombCutoff MeasureTheory ProbabilityTheory Metric Set Filter Topology VPFPChaos.Dynkin VPFPChaos
open scoped NNReal ENNReal
open Classical

variable (N : ℕ) [NeZero N]

/-- The first particle as an element of `Fin N`. -/
def i0 (N : ℕ) [NeZero N] : Fin N := ⟨0, Nat.pos_of_neZero N⟩


/-- The marks `(z, (Y, B_0))`. -/
abbrev EPh (N : ℕ) : Type := Config N × (Pos × Pos)

/-- The frame change `θ(z, Y, B_0)` of the whole space as a linear map of the marks. -/
noncomputable def thetaLin (q : EPh N) : Config N :=
  fun i => (((q.1 i).1 - (q.1 (i0 N)).1 + q.2.1), ((q.1 i).2 + q.2.2))

theorem thetaInit_eq_thetaLin (I : Interaction) (hT : I.geom ≠ .torus) (z : Config N) (Y B0 : Pos) :
    thetaInit I N z Y B0 = thetaLin N (z, (Y, B0)) := by
  unfold thetaInit thetaLin
  rw [if_neg hT, dif_pos (Nat.pos_of_neZero N)]
  rfl

noncomputable def PsiMap (q : EPh N) : EPh N := (thetaLin N q, ((q.1 (i0 N)).1, q.2.2))

noncomputable def PsiLin : EPh N →ₗ[ℝ] EPh N where
  toFun := PsiMap N
  map_add' a b := by
    refine Prod.ext (funext fun i => Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp [PsiMap, thetaLin] <;> abel
  map_smul' c a := by
    refine Prod.ext (funext fun i => Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
      simp [PsiMap, thetaLin, smul_sub, smul_add]

theorem PsiLin_ker : LinearMap.ker (PsiLin N) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro q hq
  have hq' : PsiMap N q = 0 := hq
  rw [PsiMap, Prod.mk_eq_zero] at hq'
  obtain ⟨hθ, hx⟩ := hq'
  rw [Prod.mk_eq_zero] at hx
  obtain ⟨hx0, hB⟩ := hx
  have h0 := congrFun hθ (i0 N)
  simp only [thetaLin, Pi.zero_apply, Prod.mk_eq_zero, sub_self, zero_add] at h0
  have hY : q.2.1 = 0 := h0.1
  have hi : ∀ i, (q.1 i).1 = 0 ∧ (q.1 i).2 = 0 := by
    intro i
    have h := congrFun hθ i
    simp only [thetaLin, Pi.zero_apply, Prod.mk_eq_zero, hx0, sub_zero, hB, add_zero, hY] at h
    exact h
  exact Prod.ext (funext fun i => Prod.ext (hi i).1 (hi i).2) (Prod.ext hY hB)

theorem PsiLin_det_ne : LinearMap.det (PsiLin N) ≠ 0 := by
  have hU : IsUnit (PsiLin N) := (LinearMap.isUnit_iff_ker_eq_bot _).2 (PsiLin_ker N)
  exact ((LinearMap.isUnit_iff_isUnit_det _).1 hU).ne_zero

theorem vol_PsiPreimage (s : Set (Config N)) (A B : Set Pos) :
    ((volume : Measure (Config N)).prod (volume : Measure (Pos × Pos)))
        (PsiLin N ⁻¹' (s ×ˢ (A ×ˢ B))) =
      ENNReal.ofReal |(LinearMap.det (PsiLin N))⁻¹| *
        ((volume : Measure (Config N)) s * ((volume : Measure Pos) A * (volume : Measure Pos) B)) := by
  have hC := config_volume_isAddHaarMeasure N
  have hP : (volume : Measure Pos).IsAddHaarMeasure := inferInstance
  have hPP : (volume : Measure (Pos × Pos)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hE : ((volume : Measure (Config N)).prod (volume : Measure (Pos × Pos))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [MeasureTheory.Measure.addHaar_preimage_linearMap _ (PsiLin_det_ne N)]
  congr 1
  rw [Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]

/-- The inclusion of the retained box into the preimage of a product box (first marginal, whole space). -/
theorem nuH_box_subset (I : Interaction) (hT : I.geom ≠ .torus) (ρ0 : ℝ) (s : Set (Config N)) :
    {q : EPh N | q.1 ∈ {z : Config N | ∀ i, ‖(z i).1‖ ≤ ρ0} ∧ q.2 ∈ ball (0 : Pos) 1 ×ˢ ball (0 : Pos) 1 ∧
        thetaInit I N q.1 q.2.1 q.2.2 ∈ s} ⊆
      PsiLin N ⁻¹' (s ×ˢ (closedBall (0 : Pos) ρ0 ×ˢ ball (0 : Pos) 1)) := by
  rintro ⟨z, Y, B0⟩ ⟨hz, ⟨hY, hB⟩, hs⟩
  simp only [Set.mem_preimage, PsiLin, PsiMap, LinearMap.coe_mk, AddHom.coe_mk, Set.mem_prod,
    mem_closedBall_zero_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [thetaInit_eq_thetaLin N I hT] at hs
    exact hs
  · exact hz (i0 N)
  · exact hB


theorem config_sigmaFinite (N : ℕ) : SigmaFinite (volume : Measure (Config N)) := by
  unfold Config
  exact MeasureTheory.Measure.pi.sigmaFinite _

/-- The law of the marks is dominated by a constant times the volume on the box `B_{ρ0} × B_1 × B_1`. -/
theorem marks_le_box (μN : Measure (Config N)) {Λ : ℝ} (hμ : μN ≤ ENNReal.ofReal Λ • volume) (ρ0 : ℝ) :
    (μN.restrict {z : Config N | ∀ i, ‖(z i).1‖ ≤ ρ0}).prod (unifBall.prod unifBall) ≤
      (ENNReal.ofReal Λ * ((volume (ball (0 : Pos) 1))⁻¹ * (volume (ball (0 : Pos) 1))⁻¹)) •
        ((volume : Measure (Config N)).prod (volume : Measure (Pos × Pos))).restrict
          ({z : Config N | ∀ i, ‖(z i).1‖ ≤ ρ0} ×ˢ (ball (0 : Pos) 1 ×ˢ ball (0 : Pos) 1)) := by
  set B := {z : Config N | ∀ i, ‖(z i).1‖ ≤ ρ0} with hB
  set T := ball (0 : Pos) 1 ×ˢ ball (0 : Pos) 1 with hT
  have hBm : MeasurableSet B := by
    have : B = ⋂ i, {z : Config N | ‖(z i).1‖ ≤ ρ0} := by
      ext z; simp [B]
    rw [this]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le ((continuous_norm.comp (continuous_fst.comp (continuous_apply i))).measurable)
        measurable_const
  have h1 : μN.restrict B ≤ ENNReal.ofReal Λ • (volume : Measure (Config N)).restrict B := by
    refine Measure.le_iff.2 fun A hA => ?_
    calc μN.restrict B A = μN (A ∩ B) := Measure.restrict_apply hA
      _ ≤ (ENNReal.ofReal Λ • (volume : Measure (Config N))) (A ∩ B) := Measure.le_iff'.1 hμ _
      _ = (ENNReal.ofReal Λ • (volume : Measure (Config N)).restrict B) A := by
        simp [Measure.smul_apply, Measure.restrict_apply hA]
  have h2 : (unifBall : Measure Pos).prod (unifBall : Measure Pos) =
      ((volume (ball (0 : Pos) 1))⁻¹ * (volume (ball (0 : Pos) 1))⁻¹) •
        ((volume : Measure Pos).restrict (ball (0 : Pos) 1)).prod
          ((volume : Measure Pos).restrict (ball (0 : Pos) 1)) := by
    unfold unifBall
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  have h3 : ((volume : Measure Pos).restrict (ball (0 : Pos) 1)).prod
      ((volume : Measure Pos).restrict (ball (0 : Pos) 1)) =
      ((volume : Measure (Pos × Pos))).restrict T := by
    rw [Measure.prod_restrict]
    rfl
  haveI : SigmaFinite (volume : Measure (Config N)) := config_sigmaFinite N
  calc (μN.restrict B).prod (unifBall.prod unifBall)
      = (μN.restrict B).prod (((volume (ball (0 : Pos) 1))⁻¹ * (volume (ball (0 : Pos) 1))⁻¹) •
          ((volume : Measure Pos).restrict (ball (0 : Pos) 1)).prod
            ((volume : Measure Pos).restrict (ball (0 : Pos) 1))) := by rw [h2]
    _ = ((volume (ball (0 : Pos) 1))⁻¹ * (volume (ball (0 : Pos) 1))⁻¹) •
          (μN.restrict B).prod (((volume : Measure Pos).restrict (ball (0 : Pos) 1)).prod
            ((volume : Measure Pos).restrict (ball (0 : Pos) 1))) := by
        rw [Measure.prod_smul_right]
    _ = ((volume (ball (0 : Pos) 1))⁻¹ * (volume (ball (0 : Pos) 1))⁻¹) •
          (μN.restrict B).prod (((volume : Measure (Pos × Pos))).restrict T) := by rw [h3]
    _ ≤ ((volume (ball (0 : Pos) 1))⁻¹ * (volume (ball (0 : Pos) 1))⁻¹) •
          (ENNReal.ofReal Λ • (volume : Measure (Config N)).restrict B).prod
            (((volume : Measure (Pos × Pos))).restrict T) := by
        gcongr
    _ = ((volume (ball (0 : Pos) 1))⁻¹ * (volume (ball (0 : Pos) 1))⁻¹ * ENNReal.ofReal Λ) •
          ((volume : Measure (Config N)).restrict B).prod
            (((volume : Measure (Pos × Pos))).restrict T) := by
        rw [Measure.prod_smul_left, smul_smul]
    _ = ((volume (ball (0 : Pos) 1))⁻¹ * (volume (ball (0 : Pos) 1))⁻¹ * ENNReal.ofReal Λ) •
          ((volume : Measure (Config N)).prod (volume : Measure (Pos × Pos))).restrict (B ×ˢ T) := by
        rw [Measure.prod_restrict]
    _ = (ENNReal.ofReal Λ * ((volume (ball (0 : Pos) 1))⁻¹ * (volume (ball (0 : Pos) 1))⁻¹)) •
          ((volume : Measure (Config N)).prod (volume : Measure (Pos × Pos))).restrict (B ×ˢ T) := by
        rw [mul_comm]


/-- Continuity of the linear frame change, hence measurability. -/
theorem continuous_thetaLin : Continuous (thetaLin N) := by
  unfold thetaLin
  fun_prop

/-- Abstract push-forward bound: if the preimage of `s` meets the box in volume `≤ D vol(s)`, the push-forward of the
marks measure is at most `(c_0 D) vol`. -/
theorem map_marks_le {Λ : ℝ} (μN : Measure (Config N)) (hμ : μN ≤ ENNReal.ofReal Λ • volume) (ρ0 : ℝ)
    (Θ : EPh N → Config N) (hΘ : Measurable Θ) (D : ℝ≥0∞)
    (hD : ∀ s : Set (Config N), MeasurableSet s →
      ((volume : Measure (Config N)).prod (volume : Measure (Pos × Pos)))
        (Θ ⁻¹' s ∩ ({z : Config N | ∀ i, ‖(z i).1‖ ≤ ρ0} ×ˢ (ball (0 : Pos) 1 ×ˢ ball (0 : Pos) 1))) ≤
        D * volume s) :
    ((μN.restrict {z : Config N | ∀ i, ‖(z i).1‖ ≤ ρ0}).prod (unifBall.prod unifBall)).map Θ ≤
      ((ENNReal.ofReal Λ * ((volume (ball (0 : Pos) 1))⁻¹ * (volume (ball (0 : Pos) 1))⁻¹)) * D) •
        (volume : Measure (Config N)) := by
  haveI := config_sigmaFinite N
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.map_apply hΘ hs, Measure.smul_apply, smul_eq_mul]
  have hK : MeasurableSet ({z : Config N | ∀ i, ‖(z i).1‖ ≤ ρ0} ×ˢ (ball (0 : Pos) 1 ×ˢ ball (0 : Pos) 1)) := by
    refine MeasurableSet.prod ?_ (measurableSet_ball.prod measurableSet_ball)
    have : {z : Config N | ∀ i, ‖(z i).1‖ ≤ ρ0} = ⋂ i, {z : Config N | ‖(z i).1‖ ≤ ρ0} := by
      ext z; simp
    rw [this]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le ((continuous_norm.comp (continuous_fst.comp (continuous_apply i))).measurable)
        measurable_const
  calc _ ≤ ((ENNReal.ofReal Λ * ((volume (ball (0 : Pos) 1))⁻¹ * (volume (ball (0 : Pos) 1))⁻¹)) •
          ((volume : Measure (Config N)).prod (volume : Measure (Pos × Pos))).restrict
            ({z : Config N | ∀ i, ‖(z i).1‖ ≤ ρ0} ×ˢ (ball (0 : Pos) 1 ×ˢ ball (0 : Pos) 1))) (Θ ⁻¹' s) :=
        Measure.le_iff'.1 (marks_le_box N μN hμ ρ0) _
    _ = (ENNReal.ofReal Λ * ((volume (ball (0 : Pos) 1))⁻¹ * (volume (ball (0 : Pos) 1))⁻¹)) *
          ((volume : Measure (Config N)).prod (volume : Measure (Pos × Pos)))
            (Θ ⁻¹' s ∩ ({z : Config N | ∀ i, ‖(z i).1‖ ≤ ρ0} ×ˢ (ball (0 : Pos) 1 ×ˢ ball (0 : Pos) 1))) := by
        rw [Measure.smul_apply, Measure.restrict_apply' hK, smul_eq_mul]
    _ ≤ (ENNReal.ofReal Λ * ((volume (ball (0 : Pos) 1))⁻¹ * (volume (ball (0 : Pos) 1))⁻¹)) * (D * volume s) :=
        mul_le_mul_of_nonneg_left (hD s hs) zero_le
    _ = _ := by ring

/-- **First marginal of `nuH`** (whole space): `≤ C vol` with `C ≠ ∞`. -/
theorem nuH_fst_le_whole (I : Interaction) (hT : I.geom ≠ .torus) (μN : Measure (Config N)) {Λ : ℝ}
    (hμ : μN ≤ ENNReal.ofReal Λ • volume) (ρ0 : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (nuH I N μN ρ0).map Prod.fst ≤ C • (volume : Measure (Config N)) := by
  haveI := config_sigmaFinite N
  have hΘeq : (fun q : EPh N => thetaInit I N q.1 q.2.1 q.2.2) = fun q => thetaLin N q := by
    funext q
    exact thetaInit_eq_thetaLin N I hT q.1 q.2.1 q.2.2
  have hΘ : Measurable (fun q : EPh N => thetaInit I N q.1 q.2.1 q.2.2) := by
    rw [hΘeq]; exact (continuous_thetaLin N).measurable
  have hB0 : Measurable (fun q : EPh N => B0eff I.geom q.2.2) := by
    unfold B0eff
    by_cases h : I.geom = .torus
    · simp only [h, if_true]; exact measurable_const
    · simp only [h, if_false]; exact (measurable_snd.comp measurable_snd)
  have hmap : (nuH I N μN ρ0).map Prod.fst =
      (((μN.restrict {z : Config N | ∀ i, ‖(z i).1‖ ≤ ρ0}).prod (unifBall.prod unifBall)).map
        (fun q : EPh N => thetaInit I N q.1 q.2.1 q.2.2)) := by
    unfold nuH
    rw [Measure.map_map measurable_fst (hΘ.prodMk hB0)]
    rfl
  refine ⟨(ENNReal.ofReal Λ * ((volume (ball (0 : Pos) 1))⁻¹ * (volume (ball (0 : Pos) 1))⁻¹)) *
    (ENNReal.ofReal |(LinearMap.det (PsiLin N))⁻¹| *
      (volume (closedBall (0 : Pos) ρ0) * volume (ball (0 : Pos) 1))), ?_, ?_⟩
  · refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (measure_ball_pos _ _ one_pos).ne')
        (ENNReal.inv_ne_top.2 (measure_ball_pos _ _ one_pos).ne'))) ?_
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_ball_lt_top.ne)
  · rw [hmap]
    refine le_trans (map_marks_le N μN hμ ρ0 _ hΘ
      (ENNReal.ofReal |(LinearMap.det (PsiLin N))⁻¹| * (volume (closedBall (0 : Pos) ρ0) * volume (ball (0 : Pos) 1)))
      (fun s hs => ?_)) le_rfl
    have hsub : ((fun q : EPh N => thetaInit I N q.1 q.2.1 q.2.2) ⁻¹' s ∩
        ({z : Config N | ∀ i, ‖(z i).1‖ ≤ ρ0} ×ˢ (ball (0 : Pos) 1 ×ˢ ball (0 : Pos) 1))) ⊆
        PsiLin N ⁻¹' (s ×ˢ (closedBall (0 : Pos) ρ0 ×ˢ ball (0 : Pos) 1)) :=
      fun q hq => nuH_box_subset N I hT ρ0 s ⟨hq.2.1, hq.2.2, hq.1⟩
    refine (measure_mono hsub).trans ?_
    rw [vol_PsiPreimage]
    exact le_of_eq (by ring)


/-- **First marginal of `nuH`** (torus: the frame change is the identity). -/
theorem nuH_fst_le_torus (I : Interaction) (hT : I.geom = .torus) (μN : Measure (Config N)) {Λ : ℝ}
    (hμ : μN ≤ ENNReal.ofReal Λ • volume) (ρ0 : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (nuH I N μN ρ0).map Prod.fst ≤ C • (volume : Measure (Config N)) := by
  haveI := config_sigmaFinite N
  have hΘeq : (fun q : EPh N => thetaInit I N q.1 q.2.1 q.2.2) = fun q => q.1 := by
    funext q
    unfold thetaInit
    rw [if_pos hT]
  have hΘ : Measurable (fun q : EPh N => thetaInit I N q.1 q.2.1 q.2.2) := by
    rw [hΘeq]; exact measurable_fst
  have hB0 : Measurable (fun q : EPh N => B0eff I.geom q.2.2) := by
    unfold B0eff
    simp only [hT, if_true]
    exact measurable_const
  have hmap : (nuH I N μN ρ0).map Prod.fst =
      (((μN.restrict {z : Config N | ∀ i, ‖(z i).1‖ ≤ ρ0}).prod (unifBall.prod unifBall)).map
        (fun q : EPh N => thetaInit I N q.1 q.2.1 q.2.2)) := by
    unfold nuH
    rw [Measure.map_map measurable_fst (hΘ.prodMk hB0)]
    rfl
  refine ⟨(ENNReal.ofReal Λ * ((volume (ball (0 : Pos) 1))⁻¹ * (volume (ball (0 : Pos) 1))⁻¹)) *
    (volume (ball (0 : Pos) 1) * volume (ball (0 : Pos) 1)), ?_, ?_⟩
  · refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (measure_ball_pos _ _ one_pos).ne')
        (ENNReal.inv_ne_top.2 (measure_ball_pos _ _ one_pos).ne'))) ?_
    exact ENNReal.mul_ne_top measure_ball_lt_top.ne measure_ball_lt_top.ne
  · rw [hmap]
    refine le_trans (map_marks_le N μN hμ ρ0 _ hΘ
      (volume (ball (0 : Pos) 1) * volume (ball (0 : Pos) 1)) (fun s hs => ?_)) le_rfl
    have hsub : ((fun q : EPh N => thetaInit I N q.1 q.2.1 q.2.2) ⁻¹' s ∩
        ({z : Config N | ∀ i, ‖(z i).1‖ ≤ ρ0} ×ˢ (ball (0 : Pos) 1 ×ˢ ball (0 : Pos) 1))) ⊆
        s ×ˢ (ball (0 : Pos) 1 ×ˢ ball (0 : Pos) 1) :=
      fun q hq => ⟨by simpa [hΘeq] using hq.1, hq.2.2⟩
    refine (measure_mono hsub).trans (le_of_eq ?_)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
    ring

/-- **First marginal of `nuH`**, both geometries: `≤ C vol` with `C ≠ ∞`, for `μ_N ≤ Λ vol`. -/
theorem nuH_fst_le (I : Interaction) (μN : Measure (Config N)) {Λ : ℝ}
    (hμ : μN ≤ ENNReal.ofReal Λ • volume) (ρ0 : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (nuH I N μN ρ0).map Prod.fst ≤ C • (volume : Measure (Config N)) := by
  by_cases hT : I.geom = .torus
  · exact nuH_fst_le_torus N I hT μN hμ ρ0
  · exact nuH_fst_le_whole N I hT μN hμ ρ0


theorem isRegProcess_eq_regSol {I : Interaction} {ρ : ℝ} {Kt : Pos → Pos} (hK : RegKernel I ρ Kt)
    {U' : Type} [MeasurableSpace U'] (z0 : U' → Config N) (ν' : Measure U') (W' : Measure C(ℝ≥0, Pos))
    (Zr : ℝ≥0 → Samp U' N → Config N) (h : IsRegProcess Kt z0 I.σ ν' W' Zr) :
    ∀ᵐ p ∂(Pr ν' W'), ∀ t : ℝ≥0,
      Zr t p = regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) (t : ℝ) := by
  obtain ⟨L, hL⟩ := forceKt_lipschitz hK N
  filter_upwards [h.position, h.velocity] with p hpos hvel
  intro t
  set c := Real.sqrt (2 * I.σ) with hc
  have hZc : Continuous fun s : ℝ => Zr s.toNNReal p :=
    (h.cont p).comp continuous_real_toNNReal
  have hfc : ∀ i, Continuous fun s : ℝ => (Zr s.toNNReal p i).2 := fun i =>
    ((continuous_apply i).comp hZc).snd
  have hgc : ∀ i, Continuous fun s : ℝ => forceKt Kt N (Zr s.toNNReal p) i := fun i =>
    (continuous_apply i).comp (hL.continuous.comp hZc)
  let Ξ : ℝ → Config N := fun s i => ((z0 p.1 i).1 + ∫ u in (0 : ℝ)..s, (Zr u.toNNReal p i).2,
    (z0 p.1 i).2 + ∫ u in (0 : ℝ)..s, forceKt Kt N (Zr u.toNNReal p) i)
  have hΞd : ∀ s : ℝ, HasDerivAt Ξ (fun i => ((Zr s.toNNReal p i).2, forceKt Kt N (Zr s.toNNReal p) i)) s := by
    intro s
    rw [hasDerivAt_pi]
    intro i
    exact (((hfc i).integral_hasStrictDerivAt 0 s).hasDerivAt.const_add _).prodMk
      ((hgc i).integral_hasStrictDerivAt 0 s |>.hasDerivAt.const_add _)
  have hΞc : Continuous Ξ := continuous_iff_continuousAt.2 fun s => (hΞd s).continuousAt
  have hst : Zr 0 p = z0 p.1 := h.start p
  have hΞ0 : Ξ 0 = z0 p.1 := by
    funext i
    simp [Ξ]
  -- positions and velocities of the process along `Ξ`, for real times `s ≥ 0`
  have hXΞ : ∀ s : ℝ, 0 ≤ s → ∀ i, (Zr s.toNNReal p i).1 = (Ξ s i).1 := by
    intro s hs i
    have h1 := hpos s.toNNReal i
    rw [Real.coe_toNNReal s hs, hst] at h1
    rw [h1]
  have hVΞ : ∀ s : ℝ, 0 ≤ s → ∀ i, (Zr s.toNNReal p i).2 = (Ξ s i).2 + noiseInc c p.2 s i := by
    intro s hs i
    have h1 := hvel s.toNNReal i
    rw [Real.coe_toNNReal s hs, hst] at h1
    rw [h1]
    simp only [Ξ, noiseInc, noiseAt, Real.toNNReal_zero]
  have hcmp := dist_le_of_trajectories_ODE (v := regField c (forceKt Kt N) p.2) (K := 1 + L)
    (f := Ξ) (g := solODE c (forceKt Kt N) p.2 (z0 p.1)) (a := 0) (b := (t : ℝ)) (δ := 0)
    (fun s => regField_lipschitz hL c p.2 s) hΞc.continuousOn
    (fun s hs => by
      refine (hΞd s).hasDerivWithinAt.congr_deriv ?_
      funext i
      have hF : forceKt Kt N (Ξ s) = forceKt Kt N (Zr s.toNNReal p) :=
        forceKt_congr_pos Kt N (fun j => (hXΞ s hs.1 j).symm)
      show _ = ((Ξ s i).2 + noiseInc c p.2 s i, forceKt Kt N (Ξ s) i)
      rw [← hVΞ s hs.1 i, hF])
    (solODE_continuous hL c p.2 (z0 p.1)).continuousOn
    (fun s _ => ((solODE_spec hL c p.2 (z0 p.1)).2 s).hasDerivWithinAt)
    (le_of_eq (by
      rw [(solODE_spec hL c p.2 (z0 p.1)).1, hΞ0, dist_self]))
  have heq : Ξ (t : ℝ) = solODE c (forceKt Kt N) p.2 (z0 p.1) (t : ℝ) := by
    have := hcmp t ⟨NNReal.coe_nonneg t, le_rfl⟩
    simpa using this
  have hXt := hXΞ t (NNReal.coe_nonneg t)
  have hVt := hVΞ t (NNReal.coe_nonneg t)
  rw [Real.toNNReal_coe] at hXt hVt
  funext i
  refine Prod.ext ?_ ?_
  · show (Zr t p i).1 = (solODE c (forceKt Kt N) p.2 (z0 p.1) (t : ℝ) i).1
    rw [hXt i, heq]
  · show (Zr t p i).2 = (solODE c (forceKt Kt N) p.2 (z0 p.1) (t : ℝ) i).2 + noiseInc c p.2 (t : ℝ) i
    rw [hVt i, heq]


/-- The clock integral is continuous in time (the integrand is bounded and measurable, `Cs ≥ 0`). -/
theorem Aint_continuous_time (ε A0 A M Cs : ℝ) (hCs : 0 ≤ Cs) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (hZc : ∀ p, Continuous fun t => Zr t p)
    (p : Samp (UH N) N) :
    Continuous fun t : ℝ≥0 => Aint N ε A0 A M Cs G Zr t p := by
  set g : ℝ → ℝ := fun u => if live (zeta1 N ε A0 A M G Zr p) u then cW N Cs G Zr u.toNNReal p else 0
    with hg
  have hcap : 0 ≤ Cs * (N : ℝ) ^ 2 * Lg N := by
    have : (0 : ℝ) ≤ Lg N := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
    positivity
  have hgm : Measurable g := by
    have hcW : Measurable fun u : ℝ => cW N Cs G Zr u.toNNReal p := by
      have hZu : Measurable fun u : ℝ => Zr u.toNNReal p :=
        ((hZc p).comp continuous_real_toNNReal).measurable
      exact ((measurable_Wk N G Cs).comp hZu).min measurable_const
    have hset : MeasurableSet {u : ℝ | live (zeta1 N ε A0 A M G Zr p) u} :=
      measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal) measurable_const
    exact Measurable.ite hset hcW measurable_const
  have hB : ∀ u, ‖g u‖ ≤ Cs * (N : ℝ) ^ 2 * Lg N := by
    intro u
    simp only [hg]
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact min_le_right _ _
      · exact le_min (Wk_nonneg N G Cs hCs _) hcap
    · simpa using hcap
  have hint : ∀ a b : ℝ, IntervalIntegrable g volume a b := by
    intro a b
    rcases le_total a b with h | h
    · exact intervalIntegrable_of_bdd' hgm h (fun u _ => hB u)
    · exact (intervalIntegrable_of_bdd' hgm h (fun u _ => hB u)).symm
  have hprim := intervalIntegral.continuous_primitive hint 0
  have heq : (fun t : ℝ≥0 => Aint N ε A0 A M Cs G Zr t p) =
      fun t : ℝ≥0 => ∫ u in (0 : ℝ)..(t : ℝ), g u := rfl
  rw [heq]
  exact hprim.comp NNReal.continuous_coe


/-- **Measurability in time** (blueprint `muK_measurable_coe`): `t ↦ muK t s` is measurable. -/
theorem muK_measurable_coe (ε A0 A M Cs : ℝ) (hCs : 0 ≤ Cs) (G : Geometry) {ν : Measure (UH N)} [SFinite ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} (hZc : ∀ p, Continuous fun t => Zr t p)
    (hZa : ∀ t, Measurable[filt t] (Zr t)) {k : ℕ} (hk : k ≤ N) {s : Set (Fin k → Phase)}
    (hs : MeasurableSet s) :
    Measurable fun t : ℝ≥0 => muK N ε A0 A M Cs G ν W Zr hk t s := by
  haveI := hW.isProbabilityMeasure
  have hZa' : ∀ t, Measurable (Zr t) := fun t => (hZa t).mono (filt_le t) le_rfl
  have hstop : IsStopTime (zeta1 N ε A0 A M G Zr) := isStopTime_zeta1 N ε A0 A M G Zr hZc hZa
  have hζm : Measurable (zeta1 N ε A0 A M G Zr) := measurable_stopTime' hstop
  have hstopT : Measurable fun q : ℝ≥0 × Samp (UH N) N => stopT (zeta1 N ε A0 A M G Zr q.2) q.1 :=
    (ENNReal.measurable_toNNReal.comp
      ((measurable_coe_nnreal_ennreal.comp measurable_fst).min (hζm.comp measurable_snd)))
  have hZj : Measurable fun q : ℝ≥0 × Samp (UH N) N => Zr q.1 q.2 := measurable_zr_joint N Zr hZc hZa
  have hZkj : Measurable fun q : ℝ≥0 × Samp (UH N) N => Zk N ε A0 A M G Zr hk q.1 q.2 := by
    refine measurable_pi_iff.2 fun i => ?_
    have h1 : Measurable fun q : ℝ≥0 × Samp (UH N) N =>
        Zr (stopT (zeta1 N ε A0 A M G Zr q.2) q.1) q.2 :=
      hZj.comp (hstopT.prodMk measurable_snd)
    exact (measurable_pi_apply (Fin.castLE hk i)).comp h1
  have hAint : Measurable fun q : ℝ≥0 × Samp (UH N) N => Aint N ε A0 A M Cs G Zr q.1 q.2 :=
    measurable_uncurry_of_continuous_of_measurable
      (fun p => Aint_continuous_time N ε A0 A M Cs hCs G Zr hZc p)
      (fun t => (Aint_adapted N ε A0 A M Cs G Zr hZc hZa hstop t).mono (filt_le t) le_rfl)
  set S : Set (ℝ≥0 × Samp (UH N) N) := (fun q : ℝ≥0 × Samp (UH N) N => Zk N ε A0 A M G Zr hk q.1 q.2) ⁻¹' s
    with hS
  have hSm : MeasurableSet S := hZkj hs
  set g : ℝ≥0 × Samp (UH N) N → ℝ≥0∞ := fun q =>
      ENNReal.ofReal (if (q.1 : ℝ≥0∞) < zeta1 N ε A0 A M G Zr q.2
        then Real.exp (-Aint N ε A0 A M Cs G Zr q.1 q.2) else 0) with hg
  have hgm : Measurable g := by
    refine ENNReal.measurable_ofReal.comp (Measurable.ite ?_ ?_ measurable_const)
    · exact measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst) (hζm.comp measurable_snd)
    · exact Real.continuous_exp.measurable.comp hAint.neg
  set F : ℝ≥0 × Samp (UH N) N → ℝ≥0∞ := S.indicator g with hF
  have hFm : Measurable F := hgm.indicator hSm
  have hmuK : ∀ t : ℝ≥0, muK N ε A0 A M Cs G ν W Zr hk t s = ∫⁻ p, F (t, p) ∂(Pr ν W) := by
    intro t
    have hZt : Measurable (fun p : Samp (UH N) N => Zk N ε A0 A M G Zr hk t p) :=
      Measurable.of_uncurry_left (f := fun (t' : ℝ≥0) (p : Samp (UH N) N) => Zk N ε A0 A M G Zr hk t' p)
        (x := t) hZkj
    have hSt : MeasurableSet ((fun p : Samp (UH N) N => Zk N ε A0 A M G Zr hk t p) ⁻¹' s) := hZt hs
    rw [muK, survMeasure, Measure.map_apply hZt hs, withDensity_apply _ hSt, ← lintegral_indicator hSt]
    refine lintegral_congr fun p => ?_
    simp only [hF, hS, hg, Set.indicator, Set.mem_preimage]
  have hfin : Measurable fun t : ℝ≥0 => ∫⁻ p, F (t, p) ∂(Pr ν W) :=
    hFm.lintegral_prod_right'
  simpa only [hmuK] using hfin


/-- Volume of a cylinder: the first `k` coordinates lie in `s`, the others in `B`. -/
theorem volume_marg_box {k : ℕ} (hk : k ≤ N) (s : Set (Fin k → Phase))
    (B : Set Phase) :
    (volume : Measure (Fin N → Phase))
      {z | (fun i : Fin k => z (Fin.castLE hk i)) ∈ s ∧ ∀ i : Fin N, k ≤ i.val → z i ∈ B}
      = volume s * volume B ^ (N - k) := by
  set e : Fin k ⊕ Fin (N - k) ≃ Fin N := finSumFinEquiv.trans (finCongr (by omega)) with he
  have he_inl : ∀ i : Fin k, e (Sum.inl i) = Fin.castLE hk i := by
    intro i; ext; simp [he]
  have he_inr : ∀ j : Fin (N - k), (e (Sum.inr j)).val = k + j.val := by
    intro j; simp [he]
  have h1 := measurePreserving_piCongrLeft (fun _ : Fin N => (volume : Measure Phase)) e
  have h2 := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin k ⊕ Fin (N - k) => Phase) (fun _ => (volume : Measure Phase))
  set E : Set ((Fin k → Phase) × (Fin (N - k) → Phase)) :=
    s ×ˢ (Set.univ.pi fun _ : Fin (N - k) => B) with hE
  have hset : (MeasurableEquiv.piCongrLeft (fun _ : Fin N => Phase) e) ⁻¹'
      {z : Fin N → Phase | (fun i : Fin k => z (Fin.castLE hk i)) ∈ s ∧ ∀ i : Fin N, k ≤ i.val → z i ∈ B}
      = (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (N - k) => Phase)) ⁻¹' E := by
    ext w
    simp only [mem_preimage, mem_setOf_eq, hE, mem_prod, Set.mem_pi, mem_univ, forall_const]
    have hpl : ∀ a, (MeasurableEquiv.piCongrLeft (fun _ : Fin N => Phase) e) w (e a) = w a := fun a =>
      Equiv.piCongrLeft_apply_apply (P := fun _ => Phase) e w a
    have hcast : (fun i : Fin k => (MeasurableEquiv.piCongrLeft (fun _ : Fin N => Phase) e) w (Fin.castLE hk i))
        = fun i => w (Sum.inl i) := by
      funext i; rw [← he_inl i, hpl]
    have hsum : ((MeasurableEquiv.sumPiEquivProdPi fun _ : Fin k ⊕ Fin (N - k) => Phase) w).1
        = fun i => w (Sum.inl i) := rfl
    have hsum2 : ((MeasurableEquiv.sumPiEquivProdPi fun _ : Fin k ⊕ Fin (N - k) => Phase) w).2
        = fun j => w (Sum.inr j) := rfl
    rw [hcast, hsum, hsum2]
    constructor
    · rintro ⟨h1', h2'⟩
      refine ⟨h1', fun j => ?_⟩
      have := h2' (e (Sum.inr j)) (by rw [he_inr]; omega)
      rwa [hpl] at this
    · rintro ⟨h1', h2'⟩
      refine ⟨h1', fun i hi => ?_⟩
      have hij : e (Sum.inr (⟨i.val - k, by omega⟩ : Fin (N - k))) = i :=
        Fin.ext (by rw [he_inr]; simp only; omega)
      rw [← hij, hpl]
      exact h2' _
  rw [show (volume : Measure (Fin N → Phase)) = Measure.pi fun _ : Fin N => (volume : Measure Phase) from rfl]
  haveI : ∀ n : ℕ, SigmaFinite (Measure.pi fun _ : Fin n => (volume : Measure Phase)) :=
    fun n => Measure.pi.sigmaFinite _
  rw [← h1.measure_preimage_equiv, hset, h2.measure_preimage_equiv, hE, Measure.prod_prod,
    Measure.pi_pi]
  simp [Finset.prod_const]
  rfl

/-- Joint continuity of the regularised flow in `(w, z_0)` at a fixed time in `[0, T]`. -/
theorem regSol_cont_time {L : ℝ≥0} {F : Config N → Fin N → Pos} (hF : LipschitzWith L F)
    (c : ℝ) {T : ℝ} (hT : 0 ≤ T) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    Continuous fun p : Config N × (Fin N → C(ℝ≥0, Pos)) => regSol c F p.2 p.1 t :=
  (continuous_eval_const (⟨t, ht⟩ : Icc (0 : ℝ) T)).comp (regPath_continuous hF c hT)

/-- **N-particle density bound.** If the first marginal of `ν` is `≤ C • vol`, then the law of
`Zr t` is `≤ C Cv • vol` uniformly for `t ≤ T`. -/
theorem Pr_regSol_le {ρ : ℝ} {I : Interaction} {Kt : Pos → Pos} (hK : RegKernel I ρ Kt)
    {ν : Measure (UH N)} [SFinite ν] {W : Measure C(ℝ≥0, Pos)} [IsProbabilityMeasure W]
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hfst : ν.map Prod.fst ≤ C • (volume : Measure (Config N)))
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ t : ℝ≥0, (t : ℝ) ≤ T → ∀ A : Set (Config N), MeasurableSet A →
      (Pr ν W : Measure (Samp (UH N) N)) ((fun p => Zr t p) ⁻¹' A) ≤ D * volume A := by
  obtain ⟨L, hL⟩ := forceKt_lipschitz hK N
  obtain ⟨Cv, hCv, hcv⟩ := regSol_preimage_volume_le_uniform hL (Real.sqrt (2 * I.σ)) T
  refine ⟨C * Cv, ENNReal.mul_ne_top hC hCv, fun t htT A hA => ?_⟩
  have ht : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨NNReal.coe_nonneg t, htT⟩
  set G : Samp (UH N) N → Config N := fun p => regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 p.1.1 (t : ℝ)
    with hG
  have hGc : Continuous G :=
    (regSol_cont_time N hL (Real.sqrt (2 * I.σ)) hT (t : ℝ) ht).comp
      (((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have hGm : Measurable G := hGc.measurable
  have hae : (fun p => Zr t p) ⁻¹' A ≤ᵐ[(Pr ν W : Measure (Samp (UH N) N))] G ⁻¹' A := by
    filter_upwards [isRegProcess_eq_regSol N hK (fun u : UH N => u.1) ν W Zr hZ] with p hp
    intro hmem
    have hGp : G p = Zr t p := (hp t).symm
    show G p ∈ A
    rw [hGp]
    exact hmem
  refine le_trans (measure_mono_ae hae) ?_
  rw [show (Pr ν W : Measure (Samp (UH N) N)) = ν.prod (Measure.pi fun _ : Fin N => W) from rfl]
  rw [Measure.prod_apply_symm (hGm hA)]
  have hslice : ∀ w : Fin N → C(ℝ≥0, Pos),
      ν ((fun u : UH N => (u, w)) ⁻¹' (G ⁻¹' A)) ≤ C * (Cv * volume A) := by
    intro w
    set f : Config N → Config N := fun z0 => regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) w z0 (t : ℝ)
      with hf
    have hset' : (fun u : UH N => (u, w)) ⁻¹' (G ⁻¹' A) = Prod.fst ⁻¹' (f ⁻¹' A) := rfl
    rw [hset']
    calc ν (Prod.fst ⁻¹' (f ⁻¹' A)) ≤ ν.map Prod.fst (f ⁻¹' A) :=
          Measure.le_map_apply measurable_fst.aemeasurable _
      _ ≤ (C • (volume : Measure (Config N))) (f ⁻¹' A) := Measure.le_iff'.1 hfst _
      _ = C * volume (f ⁻¹' A) := by rw [Measure.smul_apply, smul_eq_mul]
      _ ≤ C * (Cv * volume A) := by
          gcongr
          exact hcv w (t : ℝ) ht A hA
  calc ∫⁻ w, ν ((fun u : UH N => (u, w)) ⁻¹' (G ⁻¹' A)) ∂(Measure.pi fun _ : Fin N => W)
      ≤ ∫⁻ _w, C * (Cv * volume A) ∂(Measure.pi fun _ : Fin N => W) := lintegral_mono hslice
    _ = C * Cv * volume A := by
      rw [lintegral_const, measure_univ, mul_one, mul_assoc]

/-- The initial positions of `nuH` are bounded by `2|ρ_0| + 1`, almost surely. -/
theorem nuH_pos_ae (I : Interaction) (N : ℕ) [NeZero N] (μN : Measure (Config N)) (ρ0 : ℝ) :
    ∀ᵐ u ∂(nuH I N μN ρ0), ∀ i, ‖(u.1 i).1‖ ≤ 2 * |ρ0| + 1 := by
  set B : Set (Config N) := {z | ∀ i, ‖(z i).1‖ ≤ ρ0} with hBdef
  have hB : MeasurableSet B := by
    have : B = ⋂ i : Fin N, {z : Config N | ‖(z i).1‖ ≤ ρ0} := by ext z; simp [hBdef]
    rw [this]
    refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
    exact (measurable_fst.comp (measurable_pi_apply i)).norm
  haveI : IsFiniteMeasure (unifBall : Measure Pos) := by
    constructor
    unfold unifBall
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (measure_ball_pos volume (0 : Pos) one_pos))
      measure_ball_lt_top
  have hball : ∀ᵐ b ∂(unifBall : Measure Pos), b ∈ Metric.ball (0 : Pos) 1 := by
    rw [MeasureTheory.ae_iff]
    have hset : {a : Pos | ¬ a ∈ Metric.ball (0 : Pos) 1} = (Metric.ball (0 : Pos) 1)ᶜ := rfl
    unfold unifBall
    rw [hset, Measure.smul_apply, Measure.restrict_apply measurableSet_ball.compl,
      Set.compl_inter_self, measure_empty, smul_zero]
  have hbad : ((μN.restrict B).prod ((unifBall : Measure Pos).prod (unifBall : Measure Pos)))
      {q | ¬ (q.1 ∈ B ∧ q.2.1 ∈ Metric.ball (0 : Pos) 1)} = 0 := by
    have hsub : {q : Config N × (Pos × Pos) | ¬ (q.1 ∈ B ∧ q.2.1 ∈ Metric.ball (0 : Pos) 1)} ⊆
        (Bᶜ ×ˢ (Set.univ : Set (Pos × Pos))) ∪
          (Set.univ ×ˢ ((Metric.ball (0 : Pos) 1)ᶜ ×ˢ (Set.univ : Set Pos))) := by
      intro q hq
      by_cases h1 : q.1 ∈ B
      · right
        have h2 : q.2.1 ∉ Metric.ball (0 : Pos) 1 := fun h => hq ⟨h1, h⟩
        exact ⟨trivial, ⟨h2, trivial⟩⟩
      · left; exact ⟨h1, trivial⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, Measure.restrict_apply hB.compl]
      have : Bᶜ ∩ B = ∅ := by ext z; simp
      rw [this, measure_empty, zero_mul]
    · rw [Measure.prod_prod, Measure.prod_prod]
      have h0 : (unifBall : Measure Pos) ((Metric.ball (0 : Pos) 1)ᶜ) = 0 :=
        MeasureTheory.ae_iff.1 hball
      rw [h0, zero_mul, mul_zero]
  have hprod := MeasureTheory.ae_iff.2 hbad
  have hF : Measurable (fun q : Config N × (Pos × Pos) =>
      (thetaInit I N q.1 q.2.1 q.2.2, B0eff I.geom q.2.2)) :=
    (measurable_thetaInit I N).prodMk ((measurable_B0eff I.geom).comp (measurable_snd.comp measurable_snd))
  have hmeas : MeasurableSet {u : UH N | ∀ i, ‖(u.1 i).1‖ ≤ 2 * |ρ0| + 1} := by
    have : {u : UH N | ∀ i, ‖(u.1 i).1‖ ≤ 2 * |ρ0| + 1} =
        ⋂ i : Fin N, {u : UH N | ‖(u.1 i).1‖ ≤ 2 * |ρ0| + 1} := by ext u; simp
    rw [this]
    refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
    exact (measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).norm
  unfold nuH
  refine (ae_map_iff hF.aemeasurable hmeas).2 ?_
  filter_upwards [hprod] with q hq
  have hq1 : ∀ i, ‖(q.1 i).1‖ ≤ ρ0 := hq.1
  have hq2 : ‖q.2.1‖ < 1 := mem_ball_zero_iff.1 hq.2
  intro i
  by_cases hT : I.geom = .torus
  · have hθ : thetaInit I N q.1 q.2.1 q.2.2 = q.1 := by
      unfold thetaInit; rw [if_pos hT]
    show ‖((thetaInit I N q.1 q.2.1 q.2.2) i).1‖ ≤ 2 * |ρ0| + 1
    rw [hθ]
    have h3 := hq1 i
    have h5 := le_abs_self ρ0
    have h6 := abs_nonneg ρ0
    linarith
  · have hθ : thetaInit I N q.1 q.2.1 q.2.2 = thetaLin N (q.1, (q.2.1, q.2.2)) :=
      thetaInit_eq_thetaLin N I hT q.1 q.2.1 q.2.2
    show ‖((thetaInit I N q.1 q.2.1 q.2.2) i).1‖ ≤ 2 * |ρ0| + 1
    rw [hθ]
    show ‖(q.1 i).1 - (q.1 (i0 N)).1 + q.2.1‖ ≤ 2 * |ρ0| + 1
    have h1 := norm_add_le ((q.1 i).1 - (q.1 (i0 N)).1) q.2.1
    have h2 := norm_sub_le (q.1 i).1 (q.1 (i0 N)).1
    have h3 := hq1 i
    have h4 := hq1 (i0 N)
    have h5 := le_abs_self ρ0
    have h6 := abs_nonneg ρ0
    linarith

/-- The clock integral is nonnegative when `Cs ≥ 0`. -/
theorem Aint_nonneg (ε A0 A M Cs : ℝ) (hCs : 0 ≤ Cs) (G : Geometry)
    (Zr : ℝ≥0 → Samp (UH N) N → Config N) (t : ℝ≥0) (p : Samp (UH N) N) :
    0 ≤ Aint N ε A0 A M Cs G Zr t p := by
  have hL : (0 : ℝ) ≤ Lg N := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
  unfold Aint
  refine intervalIntegral.integral_nonneg (by positivity) fun u _ => ?_
  split_ifs
  · exact le_min (Wk_nonneg N G Cs hCs _) (by positivity)
  · exact le_refl 0

/-- The box `B(ρ_0, M, T)` of positions and velocities that the particles stay in before `ζ`. -/
noncomputable def boxSet (ρ0 M T : ℝ) : Set Phase :=
  Metric.closedBall (0 : Pos) (2 * |ρ0| + 1 + T * (|M| * Real.sqrt (Lg N) + 1)) ×ˢ
    Metric.closedBall (0 : Pos) (|M| * Real.sqrt (Lg N) + 1)

/-- The cylinder: the first `k` particles lie in `s`, all particles with index `≥ k` lie in `B`. -/
def cylSet {k : ℕ} (hk : k ≤ N) (s : Set (Fin k → Phase)) (B : Set Phase) : Set (Config N) :=
  {z | (fun i : Fin k => z (Fin.castLE hk i)) ∈ s ∧ ∀ i : Fin N, k ≤ i.val → z i ∈ B}

theorem measurableSet_cylSet {k : ℕ} (hk : k ≤ N) {s : Set (Fin k → Phase)} (hs : MeasurableSet s)
    {B : Set Phase} (hB : MeasurableSet B) : MeasurableSet (cylSet N hk s B) := by
  have h1 : MeasurableSet {z : Config N | (fun i : Fin k => z (Fin.castLE hk i)) ∈ s} :=
    hs.preimage (measurable_pi_iff.2 fun i => measurable_pi_apply _)
  have h2 : MeasurableSet {z : Config N | ∀ i : Fin N, k ≤ i.val → z i ∈ B} := by
    have : {z : Config N | ∀ i : Fin N, k ≤ i.val → z i ∈ B} =
        ⋂ i : Fin N, ⋂ (_ : k ≤ i.val), (fun z : Config N => z i) ⁻¹' B := by
      ext z; simp
    rw [this]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (measurable_pi_apply i) hB
  exact h1.inter h2

theorem Zk_measurable {ε A0 A M : ℝ} {G : Geometry} {Zr : ℝ≥0 → Samp (UH N) N → Config N}
    (hZc : ∀ p, Continuous fun t => Zr t p) (hZa : ∀ t, Measurable[filt t] (Zr t))
    {k : ℕ} (hk : k ≤ N) (t : ℝ≥0) :
    Measurable (Zk N ε A0 A M G Zr hk t) := by
  have hstop : IsStopTime (zeta1 N ε A0 A M G Zr) := isStopTime_zeta1 N ε A0 A M G Zr hZc hZa
  have hζm : Measurable (zeta1 N ε A0 A M G Zr) := measurable_stopTime' hstop
  have hstopT : Measurable fun q : ℝ≥0 × Samp (UH N) N => stopT (zeta1 N ε A0 A M G Zr q.2) q.1 :=
    (ENNReal.measurable_toNNReal.comp
      ((measurable_coe_nnreal_ennreal.comp measurable_fst).min (hζm.comp measurable_snd)))
  have hZj : Measurable fun q : ℝ≥0 × Samp (UH N) N => Zr q.1 q.2 := measurable_zr_joint N Zr hZc hZa
  have hZkj : Measurable fun q : ℝ≥0 × Samp (UH N) N => Zk N ε A0 A M G Zr hk q.1 q.2 := by
    refine measurable_pi_iff.2 fun i => ?_
    have h1 : Measurable fun q : ℝ≥0 × Samp (UH N) N =>
        Zr (stopT (zeta1 N ε A0 A M G Zr q.2) q.1) q.2 :=
      hZj.comp (hstopT.prodMk measurable_snd)
    exact (measurable_pi_apply (Fin.castLE hk i)).comp h1
  exact Measurable.of_uncurry_left (f := fun (t' : ℝ≥0) (p : Samp (UH N) N) => Zk N ε A0 A M G Zr hk t' p)
    (x := t) hZkj

/-- The integral representation of `muK` on measurable sets. -/
theorem muK_eq_lintegral {ε A0 A M Cs : ℝ} {G : Geometry} {ν : Measure (UH N)}
    {W : Measure C(ℝ≥0, Pos)} {Zr : ℝ≥0 → Samp (UH N) N → Config N} {k : ℕ} (hk : k ≤ N)
    (t : ℝ≥0) (hZkm : Measurable (Zk N ε A0 A M G Zr hk t)) {s : Set (Fin k → Phase)}
    (hs : MeasurableSet s) :
    muK N ε A0 A M Cs G ν W Zr hk t s = ∫⁻ p, (Zk N ε A0 A M G Zr hk t ⁻¹' s).indicator
      (fun p => ENNReal.ofReal (if (t : ℝ≥0∞) < zeta1 N ε A0 A M G Zr p
        then Real.exp (-Aint N ε A0 A M Cs G Zr t p) else 0)) p ∂(Pr ν W) := by
  have hSt : MeasurableSet (Zk N ε A0 A M G Zr hk t ⁻¹' s) := hZkm hs
  rw [muK, survMeasure, Measure.map_apply hZkm hs, withDensity_apply _ hSt,
    ← lintegral_indicator hSt]


theorem stopT_eq_self {ζ : ℝ≥0∞} {t : ℝ≥0} (h : (t : ℝ≥0∞) < ζ) : stopT ζ t = t := by
  unfold stopT
  rw [min_eq_left h.le, ENNReal.toNNReal_coe]

theorem measurableSet_boxSet (ρ0 M T : ℝ) : MeasurableSet (boxSet N ρ0 M T) :=
  (measurableSet_closedBall).prod measurableSet_closedBall

/-- **Box property.** Almost surely, before `ζ_1` (and up to time `T`) every particle stays in `boxSet`. -/
theorem box_ae {ε A0 A M σ : ℝ} {G : Geometry} {Kt : Pos → Pos} {ν : Measure (UH N)}
    {W : Measure C(ℝ≥0, Pos)} {Zr : ℝ≥0 → Samp (UH N) N → Config N}
    (hZ : IsRegProcess Kt (fun u : UH N => u.1) σ ν W Zr) {ρ0 T : ℝ}
    (hpos : ∀ᵐ p ∂(Pr ν W : Measure (Samp (UH N) N)), ∀ i, ‖((p.1).1 i).1‖ ≤ 2 * |ρ0| + 1) :
    ∀ᵐ p ∂(Pr ν W : Measure (Samp (UH N) N)), ∀ t : ℝ≥0, (t : ℝ) ≤ T → (t : ℝ≥0∞) < zeta1 N ε A0 A M G Zr p →
      ∀ i, Zr t p i ∈ boxSet N ρ0 M T := by
  filter_upwards [hZ.position, hpos] with p hp hp0
  intro t ht hζ i
  have hRv : 0 ≤ |M| * Real.sqrt (Lg N) + 1 := by positivity
  have hvelRv : ∀ u : ℝ≥0, (u : ℝ≥0∞) < zeta1 N ε A0 A M G Zr p → ∀ j,
      ‖(Zr u p j).2‖ ≤ |M| * Real.sqrt (Lg N) + 1 := by
    intro u hu j
    have h1 := vel_lt_of_lt_zeta1 N ε A0 A M G Zr p u hu j
    have h2 : M * Real.sqrt (Lg N) ≤ |M| * Real.sqrt (Lg N) :=
      mul_le_mul_of_nonneg_right (le_abs_self M) (Real.sqrt_nonneg _)
    linarith
  have hstart : Zr 0 p = p.1.1 := hZ.start p
  have hint : ‖∫ u in (0 : ℝ)..(t : ℝ), (Zr u.toNNReal p i).2‖ ≤
      (|M| * Real.sqrt (Lg N) + 1) * (t : ℝ) := by
    have hb : ∀ u ∈ Set.uIoc (0 : ℝ) (t : ℝ), ‖(Zr u.toNNReal p i).2‖ ≤ |M| * Real.sqrt (Lg N) + 1 := by
      intro u hu
      rw [Set.uIoc_of_le (NNReal.coe_nonneg t)] at hu
      have hut : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
      exact hvelRv _ (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hut) hζ) i
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)] at this
    exact this
  have hpos_t : ‖(Zr t p i).1‖ ≤ 2 * |ρ0| + 1 + T * (|M| * Real.sqrt (Lg N) + 1) := by
    have h0 : ‖(Zr 0 p i).1‖ ≤ 2 * |ρ0| + 1 := by rw [hstart]; exact hp0 i
    have h2 : (|M| * Real.sqrt (Lg N) + 1) * (t : ℝ) ≤ T * (|M| * Real.sqrt (Lg N) + 1) := by
      rw [mul_comm T]; exact mul_le_mul_of_nonneg_left ht hRv
    rw [hp t i]
    calc ‖(Zr 0 p i).1 + ∫ u in (0 : ℝ)..(t : ℝ), (Zr u.toNNReal p i).2‖
        ≤ ‖(Zr 0 p i).1‖ + ‖∫ u in (0 : ℝ)..(t : ℝ), (Zr u.toNNReal p i).2‖ := norm_add_le _ _
      _ ≤ (2 * |ρ0| + 1) + (|M| * Real.sqrt (Lg N) + 1) * (t : ℝ) := add_le_add h0 hint
      _ ≤ 2 * |ρ0| + 1 + T * (|M| * Real.sqrt (Lg N) + 1) := by linarith
  exact ⟨mem_closedBall_zero_iff.2 hpos_t, mem_closedBall_zero_iff.2 (hvelRv t hζ i)⟩


/-- Comparison of the frozen marginal with the cylinder probability (on the box event). -/
theorem muK_le_Pr {ε A0 A M Cs ρ0 T : ℝ} {G : Geometry} (hCs : 0 ≤ Cs)
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} {ν : Measure (UH N)} {W : Measure C(ℝ≥0, Pos)}
    (hZc : ∀ p, Continuous fun t => Zr t p) (hZa : ∀ t, Measurable[filt t] (Zr t))
    {k : ℕ} (hk : k ≤ N) (t : ℝ≥0) (ht : (t : ℝ) ≤ T) {s : Set (Fin k → Phase)}
    (hs : MeasurableSet s)
    (hbox : ∀ᵐ p ∂(Pr ν W : Measure (Samp (UH N) N)), ∀ t' : ℝ≥0, (t' : ℝ) ≤ T →
      (t' : ℝ≥0∞) < zeta1 N ε A0 A M G Zr p → ∀ i, Zr t' p i ∈ boxSet N ρ0 M T) :
    muK N ε A0 A M Cs G ν W Zr hk t s ≤
      (Pr ν W : Measure (Samp (UH N) N)) ((fun p => Zr t p) ⁻¹' cylSet N hk s (boxSet N ρ0 M T)) := by
  have hZkm := Zk_measurable N (ε := ε) (A0 := A0) (A := A) (M := M) (G := G) hZc hZa hk t
  have hZrm : Measurable (fun p : Samp (UH N) N => Zr t p) := (hZa t).mono (filt_le t) le_rfl
  have hA := measurableSet_cylSet N hk hs (measurableSet_boxSet N ρ0 M T)
  rw [muK_eq_lintegral N hk t hZkm hs]
  refine le_trans (lintegral_mono_ae ?_) (le_of_eq (lintegral_indicator_one (hZrm hA)))
  filter_upwards [hbox] with p hbp
  by_cases hp : Zk N ε A0 A M G Zr hk t p ∈ s
  · by_cases hζ : (t : ℝ≥0∞) < zeta1 N ε A0 A M G Zr p
    · have hproj : (fun i : Fin k => Zr t p (Fin.castLE hk i)) = Zk N ε A0 A M G Zr hk t p := by
        funext i
        show Zr t p (Fin.castLE hk i) = Zr (stopT (zeta1 N ε A0 A M G Zr p) t) p (Fin.castLE hk i)
        rw [stopT_eq_self hζ]
      have hmem : Zr t p ∈ cylSet N hk s (boxSet N ρ0 M T) := by
        refine ⟨?_, fun i _ => hbp t ht hζ i⟩
        rw [hproj]; exact hp
      rw [Set.indicator_of_mem (show p ∈ Zk N ε A0 A M G Zr hk t ⁻¹' s from hp),
        Set.indicator_of_mem (show p ∈ (fun p => Zr t p) ⁻¹' cylSet N hk s (boxSet N ρ0 M T) from hmem),
        if_pos hζ]
      exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2
        (Aint_nonneg N ε A0 A M Cs hCs G Zr t p)))
    · rw [Set.indicator_of_mem (show p ∈ Zk N ε A0 A M G Zr hk t ⁻¹' s from hp), if_neg hζ,
        ENNReal.ofReal_zero]
      exact zero_le
  · rw [Set.indicator_of_notMem (show p ∉ Zk N ε A0 A M G Zr hk t ⁻¹' s from hp)]
    exact zero_le


/-- The datum measure `nuH` is σ-finite (from the first-marginal bound). -/
theorem nuH_sigmaFinite (I : Interaction) (μN : Measure (Config N)) (ρ0 : ℝ) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hfst : (nuH I N μN ρ0).map Prod.fst ≤ C • (volume : Measure (Config N))) :
    SigmaFinite (nuH I N μN ρ0) := by
  haveI := config_volume_isAddHaarMeasure N
  refine Measure.sigmaFinite_of_countable (S := Set.range fun n : ℕ => Prod.fst ⁻¹' closedBall (0 : Config N) n)
    (Set.countable_range _) ?_ ?_
  · rintro _ ⟨n, rfl⟩
    rw [← Measure.map_apply measurable_fst measurableSet_closedBall]
    refine lt_of_le_of_lt (Measure.le_iff'.1 hfst _) ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hC) measure_closedBall_lt_top
  · refine Set.eq_univ_of_forall fun u => ⟨_, ⟨⌈‖u.1‖⌉₊, rfl⟩, ?_⟩
    exact mem_closedBall_zero_iff.2 (Nat.le_ceil _)


/-- **Density of the first `k` particles** (blueprint `muK_density`, with the repairs `hW`, `hCs`). -/
theorem muK_density {ρ : ℝ} (I : Interaction) (A0 A M Cs : ℝ) (hCs : 0 ≤ Cs)
    {Kt : Pos → Pos} (hK : RegKernel I ρ Kt)
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {Zr : ℝ≥0 → Samp (UH N) N → Config N} {ν : Measure (UH N)}
    (hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ ν W Zr)
    {Λ : ℝ} {μN : Measure (Config N)} {ρ0 : ℝ}
    (hμ : μN ≤ ENNReal.ofReal Λ • (volume : Measure (Config N)))
    (hν : ν = nuH I N μN ρ0) {k : ℕ} (hk : k ≤ N) (T : ℝ≥0) :
    ∃ (Cg : ℝ) (𝒦 : Set (Fin k → Phase)), IsCompact 𝒦 ∧ ∀ t ≤ T,
      muK N I.ε A0 A M Cs I.geom ν W Zr hk t ≪ volume ∧
      ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
        (muK N I.ε A0 A M Cs I.geom ν W Zr hk t).rnDeriv volume z ≤ ENNReal.ofReal Cg ∧
        (z ∉ 𝒦 → (muK N I.ε A0 A M Cs I.geom ν W Zr hk t).rnDeriv volume z = 0) := by
  haveI : IsProbabilityMeasure W := hW.isProbabilityMeasure
  subst hν
  obtain ⟨C, hC, hfst⟩ := nuH_fst_le N I μN hμ ρ0
  haveI : SigmaFinite (nuH I N μN ρ0) := nuH_sigmaFinite N I μN ρ0 hC hfst
  have hpos : ∀ᵐ u ∂(nuH I N μN ρ0), ∀ i, ‖(u.1 i).1‖ ≤ 2 * |ρ0| + 1 := nuH_pos_ae I N μN ρ0
  have hpos_Pr : ∀ᵐ p ∂(Pr (nuH I N μN ρ0) W : Measure (Samp (UH N) N)),
      ∀ i, ‖((p.1).1 i).1‖ ≤ 2 * |ρ0| + 1 :=
    (Measure.quasiMeasurePreserving_fst).ae hpos
  obtain ⟨D, hD, hPr⟩ := Pr_regSol_le N hK hZ hC hfst (T : ℝ) (NNReal.coe_nonneg T)
  have hbox := box_ae N (ε := I.ε) (A0 := A0) (A := A) (M := M) (G := I.geom) (ρ0 := ρ0)
    (T := (T : ℝ)) hZ hpos_Pr
  have hBxfin : volume (boxSet N ρ0 M T) ≠ ⊤ := by
    unfold boxSet
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne
  set Dk : ℝ≥0∞ := D * volume (boxSet N ρ0 M T) ^ (N - k) with hDkdef
  have hDk : Dk ≠ ⊤ := ENNReal.mul_ne_top hD (ENNReal.pow_ne_top hBxfin)
  have hmain : ∀ t : ℝ≥0, (t : ℝ) ≤ T → ∀ s : Set (Fin k → Phase), MeasurableSet s →
      muK N I.ε A0 A M Cs I.geom (nuH I N μN ρ0) W Zr hk t s ≤ Dk * volume s := by
    intro t ht s hs
    refine le_trans (muK_le_Pr N hCs hZ.cont hZ.adapted hk t ht hs hbox) ?_
    have hcyl := hPr t ht (cylSet N hk s (boxSet N ρ0 M T))
      (measurableSet_cylSet N hk hs (measurableSet_boxSet N ρ0 M T))
    have hv : volume (cylSet N hk s (boxSet N ρ0 M T)) =
        volume s * volume (boxSet N ρ0 M T) ^ (N - k) := volume_marg_box N hk s (boxSet N ρ0 M T)
    refine le_trans hcyl (le_of_eq ?_)
    rw [hv, hDkdef]
    ring
  have hK𝒦 : IsCompact (Set.univ.pi fun _ : Fin k => boxSet N ρ0 M T) := by
    refine isCompact_univ_pi fun _ => ?_
    unfold boxSet
    exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  refine ⟨(Dk).toReal, Set.univ.pi fun _ : Fin k => boxSet N ρ0 M T, hK𝒦, fun t ht => ?_⟩
  have hμt : muK N I.ε A0 A M Cs I.geom (nuH I N μN ρ0) W Zr hk t ≤ Dk • volume := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact hmain t ht s hs
  haveI : SigmaFinite (volume : Measure (Fin k → Phase)) := Measure.pi.sigmaFinite _
  have hDkr : Dk • (volume : Measure (Fin k → Phase)) = (Dk.toNNReal) • (volume : Measure (Fin k → Phase)) :=
    Measure.ext fun s _ => by
      simp only [Measure.smul_apply, smul_eq_mul, ENNReal.smul_def, ENNReal.coe_toNNReal hDk]
  haveI hsf : SigmaFinite (muK N I.ε A0 A M Cs I.geom (nuH I N μN ρ0) W Zr hk t) :=
    Measure.sigmaFinite_of_le ((Dk.toNNReal) • (volume : Measure (Fin k → Phase))) (hμt.trans_eq hDkr)
  have hac : muK N I.ε A0 A M Cs I.geom (nuH I N μN ρ0) W Zr hk t ≪ volume :=
    Measure.absolutelyContinuous_of_le_smul hμt
  refine ⟨hac, ?_⟩
  have hsupp : muK N I.ε A0 A M Cs I.geom (nuH I N μN ρ0) W Zr hk t
      (Set.univ.pi fun _ : Fin k => boxSet N ρ0 M T)ᶜ = 0 := by
    have hZkm := Zk_measurable N (ε := I.ε) (A0 := A0) (A := A) (M := M) (G := I.geom) hZ.cont hZ.adapted hk t
    rw [muK_eq_lintegral N hk t hZkm hK𝒦.isClosed.measurableSet.compl]
    have hzero : ∀ᵐ p ∂(Pr (nuH I N μN ρ0) W : Measure (Samp (UH N) N)),
        (Zk N I.ε A0 A M I.geom Zr hk t ⁻¹'
          (Set.univ.pi fun _ : Fin k => boxSet N ρ0 M T)ᶜ).indicator
          (fun p => ENNReal.ofReal (if (t : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p
            then Real.exp (-Aint N I.ε A0 A M Cs I.geom Zr t p) else 0)) p = 0 := by
      filter_upwards [hbox] with p hbp
      by_cases hp : Zk N I.ε A0 A M I.geom Zr hk t p ∈ (Set.univ.pi fun _ : Fin k => boxSet N ρ0 M T)ᶜ
      · by_cases hζ : (t : ℝ≥0∞) < zeta1 N I.ε A0 A M I.geom Zr p
        · exfalso
          apply hp
          refine Set.mem_univ_pi.2 fun i => ?_
          show Zr (stopT (zeta1 N I.ε A0 A M I.geom Zr p) t) p (Fin.castLE hk i) ∈ _
          rw [stopT_eq_self hζ]
          exact hbp t (NNReal.coe_le_coe.2 ht) hζ _
        · rw [Set.indicator_of_mem (show p ∈ Zk N I.ε A0 A M I.geom Zr hk t ⁻¹'
            (Set.univ.pi fun _ : Fin k => boxSet N ρ0 M T)ᶜ from hp), if_neg hζ, ENNReal.ofReal_zero]
      · rw [Set.indicator_of_notMem (show p ∉ Zk N I.ε A0 A M I.geom Zr hk t ⁻¹'
            (Set.univ.pi fun _ : Fin k => boxSet N ρ0 M T)ᶜ from hp)]
    rw [lintegral_congr_ae hzero, lintegral_zero]
  have hdens : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      (muK N I.ε A0 A M Cs I.geom (nuH I N μN ρ0) W Zr hk t).rnDeriv volume z ≤ Dk := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _) fun s hs _ => ?_
    rw [Measure.setLIntegral_rnDeriv' hac hs, setLIntegral_const]
    rw [Measure.le_iff] at hμt
    have := hμt s hs
    rw [Measure.smul_apply, smul_eq_mul] at this
    exact this
  have hsupp' : ∀ᵐ z ∂(volume : Measure (Fin k → Phase)),
      z ∉ (Set.univ.pi fun _ : Fin k => boxSet N ρ0 M T) →
        (muK N I.ε A0 A M Cs I.geom (nuH I N μN ρ0) W Zr hk t).rnDeriv volume z = 0 := by
    have h0 : ∫⁻ x in (Set.univ.pi fun _ : Fin k => boxSet N ρ0 M T)ᶜ,
        (muK N I.ε A0 A M Cs I.geom (nuH I N μN ρ0) W Zr hk t).rnDeriv volume x ∂volume = 0 := by
      rw [Measure.setLIntegral_rnDeriv' hac hK𝒦.isClosed.measurableSet.compl, hsupp]
    exact (setLIntegral_eq_zero_iff hK𝒦.isClosed.measurableSet.compl
      (Measure.measurable_rnDeriv _ _)).1 h0
  filter_upwards [hdens, hsupp'] with z h1 h2
  exact ⟨by rw [ENNReal.ofReal_toReal hDk]; exact h1, h2⟩

end VPFPChaos.Hierarchy

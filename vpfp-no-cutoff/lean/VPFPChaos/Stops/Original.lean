module

public import VPFPChaos.Stops.Total
public import VPFPChaos.Stops.Lifetime
public import VPFPChaos.Stops.Relabel
public import VPFPChaos.Forward.SmallOff
public import VPFPChaos.Endgame.Setting
public import VPFPChaos.Hierarchy.PropWeights
public import VPFPChaos.Infra.ODE.RegKernel
import VPFPChaos.Hierarchy.FrameShift

/-! The canonical stop in the original variables (STOPS, T4). -/

@[expose] public section

namespace VPFPChaos.Stops

open CoulombCutoff VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin VPFPChaos.Endgame
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

/-- The canonical regularised process solves the pathwise integral equations;
the same choice is used for every truncation of the initial law. -/
theorem original_regProcess {U : Type*} [MeasurableSpace U] {N : ℕ} (I : Interaction) {ρ : ℝ}
    {Kt : Pos → Pos} (hK : RegKernel I ρ Kt) {ν : Measure U} [IsFiniteMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (z0 : U → Config N)
    (hz0 : Measurable z0) :
    IsRegProcess Kt z0 I.σ ν W
      (fun t p => regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) (t : ℝ)) := by
  obtain ⟨L, hL⟩ := forceKt_lipschitz hK N
  refine
    { cont := fun p => (regSol_continuous hL _ p.2 (z0 p.1)).comp NNReal.continuous_coe
      adapted := fun t => ?_
      start := fun p => ?_
      position := Filter.Eventually.of_forall fun p t i => ?_
      velocity := Filter.Eventually.of_forall fun p t i => ?_ }
  · -- adaptedness: the process at time `t` is a measurable function of the past at time `t`
    have hGm : Measurable fun q : Samp U N =>
        regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) q.2 (z0 q.1) (t : ℝ) :=
      (regSol_continuous_init hL _ (t := (t : ℝ)) t.2).measurable.comp
        ((hz0.comp measurable_fst).prodMk measurable_snd)
    show Measurable[filt t] fun p : Samp U N =>
        regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) (t : ℝ)
    have hfun : (fun p : Samp U N => regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) (t : ℝ))
        = (fun q : Samp U N => regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) q.2 (z0 q.1) (t : ℝ))
          ∘ past t := by
      funext p
      exact (regSol_past hL _ t p.2 (z0 p.1)).symm
    rw [hfun]
    exact hGm.comp (comap_measurable (past t))
  · show regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) ((0 : ℝ≥0) : ℝ) = z0 p.1
    rw [NNReal.coe_zero]
    exact regSol_zero hL _ p.2 (z0 p.1)
  · -- position equation
    show (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) (t : ℝ) i).1 =
      (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) ((0 : ℝ≥0) : ℝ) i).1 +
        ∫ u in (0 : ℝ)..(t : ℝ),
          (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) ((u.toNNReal : ℝ≥0) : ℝ) i).2
    rw [NNReal.coe_zero, regSol_zero hL _ p.2 (z0 p.1),
      regSol_position hL _ p.2 (z0 p.1) i (t : ℝ)]
    congr 1
    refine intervalIntegral.integral_congr fun u hu => ?_
    have hu' := hu
    rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hu'
    simp only [Real.coe_toNNReal u hu'.1]
  · -- velocity equation
    show (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) (t : ℝ) i).2 =
      (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1) ((0 : ℝ≥0) : ℝ) i).2 +
        (∫ u in (0 : ℝ)..(t : ℝ),
          forceKt Kt N (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1)
            ((u.toNNReal : ℝ≥0) : ℝ)) i) +
        Real.sqrt (2 * I.σ) • (p.2 i t - p.2 i 0)
    have hn : noiseInc (Real.sqrt (2 * I.σ)) p.2 (t : ℝ) i =
        Real.sqrt (2 * I.σ) • (p.2 i t - p.2 i 0) := by
      simp only [noiseInc, noiseAt, Real.toNNReal_coe, Real.toNNReal_zero]
    have hint : (∫ u in (0 : ℝ)..(t : ℝ),
          forceKt Kt N (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2 (z0 p.1)
            ((u.toNNReal : ℝ≥0) : ℝ)) i) =
        ∫ u in (0 : ℝ)..(t : ℝ), forceKt Kt N (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) p.2
          (z0 p.1) u) i := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have h := coe_toNNReal_eqOn t hu
      simp only [id] at h
      simp only [h]
    rw [NNReal.coe_zero, regSol_zero hL _ p.2 (z0 p.1),
      regSol_velocity hL (fun z z' h => forceKt_congr_pos Kt N h) _ p.2 (z0 p.1) i (t : ℝ),
      hint, hn]


/-- Canonical path independent of the distribution of the marks. -/
noncomputable def origPath {N : ℕ} (I : Interaction) (Kt : Pos → Pos)
    (z : Config N) (w : Fin N → C(ℝ≥0, Pos)) (t : ℝ≥0) : Config N :=
  regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) w z (t : ℝ)

theorem origPath_cont {N : ℕ} {I : Interaction} {ρ : ℝ} {Kt : Pos → Pos}
    (hK : RegKernel I ρ Kt) (z : Config N) (w : Fin N → C(ℝ≥0, Pos)) :
    Continuous (origPath I Kt z w) := by
  obtain ⟨L,hL⟩ := forceKt_lipschitz hK N
  exact (regSol_continuous hL _ w z).comp NNReal.continuous_coe

theorem origPath_zero {N : ℕ} {I : Interaction} {ρ : ℝ} {Kt : Pos → Pos}
    (hK : RegKernel I ρ Kt) (z : Config N) (w : Fin N → C(ℝ≥0, Pos)) :
    origPath I Kt z w 0 = z := by
  obtain ⟨L,hL⟩ := forceKt_lipschitz hK N
  exact regSol_zero hL _ w z

theorem origPath_pos {N : ℕ} {I : Interaction} {ρ : ℝ} {Kt : Pos → Pos}
    (hK : RegKernel I ρ Kt) (z : Config N) (w : Fin N → C(ℝ≥0, Pos))
    (t : ℝ≥0) (i : Fin N) :
    (origPath I Kt z w t i).1 = (origPath I Kt z w 0 i).1 +
      ∫ u in (0 : ℝ)..(t : ℝ), (origPath I Kt z w u.toNNReal i).2 := by
  obtain ⟨L,hL⟩ := forceKt_lipschitz hK N
  show (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) w z (t : ℝ) i).1 =
    (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) w z ((0 : ℝ≥0) : ℝ) i).1 +
      ∫ u in (0 : ℝ)..(t : ℝ),
        (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) w z ((u.toNNReal : ℝ≥0) : ℝ) i).2
  rw [NNReal.coe_zero, regSol_zero hL _ w z,
    regSol_position hL _ w z i (t : ℝ)]
  congr 1
  refine intervalIntegral.integral_congr fun u hu => ?_
  have hu' := hu
  rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hu'
  simp only [Real.coe_toNNReal u hu'.1]

theorem origPath_vel {N : ℕ} {I : Interaction} {ρ : ℝ} {Kt : Pos → Pos}
    (hK : RegKernel I ρ Kt) (z : Config N) (w : Fin N → C(ℝ≥0, Pos))
    (t : ℝ≥0) (i : Fin N) :
    (origPath I Kt z w t i).2 = (origPath I Kt z w 0 i).2 +
      (∫ u in (0 : ℝ)..(t : ℝ), forceKt Kt N (origPath I Kt z w u.toNNReal) i) +
        Real.sqrt (2 * I.σ) • (w i t - w i 0) := by
  obtain ⟨L,hL⟩ := forceKt_lipschitz hK N
  show (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) w z (t : ℝ) i).2 =
    (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) w z ((0 : ℝ≥0) : ℝ) i).2 +
      (∫ u in (0 : ℝ)..(t : ℝ),
        forceKt Kt N (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) w z
          ((u.toNNReal : ℝ≥0) : ℝ)) i) +
      Real.sqrt (2 * I.σ) • (w i t - w i 0)
  have hn : noiseInc (Real.sqrt (2 * I.σ)) w (t : ℝ) i =
      Real.sqrt (2 * I.σ) • (w i t - w i 0) := by
    simp only [noiseInc, noiseAt, Real.toNNReal_coe, Real.toNNReal_zero]
  have hint : (∫ u in (0 : ℝ)..(t : ℝ),
        forceKt Kt N (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) w z
          ((u.toNNReal : ℝ≥0) : ℝ)) i) =
      ∫ u in (0 : ℝ)..(t : ℝ), forceKt Kt N (regSol (Real.sqrt (2 * I.σ)) (forceKt Kt N) w
        z u) i := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    have h := coe_toNNReal_eqOn t hu
    simp only [id] at h
    simp only [h]
  rw [NNReal.coe_zero, regSol_zero hL _ w z,
    regSol_velocity hL (fun z z' h => forceKt_congr_pos Kt N h) _ w z i (t : ℝ),
    hint, hn]


theorem origPath_perm {N : ℕ} {I : Interaction} {ρ : ℝ} {Kt : Pos → Pos}
    (hK : RegKernel I ρ Kt) (π : Equiv.Perm (Fin N)) (z : Config N)
    (w : Fin N → C(ℝ≥0, Pos)) (t : ℝ≥0) :
    origPath I Kt (fun i => z (π i)) (permNoise π w) t =
      permShift π 0 (origPath I Kt z w t) := by
  refine pathwise_relabel hK π 0 w (origPath_cont hK _ _) (origPath_cont hK _ _) ?_
    (origPath_pos hK _ _) (origPath_pos hK _ _) (origPath_vel hK _ _) (origPath_vel hK _ _) t
  rw [origPath_zero hK, origPath_zero hK]
  funext i
  simp [permShift]

variable {I : Interaction}

private theorem original_clock_mono (D : ExitData I) (p : Samp (UH D.N) D.N) :
    Monotone fun t : ℝ≥0 => Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t p := by
  intro s t hst
  simp only [Aint_eq_primitive]
  let g := clockG D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr p
  have hi (a b : ℝ) : IntervalIntegrable g volume a b := intervalIntegrable_of_bdd
    (clockG_measurable D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.hZ.cont p)
    (fun u => by rw [Real.norm_of_nonneg (clockG_nonneg D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr p u)]
                 exact clockG_le D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr p u) a b
  have hnon := intervalIntegral.integral_nonneg (μ:=volume) (NNReal.coe_le_coe.mpr hst)
    (fun u _ => clockG_nonneg D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr p u)
  change (∫ u in (0:ℝ)..(s:ℝ), g u) ≤ ∫ u in (0:ℝ)..(t:ℝ), g u
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s t)]
  linarith

theorem original_clock_before_iff (D : ExitData I) (p : Samp (UH D.N) D.N) (e : ℝ) (T : ℝ≥0) :
    ((T:ℝ≥0∞) < ⨅ (t : ℝ≥0) (_ : e ≤ Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t p), (t : ℝ≥0∞)) ↔
      Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr T p < e := by
  let a := fun t : ℝ≥0 => Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t p
  let S := {t : ℝ≥0 | e ≤ a t}
  have hc : Continuous a := by
    have h := (Aint_continuous_u D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr D.hZ.cont p).comp NNReal.continuous_coe
    simpa [a, Function.comp_def] using h
  constructor
  · intro h
    by_contra! he
    exact (not_le.mpr h) (iInf₂_le T he)
  · intro h
    by_cases hn : S.Nonempty
    · have hs : IsClosed S := isClosed_le continuous_const hc
      have hm := hs.csInf_mem hn ⟨0,fun t _ => by positivity⟩
      have hlt : T < sInf S := by
        by_contra! hle
        have he := original_clock_mono D p hle
        change e ≤ a (sInf S) at hm
        change a _ ≤ a _ at he
        linarith
      have heq : ((sInf S : ℝ≥0):ℝ≥0∞) = ⨅ (t : ℝ≥0) (_ : e ≤ a t), (t : ℝ≥0∞) := ENNReal.coe_sInf hn
      rw [← heq]
      exact ENNReal.coe_lt_coe.mpr hlt
    · have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
      have htop : (⨅ (t : ℝ≥0) (_ : e ≤ a t), (t : ℝ≥0∞)) = ⊤ := by
        simp only [iInf_eq_top]
        intro t ht
        have hm : t ∈ S := ht
        rw [he] at hm
        exact (Set.notMem_empty _ hm).elim
      rw [htop]
      exact ENNReal.coe_lt_top


/-- The full marked stop is a stopping time, since the clock is continuous and monotone. -/
theorem zetaFull_stop (D : ExitData I) : IsStopTime (zetaFull D) := by
  intro t
  have hz := isStopTime_zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr D.hZ.cont D.hZ.adapted
  have ha := Aint_adapted D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.hZ.cont D.hZ.adapted hz t
  let E : Samp (UH D.N × ℝ) D.N → Samp (UH D.N) D.N := fun p => (p.1.1,p.2)
  have hE : Measurable[filt t, filt t] E := by
    apply Measurable.of_comap_le
    rw [filt, MeasurableSpace.comap_comp]
    change MeasurableSpace.comap (past t ∘ E) inferInstance ≤ _
    have he : past t ∘ E = E ∘ past t := rfl
    rw [he, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono ((measurable_fst.comp measurable_fst).prodMk measurable_snd).comap_le
  have hm : Measurable[filt t] (fun p : Samp (UH D.N × ℝ) D.N => p.1.2) :=
    measurable_snd.comp (measurable_filt_fst t)
  have hset : {p | zetaFull D p ≤ (t : ℝ≥0∞)} =
      E ⁻¹' {p | D.z1 p ≤ (t : ℝ≥0∞)} ∪ {p | p.1.2 ≤ Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t (E p)} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_preimage, zetaFull, min_le_iff, E]
    have hc := not_congr (original_clock_before_iff D (p.1.1,p.2) p.1.2 t)
    simp only [not_lt] at hc
    rw [hc]
  rw [hset]
  exact (hE (hz t)).union (measurableSet_le hm (ha.comp hE))

/-- Embed an original sample as a marked sample with zero velocity shift. -/
def originalEmbed {N : ℕ} (p : Sp N) : Samp (UH N × ℝ) N :=
  (((p.1.1, 0),p.1.2),p.2)

/-- Use the canonical marked construction at velocity mark zero, with a discard for nonzero initial noise. -/
noncomputable def originalZeta (D : ExitData I) (p : Sp D.N) : ℝ≥0∞ :=
  if ∀ i, p.2 i 0 = 0 then zetaFull D (originalEmbed p) else 0

theorem originalZeta_stop (D : ExitData I) : IsStopTime (originalZeta D) := by
  intro t
  have hE : Measurable[filt t, filt t] (originalEmbed (N := D.N)) := by
    apply Measurable.of_comap_le
    rw [filt, MeasurableSpace.comap_comp]
    change MeasurableSpace.comap (past t ∘ originalEmbed) inferInstance ≤ _
    rw [show past t ∘ (originalEmbed (N := D.N)) = originalEmbed ∘ past t from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (show Measurable (originalEmbed (N := D.N)) from by
      unfold originalEmbed
      fun_prop).comap_le
  have hW : MeasurableSet[filt t] {p : Sp D.N | ∀ i, p.2 i 0 = 0} := by
    rw [show {p : Sp D.N | ∀ i, p.2 i 0 = 0} = ⋂ i : Fin D.N, {p | p.2 i 0 = 0} from by
      ext p; simp]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun (measurable_filt_noise t 0 zero_le i) measurable_const
  have hset : {p : Sp D.N | originalZeta D p ≤ (t : ℝ≥0∞)} =
      {p : Sp D.N | ∀ i, p.2 i 0 = 0}ᶜ ∪ originalEmbed ⁻¹' {p | zetaFull D p ≤ (t : ℝ≥0∞)} := by
    ext p; by_cases h : ∀ i, p.2 i 0 = 0 <;> simp [originalZeta,h]
  rw [hset]
  exact hW.compl.union (hE (zetaFull_stop D t))


/-- When the original stop is positive, the configuration stays strictly separated up
to and including the endpoint (the separation threshold for the kernel is half that for Good). -/
theorem original_sep (D : ExitData I) (hN : 2 ≤ D.N)
    (hcan : ∀ t p, D.Zr t p = origPath I D.Kt p.1.1 p.2 t)
    (p : Sp D.N) (t : ℝ≥0) (hpos : 0 < originalZeta D p)
    (ht : (t : ℝ≥0∞) ≤ originalZeta D p) :
    ∀ i j, i ≠ j → rStarE D.N I.ε / 2 <
      rd I.geom (origPath I D.Kt p.1.1 p.2 t i).1 (origPath I D.Kt p.1.1 p.2 t j).1 := by
  have hr := rStarE_pos D.N hN I.ε
  have hw : ∀ i, p.2 i 0 = 0 := by
    by_contra h
    simp [originalZeta,h] at hpos
  let q : Samp (UH D.N) D.N := ((p.1.1,0),p.2)
  have hz : originalZeta D p ≤ D.z1 q := by
    simp only [originalZeta,if_pos hw,zetaFull,originalEmbed,q]
    exact min_le_left _ _
  have hgood (s : ℝ≥0) (hs : (s : ℝ≥0∞) < D.z1 q) :=
    good_of_lt_zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr q s hs
  intro i j hij
  have hle : rStarE D.N I.ε ≤ rd I.geom (D.Zr t q i).1 (D.Zr t q j).1 := by
    by_cases h0 : t = 0
    · subst t
      exact ((hgood 0 (by simpa using hpos.trans_le hz)).1 i j hij).le
    · let F : ℝ → ℝ := fun u => rd I.geom (D.Zr u.toNNReal q i).1 (D.Zr u.toNNReal q j).1
      have hF : Continuous F := (continuous_rd_config I.geom i j).comp ((D.hZ.cont q).comp continuous_real_toNNReal)
      have hcl : IsClosed {u : ℝ | rStarE D.N I.ε ≤ F u} := isClosed_le continuous_const hF
      have hsub : Ioo (0 : ℝ) (t : ℝ) ⊆ {u : ℝ | rStarE D.N I.ε ≤ F u} := by
        intro u hu
        have hu' : u.toNNReal < t := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal u hu.1.le]
          exact hu.2
        exact ((hgood u.toNNReal ((ENNReal.coe_lt_coe.mpr hu').trans_le (ht.trans hz))).1 i j hij).le
      have hm := closure_minimal hsub hcl
      have ht0 : (0 : ℝ) < t := by exact_mod_cast bot_lt_iff_ne_bot.mpr h0
      rw [closure_Ioo ht0.ne] at hm
      have hh := hm (show (t : ℝ) ∈ Icc 0 (t : ℝ) from ⟨t.2,le_rfl⟩)
      simpa [F] using hh
  rw [hcan t q] at hle
  exact (show rStarE D.N I.ε / 2 < rStarE D.N I.ε by linarith).trans_le hle

/-- A positive original stop permits the use of the singular solution on the closed stopped
time interval. -/
theorem original_path_lifetime (D : ExitData I) (hN : 2 ≤ D.N)
    (hK : D.Kt = regKernel I (rStarE D.N I.ε / 2))
    (hcan : ∀ t p, D.Zr t p = origPath I D.Kt p.1.1 p.2 t)
    (p : Sp D.N) (t : ℝ≥0) (hpos : 0 < originalZeta D p)
    (ht : (t : ℝ≥0∞) ≤ originalZeta D p) :
    (t : ℝ≥0∞) < lifetime I p.2 p.1.1 ∧
      solAt I p.2 p.1.1 t = origPath I D.Kt p.1.1 p.2 t := by
  have hw : ∀ i, p.2 i 0 = 0 := by
    by_contra h
    simp [originalZeta,h] at hpos
  have hr : 0 < rStarE D.N I.ε / 2 := by linarith [rStarE_pos D.N hN I.ε]
  obtain ⟨L,hL⟩ := forceReg_lipschitz (N := D.N) I hr
  have hsep : ∀ u ∈ Icc (0 : ℝ) (t : ℝ), ∀ i j : Fin D.N, i ≠ j →
      rStarE D.N I.ε / 2 < perDist I
        ((regSol (Real.sqrt (2 * I.σ)) (forceReg I D.N (rStarE D.N I.ε / 2)) p.2 p.1.1 u i).1 -
         (regSol (Real.sqrt (2 * I.σ)) (forceReg I D.N (rStarE D.N I.ε / 2)) p.2 p.1.1 u j).1) := by
    intro u hu i j hij
    have hut : u.toNNReal ≤ t := by
      rw [← NNReal.coe_le_coe,Real.coe_toNNReal u hu.1]; exact hu.2
    have hh := original_sep D hN hcan p u.toNNReal hpos ((ENNReal.coe_le_coe.mpr hut).trans ht) i j hij
    rw [hK] at hh
    have hF : forceKt (regKernel I (rStarE D.N I.ε / 2)) D.N = forceReg I D.N (rStarE D.N I.ε / 2) := rfl
    simpa [origPath,hF,rd,perDist,Real.coe_toNNReal u hu.1] using hh
  have hl := lt_lifetime_of_sep I hr hL hw p.1.1 hsep
  refine ⟨hl,?_⟩
  rw [solAt,dif_pos hl,hK]
  exact isParticleSol_unique I (solOf_spec I hl) (regSol_isParticleSol I hr hL hw p.1.1 hsep) t ⟨t.2,le_rfl⟩


theorem solAt_zero_orig (I : Interaction) {N : ℕ} (w : Fin N → C(ℝ≥0, Pos))
    (z : Config N) : solAt I w z 0 = z := by
  unfold solAt
  split_ifs with h
  · exact (solOf_spec I h).start
  · rfl

theorem originalZeta_life (D : ExitData I) (hN : 2 ≤ D.N)
    (hK : D.Kt = regKernel I (rStarE D.N I.ε / 2))
    (hcan : ∀ t p, D.Zr t p = origPath I D.Kt p.1.1 p.2 t)
    (p : Sp D.N) :
    originalZeta D p ≤ lifetime I p.2 p.1.1 ∧
      (originalZeta D p = 0 ∨ originalZeta D p = ⊤ ∨ originalZeta D p < lifetime I p.2 p.1.1) := by
  by_cases hz : originalZeta D p = 0
  · rw [hz]; exact ⟨zero_le,Or.inl rfl⟩
  have hp : 0 < originalZeta D p := bot_lt_iff_ne_bot.mpr hz
  by_cases htop : originalZeta D p = ⊤
  · refine ⟨?_,Or.inr (Or.inl htop)⟩
    by_contra! hh
    have heq : (lifetime I p.2 p.1.1).toNNReal = (lifetime I p.2 p.1.1).toNNReal := rfl
    have hc := ENNReal.coe_toNNReal (ne_top_of_lt (hh.trans_le le_top))
    have hl := (original_path_lifetime D hN hK hcan p (lifetime I p.2 p.1.1).toNNReal hp
      (by rw [htop]; exact le_top)).1
    rw [hc] at hl
    exact lt_irrefl _ hl
  · have hc := ENNReal.coe_toNNReal htop
    have hl := (original_path_lifetime D hN hK hcan p (originalZeta D p).toNNReal hp (le_of_eq hc)).1
    rw [hc] at hl
    exact ⟨hl.le,Or.inr (Or.inr hl)⟩

theorem originalZeta_eq_stopped (D : ExitData I) (hN : 2 ≤ D.N)
    (hK : D.Kt = regKernel I (rStarE D.N I.ε / 2))
    (hcan : ∀ t p, D.Zr t p = origPath I D.Kt p.1.1 p.2 t)
    (p : Sp D.N) (t : ℝ≥0) :
    solAt I p.2 p.1.1 (stopT (originalZeta D p) t) =
      origPath I D.Kt p.1.1 p.2 (stopT (originalZeta D p) t) := by
  by_cases hz : originalZeta D p = 0
  · simp [hz,stopT,solAt_zero_orig,origPath_zero D.hK]
  · have hp : 0 < originalZeta D p := bot_lt_iff_ne_bot.mpr hz
    exact (original_path_lifetime D hN hK hcan p _ hp (by
      unfold stopT
      rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
      exact min_le_right _ _)).2

theorem originalZeta_adapted (D : ExitData I) (hN : 2 ≤ D.N)
    (hK : D.Kt = regKernel I (rStarE D.N I.ε / 2))
    (hcan : ∀ t p, D.Zr t p = origPath I D.Kt p.1.1 p.2 t)
    (t : ℝ≥0) :
    Measurable[filt t] (fun p : Sp D.N => solAt I p.2 p.1.1 (stopT (originalZeta D p) t)) := by
  let Z : ℝ≥0 → Sp D.N → Config D.N := fun s p => origPath I D.Kt p.1.1 p.2 s
  let ν : Measure (Config D.N × ℝ) := 0
  have hZ : IsRegProcess D.Kt (fun u : Config D.N × ℝ => u.1) I.σ ν D.W Z :=
    original_regProcess I D.hK Prod.fst measurable_fst
  have hSA : MeasureTheory.StronglyAdapted (sampFilt (Config D.N × ℝ) D.N) Z :=
    fun s => (hZ.adapted s).stronglyMeasurable
  have hSP := hSA.isStronglyProgressive_of_continuous hZ.cont
  have hτ := isStoppingTime_stopT' (originalZeta_stop D) t
  have hle : ∀ p : Sp D.N, ((stopT (originalZeta D p) t : ℝ≥0) : WithTop ℝ≥0) ≤ ((t : ℝ≥0) : WithTop ℝ≥0) :=
    fun p => WithTop.coe_le_coe.2 (stopT_le' _ t)
  have hSM := MeasureTheory.stronglyMeasurable_stoppedValue_of_le hSP hτ hle
  have heq : (fun p : Sp D.N => solAt I p.2 p.1.1 (stopT (originalZeta D p) t)) =
      fun p => Z (stopT (originalZeta D p) t) p := by
    funext p; exact originalZeta_eq_stopped D hN hK hcan p t
  rw [heq]
  exact hSM.measurable

theorem originalZeta_good (D : ExitData I) (hN : 2 ≤ D.N)
    (hK : D.Kt = regKernel I (rStarE D.N I.ε / 2))
    (hcan : ∀ t p, D.Zr t p = origPath I D.Kt p.1.1 p.2 t)
    (p : Sp D.N) (t : ℝ≥0) (h : (t : ℝ≥0∞) < lifetime I p.2 p.1.1)
    (ht : (t : ℝ≥0∞) < originalZeta D p) :
    Good I.ε I.geom D.N D.M D.A 0 (solOf I h t) := by
  have hw : ∀ i, p.2 i 0 = 0 := by
    by_contra hbad
    simp [originalZeta,hbad] at ht
  let q : Samp (UH D.N) D.N := ((p.1.1,0),p.2)
  have hz : originalZeta D p ≤ D.z1 q := by
    simp only [originalZeta,if_pos hw,zetaFull,originalEmbed,q]
    exact min_le_left _ _
  have hg := good_of_lt_zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr q t (ht.trans_le hz)
  rw [hcan] at hg
  have he := (original_path_lifetime D hN hK hcan p t (zero_le.trans_lt ht) ht.le).2
  rw [solAt,dif_pos h] at he
  rw [he]
  exact hg

theorem originalZeta_perm (D : ExitData I)
    (hcan : ∀ t p, D.Zr t p = origPath I D.Kt p.1.1 p.2 t)
    (π : Equiv.Perm (Fin D.N)) (p : Sp D.N) :
    originalZeta D (permSp π p) = originalZeta D p := by
  have hw : (∀ i, (permSp π p).2 i 0 = 0) ↔ ∀ i, p.2 i 0 = 0 := by
    change (∀ i, p.2 (π i) 0 = 0) ↔ _
    exact perm_forall1 π (fun i => p.2 i 0 = 0)
  by_cases hh : ∀ i, p.2 i 0 = 0
  · simp only [originalZeta,if_pos hh,if_pos (hw.mpr hh)]
    let q : Samp (UH D.N) D.N := ((p.1.1,0),p.2)
    let q' : Samp (UH D.N) D.N := (((permSp π p).1.1,0),(permSp π p).2)
    have hrel : ∀ t, D.Zr t q' = permShift π 0 (D.Zr t q) := by
      intro t; rw [hcan,hcan]
      exact origPath_perm D.hK π p.1.1 p.2 t
    have hz := zeta1_permShift D.N I.ε D.A0 D.A D.M I.geom D.Zr q q' π 0 rfl hrel
    have ha := fun t => Aint_permShift I.ε D.A0 D.A D.M D.Cs D.N I.geom D.Zr t q q' π 0 rfl hrel
    change min (D.z1 q') (⨅ (t : ℝ≥0) (_ : p.1.2 ≤ Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t q'), (t : ℝ≥0∞)) =
      min (D.z1 q) (⨅ (t : ℝ≥0) (_ : p.1.2 ≤ Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t q), (t : ℝ≥0∞))
    change D.z1 q' = D.z1 q at hz
    rw [hz]
    simp_rw [ha]
  · simp [originalZeta,hh,not_congr hw |>.mpr hh]


theorem Qi_original_shift {N : ℕ} (G : Geometry) (z : Config N) (a b : Pos) (i : Fin N) :
    Qi G N (shift a b z) i = Qi G N z i := by
  unfold Qi shift
  simp only [rd_add_common]

theorem disc_original_shift {N : ℕ} (G : Geometry) (A0 : ℝ) (z : Config N) (a b : Pos) :
    Disc G N A0 (shift a b z) ↔ Disc G N A0 z := by
  unfold Disc
  simp only [Qi_original_shift,shift,rd_add_common]

theorem good_original_shift {N : ℕ} (G : Geometry) (ε M A : ℝ) (z : Config N) (a b : Pos)
    (hb : B0eff G b = b) :
    Good ε G N M A b (shift a b z) ↔ Good ε G N M A 0 z := by
  have h0 : B0eff G 0 = 0 := by unfold B0eff; split_ifs <;> rfl
  unfold Good
  simp only [Qi_original_shift,shift,rd_add_common,hb,h0,add_sub_cancel_right,sub_zero]

theorem Wk_original_shift {N : ℕ} (G : Geometry) (Cs : ℝ) (z : Config N) (a b : Pos) :
    Wk G N N Cs (shift a b z) = Wk G N N Cs z := by
  unfold Wk shift Uij
  simp only [rd_add_common]

/-- The two marked samples give exactly the same clock and exit when their paths differ
by a change of frame with admissible velocity mark. -/
theorem zetaFull_original_shift (D : ExitData I)
    (p q : Samp (UH D.N × ℝ) D.N) (a : ℝ≥0 → Pos) (b : Pos)
    (h0 : p.1.1.2 = 0) (hb : q.1.1.2 = b) (hbe : B0eff I.geom b = b)
    (hbn : ‖b‖ ≤ 1) (he : q.1.2 = p.1.2)
    (hrel : ∀ t, D.Zr t (q.1.1,q.2) = shift (a t) b (D.Zr t (p.1.1,p.2))) :
    zetaFull D q = zetaFull D p := by
  have hzero : B0eff I.geom 0 = 0 := by unfold B0eff; split_ifs <;> rfl
  have hz : D.z1 (q.1.1,q.2) = D.z1 (p.1.1,p.2) := by
    unfold ExitData.z1 zeta1
    simp only [hb,h0,hbe,hzero,norm_zero,not_lt.mpr hbn,show ¬ (1:ℝ) < 0 by norm_num,or_false]
    rw [hrel 0,disc_original_shift]
    congr 1
    have hh : ∀ t : ℝ≥0, (⨅ (_ : ¬ Good I.ε I.geom D.N D.M D.A b (D.Zr t (q.1.1,q.2))), (t : ℝ≥0∞)) =
      ⨅ (_ : ¬ Good I.ε I.geom D.N D.M D.A 0 (D.Zr t (p.1.1,p.2))), (t : ℝ≥0∞) := by
      intro t
      rw [hrel t,good_original_shift I.geom I.ε D.M D.A _ _ _ hbe]
    simp_rw [hh]
  have ha (t : ℝ≥0) : Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t (q.1.1,q.2) =
      Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t (p.1.1,p.2) := by
    unfold Aint
    change (∫ u in (0:ℝ)..(t:ℝ), (if live (D.z1 (q.1.1,q.2)) u then _ else _)) = _
    rw [hz]
    congr 1
    funext u
    unfold cW
    rw [hrel u.toNNReal,Wk_original_shift]
    rfl
  unfold zetaFull
  rw [hz,he]
  simp_rw [ha]


/-- Restriction of the original initial law to the ball used by the hierarchy. -/
noncomputable def originalInit (D : ExitData I) : Measure (Config D.N) :=
  (Measure.pi fun _ : Fin D.N => initialMeasure D.fIn).restrict {z | ∀ i, ‖(z i).1‖ ≤ D.ρ0}

abbrev OriginalMarks (N : ℕ) := (Config N × (Pos × Pos)) × ℝ

noncomputable def originalBase (D : ExitData I) : Measure (Samp (OriginalMarks D.N) D.N) :=
  Pr (((originalInit D).prod (unifBall.prod unifBall)).prod (expMeasure 1)) D.W

noncomputable def originalRestricted (D : ExitData I) : Measure (Sp D.N) :=
  Pr ((originalInit D).prod (expMeasure 1)) D.W

noncomputable def markedProjection (D : ExitData I) (p : Samp (OriginalMarks D.N) D.N) :
    Samp (UH D.N × ℝ) D.N :=
  (((thetaInit I D.N p.1.1.1 p.1.1.2.1 p.1.1.2.2,B0eff I.geom p.1.1.2.2), p.1.2),p.2)

def originalProjection {N : ℕ} (p : Samp (OriginalMarks N) N) : Sp N :=
  ((p.1.1.1,p.1.2),p.2)

theorem measurable_markedProjection (D : ExitData I) : Measurable (markedProjection D) := by
  unfold markedProjection
  exact ((((measurable_thetaInit I D.N).prodMk ((measurable_B0eff I.geom).comp
      (measurable_snd.comp measurable_snd))).comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd

theorem measurable_originalProjection (N : ℕ) : Measurable (originalProjection (N := N)) := by
  unfold originalProjection; fun_prop

theorem markedProjection_mp (D : ExitData I) :
    MeasurePreserving (markedProjection D) (originalBase D) (Pr (D.ν.prod (expMeasure 1)) D.W) := by
  haveI : IsProbabilityMeasure unifBall := unifBall_isProbabilityMeasure
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  haveI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (initialMeasure D.fIn) := initialMeasure_isProb _ D.hf.2.2.2.2.1
  let f : Config D.N × (Pos × Pos) → UH D.N :=
    fun z => (thetaInit I D.N z.1 z.2.1 z.2.2,B0eff I.geom z.2.2)
  have hf : Measurable f := (measurable_thetaInit I D.N).prodMk ((measurable_B0eff I.geom).comp
    (measurable_snd.comp measurable_snd))
  refine ⟨measurable_markedProjection D,?_⟩
  change ((originalInit D).prod (unifBall.prod unifBall) |>.prod (expMeasure 1) |>.prod
    (Measure.pi fun _ : Fin D.N => D.W)).map (Prod.map (Prod.map f id) id) = _
  rw [← Measure.map_prod_map _ _ (hf.prodMap measurable_id) measurable_id, Measure.map_id,
      ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
  rfl

theorem originalProjection_mp (D : ExitData I) :
    MeasurePreserving (originalProjection (N := D.N)) (originalBase D) (originalRestricted D) := by
  haveI : IsProbabilityMeasure unifBall := unifBall_isProbabilityMeasure
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  haveI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (initialMeasure D.fIn) := initialMeasure_isProb _ D.hf.2.2.2.2.1
  refine ⟨measurable_originalProjection _,?_⟩
  change ((originalInit D).prod (unifBall.prod unifBall) |>.prod (expMeasure 1) |>.prod
    (Measure.pi fun _ : Fin D.N => D.W)).map (Prod.map (Prod.map Prod.fst id) id) = _
  rw [← Measure.map_prod_map _ _ (measurable_fst.prodMap measurable_id) measurable_id, Measure.map_id,
    ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id,
    Measure.map_fst_prod, measure_univ,one_smul]
  rfl


/-- Both projections of the augmented sample have the same stopping time, and their
regularised paths differ by a common phase-space shift. -/
theorem original_marked_ae (D : ExitData I)
    (hcan : ∀ t p, D.Zr t p = origPath I D.Kt p.1.1 p.2 t) :
    ∀ᵐ p ∂originalBase D,
      originalZeta D (originalProjection p) = zetaFull D (markedProjection D p) ∧
      ∀ t : ℝ≥0, ∃ a b : Pos,
        D.Zr t ((markedProjection D p).1.1,(markedProjection D p).2) =
          shift a b (D.Zr t ((p.1.1.1,0),p.2)) := by
  haveI : IsProbabilityMeasure unifBall := unifBall_isProbabilityMeasure
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  haveI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (initialMeasure D.fIn) := initialMeasure_isProb _ D.hf.2.2.2.2.1
  let ν : Measure (OriginalMarks D.N) := ((originalInit D).prod (unifBall.prod unifBall)).prod (expMeasure 1)
  haveI : IsFiniteMeasure ν := by dsimp [ν,originalInit]; infer_instance
  let Z0 : ℝ≥0 → Samp (OriginalMarks D.N) D.N → Config D.N :=
    fun t p => origPath I D.Kt p.1.1.1 p.2 t
  let Z1 : ℝ≥0 → Samp (OriginalMarks D.N) D.N → Config D.N :=
    fun t p => origPath I D.Kt (thetaInit I D.N p.1.1.1 p.1.1.2.1 p.1.1.2.2) p.2 t
  have hZ0 : IsRegProcess D.Kt (fun u : OriginalMarks D.N => u.1.1) I.σ ν D.W Z0 :=
    original_regProcess I D.hK _ (measurable_fst.comp measurable_fst)
  have hZ1 : IsRegProcess D.Kt (fun u : OriginalMarks D.N => thetaInit I D.N u.1.1 u.1.2.1 u.1.2.2) I.σ ν D.W Z1 :=
    original_regProcess I D.hK _ ((measurable_thetaInit I D.N).comp measurable_fst)
  have hW : ∀ᵐ p ∂originalBase D, ∀ i, p.2 i 0 = 0 := ae_noise_start D.hW
  have hB : ∀ᵐ p ∂originalBase D, ‖B0eff I.geom p.1.1.2.2‖ ≤ 1 := by
    have h := ae_unifBall_B0 I.geom
    have h1 := (Measure.quasiMeasurePreserving_snd (μ := unifBall) (ν := unifBall)).ae h
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := originalInit D) (ν := unifBall.prod unifBall)).ae h1
    have h3 := (Measure.quasiMeasurePreserving_fst
      (μ := (originalInit D).prod (unifBall.prod unifBall)) (ν := expMeasure 1)).ae h2
    exact (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := Measure.pi fun _ : Fin D.N => D.W)).ae h3
  by_cases hg : I.geom = .whole
  · have hframe := frame_shift hg D.hK (fun u : OriginalMarks D.N => u.1.1)
      (fun u => u.1.2.1) (fun u => u.1.2.2) hZ0 hZ1
    filter_upwards [hframe,hW,hB] with p hp hw hb
    let a := fun t : ℝ≥0 => -(p.1.1.1 0).1 + p.1.1.2.1 + (t : ℝ) • p.1.1.2.2
    let b := p.1.1.2.2
    have heff : B0eff I.geom b = b := by simp [B0eff,hg]
    have hrel : ∀ t, D.Zr t ((markedProjection D p).1.1,(markedProjection D p).2) =
      shift (a t) b (D.Zr t ((p.1.1.1,0),p.2)) := by
      intro t; rw [hcan,hcan]
      funext i
      have h := hp t i
      change Z1 t p i = _ at h
      change Z1 t p i = _
      rw [h]
      unfold shift a b
      change (_, _) = (((Z0 t p i).1 + _),_)
      congr 1
      abel
    refine ⟨?_,fun t => ⟨a t,b,hrel t⟩⟩
    rw [originalZeta,if_pos (show ∀ i, (originalProjection p).2 i 0 = 0 from hw)]
    symm
    refine zetaFull_original_shift D (originalEmbed (originalProjection p)) (markedProjection D p) a b rfl ?_ heff ?_ rfl hrel
    · exact heff
    · exact heff ▸ hb
  · have hg' : I.geom = .torus := by cases h : I.geom <;> simp_all
    filter_upwards [hW] with p hw
    have hrel : ∀ t, D.Zr t ((markedProjection D p).1.1,(markedProjection D p).2) =
      shift 0 0 (D.Zr t ((p.1.1.1,0),p.2)) := by
      intro t; rw [hcan,hcan]
      funext i
      simp [markedProjection,thetaInit,hg',shift]
    refine ⟨?_,fun t => ⟨0,0,hrel t⟩⟩
    rw [originalZeta,if_pos (show ∀ i, (originalProjection p).2 i 0 = 0 from hw)]
    symm
    refine zetaFull_original_shift D (originalEmbed (originalProjection p)) (markedProjection D p)
      (fun _ => 0) 0 rfl ?_ ?_ (by simp) rfl hrel <;> simp [markedProjection,B0eff,hg']


theorem original_exit_eq (D : ExitData I)
    (hcan : ∀ t p, D.Zr t p = origPath I D.Kt p.1.1 p.2 t) :
    originalRestricted D {p | originalZeta D p ≤ (D.T : ℝ≥0∞)} = D.totalExit := by
  have hm := measurable_stopTime' (originalZeta_stop D)
  have hm' := measurable_stopTime' (zetaFull_stop D)
  rw [totalExit_eq]
  rw [← (originalProjection_mp D).map_eq, ← (markedProjection_mp D).map_eq]
  rw [Measure.map_apply (measurable_originalProjection _) (measurableSet_le hm measurable_const),
    Measure.map_apply (measurable_markedProjection D) (measurableSet_le hm' measurable_const)]
  apply measure_congr
  filter_upwards [original_marked_ae D hcan] with p hp
  simp [hp.1]

/-- Averaging the independent exponential mark exactly gives the weighted exit integral. -/
theorem zetaFull_lintegral (D : ExitData I) (t : ℝ≥0) (g : Config D.N → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ q : Samp (UH D.N × ℝ) D.N,
      (if (t : ℝ≥0∞) < zetaFull D q then g (D.Zr t (q.1.1,q.2)) else 0)
      ∂(Pr (D.ν.prod (expMeasure 1)) D.W) = D.E t g := by
  haveI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let a := Aint D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr t
  have ha : Measurable a := by
    have hs := isStopTime_zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr D.hZ.cont D.hZ.adapted
    exact (Aint_adapted D.N I.ε D.A0 D.A D.M D.Cs I.geom D.Zr D.hZ.cont D.hZ.adapted hs t).mono (filt_le _) le_rfl
  let Φe : Samp (UH D.N × ℝ) D.N ≃ᵐ Samp (UH D.N) D.N × ℝ :=
    MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl (UH D.N)).prodCongr MeasurableEquiv.prodComm).trans
        MeasurableEquiv.prodAssoc.symm)
  have hPP : MeasurePreserving Φe (Pr (D.ν.prod (expMeasure 1)) D.W) (D.P.prod (expMeasure 1)) := by
    have h1 := measurePreserving_prodAssoc D.ν (expMeasure 1) (Measure.pi fun _ : Fin D.N => D.W)
    have h2 := (MeasurePreserving.id D.ν).prod (Measure.measurePreserving_swap
      (μ := expMeasure 1) (ν := Measure.pi fun _ : Fin D.N => D.W))
    have h3 := (measurePreserving_prodAssoc D.ν (Measure.pi fun _ : Fin D.N => D.W) (expMeasure 1)).symm
    exact h3.comp (h2.comp h1)
  let G : Samp (UH D.N) D.N × ℝ → ℝ≥0∞ := fun y =>
    if (t : ℝ≥0∞) < D.z1 y.1 ∧ a y.1 < y.2 then g (D.Zr t y.1) else 0
  have hG : Measurable G := Measurable.ite
    ((measurableSet_lt measurable_const (D.measurable_z1.comp measurable_fst)).inter
      (measurableSet_lt (ha.comp measurable_fst) measurable_snd))
    (hg.comp (((D.hZ.adapted t).mono (filt_le _) le_rfl).comp measurable_fst)) measurable_const
  have he : (fun q : Samp (UH D.N × ℝ) D.N => if (t : ℝ≥0∞) < zetaFull D q then g (D.Zr t (q.1.1,q.2)) else 0) = G ∘ Φe := by
    funext q
    have hz : (t : ℝ≥0∞) < zetaFull D q ↔ (t : ℝ≥0∞) < D.z1 (q.1.1,q.2) ∧ a (q.1.1,q.2) < q.1.2 := by
      rw [zetaFull,lt_min_iff,original_clock_before_iff]
    change _ = if (t : ℝ≥0∞) < D.z1 (q.1.1,q.2) ∧ a (q.1.1,q.2) < q.1.2 then _ else _
    by_cases h : (t : ℝ≥0∞) < zetaFull D q
    · simp [h,hz.mp h]
      rfl
    · simp [h,(not_congr hz).mp h]
  rw [he]
  change (∫⁻ q, G (Φe q) ∂(Pr (D.ν.prod (expMeasure 1)) D.W)) = _
  rw [← lintegral_map hG hPP.measurable, hPP.map_eq, lintegral_prod _ hG.aemeasurable]
  unfold ExitData.E
  refine lintegral_congr fun p => ?_
  by_cases hp : (t : ℝ≥0∞) < D.z1 p
  · have hfun : (fun e : ℝ => G (p,e)) = (Ioi (a p)).indicator (fun _ => g (D.Zr t p)) := by
      funext e; simp [G,hp,Set.indicator_apply]
    rw [hfun,lintegral_indicator measurableSet_Ioi,lintegral_const,Measure.restrict_apply_univ,if_pos hp,mul_comm]
    have hh := expMeasure_real_Ioi (Aint_nonneg' D.N I.ε D.A0 D.A D.M D.Cs D.hCs I.geom D.Zr t p)
    rw [measureReal_def] at hh
    rw [ExitData.surv,← hh,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · simp [G,hp]


/-- Transfer any shift invariant nonnegative test from the marked hierarchy to the
original restricted sample. -/
theorem original_lintegral_eq (D : ExitData I) (hN : 2 ≤ D.N)
    (hK : D.Kt = regKernel I (rStarE D.N I.ε / 2))
    (hcan : ∀ t p, D.Zr t p = origPath I D.Kt p.1.1 p.2 t)
    (t : ℝ≥0) (g : Config D.N → ℝ≥0∞) (hg : Measurable g)
    (hinv : ∀ a b z, g (shift a b z) = g z) :
    ∫⁻ p : Sp D.N, (if (t : ℝ≥0∞) < originalZeta D p then g (solAt I p.2 p.1.1 t) else 0)
      ∂(originalRestricted D) = D.E t g := by
  let F : Sp D.N → ℝ≥0∞ := fun p => if (t : ℝ≥0∞) < originalZeta D p then
      g (origPath I D.Kt p.1.1 p.2 t) else 0
  have hF : Measurable F := by
    let ν : Measure (Config D.N × ℝ) := 0
    have hZ : IsRegProcess D.Kt (fun u : Config D.N × ℝ => u.1) I.σ ν D.W
      (fun s p => origPath I D.Kt p.1.1 p.2 s) := original_regProcess I D.hK _ measurable_fst
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_stopTime' (originalZeta_stop D)))
      (hg.comp ((hZ.adapted t).mono (filt_le _) le_rfl)) measurable_const
  have hL : ∀ p : Sp D.N, (if (t : ℝ≥0∞) < originalZeta D p then g (solAt I p.2 p.1.1 t) else 0) = F p := by
    intro p
    by_cases h : (t : ℝ≥0∞) < originalZeta D p
    · simp only [F,if_pos h,(original_path_lifetime D hN hK hcan p t (zero_le.trans_lt h) h.le).2]
    · simp [F,h]
  simp_rw [hL]
  rw [← (originalProjection_mp D).map_eq, lintegral_map hF (measurable_originalProjection _)]
  rw [← zetaFull_lintegral D t g hg, ← (markedProjection_mp D).map_eq]
  have hG : Measurable (fun q : Samp (UH D.N × ℝ) D.N => if (t : ℝ≥0∞) < zetaFull D q then
      g (D.Zr t (q.1.1,q.2)) else 0) := Measurable.ite
    (measurableSet_lt measurable_const (measurable_stopTime' (zetaFull_stop D)))
    (hg.comp (((D.hZ.adapted t).mono (filt_le _) le_rfl).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))) measurable_const
  rw [lintegral_map hG (measurable_markedProjection D)]
  refine lintegral_congr_ae ?_
  filter_upwards [original_marked_ae D hcan] with p hp
  obtain ⟨a,b,hab⟩ := hp.2 t
  simp only [F,hab,hinv,hcan t ((p.1.1.1,0),p.2)]
  rw [hp.1]
  rfl


def originalBox (N : ℕ) (r : ℝ) : Set (Sp N) :=
  {p | ∀ i, ‖(p.1.1 i).1‖ ≤ r}

theorem originalBox_mono (N : ℕ) : Monotone (originalBox N) :=
  fun _ _ h _ hp i => (hp i).trans h

theorem originalBox_measurable (N : ℕ) (r : ℝ) : MeasurableSet (originalBox N r) := by
  rw [show originalBox N r = ⋂ i : Fin N, {p : Sp N | ‖(p.1.1 i).1‖ ≤ r} from by
    ext p; simp [originalBox]]
  exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const

theorem originalBox_union (N : ℕ) : (⋃ n : ℕ, originalBox N n) = univ := by
  ext p
  simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
  obtain ⟨B,hB⟩ := finite_range (fun i : Fin N => ‖(p.1.1 i).1‖) |>.bddAbove
  obtain ⟨n,hn⟩ := exists_nat_ge B
  exact ⟨n,fun i => (hB ⟨i,rfl⟩).trans hn⟩

theorem originalRestricted_eq (D : ExitData I) :
    originalRestricted D = (PP D.fIn D.N D.W).restrict (originalBox D.N D.ρ0) := by
  haveI : IsProbabilityMeasure D.W := D.hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  haveI : IsProbabilityMeasure (initialMeasure D.fIn) := initialMeasure_isProb _ D.hf.2.2.2.2.1
  unfold originalRestricted originalInit PP margin Pr
  rw [Measure.restrict_prod_eq_prod_univ,Measure.restrict_prod_eq_prod_univ]
  congr 1
  ext p; simp [originalBox]

theorem original_measure_limit {N : ℕ} (μ : Measure (Sp N)) (s : Set (Sp N)) (hs : MeasurableSet s) (B : ℝ≥0∞)
    (h : ∀ n : ℕ, μ.restrict (originalBox N n) s ≤ B) : μ s ≤ B := by
  have he : (⋃ n : ℕ, s ∩ originalBox N n) = s := by
    rw [← Set.inter_iUnion,originalBox_union,Set.inter_univ]
  have hm : Monotone fun n : ℕ => s ∩ originalBox N n := fun a b hab =>
    Set.inter_subset_inter_right s (originalBox_mono N (show (a : ℝ) ≤ (b : ℝ) by exact_mod_cast hab))
  rw [← he,hm.measure_iUnion]
  exact iSup_le fun n => by simpa [Measure.restrict_apply hs] using h n

theorem original_lintegral_limit {N : ℕ} (μ : Measure (Sp N)) (g : Sp N → ℝ≥0∞) (B : ℝ≥0∞)
    (h : ∀ n : ℕ, ∫⁻ p in originalBox N n, g p ∂μ ≤ B) : ∫⁻ p, g p ∂μ ≤ B := by
  have hmono : Monotone fun n : ℕ => originalBox N (n : ℝ) := fun a b hab =>
    originalBox_mono N (show (a : ℝ) ≤ (b : ℝ) by exact_mod_cast hab)
  have hdir := hmono.directed_le
  rw [← Measure.restrict_univ (μ := μ), ← originalBox_union N, setLIntegral_iUnion_of_directed _ hdir]
  exact iSup_le h


/-- Uniform choices of the hierarchy and exit constants.  This data is retained for T5,
so the signed flux estimate uses the very same stop as T4. -/
structure OriginalParams (I : Interaction) (α Mα Λ : ℝ) where
  T : ℝ≥0
  c : StopConsts
  A0 : ℝ
  Cs : ℝ
  CA : ℝ
  N0 : ℕ
  hα : 0 < α
  hT : 0 < T
  hc : c.Ok I T
  h4l0 : 4 * c.l0 < α
  hCs : 0 ≤ Cs
  hCA : 0 ≤ CA
  hA : A0 < c.A
  hN0 : 2 ≤ N0
  small : ∀ N : ℕ, 3 ≤ N → N < N0 → 1 ≤ c.C * failureRate I N
  weights : ∀ N ≥ N0, ∀ [NeZero N] (fIn : Phase → ℝ), IsInitialDensity I.geom α Mα Λ fIn →
      ∀ (ρ0 : ℝ) {Kt : Pos → Pos} (_ : RegKernel I (rStarE N I.ε / 2) Kt) (W : Measure C(ℝ≥0, Pos)) (_ : IsWienerMeasure W)
        (Zr : ℝ≥0 → Samp (UH N) N → Config N),
        IsRegProcess Kt (fun u : UH N => u.1) I.σ
          (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) W Zr →
        ∀ t : ℝ≥0, t ≤ T → ∀ k (hk : 0 < k) (hkN : k ≤ N),
          Ynorm I N hk c.l0 c.κ t
            (muK N I.ε A0 c.A c.M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) W Zr hkN t)
            ≤ ENNReal.ofReal (c.C0 ^ k) ∧
          (∀ (hlt : k < N) (i : Fin k),
            LpW I N hk c.l0 c.κ t (Jflux I N k i
              (muK N I.ε A0 c.A c.M Cs I.geom (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) W Zr (Nat.succ_le_of_lt hlt) t))
            ≤ ENNReal.ofReal (CA * c.C0 ^ (k+1)))
  exit : ∀ D : ExitData I, D.α = α → D.Mα = Mα → D.Λ = Λ →
    D.l0 = c.l0 → D.C0 = c.C0 → D.CA = CA → D.M = c.M → D.T ≤ T → D.Cs ≤ Cs →
    A0 ≤ D.A0 → c.A ≤ D.A → N0 ≤ D.N → D.totalExit ≤ ENNReal.ofReal (c.C * failureRate I D.N)

private theorem failureRate_pos_orig (I : Interaction) (N : ℕ) (hN : 2 ≤ N) : 0 < failureRate I N := by
  unfold failureRate
  have hN' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  split_ifs
  · exact Real.rpow_pos_of_pos (by linarith) _
  · exact one_div_pos.mpr (Real.log_pos hN')

theorem original_params_exists (htot : ExitTotalStatement I) (α Mα Λ : ℝ) (hα : 0 < α) :
    Nonempty (OriginalParams I α Mα Λ) := by
  obtain ⟨A0m,hA0m⟩ := htot α Mα Λ hα
  let A0 := max A0m 0
  obtain ⟨l0,hl0,h4,h2c,C0,hC0,hweights⟩ := prop_weights I α Mα Λ hα A0
  obtain ⟨A1,M1,hexit⟩ := hA0m l0 C0
  let A := max A1 A0 + 1
  let M := max M1 1
  have hM : 1 ≤ M := le_max_right _ _
  obtain ⟨κ,Cs,CA,T,Nw,hκ,hCs,hCA,hT,hNw,hTk,hW⟩ := hweights A M hM
  obtain ⟨C,Nexit,hE⟩ := hexit M le_rfl CA T Cs
  let N0 := max Nw Nexit
  let B := ∑ n ∈ Finset.Icc 3 N0, (failureRate I n)⁻¹
  have hBn : 0 ≤ B := by
    apply Finset.sum_nonneg
    intro n hn
    exact inv_nonneg.mpr (failureRate_pos_orig I n (by have := (Finset.mem_Icc.mp hn).1; omega)).le
  let C' := max C B
  have hsmall : ∀ N : ℕ, 3 ≤ N → N < N0 → 1 ≤ C' * failureRate I N := by
    intro N hN hlt
    have hF := failureRate_pos_orig I N (by omega)
    have hmem : N ∈ Finset.Icc 3 N0 := Finset.mem_Icc.mpr ⟨hN,hlt.le⟩
    have hB : (failureRate I N)⁻¹ ≤ B := Finset.single_le_sum
      (fun n hn => inv_nonneg.mpr (failureRate_pos_orig I n (by have := (Finset.mem_Icc.mp hn).1; omega)).le) hmem
    have hC' : B ≤ C' := le_max_right _ _
    calc 1 = (failureRate I N)⁻¹ * failureRate I N := (inv_mul_cancel₀ hF.ne').symm
      _ ≤ C' * failureRate I N := mul_le_mul_of_nonneg_right (hB.trans hC') hF.le
  have hA0 : A0m ≤ A0 := le_max_left _ _
  have hA1 : A1 ≤ A := by dsimp [A]; linarith [le_max_left A1 A0]
  have hA : A0 < A := by dsimp [A]; linarith [le_max_right A1 A0]
  have hAn : 0 ≤ A := (le_max_right A0m 0).trans hA.le
  have hc : (StopConsts.mk A M l0 κ C0 C' (2 * CA * C0 ^ 3)).Ok I T :=
    ⟨hl0,h2c,hκ.le,(le_div_iff₀ hκ).mp hTk,hAn,hM,hC0⟩
  refine ⟨{
    T := T
    c := ⟨A,M,l0,κ,C0,C',2 * CA * C0 ^ 3⟩
    A0 := A0
    Cs := Cs
    CA := CA
    N0 := N0
    hα := hα
    hT := hT
    hc := hc
    h4l0 := h4
    hCs := hCs.le
    hCA := hCA
    hA := hA
    hN0 := hNw.trans (le_max_left _ _)
    small := hsmall
    weights := ?_
    exit := ?_ }⟩
  · intro N hN inst fIn hf ρ0 Kt hK W hW' Zr hZ t ht k hk hkN
    exact hW N ((le_max_left _ _).trans hN) fIn hf ρ0 hK W hW' Zr hZ t ht k hk hkN
  · intro D hα' hMα' hΛ' hl0' hC0' hCA' hM' hT' hCs' hA0' hA' hN'
    refine (hE D hα' hMα' hΛ' hl0' hC0' hCA' hM' hT' hCs' (hA0.trans hA0') (hA1.trans hA') ((le_max_right _ _).trans hN')).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (failureRate_pos_orig I D.N ((hNw.trans (le_max_left _ _)).trans hN')).le)


namespace OriginalParams

variable {α Mα Λ : ℝ} (P : OriginalParams I α Mα Λ)

/-- Build the data at an arbitrary truncation radius; the process and stop do not depend
on this radius. -/
@[reducible] noncomputable def data (N : ℕ) (hN : P.N0 ≤ N) (fIn : Phase → ℝ)
    (hf : IsInitialDensity I.geom α Mα Λ fIn) (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) (ρ0 : ℝ) : ExitData I := by
  haveI : NeZero N := ⟨by have := P.hN0.trans hN; omega⟩
  haveI : IsProbabilityMeasure unifBall := unifBall_isProbabilityMeasure
  haveI : IsProbabilityMeasure (initialMeasure fIn) := initialMeasure_isProb _ hf.2.2.2.2.1
  have hr : 0 < rStarE N I.ε / 2 := by linarith [rStarE_pos N (P.hN0.trans hN) I.ε]
  let Kt := regKernel I (rStarE N I.ε / 2)
  let Zr : ℝ≥0 → Samp (UH N) N → Config N := fun t p => origPath I Kt p.1.1 p.2 t
  have hK := regKernel_isRegKernel I hr
  haveI : IsFiniteMeasure (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) := by
    unfold nuH; infer_instance
  have hZ : IsRegProcess Kt (fun u : UH N => u.1) I.σ
      (nuH I N (Measure.pi fun _ : Fin N => initialMeasure fIn) ρ0) W Zr :=
    original_regProcess I hK _ measurable_fst
  have hYJ := P.weights N hN fIn hf ρ0 hK W hW Zr hZ
  exact {
    N := N
    α := α
    Mα := Mα
    Λ := Λ
    fIn := fIn
    ρ0 := ρ0
    A0 := P.A0
    A := P.c.A
    M := P.c.M
    Cs := P.Cs
    l0 := P.c.l0
    κ := P.c.κ
    C0 := P.c.C0
    CA := P.CA
    T := P.T
    Kt := Kt
    W := W
    Zr := Zr
    hα := P.hα
    hf := hf
    hl0 := P.hc.1
    h4l0 := P.h4l0
    h2c := P.hc.2.1
    hκ := P.hc.2.2.1
    hCs := P.hCs
    hT := P.hc.2.2.2.1
    hC0 := P.hc.2.2.2.2.2.2
    hCA := P.hCA
    hA := P.hA
    hM := P.hc.2.2.2.2.2.1
    hK := hK
    hW := hW
    hZ := hZ
    hY := fun t ht k hk hkN => (hYJ t ht k hk hkN).1
    hJ := fun t ht k hk hlt i => (hYJ t ht k hk hlt.le).2 hlt i }

theorem data_exit (N : ℕ) (hN : P.N0 ≤ N) (fIn : Phase → ℝ)
    (hf : IsInitialDensity I.geom α Mα Λ fIn) (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) (ρ0 : ℝ) :
    (P.data N hN fIn hf W hW ρ0).totalExit ≤ ENNReal.ofReal (P.c.C * failureRate I N) :=
  P.exit _ rfl rfl rfl rfl rfl rfl rfl le_rfl le_rfl le_rfl le_rfl hN

/-- The same expression for the stop at every truncation radius. -/
theorem data_stop_eq (N : ℕ) (hN : P.N0 ≤ N) (fIn : Phase → ℝ)
    (hf : IsInitialDensity I.geom α Mα Λ fIn) (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) (r r' : ℝ) :
    originalZeta (P.data N hN fIn hf W hW r) = originalZeta (P.data N hN fIn hf W hW r') := rfl

noncomputable def stop (N : ℕ) (fIn : Phase → ℝ)
    (hf : IsInitialDensity I.geom α Mα Λ fIn) (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) : Sp N → ℝ≥0∞ :=
  if hN : P.N0 ≤ N then originalZeta (P.data N hN fIn hf W hW 0) else fun _ => 0

theorem stop_big (N : ℕ) (hN : P.N0 ≤ N) (fIn : Phase → ℝ)
    (hf : IsInitialDensity I.geom α Mα Λ fIn) (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) (r : ℝ) :
    P.stop N fIn hf W hW = originalZeta (P.data N hN fIn hf W hW r) := by
  rw [stop,dif_pos hN]
  exact P.data_stop_eq N hN fIn hf W hW 0 r

theorem stop_small (N : ℕ) (hN : N < P.N0) (fIn : Phase → ℝ)
    (hf : IsInitialDensity I.geom α Mα Λ fIn) (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) :
    P.stop N fIn hf W hW = fun _ => 0 := by simp [stop,not_le.mpr hN]

theorem stop_isStopTime (N : ℕ) (fIn : Phase → ℝ)
    (hf : IsInitialDensity I.geom α Mα Λ fIn) (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) : IsStopTime (P.stop N fIn hf W hW) := by
  by_cases hN : P.N0 ≤ N
  · rw [P.stop_big N hN fIn hf W hW 0]
    exact originalZeta_stop _
  · rw [P.stop_small N (not_le.mp hN) fIn hf W hW]
    intro t; simp

theorem stop_symm (N : ℕ) (fIn : Phase → ℝ)
    (hf : IsInitialDensity I.geom α Mα Λ fIn) (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) (π : Equiv.Perm (Fin N)) (p : Sp N) :
    P.stop N fIn hf W hW (permSp π p) = P.stop N fIn hf W hW p := by
  by_cases hN : P.N0 ≤ N
  · rw [P.stop_big N hN fIn hf W hW 0]
    exact originalZeta_perm (P.data N hN fIn hf W hW 0) (fun _ _ => rfl) π p
  · rw [P.stop_small N (not_le.mp hN) fIn hf W hW]

theorem stop_adapted (N : ℕ) (fIn : Phase → ℝ)
    (hf : IsInitialDensity I.geom α Mα Λ fIn) (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) (t : ℝ≥0) :
    Measurable[filt t] (fun p : Sp N => solAt I p.2 p.1.1 (stopT (P.stop N fIn hf W hW p) t)) := by
  by_cases hN : P.N0 ≤ N
  · rw [P.stop_big N hN fIn hf W hW 0]
    exact originalZeta_adapted (P.data N hN fIn hf W hW 0) (P.hN0.trans hN) rfl (fun _ _ => rfl) t
  · rw [P.stop_small N (not_le.mp hN) fIn hf W hW]
    simp only [stopT,min_zero,ENNReal.toNNReal_zero,solAt_zero_orig]
    exact measurable_fst.comp (measurable_filt_fst t)

theorem stop_life (N : ℕ) (fIn : Phase → ℝ)
    (hf : IsInitialDensity I.geom α Mα Λ fIn) (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) (p : Sp N) :
    P.stop N fIn hf W hW p ≤ lifetime I p.2 p.1.1 ∧
      (P.stop N fIn hf W hW p = 0 ∨ P.stop N fIn hf W hW p = ⊤ ∨
        P.stop N fIn hf W hW p < lifetime I p.2 p.1.1) := by
  by_cases hN : P.N0 ≤ N
  · rw [P.stop_big N hN fIn hf W hW 0]
    exact originalZeta_life (P.data N hN fIn hf W hW 0) (P.hN0.trans hN) rfl (fun _ _ => rfl) p
  · rw [P.stop_small N (not_le.mp hN) fIn hf W hW]
    exact ⟨zero_le,Or.inl rfl⟩

theorem stop_good (N : ℕ) (fIn : Phase → ℝ)
    (hf : IsInitialDensity I.geom α Mα Λ fIn) (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) (p : Sp N) (t : ℝ≥0) (h : (t : ℝ≥0∞) < lifetime I p.2 p.1.1)
    (ht : (t : ℝ≥0∞) < P.stop N fIn hf W hW p) :
    Good I.ε I.geom N P.c.M P.c.A 0 (solOf I h t) := by
  by_cases hN : P.N0 ≤ N
  · rw [P.stop_big N hN fIn hf W hW 0] at ht
    exact originalZeta_good (P.data N hN fIn hf W hW 0) (P.hN0.trans hN) rfl (fun _ _ => rfl) p t h ht
  · rw [P.stop_small N (not_le.mp hN) fIn hf W hW] at ht
    exact (not_lt_zero ht).elim

theorem stop_prob (N : ℕ) (hN : 3 ≤ N) (fIn : Phase → ℝ)
    (hf : IsInitialDensity I.geom α Mα Λ fIn) (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) :
    PP fIn N W {p | P.stop N fIn hf W hW p ≤ (P.T : ℝ≥0∞)} ≤ ENNReal.ofReal (P.c.C * failureRate I N) := by
  haveI : IsProbabilityMeasure (initialMeasure fIn) := initialMeasure_isProb _ hf.2.2.2.2.1
  haveI : IsProbabilityMeasure W := hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  haveI : IsProbabilityMeasure (PP fIn N W) := by unfold PP margin Pr; infer_instance
  by_cases hNb : P.N0 ≤ N
  · apply original_measure_limit _ _ (measurableSet_le (measurable_stopTime' (P.stop_isStopTime N fIn hf W hW)) measurable_const)
    intro n
    let D := P.data N hNb fIn hf W hW n
    rw [P.stop_big N hNb fIn hf W hW n]
    have hr := originalRestricted_eq D
    change originalRestricted D = (PP fIn N W).restrict (originalBox N n) at hr
    rw [← hr]
    have he := original_exit_eq D (fun _ _ => rfl)
    change originalRestricted D {p | originalZeta D p ≤ (P.T : ℝ≥0∞)} = _ at he
    rw [he]
    exact P.data_exit N hNb fIn hf W hW n
  · calc _ ≤ PP fIn N W univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ ≤ _ := by simpa using ENNReal.ofReal_le_ofReal (P.small N hN (not_le.mp hNb))

theorem stop_dual (N : ℕ) (fIn : Phase → ℝ)
    (hf : IsInitialDensity I.geom α Mα Λ fIn) (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) : DualBound I N fIn W P.T P.c (P.stop N fIn hf W hW) := by
  intro k hk ι hι t ht h hm hinv
  by_cases hN : P.N0 ≤ N
  · apply original_lintegral_limit
    intro n
    let D := P.data N hN fIn hf W hW n
    rw [P.stop_big N hN fIn hf W hW n]
    have hr := originalRestricted_eq D
    change originalRestricted D = (PP fIn N W).restrict (originalBox N n) at hr
    rw [← hr]
    let g : Config N → ℝ≥0∞ := fun z => h (fun l => z (ι l))
    have hg : Measurable g := hm.comp (measurable_pi_iff.mpr fun l => measurable_pi_apply _)
    have hgi : ∀ a b z, g (shift a b z) = g z := fun a b z => hinv a b (fun l => z (ι l))
    have he := original_lintegral_eq D (P.hN0.trans hN) rfl (fun _ _ => rfl) t g hg hgi
    change (∫⁻ p : Sp N, (if (t : ℝ≥0∞) < originalZeta D p then h (fun l => solAt I p.2 p.1.1 t (ι l)) else 0)
      ∂originalRestricted D) = D.E t g at he
    rw [he]
    exact dual_relabel D hk ι hι ht hm (fun a z => by
      have he : shift a 0 z = translate a z := by funext l; simp [shift,translate]
      rw [← he]; exact hinv a 0 z)
  · rw [P.stop_small N (not_le.mp hN) fIn hf W hW]
    simp


end OriginalParams


def StopExtras (I : Interaction) {N : ℕ} (ζ : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ → ℝ≥0∞) : Prop :=
  IsStopTime (fun p : Samp (Config N × ℝ) N => ζ ((p.1.1, p.2), p.1.2)) ∧
  (∀ (σ : Equiv.Perm (Fin N)) (p : Samp (Config N × ℝ) N),
    ζ (((fun i => p.1.1 (σ i)), fun i => p.2 (σ i)), p.1.2) = ζ ((p.1.1, p.2), p.1.2)) ∧
  (∀ t : ℝ≥0, Measurable[filt t] (fun p : Samp (Config N × ℝ) N =>
    solAt I p.2 p.1.1 (min (t : ℝ≥0∞) (ζ ((p.1.1, p.2), p.1.2))).toNNReal)) ∧
  (∀ ω : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ, ζ ω = 0 ∨ ζ ω = ⊤ ∨ ζ ω < lifetime I ω.1.2 ω.1.1)

theorem stop_in_original_variables (htot : ExitTotalStatement I) (α Mα Λ : ℝ) (hα : 0 < α) :
    ∃ (T : ℝ≥0) (C A M l0 κ C0 : ℝ), 0 < T ∧ ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W → ∀ N : ℕ, 3 ≤ N → ∃ ζ : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ → ℝ≥0∞,
        Measurable ζ ∧ StopExtras I ζ ∧ (∀ ω, ζ ω ≤ lifetime I ω.1.2 ω.1.1) ∧
        (((Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W)).prod
          (ProbabilityTheory.expMeasure 1)) {ω | ζ ω ≤ (T : ℝ≥0∞)} ≤ ENNReal.ofReal (C * failureRate I N) ∧
        (∀ (ω : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ) (t : ℝ≥0) (h : (t : ℝ≥0∞) < lifetime I ω.1.2 ω.1.1), (t : ℝ≥0∞) < ζ ω →
          Good I.ε I.geom N M A 0 (solOf I h t)) ∧
        (∀ (k : ℕ) (hk : 0 < k) (ι : Fin k → Fin N), Function.Injective ι → ∀ t : ℝ≥0, t ≤ T →
          ∀ h : (Fin k → Phase) → ℝ≥0∞, Measurable h → (∀ a b z, h (shift a b z) = h z) →
            ∫⁻ ω, (if (t : ℝ≥0∞) < ζ ω then h (fun l => solAt I ω.1.2 ω.1.1 t (ι l)) else 0)
              ∂(((Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W)).prod
                (ProbabilityTheory.expMeasure 1))
            ≤ ENNReal.ofReal (C0 ^ k) ^ (1 / 256 : ℝ) *
              (∫⁻ z in Aset I.ε I.geom N A k, h z ^ (256 / 255 : ℝ) *
                ENNReal.ofReal (wk I N hk l0 κ t z) ^ (-(1 / 255 : ℝ))) ^ (255 / 256 : ℝ)) := by
  obtain ⟨P⟩ := original_params_exists htot α Mα Λ hα
  refine ⟨P.T,P.c.C,P.c.A,P.c.M,P.c.l0,P.c.κ,P.c.C0,P.hT,?_⟩
  intro fIn hf W hW N hN
  let ζ := P.stop N fIn hf W hW
  let ζ' : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ → ℝ≥0∞ := ζ ∘ toSp
  have hs := P.stop_isStopTime N fIn hf W hW
  have hm : Measurable ζ := measurable_stopTime' hs
  have hto : Measurable (toSp (N := N)) := by unfold toSp; fun_prop
  haveI : IsProbabilityMeasure (initialMeasure fIn) := initialMeasure_isProb _ hf.2.2.2.2.1
  haveI : IsProbabilityMeasure W := hW.isProbabilityMeasure
  have hmp := toSp_measurePreserving fIn N W
  refine ⟨ζ',hm.comp hto,?_,fun ω => (P.stop_life N fIn hf W hW (toSp ω)).1,?_,?_,?_⟩
  · refine ⟨hs,?_,?_,?_⟩
    · intro σ p
      exact P.stop_symm N fIn hf W hW σ p
    · intro t
      exact P.stop_adapted N fIn hf W hW t
    · intro ω
      exact (P.stop_life N fIn hf W hW (toSp ω)).2
  · change (((Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W)).prod
      (expMeasure 1)) (toSp ⁻¹' {p | ζ p ≤ (P.T : ℝ≥0∞)}) ≤ _
    rw [hmp.measure_preimage (measurableSet_le hm measurable_const).nullMeasurableSet]
    exact P.stop_prob N hN fIn hf W hW
  · intro ω t h ht
    exact P.stop_good N fIn hf W hW (toSp ω) t h ht
  · intro k hk ι hι t ht h hmeas hinv
    let F : Sp N → ℝ≥0∞ := fun p =>
      if (t : ℝ≥0∞) < ζ p then h (fun l => solAt I p.2 p.1.1 t (ι l)) else 0
    have hF : Measurable F := by
      have hst := P.stop_adapted N fIn hf W hW t
      have hst' : Measurable (fun p : Sp N => solAt I p.2 p.1.1 (stopT (ζ p) t)) :=
        hst.mono (filt_le _) le_rfl
      let G : Sp N → ℝ≥0∞ := fun p => if (t : ℝ≥0∞) < ζ p then
        h (fun l => solAt I p.2 p.1.1 (stopT (ζ p) t) (ι l)) else 0
      have hG : Measurable G := Measurable.ite (measurableSet_lt measurable_const hm)
        (hmeas.comp ((measurable_pi_iff.mpr fun l => measurable_pi_apply (ι l)).comp hst')) measurable_const
      have he : F = G := by
        funext p
        by_cases hp : (t : ℝ≥0∞) < ζ p
        · simp [F,G,hp,stopT_of_lt' hp]
        · simp [F,G,hp]
      rw [he]; exact hG
    change (∫⁻ ω, F (toSp ω) ∂_) ≤ _
    rw [← lintegral_map hF hto,hmp.map_eq]
    exact P.stop_dual N fIn hf W hW k hk ι hι t ht h hmeas hinv



end VPFPChaos.Stops

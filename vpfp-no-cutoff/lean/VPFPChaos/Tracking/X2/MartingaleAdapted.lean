module

public import VPFPChaos.Tracking.X2.MartingaleApp
public import VPFPChaos.Infra.Dynkin.Straddle
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# X2: adaptedness of the pathwise martingale functional

The pathwise martingale functional
`trkX2_mart ν f (Z ω) t = f (Z ω t) - f (Z ω 0) - ∫_0^t L f (Z ω s) ds`
is adapted to the past filtration as soon as the underlying path is adapted,
the terminal states are adapted, the generator integrand is adapted at each
deterministic time, and the integrand is continuous in time along each path.

The proof writes the interval integral as the pointwise limit of left-endpoint
Riemann sums over the uniform mesh `mesh 0 t n ·` of `Infra/Dynkin/Mesh.lean`.
Each Riemann sum is a finite sum of `filt t`-measurable functions, and the
pointwise limit of measurable functions into `ℝ` is measurable.  We prove the
general interval-integral lemma and then specialise it to `trkX2_mart`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory ProbabilityTheory Set Classical Filter Topology
open scoped NNReal ENNReal

/-- A pointwise limit of functions measurable for a fixed `σ`-algebra is measurable. -/
private lemma trkX2_measurable_of_tendsto_filt {Ω : Type*} {m : MeasurableSpace Ω}
    {F : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hF : ∀ n, Measurable[m] (F n))
    (hlim : ∀ ω, Tendsto (fun n => F n ω) atTop (𝓝 (G ω))) :
    Measurable[m] G := by
  have hlim' : Tendsto F atTop (𝓝 G) := tendsto_pi_nhds.mpr hlim
  exact @measurable_of_tendsto_metrizable Ω ℝ m _ _ _ _ F G hF hlim'

/-- The clamp of `u` to `[0, t]`, used to extend a function continuous on `[0, t]`. -/
private noncomputable def trkX2_clamp (t : ℝ) (u : ℝ) : ℝ := max 0 (min u t)

/-- The clamp to `[0, t]` is continuous. -/
private lemma trkX2_clamp_continuous (t : ℝ) :
    Continuous (fun u : ℝ => trkX2_clamp t u) := by
  unfold trkX2_clamp
  exact continuous_const.max (continuous_id.min continuous_const)

/-- The clamp to `[0, t]` lands in `[0, t]`. -/
private lemma trkX2_clamp_mem {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    trkX2_clamp t u ∈ Icc (0 : ℝ) t := by
  unfold trkX2_clamp
  constructor
  · exact le_max_left _ _
  · exact max_le ht (min_le_right _ _)

/-- The clamp of a nonpositive number is zero. -/
private lemma trkX2_clamp_eq_zero {t u : ℝ} (hu : u ≤ 0) (ht : 0 ≤ t) :
    trkX2_clamp t u = 0 := by
  unfold trkX2_clamp
  rw [min_eq_left (hu.trans ht), max_eq_left hu]

/-- The clamp of a number at least `t` is `t`. -/
private lemma trkX2_clamp_eq_right {t u : ℝ} (hu : t ≤ u) (ht : 0 ≤ t) :
    trkX2_clamp t u = t := by
  unfold trkX2_clamp
  rw [min_eq_right hu, max_eq_right ht]

/-- Mesh points are at or after the left endpoint. -/
private lemma trkX2_mesh_ge (s t : ℝ≥0) (n m : ℕ) :
    s ≤ VPFPChaos.Dynkin.mesh s t n m := by
  unfold VPFPChaos.Dynkin.mesh
  exact le_self_add

/-- Measurability with respect to the past filtration `filt t` of an interval integral
of an adapted continuous integrand. -/
theorem trkX2_intervalIntegral_adapted {N : ℕ} {T : ℝ} (t : ℝ≥0) (ht : (t : ℝ) ≤ T)
    {F : ℝ → Config N × Noise N → ℝ}
    (hFad : ∀ (s : ℝ≥0), StronglyMeasurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N) s]
      (fun ω => F (s : ℝ) ω))
    (hFcont : ∀ ω, ContinuousOn (fun s => F s ω) (Icc (0 : ℝ) T)) :
    StronglyMeasurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N) t]
      (fun ω => ∫ u in (0 : ℝ)..(t : ℝ), F u ω) := by
  have ht0 : 0 ≤ (t : ℝ) := t.2
  -- The Riemann sums at mesh `0, t, n`.
  set R : ℕ → Config N × Noise N → ℝ := fun n ω =>
    ∑ m ∈ Finset.range n, ((t : ℝ) / (n : ℝ)) * F ((VPFPChaos.Dynkin.mesh 0 t n m : ℝ≥0) : ℝ) ω
    with hRdef
  have hRmeas : ∀ n, Measurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N) t] (R n) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      have hzero : R 0 = fun _ => (0 : ℝ) := by
        funext ω; simp [R]
      rw [hzero]
      exact measurable_const
    · refine Finset.measurable_sum _ fun m hm => ?_
      have hmn : m < n := Finset.mem_range.mp hm
      have hle : VPFPChaos.Dynkin.mesh 0 t n m ≤ t := by
        have hmono := VPFPChaos.Dynkin.mesh_mono (s := (0 : ℝ≥0)) (t := t) (by positivity) (n := n)
          (m := m) (m' := n) (by omega)
        have hlast := VPFPChaos.Dynkin.mesh_last (s := (0 : ℝ≥0)) (t := t)
          (n := n) (Nat.pos_of_ne_zero hn) (by positivity)
        simpa [hlast, VPFPChaos.Dynkin.mesh_zero] using hmono
      have hterm : StronglyMeasurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N) t]
          (fun ω => F ((VPFPChaos.Dynkin.mesh 0 t n m : ℝ≥0) : ℝ) ω) :=
        (hFad (VPFPChaos.Dynkin.mesh 0 t n m)).mono
          (VPFPChaos.Dynkin.filt_mono hle)
      exact hterm.measurable.const_mul _
  -- Pointwise convergence to the interval integral.
  have hconv : ∀ ω, Tendsto (fun n => R n ω) atTop
      (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), F u ω)) := by
    intro ω
    let g : ℝ → ℝ := fun u => F (trkX2_clamp (t : ℝ) u) ω
    have hgcont : Continuous g :=
      (hFcont ω).comp_continuous (trkX2_clamp_continuous _)
        (fun u => Icc_subset_Icc le_rfl ht (trkX2_clamp_mem ht0 u))
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) (t : ℝ)) (f := fun u : ℝ => F u ω)
      ((hFcont ω).mono (Icc_subset_Icc le_rfl ht))
    have hbound : ∀ u : ℝ, |g u| ≤ max B (max |F 0 ω| |F (t : ℝ) ω|) := by
      intro u
      by_cases hu0 : u ≤ 0
      · have hgu : g u = F 0 ω := by
          simp only [g]
          rw [trkX2_clamp_eq_zero hu0 ht0]
        rw [hgu]
        exact (le_max_left _ _).trans (le_max_right _ _)
      · by_cases hut : (t : ℝ) ≤ u
        · have hgu : g u = F (t : ℝ) ω := by
            simp only [g]
            rw [trkX2_clamp_eq_right hut ht0]
          rw [hgu]
          exact (le_max_right _ _).trans (le_max_right _ _)
        · have humem : u ∈ Icc (0 : ℝ) (t : ℝ) := ⟨le_of_not_ge hu0, le_of_not_ge hut⟩
          have hgu : g u = F u ω := by
            simp only [g]
            congr 1
            unfold trkX2_clamp
            rw [min_eq_left humem.2, max_eq_right humem.1]
          rw [hgu]
          exact (hB u humem).trans (le_max_left _ _)
    have hriem := VPFPChaos.Dynkin.tendsto_riemann_mesh 0 t (by positivity : (0 : ℝ≥0) ≤ t)
      g hgcont.measurable hbound 0 (fun u _ => hgcont.continuousAt)
    have hsum : ∀ n, R n ω = ∑ m ∈ Finset.range n,
        (((t - 0 : ℝ≥0) / n : ℝ)) * g (VPFPChaos.Dynkin.mesh 0 t n m) := by
      intro n
      refine Finset.sum_congr rfl fun m hm => ?_
      by_cases hn : n = 0
      · subst hn; simp at hm
      · have hmem : VPFPChaos.Dynkin.mesh 0 t n m ∈ Icc (0 : ℝ≥0) t := by
          refine ⟨trkX2_mesh_ge 0 t n m, ?_⟩
          have hmn : m ≤ n := by
            have hm' : m < n := Finset.mem_range.mp hm
            omega
          have hle : VPFPChaos.Dynkin.mesh 0 t n m ≤ VPFPChaos.Dynkin.mesh 0 t n n :=
            VPFPChaos.Dynkin.mesh_mono (by positivity : (0 : ℝ≥0) ≤ t) hmn
          rw [VPFPChaos.Dynkin.mesh_last 0 t (Nat.pos_of_ne_zero hn) (by positivity)] at hle
          exact hle
        have hclamp : trkX2_clamp ((t : ℝ≥0) : ℝ) ((VPFPChaos.Dynkin.mesh 0 t n m : ℝ≥0) : ℝ)
            = ((VPFPChaos.Dynkin.mesh 0 t n m : ℝ≥0) : ℝ) := by
          unfold trkX2_clamp
          rw [min_eq_left (by exact_mod_cast hmem.2), max_eq_right (by exact_mod_cast hmem.1)]
        simp only [g, hclamp, NNReal.coe_sub zero_le, NNReal.coe_zero, sub_zero]
    have hint : (∫ u in (((0 : ℝ≥0) : ℝ))..(t : ℝ), g u) =
        ∫ u in (0 : ℝ)..(t : ℝ), F u ω := by
      simp only [NNReal.coe_zero]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le ht0] at hu
      simp only [g]
      congr 1
      unfold trkX2_clamp
      rw [min_eq_left hu.2, max_eq_right hu.1]
    rw [hint] at hriem
    exact hriem.congr' (Filter.Eventually.of_forall fun n => (hsum n).symm)
  exact (trkX2_measurable_of_tendsto_filt hRmeas hconv).stronglyMeasurable

/-- Adaptedness of the pathwise martingale functional of a scalar state function `f`. -/
theorem trkX2_martFunc_adapted {N : ℕ} {T : ℝ} (t : ℝ≥0) (ht : (t : ℝ) ≤ T)
    {ν : ℝ} {f : Config N → ℝ} {Z : Config N × Noise N → ℝ → Config N}
    (hfZ : ∀ (s : ℝ≥0), StronglyMeasurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N) s]
      (fun ω => f (Z ω (s : ℝ))))
    (hGad : ∀ (s : ℝ≥0), StronglyMeasurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N) s]
      (fun ω => VPFPChaos.Dynkin.genK ν f (Z ω (s : ℝ)) (forceC N (Z ω (s : ℝ)))))
    (hGcont : ∀ ω, ContinuousOn
      (fun s : ℝ => VPFPChaos.Dynkin.genK ν f (Z ω s) (forceC N (Z ω s)))
      (Icc (0 : ℝ) T)) :
    StronglyMeasurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N) t]
      (fun ω => trkX2_mart ν f (Z ω) (t : ℝ)) := by
  have hInt : StronglyMeasurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N) t]
      (fun ω => ∫ s in (0 : ℝ)..(t : ℝ),
        VPFPChaos.Dynkin.genK ν f (Z ω s) (forceC N (Z ω s))) :=
    trkX2_intervalIntegral_adapted (N := N) (T := T) t ht
      (F := fun s ω => VPFPChaos.Dynkin.genK ν f (Z ω s) (forceC N (Z ω s)))
      (fun s => hGad s) hGcont
  have hFt : StronglyMeasurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N) t]
      (fun ω => f (Z ω (t : ℝ))) := hfZ t
  have hF0 : StronglyMeasurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N) t]
      (fun ω => f (Z ω ((0 : ℝ≥0) : ℝ))) :=
    (hfZ 0).mono (VPFPChaos.Dynkin.filt_mono t.2)
  have hcomb := (hFt.sub hF0).sub hInt
  have hfun : (((fun ω => f (Z ω (t : ℝ))) - fun ω => f (Z ω ((0 : ℝ≥0) : ℝ))) -
      fun ω => ∫ s in (0 : ℝ)..(t : ℝ),
        VPFPChaos.Dynkin.genK ν f (Z ω s) (forceC N (Z ω s)))
      = fun ω => trkX2_mart ν f (Z ω) (t : ℝ) := by
    funext ω
    simp only [Pi.sub_apply, trkX2_mart, NNReal.coe_zero]
  rw [hfun] at hcomb
  exact hcomb

/-- Mesh times burn never exceeding `Tnn`. -/
lemma trkX2_meshTime_le (Tnn : ℝ≥0) (n k : ℕ) :
    trkX2_meshTime Tnn n k ≤ Tnn := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [trkX2_meshTime]
  unfold trkX2_meshTime
  have hmin : ((min k n : ℕ) : ℝ≥0) ≤ (n : ℝ≥0) := by
    exact_mod_cast (min_le_right k n : min k n ≤ n)
  have hstep : ((min k n : ℕ) : ℝ≥0) * Tnn / (n : ℝ≥0)
      ≤ (n : ℝ≥0) * Tnn / (n : ℝ≥0) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right hmin (by positivity)
  calc ((min k n : ℕ) : ℝ≥0) * Tnn / (n : ℝ≥0)
      ≤ (n : ℝ≥0) * Tnn / (n : ℝ≥0) := hstep
    _ = Tnn := by
        have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp [hn']

/-- The `adapted` field of `trkX2_MartMeshHyp` for the scalar pathwise martingale
`trkX2_martFunc`, from adaptedness and pathwise continuity of the generator integrand. -/
theorem trkX2_martFunc_mesh_adapted {N : ℕ} {Tnn : ℝ≥0} {T : ℝ}
    (hTnn : (Tnn : ℝ) = T) {ν : ℝ} {f : Config N → ℝ}
    {Z : Config N × Noise N → ℝ → Config N}
    (hfZ : ∀ (s : ℝ≥0), StronglyMeasurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N) s]
      (fun ω => f (Z ω (s : ℝ))))
    (hGad : ∀ (s : ℝ≥0), StronglyMeasurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N) s]
      (fun ω => VPFPChaos.Dynkin.genK ν f (Z ω (s : ℝ)) (forceC N (Z ω (s : ℝ)))))
    (hGcont : ∀ ω, ContinuousOn
      (fun s : ℝ => VPFPChaos.Dynkin.genK ν f (Z ω s) (forceC N (Z ω s)))
      (Icc (0 : ℝ) T)) :
    ∀ (m k : ℕ), StronglyMeasurable[VPFPChaos.Dynkin.filt (U := Config N) (N := N)
      (trkX2_meshTime Tnn (2 ^ m) k)]
      (fun ω => trkX2_martFunc ν f Z
        ((trkX2_meshTime Tnn (2 ^ m) k : ℝ≥0) : ℝ) ω) := by
  intro m k
  have hle : (trkX2_meshTime Tnn (2 ^ m) k : ℝ) ≤ T := by
    rw [← hTnn]
    exact_mod_cast trkX2_meshTime_le Tnn (2 ^ m) k
  exact trkX2_martFunc_adapted (N := N) (T := T) (trkX2_meshTime Tnn (2 ^ m) k)
    hle hfZ hGad hGcont

end VPFPChaos.Tracking.X2

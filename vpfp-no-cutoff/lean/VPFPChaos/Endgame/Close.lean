module

public import VPFPChaos.Endgame.Setting
import VPFPChaos.Stops.Initial
public import VPFPChaos.Endgame.KernelIntegrals

/-! Initial close pairs for the original comparison sampling law. -/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory ProbabilityTheory Set
open VPFPChaos.Hierarchy VPFPChaos.Stops VPFPChaos.Dynkin
open scoped NNReal ENNReal

/-- The original sampling law has a uniform cubic bound for initial pair
separation, by its product initial-position marginal. -/
theorem initial_pair_close (I : Interaction) (α Mα Λ : ℝ) (T : ℝ≥0) (c : StopConsts)
    (Cρ Cℓ : ℝ) :
    ∃ C : ℝ, ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, ∀ (i j : Fin S.N), i ≠ j →
      ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
        S.P {p | rd I.geom (p.1.1 i).1 (p.1.1 j).1 ≤ s} ≤ ENNReal.ofReal (C * s ^ 3) := by
  by_cases hα : 0 < α
  swap
  · exact ⟨0, fun S => (hα S.hα).elim⟩
  obtain ⟨C,hC⟩ := initial_phase_pair_probability I.geom α Mα Λ hα
  refine ⟨C,fun S i j hij s hs _ => ?_⟩
  haveI : IsProbabilityMeasure S.W := S.hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have h := toSp_measurePreserving S.fIn S.N S.W
  let E : Set (Config S.N) := {z | rd I.geom (z i).1 (z j).1 ≤ s}
  have hrd : Measurable (fun z : Config S.N => rd I.geom (z i).1 (z j).1) :=
    (rd_continuous I.geom).measurable.comp (f := fun z : Config S.N => ((z i).1,(z j).1))
      ((measurable_fst.comp (measurable_pi_apply i)).prodMk
        (measurable_fst.comp (measurable_pi_apply j)))
  have hE : MeasurableSet E := measurableSet_le hrd measurable_const
  have hEp : MeasurableSet {p : Sp S.N | p.1.1 ∈ E} := (measurable_fst.comp measurable_fst) hE
  change S.P {p | p.1.1 ∈ E} ≤ _
  rw [CompSetting.P, ← h.map_eq, Measure.map_apply h.measurable hEp]
  have he : (toSp (N := S.N)) ⁻¹' {p | p.1.1 ∈ E} =
      ((E ×ˢ (univ : Set (Fin S.N → C(ℝ≥0, Pos)))) ×ˢ (univ : Set ℝ)) := by
    ext p; simp [toSp]
  rw [he]
  change (((Measure.pi fun _ : Fin S.N => initialMeasure S.fIn).prod
    (Measure.pi fun _ : Fin S.N => S.W)).prod (expMeasure 1))
      ((E ×ˢ univ) ×ˢ univ) ≤ _
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, mul_one]
  exact hC S.fIn S.hfIn S.N i j hij s hs


/-- Between an initial point outside the shell and a point reaching its
inner boundary there is a complete crossing on one closed subinterval.
Only continuity of the radial coordinate is needed. -/
theorem shell_crossing_interval {r : ℝ → ℝ} {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (hr : ContinuousOn r (Icc 0 t)) (hstart : 2*b < r 0) (hend : r t ≤ b) :
    ∃ a e : ℝ, 0 ≤ a ∧ a ≤ e ∧ e ≤ t ∧ r a = 2*b ∧ r e = b ∧
      ∀ s ∈ Icc a e, b ≤ r s ∧ r s ≤ 2*b := by
  let E := Icc 0 t ∩ r ⁻¹' {b}
  have hE : IsCompact E :=
    isCompact_Icc.of_isClosed_subset (hr.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hEn : E.Nonempty := by
    obtain ⟨u,hu,hur⟩ := intermediate_value_Icc' ht hr ⟨hend,by linarith⟩
    exact ⟨u,hu,mem_singleton_iff.mpr hur⟩
  obtain ⟨e,he,hmin⟩ := hE.exists_isMinOn hEn continuousOn_id
  have her : r e = b := he.2
  have he0 : 0 ≤ e := he.1.1
  have het : e ≤ t := he.1.2
  have hre : ContinuousOn r (Icc 0 e) := hr.mono (Icc_subset_Icc le_rfl het)
  let A := Icc 0 e ∩ r ⁻¹' {2*b}
  have hA : IsCompact A :=
    isCompact_Icc.of_isClosed_subset (hre.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hAn : A.Nonempty := by
    obtain ⟨u,hu,hur⟩ := intermediate_value_Icc' he0 hre ⟨by linarith, hstart.le⟩
    exact ⟨u,hu,mem_singleton_iff.mpr hur⟩
  obtain ⟨a,ha,hmax⟩ := hA.exists_isMaxOn hAn continuousOn_id
  have har : r a = 2*b := ha.2
  have ha0 : 0 ≤ a := ha.1.1
  have hae : a ≤ e := ha.1.2
  refine ⟨a,e,ha0,hae,het,har,her,fun s hs => ⟨?_,?_⟩⟩
  · by_contra! h
    have hs0 := ha0.trans hs.1
    have hst := hs.2.trans het
    obtain ⟨u,hu,hur⟩ := intermediate_value_Icc' hs0
      (hr.mono (Icc_subset_Icc le_rfl hst)) ⟨h.le,by linarith⟩
    have heu : e ≤ u := hmin ⟨⟨hu.1,hu.2.trans hst⟩,mem_singleton_iff.mpr hur⟩
    have hes : e = s := le_antisymm (heu.trans hu.2) hs.2
    linarith [congrArg r hes]
  · by_contra! h
    obtain ⟨u,hu,hur⟩ := intermediate_value_Icc' hs.2
      (hre.mono (Icc_subset_Icc (ha0.trans hs.1) le_rfl)) ⟨by linarith,h.le⟩
    have hua : u ≤ a := hmax ⟨⟨(ha0.trans hs.1).trans hu.1,hu.2⟩,mem_singleton_iff.mpr hur⟩
    have hsa : s = a := le_antisymm (hu.1.trans hua) hs.1
    linarith [congrArg r hsa]


section Reach

variable {I : Interaction} {α Mα Λ Cρ Cℓ : ℝ} {T : ℝ≥0} {c : StopConsts}
variable (S : CompSetting I α Mα Λ T c Cρ Cℓ)

private theorem solAt_start {N : ℕ} (w : Fin N → C(ℝ≥0, Pos)) (z : Config N) :
    solAt I w z 0 = z := by
  unfold solAt
  split
  · exact (solOf_spec I ‹_›).start
  · rfl

private theorem Z_start (p : Sp S.N) : S.Z 0 p = p.1.1 := by
  simpa [CompSetting.Z] using (solAt_start (I := I) p.2 p.1.1)

private theorem Z_before (p : Sp S.N) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ S.ζ p) :
    S.Z t p = solAt I p.2 p.1.1 t := by simp [CompSetting.Z, min_eq_left ht]

theorem Z_continuous (p : Sp S.N) : Continuous fun t => S.Z t p := by
  have contSol (H : ℝ≥0) (h : (H : ℝ≥0∞) < lifetime I p.2 p.1.1) :
      ContinuousOn (fun t : ℝ≥0 => solOf I h t) (Iic H) :=
    (solOf_spec I h).continuousOn.comp NNReal.continuous_coe.continuousOn
      (fun u hu => ⟨u.2, NNReal.coe_le_coe.mpr hu⟩)
  rcases S.hstop.lt_life p with h | h | h
  · have he : (fun t => S.Z t p) = fun _ : ℝ≥0 => p.1.1 := by
      funext t
      simpa [CompSetting.Z, h] using (solAt_start (I := I) p.2 p.1.1)
    rw [he]
    exact continuous_const
  · apply continuous_iff_continuousAt.mpr
    intro t
    let H := t + 1
    have htH : t < H := by simp [H]
    have hH : (H : ℝ≥0∞) < lifetime I p.2 p.1.1 :=
      (ENNReal.coe_lt_top : (H : ℝ≥0∞) < ⊤).trans_le (h ▸ S.hstop.le_life p)
    apply ((contSol H hH).congr (fun u hu => ?_)).continuousAt (Iic_mem_nhds htH)
    rw [Z_before S p (h ▸ le_top), solAt_eq_solOf I hH hu]
  · have hζ : S.ζ p ≠ ⊤ := ne_top_of_lt h
    let H := (S.ζ p).toNNReal
    have hh : (H : ℝ≥0∞) = S.ζ p := ENNReal.coe_toNNReal hζ
    have hH : (H : ℝ≥0∞) < lifetime I p.2 p.1.1 := hh ▸ h
    have hcomp := (contSol H hH).comp_continuous (f := fun t : ℝ≥0 => min t H)
      (continuous_id.min continuous_const) (fun t => min_le_right t H)
    convert hcomp using 1
    funext t
    simp only [Function.comp_apply, CompSetting.Z, ← hh, ← ENNReal.coe_min,
      ENNReal.toNNReal_coe]
    exact solAt_eq_solOf I hH (min_le_right _ _)

/-- The specified pair reaches the cutoff at a time no later than the global stop. -/
def Reach (i j : Fin S.N) (p : Sp S.N) : Prop :=
  ∃ t : ℝ≥0, t ≤ T ∧ (t : ℝ≥0∞) ≤ S.ζ p ∧ rd I.geom (S.Z t p i).1 (S.Z t p j).1 ≤ bR S.N

def pairIndex {N : ℕ} (i j : Fin N) : Fin 2 → Fin N := ![i,j]

private theorem pairIndex_injective {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    Function.Injective (pairIndex i j) := by
  intro a b he
  fin_cases a <;> fin_cases b <;> simp_all [pairIndex]

open Classical in
noncomputable def liveShell (i j : Fin S.N) (u : ℝ) (p : Sp S.N) : ℝ≥0∞ :=
  if (u.toNNReal : ℝ≥0∞) < S.ζ p then
    shellH I (bR S.N) (fun k => S.Z u.toNNReal p (pairIndex i j k))
  else 0

private theorem shellH_measurable (I : Interaction) (b : ℝ) :
    Measurable (shellH I b) := by
  have hr : Measurable (fun z : Fin 2 → Phase => rd I.geom (z 0).1 (z 1).1) :=
    (rd_continuous I.geom).measurable.comp
      (f := fun z : Fin 2 → Phase => ((z 0).1,(z 1).1)) (by fun_prop)
  have hv (k : Fin 2) : Measurable (fun z : Fin 2 → Phase => (z k).2) :=
    measurable_snd.comp (measurable_pi_apply k)
  have hs : MeasurableSet {z : Fin 2 → Phase |
      b ≤ rd I.geom (z 0).1 (z 1).1 ∧ rd I.geom (z 0).1 (z 1).1 ≤ 2*b} :=
    (measurableSet_le measurable_const hr).inter (measurableSet_le hr measurable_const)
  exact (ENNReal.measurable_ofReal.comp ((hv 0).sub (hv 1)).norm).mul
    (Measurable.ite hs measurable_const measurable_const)

private theorem liveShell_measurable (i j : Fin S.N) :
    Measurable (Function.uncurry fun p u => liveShell S i j u p) := by
  have hz := measurable_uncurry_of_continuous_of_measurable (u := S.Z) (Z_continuous S)
    (fun t => (S.hstop.adapted t).mono (filt_le _) le_rfl)
  have hZ : Measurable fun q : Sp S.N × ℝ => S.Z q.2.toNNReal q.1 :=
    hz.comp ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst)
  unfold Function.uncurry liveShell
  exact Measurable.ite
    (measurableSet_lt (ENNReal.continuous_coe.measurable.comp
      (continuous_real_toNNReal.measurable.comp measurable_snd)) (S.hstop.meas.comp measurable_fst))
    ((shellH_measurable I _).comp (Measurable.of_eval fun k =>
      (measurable_pi_apply (pairIndex i j k)).comp hZ)) measurable_const

private theorem shell_action_of_position {N : ℕ} {w : Fin N → C(ℝ≥0, Pos)} {z : Config N}
    {t : ℝ≥0} {Z : ℝ → Config N} (hp : IsParticleSol I w z t Z)
    (i j : Fin N) {b : ℝ} (hb : 0 < b)
    (hstart : 2*b < rd I.geom (Z 0 i).1 (Z 0 j).1)
    (hclose : rd I.geom (Z t i).1 (Z t j).1 ≤ b) :
    ∃ a e : ℝ, 0 ≤ a ∧ a ≤ e ∧ e ≤ t ∧
      (∀ s ∈ Icc a e, b ≤ rd I.geom (Z s i).1 (Z s j).1 ∧
        rd I.geom (Z s i).1 (Z s j).1 ≤ 2*b) ∧
      IntegrableOn (fun s => ‖(Z s i).2 - (Z s j).2‖) (Ioo a e) ∧
      b ≤ ∫ s in Ioo a e, ‖(Z s i).2 - (Z s j).2‖ := by
  let r (s : ℝ) := rd I.geom (Z s i).1 (Z s j).1
  let v (k : Fin N) (s : ℝ) := (Z s k).2
  have hpc (k : Fin N) := continuousOn_pi.mp hp.continuousOn k
  have hc' (k : Fin N) : ContinuousOn (v k) (Icc (0 : ℝ) t) :=
    continuous_snd.comp_continuousOn (hpc k)
  have hrc : ContinuousOn r (Icc 0 (t : ℝ)) :=
    (rd_continuous I.geom).comp_continuousOn
      (f := fun s : ℝ => ((Z s i).1,(Z s j).1))
      ((continuous_fst.comp_continuousOn (hpc i)).prodMk
        (continuous_fst.comp_continuousOn (hpc j)))
  obtain ⟨a,e,ha0,hae,het,ha,he,hshell⟩ :=
    shell_crossing_interval hb t.2 hrc hstart hclose
  have hvInt (k : Fin N) : IntervalIntegrable (v k) volume a e :=
    ((hc' k).mono (Icc_subset_Icc ha0 het)).intervalIntegrable_of_Icc hae
  have hpos (k : Fin N) : (Z e k).1 - (Z a k).1 = ∫ u in a..e, v k u := by
    have hva : IntervalIntegrable (v k) volume 0 a :=
      ((hc' k).mono (Icc_subset_Icc le_rfl (hae.trans het))).intervalIntegrable_of_Icc ha0
    rw [hp.position k e ⟨ha0.trans hae,het⟩, hp.position k a ⟨ha0,hae.trans het⟩]
    change _ + (∫ u in (0:ℝ)..e, v k u) - (_ + ∫ u in (0:ℝ)..a, v k u) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals hva (hvInt k)]
    abel
  have hdisp : ((Z a i).1 - (Z a j).1) - ((Z e i).1 - (Z e j).1) =
      -(∫ u in a..e, v i u - v j u) := by
    rw [intervalIntegral.integral_sub (hvInt i) (hvInt j), ← hpos i, ← hpos j]
    abel
  have hlip := (Metric.lipschitz_infDist_pt I.geom.periods).dist_le_mul
    ((Z a i).1 - (Z a j).1) ((Z e i).1 - (Z e j).1)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
  change |r a - r e| ≤ _ at hlip
  rw [ha, he, hdisp, norm_neg, abs_of_nonneg (by linarith)] at hlip
  have hbInt : b ≤ ∫ u in Ioo a e, ‖v i u - v j u‖ := by
    have hh := hlip.trans (intervalIntegral.norm_integral_le_integral_norm hae)
    rw [intervalIntegral.integral_of_le hae, integral_Ioc_eq_integral_Ioo] at hh
    linarith
  have hint : IntegrableOn (fun u => ‖v i u - v j u‖) (Ioo a e) :=
    (by
      have hh := ((hvInt i).sub (hvInt j)).norm.1
      exact hh.mono_set Ioo_subset_Ioc_self)
  exact ⟨a,e,ha0,hae,het,hshell,hint,hbInt⟩

private theorem reach_shell_action (i j : Fin S.N) (p : Sp S.N)
    (hstart : 2 * bR S.N < rd I.geom (p.1.1 i).1 (p.1.1 j).1)
    (hr : Reach S i j p) :
    ENNReal.ofReal (bR S.N) ≤ ∫⁻ u in Icc (0 : ℝ) T, liveShell S i j u p := by
  obtain ⟨t, ht, hζ, hclose⟩ := hr
  have hb : 0 < bR S.N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < S.N by have := S.hN; omega)) _
  have ht0 : t ≠ 0 := by
    intro he
    rw [he, Z_start S] at hclose
    linarith
  have hlife : (t : ℝ≥0∞) < lifetime I p.2 p.1.1 := by
    rcases S.hstop.lt_life p with hz | hz | hz
    · exact (ht0 (by simpa [hz] using hζ)).elim
    · exact ENNReal.coe_lt_top.trans_le (hz ▸ S.hstop.le_life p)
    · exact hζ.trans_lt hz
  let Z := solOf I hlife
  let v (k : Fin S.N) (s : ℝ) := (Z s k).2
  have hp := solOf_spec I hlife
  have hZ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : S.Z s.toNNReal p = Z s := by
    have hst : s.toNNReal ≤ t := NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hs.1]; exact hs.2)
    rw [Z_before S p ((ENNReal.coe_le_coe.mpr hst).trans hζ), solAt_eq_solOf I hlife hst]
    simp [Real.coe_toNNReal _ hs.1, Z]
  have h0 : 2*bR S.N < rd I.geom (Z 0 i).1 (Z 0 j).1 := by
    simpa [Z, hp.start] using hstart
  have he' : rd I.geom (Z t i).1 (Z t j).1 ≤ bR S.N := by
    rw [← hZ t ⟨t.2,le_rfl⟩]
    simpa using hclose
  obtain ⟨a,e,ha0,hae,het,hshell,hint,hbInt⟩ := shell_action_of_position hp i j hb h0 he'
  have hsub : Ioo a e ⊆ Icc (0 : ℝ) T :=
    fun u hu => ⟨ha0.trans hu.1.le, hu.2.le.trans (het.trans (by exact_mod_cast ht))⟩
  calc
    ENNReal.ofReal (bR S.N) ≤ ENNReal.ofReal (∫ u in Ioo a e, ‖v i u - v j u‖) :=
      ENNReal.ofReal_le_ofReal hbInt
    _ = ∫⁻ u in Ioo a e, liveShell S i j u p := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro u hu
      have hu0 : 0 ≤ u := ha0.trans hu.1.le
      have hut : u < (t : ℝ) := hu.2.trans_le het
      have huζ : (u.toNNReal : ℝ≥0∞) < S.ζ p := by
        apply lt_of_lt_of_le _ hζ
        rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hu0]
        exact hut
      have hsu : bR S.N ≤ rd I.geom (Z u i).1 (Z u j).1 ∧
          rd I.geom (Z u i).1 (Z u j).1 ≤ 2 * bR S.N := hshell u ⟨hu.1.le,hu.2.le⟩
      simp [liveShell, huζ, shellH, pairIndex, hZ u ⟨hu0,hut.le⟩, hsu.1, hsu.2]; rfl
    _ ≤ _ := lintegral_mono_set hsub

/-- A fixed distinct pair reaches the cutoff with probability of order
`b ^ (d0 - 1) + b ^ 3`, uniformly over the comparison settings. -/
theorem pair_reach_bound (I : Interaction) (α Mα Λ : ℝ) (T : ℝ≥0) (c : StopConsts)
    (Cρ Cℓ : ℝ) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N →
      ∀ i j : Fin S.N, i ≠ j →
        S.P {p | Reach S i j p} ≤ ENNReal.ofReal (C * (bR S.N ^ (d0 - 1) + bR S.N ^ 3)) := by
  by_cases hl0 : 0 < c.l0
  swap
  · exact ⟨0, 0, fun S => (hl0 S.hc.1).elim⟩
  obtain ⟨Ci,hCi⟩ := initial_pair_close I α Mα Λ T c Cρ Cℓ
  obtain ⟨Cs,Ns,hCs⟩ := shell_integral I c.A c.l0 hl0
  let B : ℝ := (T : ℝ) * (c.C0 ^ 2 : ℝ) ^ (1/256 : ℝ) * (max Cs 0) ^ (255/256 : ℝ)
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (mul_nonneg T.2 (Real.rpow_nonneg (sq_nonneg _) _))
      (Real.rpow_nonneg (le_max_right _ _) _)
  refine ⟨8 * max Ci 0 + B, max 8 Ns, fun S hN i j hij => ?_⟩
  let b := bR S.N
  have hN8 : (8 : ℝ) ≤ S.N := by exact_mod_cast ((le_max_left 8 Ns).trans hN)
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have hb4 : b ≤ 1/4 := by
    have he : (8 : ℝ) ^ (-(2/3 : ℝ)) = 1/4 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [Real.rpow_neg, Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hN8 (by norm_num)).trans_eq he
  let F (p : Sp S.N) := ∫⁻ u in Icc (0 : ℝ) T, liveShell S i j u p
  have hFm : Measurable F := (liveShell_measurable S i j).lintegral_prod_right'
  haveI : IsProbabilityMeasure S.W := S.hW.isProbabilityMeasure
  haveI : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  haveI : IsProbabilityMeasure S.P := by
    change IsProbabilityMeasure ((margin S.fIn S.N).prod _)
    unfold margin
    infer_instance
  have hshift : ∀ a b' z, shellH I b (shift a b' z) = shellH I b z := by
    intro a b' z
    simp only [shellH, shift, rd, add_sub_add_right_eq_sub]
    rfl
  have htime (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) :
      ∫⁻ p, liveShell S i j u p ∂S.P ≤
        ENNReal.ofReal (((c.C0 ^ 2 : ℝ) ^ (1/256 : ℝ)) *
          ((max Cs 0) ^ (255/256 : ℝ)) * b ^ d0) := by
    have hut : u.toNNReal ≤ T := NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hu.1]; exact hu.2)
    have hd := S.hstop.dual 2 (by norm_num) (pairIndex i j)
      (pairIndex_injective hij) u.toNNReal hut (shellH I b) (shellH_measurable I _) hshift
    have hdom := hCs S.N ((le_max_right 8 Ns).trans hN) c.κ T u.toNNReal S.hc.2.2.1
      (by simpa [mul_comm] using S.hc.2.2.2.1) hut
    calc
      _ ≤ _ := by
        convert hd using 1
        apply lintegral_congr
        intro p
        unfold liveShell
        split_ifs with hh
        · rw [Z_before S p hh.le]
        · rfl
      _ ≤ ENNReal.ofReal (c.C0 ^ 2) ^ (1 / 256 : ℝ) *
          ENNReal.ofReal (max Cs 0 * b ^ 3) ^ (255 / 256 : ℝ) := by
        gcongr
        exact hdom.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (pow_nonneg hb.le _)))
      _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (le_max_right _ _) (pow_nonneg hb.le _)) (by norm_num),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (sq_nonneg _) _),
          Real.mul_rpow (le_max_right _ _) (pow_nonneg hb.le _), ← Real.rpow_natCast_mul hb.le]
        norm_num [d0, mul_assoc]
  have hEF : ∫⁻ p, F p ∂S.P ≤ ENNReal.ofReal (B * b ^ d0) := by
    unfold F
    rw [lintegral_lintegral_swap (liveShell_measurable S i j).aemeasurable]
    refine (setLIntegral_mono' measurableSet_Icc htime).trans_eq ?_
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [B]
    ring
  have hmark : S.P {p | ENNReal.ofReal b ≤ F p} ≤ ENNReal.ofReal (B * b ^ (d0 - 1)) := by
    refine (meas_ge_le_lintegral_div hFm.aemeasurable (ne_of_gt (ENNReal.ofReal_pos.mpr hb)) ENNReal.ofReal_ne_top).trans ?_
    refine (by gcongr : (∫⁻ p, F p ∂S.P) / ENNReal.ofReal b ≤ ENNReal.ofReal (B * b ^ d0) / ENNReal.ofReal b).trans_eq ?_
    rw [← ENNReal.ofReal_div_of_pos hb, mul_div_assoc, show b ^ d0 / b = b ^ (d0 - 1) by
      rw [Real.rpow_sub hb, Real.rpow_one]]
  let E : Set (Sp S.N) := {p | rd I.geom (p.1.1 i).1 (p.1.1 j).1 ≤ 2*b}
  have hcover : {p | Reach S i j p} ⊆ E ∪ {p | ENNReal.ofReal b ≤ F p} := by
    intro p hp
    by_cases h : p ∈ E
    · exact Or.inl h
    · exact Or.inr (reach_shell_action S i j p (lt_of_not_ge h) hp)
  have hinit := hCi S i j hij (2*b) (by positivity) (by linarith)
  have hb3 : 0 ≤ b ^ 3 := pow_nonneg hb.le _
  have hb' : 0 ≤ b ^ (d0 - 1) := Real.rpow_nonneg hb.le _
  calc
    _ ≤ S.P E + S.P {p | ENNReal.ofReal b ≤ F p} :=
      (measure_mono hcover).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (8 * max Ci 0 * b ^ 3) +
        ENNReal.ofReal (B * b ^ (d0 - 1)) := by
      refine add_le_add (hinit.trans (ENNReal.ofReal_le_ofReal ?_)) hmark
      calc
        Ci * (2*b)^3 = 8 * Ci * b^3 := by ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hB hb')]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_nonneg hB hb3, mul_nonneg (le_max_right Ci 0) hb']

private theorem radius_continuous {X : Type*} [TopologicalSpace X] {N : ℕ}
    (Z : X → Config N) (hZ : Continuous Z) (i j : Fin N) :
    Continuous (fun s => rd I.geom (Z s i).1 (Z s j).1) :=
  (rd_continuous I.geom).comp (f := fun s => ((Z s i).1,(Z s j).1))
    ((continuous_fst.comp ((continuous_apply i).comp hZ)).prodMk
      (continuous_fst.comp ((continuous_apply j).comp hZ)))

private theorem radius_measurable {X : Type*} [MeasurableSpace X] {N : ℕ}
    (Z : X → Config N) (hZ : Measurable Z) (i j : Fin N) :
    Measurable (fun s => rd I.geom (Z s i).1 (Z s j).1) :=
  (rd_continuous I.geom).measurable.comp (f := fun s => ((Z s i).1,(Z s j).1))
    ((measurable_fst.comp ((measurable_pi_apply i).comp hZ)).prodMk
      (measurable_fst.comp ((measurable_pi_apply j).comp hZ)))

private theorem contact_attained (p : Sp S.N) (i : Fin S.N) (t : ℝ≥0)
    (h : (⨅ (s : ℝ≥0) (_ : ∃ j, j ≠ i ∧
        rd I.geom (S.Z s p i).1 (S.Z s p j).1 ≤ bR S.N), (s : ℝ≥0∞)) ≤ (t : ℝ≥0∞)) :
    ∃ s : ℝ≥0, s ≤ t ∧ ∃ j, j ≠ i ∧ rd I.geom (S.Z s p i).1 (S.Z s p j).1 ≤ bR S.N := by
  let H (s : ℝ≥0) := ∃ j, j ≠ i ∧ rd I.geom (S.Z s p i).1 (S.Z s p j).1 ≤ bR S.N
  let A := {s | H s} ∩ Iic (t + 1)
  have hAc : IsCompact A := by
    have hclosed : IsClosed {s | H s} := by
      have he : {s | H s} = ⋃ j ∈ {j : Fin S.N | j ≠ i},
          {s | rd I.geom (S.Z s p i).1 (S.Z s p j).1 ≤ bR S.N} := by
        ext s
        simp [H]
      rw [he]
      apply (Set.toFinite _).isClosed_biUnion
      intro j _
      exact isClosed_le (radius_continuous (I := I) (fun s => S.Z s p) (Z_continuous S p) i j)
        continuous_const
    have hk : IsCompact (Iic (t + 1)) := by
      convert (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) (t + 1))) using 1
      ext u; simp
    exact hk.inter_left hclosed
  have hAn : A.Nonempty := by
    by_contra hn
    have hh : ((t + 1 : ℝ≥0) : ℝ≥0∞) ≤ ⨅ (s : ℝ≥0) (_ : H s), (s : ℝ≥0∞) :=
      le_iInf fun s => le_iInf fun hs =>
        ENNReal.coe_le_coe.mpr (le_of_not_ge fun hle => hn ⟨s,hs,hle⟩)
    exact (not_le_of_gt (ENNReal.coe_lt_coe.mpr (by simp))) (hh.trans h)
  obtain ⟨s,hs,hmin⟩ := hAc.exists_isMinOn hAn continuousOn_id
  have hsmin : (s : ℝ≥0∞) ≤ ⨅ (u : ℝ≥0) (_ : H u), (u : ℝ≥0∞) := by
    refine le_iInf fun u => le_iInf fun hu => ENNReal.coe_le_coe.mpr ?_
    by_cases hle : u ≤ t + 1
    · exact hmin ⟨hu,hle⟩
    · exact hs.2.trans (le_of_not_ge hle)
  exact ⟨s, ENNReal.coe_le_coe.mp (hsmin.trans h), hs.1⟩

open Classical in
/-- Every removed label before the global stop has an incident pair reaching the cutoff. -/
theorem mAct_le_reach (t : ℝ≥0) (ht : t ≤ T) (p : Sp S.N) :
    (S.mAct t p : ℝ≥0∞) ≤ ∑ i : Fin S.N, ∑ j ∈ Finset.univ.erase i,
      (if Reach S i j p then (1 : ℝ≥0∞) else 0) := by
  by_cases hζ : (t : ℝ≥0∞) < S.ζ p
  swap
  · simp [CompSetting.mAct, hζ]
  let A := S.Iact t p
  have hcard : (S.N - A.card : ℕ) = (Finset.univ \ A).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [CompSetting.mAct, ite_eq_left hζ, ← show A = S.Iact t p from rfl, hcard]
  calc
    _ = ∑ i ∈ Finset.univ \ A, (1 : ℝ≥0∞) := by simp
    _ ≤ ∑ i ∈ Finset.univ \ A, ∑ j ∈ Finset.univ.erase i,
        (if Reach S i j p then (1 : ℝ≥0∞) else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : S.tau i p ≤ (t : ℝ≥0∞) := by
        have hn := (Finset.mem_sdiff.mp hi).2
        apply le_of_not_gt
        simpa [A, CompSetting.Iact, hζ] using hn
      have hHit : (⨅ (s : ℝ≥0) (_ : ∃ j, j ≠ i ∧
          rd I.geom (S.Z s p i).1 (S.Z s p j).1 ≤ bR S.N), (s : ℝ≥0∞)) ≤ (t : ℝ≥0∞) := by
        rcases min_le_iff.mp hi' with h | h
        · exact (not_le_of_gt hζ h).elim
        · exact h
      obtain ⟨s,hs,j,hji,hreach⟩ := contact_attained S p i t hHit
      have hr : Reach S i j p :=
        ⟨s, hs.trans ht, (ENNReal.coe_le_coe.mpr hs).trans hζ.le, hreach⟩
      have hh := Finset.single_le_sum (f := fun j => if Reach S i j p then (1 : ℝ≥0∞) else 0)
        (fun _ _ => zero_le) (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ _⟩)
      simpa [hr] using hh
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.sdiff_subset)

private theorem Reach_measurable (i j : Fin S.N) : MeasurableSet {p | Reach S i j p} := by
  classical
  let K := Iic T
  let r (p : Sp S.N) (s : K) := rd I.geom (S.Z s p i).1 (S.Z s p j).1
  have he (p : Sp S.N) : Reach S i j p ↔ ∃ s : K, r p s ≤ bR S.N := by
    constructor
    · rintro ⟨s,hs,_,hsr⟩
      exact ⟨⟨s,hs⟩,hsr⟩
    · rintro ⟨s,hs⟩
      let u := min (s.1 : ℝ≥0∞) (S.ζ p)
      have hus : u ≤ (s.1 : ℝ≥0∞) := min_le_left _ _
      have hut : u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hus
      have hu : (u.toNNReal : ℝ≥0∞) = u := ENNReal.coe_toNNReal hut
      have huζ : (u.toNNReal : ℝ≥0∞) ≤ S.ζ p := hu.trans_le (min_le_right _ _)
      refine ⟨u.toNNReal, (ENNReal.coe_le_coe.mp (hu.trans_le hus)).trans s.2,
        huζ, ?_⟩
      have hZ : S.Z u.toNNReal p = S.Z s p := by
        rw [Z_before S p huζ]
        rfl
      simpa [hZ, r] using hs
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense K
  let U (q : ℚ) := if bR S.N < (q : ℝ) then ⋃ s ∈ D, {p | r p s < (q : ℝ)} else univ
  have hU (q : ℚ) : MeasurableSet (U q) := by
    unfold U
    split_ifs with hq
    · apply MeasurableSet.biUnion hDc
      intro s _
      have hZ : Measurable (S.Z s.1) := (S.hstop.adapted s.1).mono (filt_le _) le_rfl
      exact measurableSet_lt (radius_measurable (I := I) (S.Z s.1) hZ i j) measurable_const
    · exact MeasurableSet.univ
  have hc (p : Sp S.N) : Continuous (r p) := by
    have hZ : Continuous (fun s : K => S.Z s p) := (Z_continuous S p).comp continuous_subtypeVal
    exact radius_continuous (I := I) _ hZ i j
  have hK : IsCompact K := by
    convert (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)) using 1
    ext u; simp [K]
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have heq : {p | Reach S i j p} = ⋂ q, U q := by
    ext p
    rw [mem_ofPred_eq, he, mem_iInter]
    constructor
    · rintro ⟨s,hs⟩ q
      unfold U
      split_ifs with hq
      · obtain ⟨a,haD,ha⟩ := hD.exists_mem_open
          (isOpen_lt (hc p) continuous_const) ⟨s, hs.trans_lt hq⟩
        exact mem_iUnion₂.mpr ⟨a,haD,ha⟩
      · exact mem_univ _
    · intro h
      have hn : (univ : Set K).Nonempty := ⟨⟨(0 : ℝ≥0), NNReal.coe_le_coe.mp T.2⟩,mem_univ _⟩
      obtain ⟨s,_,hmin⟩ := isCompact_univ.exists_isMinOn hn (hc p).continuousOn
      refine ⟨s,le_of_not_gt fun hh => ?_⟩
      obtain ⟨q,hq,hqs⟩ := exists_rat_btwn hh
      have hh' := h q
      rw [show U q = ⋃ a ∈ D, {p | r p a < (q : ℝ)} by simp [U,hq]] at hh'
      obtain ⟨a,_,ha⟩ := mem_iUnion₂.mp hh'
      exact (not_lt_of_ge (hmin (mem_univ a))) ((show r p a < (q : ℝ) from ha).trans hqs)
  rw [heq]
  exact MeasurableSet.iInter hU

/-- Markov bound for a shell crossing with any time-integrated shell estimate. -/
theorem reach_le_of_shell (i j : Fin S.N) (B : ℝ≥0∞)
    (hB : (∫⁻ p, (∫⁻ u in Icc (0 : ℝ) T, liveShell S i j u p) ∂S.P) ≤ B) :
    S.P {p | Reach S i j p} ≤
      S.P {p | rd I.geom (p.1.1 i).1 (p.1.1 j).1 ≤ 2*bR S.N} +
      B / ENNReal.ofReal (bR S.N) := by
  let b := bR S.N
  have hb : 0 < b := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < S.N by have := S.hN; omega)) _
  let F (p : Sp S.N) := ∫⁻ u in Icc (0 : ℝ) T, liveShell S i j u p
  let E : Set (Sp S.N) := {p | rd I.geom (p.1.1 i).1 (p.1.1 j).1 ≤ 2*b}
  have hf : Measurable F := (liveShell_measurable S i j).lintegral_prod_right'
  have hcover : {p | Reach S i j p} ⊆ E ∪ {p | ENNReal.ofReal b ≤ F p} := by
    intro p hp
    by_cases h : p ∈ E
    · exact Or.inl h
    · exact Or.inr (reach_shell_action S i j p (lt_of_not_ge h) hp)
  have hmark := meas_ge_le_lintegral_div (μ := S.P) hf.aemeasurable
    (ne_of_gt (ENNReal.ofReal_pos.mpr hb)) ENNReal.ofReal_ne_top
  exact ((measure_mono hcover).trans (measure_union_le _ _)).trans
    (add_le_add_right (hmark.trans (show (∫⁻ p, F p ∂S.P) / ENNReal.ofReal b ≤ B / ENNReal.ofReal b by gcongr)) _)

open Classical in
/-- Convert a uniform pair probability to an expected removed-label cost. -/
theorem mAct_lintegral_le (t : ℝ≥0) (ht : t ≤ T) (K : ℝ≥0∞)
    (hK : ∀ i j : Fin S.N, i ≠ j → S.P {p | Reach S i j p} ≤ K) :
    ∫⁻ p, (S.mAct t p : ℝ≥0∞) ∂S.P ≤ (S.N : ℝ≥0∞)^2 * K := by
  let f (i j : Fin S.N) (p : Sp S.N) := if Reach S i j p then (1 : ℝ≥0∞) else 0
  have hm (i j : Fin S.N) : Measurable (f i j) :=
    Measurable.ite (Reach_measurable S i j) measurable_const measurable_const
  have hi (i j : Fin S.N) (hij : i ≠ j) : ∫⁻ p, f i j p ∂S.P ≤ K := by
    have he : f i j = {p | Reach S i j p}.indicator 1 := by
      funext p; simp [f, Set.indicator]
    rw [he, lintegral_indicator_one (Reach_measurable S i j)]
    exact hK i j hij
  calc
    _ ≤ ∫⁻ p, ∑ i : Fin S.N, ∑ j ∈ Finset.univ.erase i, f i j p ∂S.P :=
      lintegral_mono (mAct_le_reach S t ht)
    _ = ∑ i : Fin S.N, ∑ j ∈ Finset.univ.erase i, ∫⁻ p, f i j p ∂S.P := by
      rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ fun j _ => hm i j)]
      apply Finset.sum_congr rfl
      intro i _
      exact lintegral_finsetSum _ fun j _ => hm i j
    _ ≤ ∑ _i : Fin S.N, ∑ _j : Fin S.N, K := by
      apply Finset.sum_le_sum
      intro i _
      exact (Finset.sum_le_sum fun j hj => hi i j (Finset.mem_erase.mp hj).1.symm).trans
        (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    _ = _ := by simp [nsmul_eq_mul, pow_two, mul_assoc]


open Classical in
/-- The expected number of removed labels is at most the sum of the
probabilities that ordered pairs reached the cutoff. -/
theorem labels_bound (I : Interaction) (α Mα Λ : ℝ) (T : ℝ≥0) (c : StopConsts)
    (Cρ Cℓ : ℝ) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ S : CompSetting I α Mα Λ T c Cρ Cℓ, N0 ≤ S.N →
      ∀ t : ℝ≥0, t ≤ T → ∫⁻ p, (S.mAct t p : ℝ≥0∞) ∂S.P ≤
        ENNReal.ofReal (C * (S.N : ℝ) ^ 2 * bR S.N ^ (d0 - 1)) := by
  obtain ⟨C,N0,hC⟩ := pair_reach_bound I α Mα Λ T c Cρ Cℓ
  refine ⟨2*max C 0,N0,fun S hN t ht => ?_⟩
  let b := bR S.N
  have hn : (1 : ℝ) ≤ S.N := by exact_mod_cast (show 1 ≤ S.N by have := S.hN; omega)
  have hb : 0 < b := Real.rpow_pos_of_pos (by linarith) _
  have hb1 : b ≤ 1 := by
    exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hn (by norm_num)).trans_eq (Real.one_rpow _)
  have hbpow : b ^ 3 ≤ b ^ (d0 - 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hb hb1 (by norm_num [d0])
  let K := ENNReal.ofReal (2 * max C 0 * b ^ (d0 - 1))
  let f (i j : Fin S.N) (p : Sp S.N) := if Reach S i j p then (1 : ℝ≥0∞) else 0
  have hm (i j : Fin S.N) : Measurable (f i j) :=
    Measurable.ite (Reach_measurable S i j) measurable_const measurable_const
  have hi (i j : Fin S.N) (hij : i ≠ j) : ∫⁻ p, f i j p ∂S.P ≤ K := by
    have he : f i j = {p | Reach S i j p}.indicator 1 := by
      funext p; simp [f, Set.indicator]
    rw [he, lintegral_indicator_one (Reach_measurable S i j)]
    refine (hC S hN i j hij).trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : 0 ≤ b ^ (d0 - 1) := Real.rpow_nonneg hb.le _
    change C * (b ^ (d0 - 1) + b ^ 3) ≤ 2 * max C 0 * b ^ (d0 - 1)
    calc
      _ ≤ max C 0 * (b ^ (d0 - 1) + b ^ 3) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hpow (pow_nonneg hb.le _))
      _ ≤ max C 0 * (b ^ (d0 - 1) + b ^ (d0 - 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hbpow _) (le_max_right _ _)
      _ = _ := by ring
  calc
    _ ≤ ∫⁻ p, ∑ i : Fin S.N, ∑ j ∈ Finset.univ.erase i, f i j p ∂S.P :=
      lintegral_mono (mAct_le_reach S t ht)
    _ = ∑ i : Fin S.N, ∑ j ∈ Finset.univ.erase i, ∫⁻ p, f i j p ∂S.P := by
      rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ fun j _ => hm i j)]
      apply Finset.sum_congr rfl
      intro i _
      exact lintegral_finsetSum _ fun j _ => hm i j
    _ ≤ ∑ i : Fin S.N, ∑ j : Fin S.N, K := by
      apply Finset.sum_le_sum
      intro i _
      exact (Finset.sum_le_sum fun j hj => hi i j (Finset.mem_erase.mp hj).1.symm).trans
        (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [K]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      ring

end Reach

end VPFPChaos.Endgame

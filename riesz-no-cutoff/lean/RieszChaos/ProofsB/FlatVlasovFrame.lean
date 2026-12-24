module

public import RieszChaos.ProofsB.FlatRieszFlowPotential
public import RieszChaos.ProofsB.IndependentFlowSupport
public import RieszChaos.Setting.Linearised

/-!
# Proof of the Vlasov frame (frozen node `exists_vlasovFrame`)

From a `FlatProfile` we build the global characteristic flow of the clamped Riesz
Vlasov field, prove that it is a characteristic family, that it preserves Lebesgue
measure (Liouville) and that it transports the densities `f_0 dz` and `f_t dz`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal
open RieszChaos RieszChaos.ProofsB

namespace RieszChaos.FlatM4

/-- Measurability of the density `ofReal (f_t z)` for a flat profile. -/
theorem flat_density_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
  ((h.schwartz.contDiff t ht).continuous.measurable).ennreal_ofReal

/-- The clamped Riesz field `(t, x) ↦ E_{clamp t}(x)` on all of `ℝ × Pos`. -/
noncomputable def pr_G (α T : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  rieszField α f (flowClamp T t) x

theorem pr_G_continuous {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : FlatProfile α T f) :
    Continuous (fun p : ℝ × Pos => pr_G α T f p.1 p.2) := by
  have hbase := rieszField_continuousOn hα B
  have hmap : Continuous (fun p : ℝ × Pos => (flowClamp T p.1, p.2)) :=
    ((continuous_flowClamp T).comp continuous_fst).prodMk continuous_snd
  have hcomp := ContinuousOn.comp
    (g := fun q : ℝ × Pos => rieszField α f q.1 q.2)
    (f := fun p : ℝ × Pos => (flowClamp T p.1, p.2))
    (t := profileTimeInterval T ×ˢ (univ : Set Pos)) (s := (univ : Set (ℝ × Pos)))
    hbase hmap.continuousOn (fun p _ => ⟨flowClamp_mem B.hT p.1, mem_univ _⟩)
  simpa [pr_G, Function.comp_def] using (continuousOn_univ.mp hcomp)

theorem pr_G_hasFDerivAt {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : FlatProfile α T f) (t : ℝ) (x : Pos) :
    HasFDerivAt (pr_G α T f t) (rieszFieldDeriv α f (flowClamp T t) x) x :=
  rieszField_hasFDerivAt hα B (flowClamp_mem B.hT t) x

theorem pr_G_fderiv_continuous {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : FlatProfile α T f) :
    Continuous fun p : ℝ × Pos => fderiv ℝ (pr_G α T f p.1) p.2 := by
  have hfun : (fun p : ℝ × Pos => fderiv ℝ (pr_G α T f p.1) p.2) =
      fun p : ℝ × Pos => rieszFieldDeriv α f (flowClamp T p.1) p.2 := by
    funext p
    exact (pr_G_hasFDerivAt hα B p.1 p.2).fderiv
  rw [hfun]
  have hbase := rieszFieldDeriv_continuousOn hα B
  have hmap : Continuous (fun p : ℝ × Pos => (flowClamp T p.1, p.2)) :=
    ((continuous_flowClamp T).comp continuous_fst).prodMk continuous_snd
  have hcomp := ContinuousOn.comp
    (g := fun q : ℝ × Pos => rieszFieldDeriv α f q.1 q.2)
    (f := fun p : ℝ × Pos => (flowClamp T p.1, p.2))
    (t := profileTimeInterval T ×ˢ (univ : Set Pos)) (s := (univ : Set (ℝ × Pos)))
    hbase hmap.continuousOn (fun p _ => ⟨flowClamp_mem B.hT p.1, mem_univ _⟩)
  simpa [Function.comp_def] using (continuousOn_univ.mp hcomp)

theorem pr_G_fderiv_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : FlatProfile α T f) :
    ∃ K : NNReal, ∀ (t : ℝ) (x : Pos), ‖fderiv ℝ (pr_G α T f t) x‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_rieszFieldDeriv_bound hα B
  refine ⟨⟨K, hK0⟩, fun t x => ?_⟩
  rw [(pr_G_hasFDerivAt hα B t x).fderiv]
  exact hK (flowClamp T t) (flowClamp_mem B.hT t) x

theorem pr_G_lipschitz {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : FlatProfile α T f) :
    ∃ K : NNReal, ∀ t, LipschitzWith K (pr_G α T f t) := by
  obtain ⟨K, hK⟩ := pr_G_fderiv_bound hα B
  refine ⟨K, fun t => CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable
    (F := pr_G α T f) (fun t x => (pr_G_hasFDerivAt hα B t x).differentiableAt) hK t⟩

/-- Regularity of the characteristic vector field `F_t(z) = (v, E_{clamp t}(x))`. -/
theorem pr_F_facts {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : FlatProfile α T f) :
    Continuous (Function.uncurry (CoulombCutoff.vlasovField (pr_G α T f))) ∧
    (∀ t, Differentiable ℝ (CoulombCutoff.vlasovField (pr_G α T f) t)) ∧
    Continuous (fun p : ℝ × Phase =>
      fderiv ℝ (CoulombCutoff.vlasovField (pr_G α T f) p.1) p.2) ∧
    ∃ K : NNReal, ∀ (t : ℝ) (z : Phase),
      ‖fderiv ℝ (CoulombCutoff.vlasovField (pr_G α T f) t) z‖ ≤ K := by
  have hGd : ∀ t, Differentiable ℝ (pr_G α T f t) :=
    fun t x => (pr_G_hasFDerivAt hα B t x).differentiableAt
  obtain ⟨K, hK⟩ := pr_G_fderiv_bound hα B
  have hFd : ∀ t, Differentiable ℝ (CoulombCutoff.vlasovField (pr_G α T f) t) := fun t z =>
    (CoulombCutoff.hasFDerivAt_vlasovField (G := pr_G α T f) (hGd t z.1).hasFDerivAt).differentiableAt
  refine ⟨continuous_uncurry_vlasovField (pr_G_continuous hα B), hFd,
    continuous_fderiv_vlasovField hGd (pr_G_fderiv_continuous hα B), 1 + K, fun t z => ?_⟩
  have h1 := CoulombCutoff.norm_fderiv_vlasovField_le (G := pr_G α T f) (hGd t) z
  have h2 := hK t z.1
  push_cast
  linarith

theorem pr_vlasov_characteristics {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : FlatProfile α T f) :
    ∃ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristicFamily α T f φ ∧
      CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (pr_G α T f)) φ := by
  obtain ⟨hFc, hFd, hDF, K, hKb⟩ := pr_F_facts hα B
  have hLip : ∀ t, LipschitzWith K (CoulombCutoff.vlasovField (pr_G α T f) t) :=
    fun t => CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable hFd hKb t
  obtain ⟨φ, hφ⟩ := CoulombCutoff.exists_flow_of_lipschitz_timedep hFc hLip
  refine ⟨φ, ?_, hφ⟩
  have hcont_forward : ContDiffOn ℝ 1 (fun p : ℝ × Phase => φ p.1 0 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    (contDiff_timedepFlow_final hFc hFd hDF hKb hφ 0).contDiffOn
  have hcont_backward : ContDiffOn ℝ 1 (fun p : ℝ × Phase => φ 0 p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    (CoulombCutoff.hasFDerivAt_timedepFlow_initial hFc hFd hDF hKb hφ 0).1.contDiffOn
  have hderiv : ∀ t ∈ profileTimeInterval T, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      HasDerivWithinAt (fun r : ℝ => φ r s z)
        (vlasovField α f t (φ t s z)) (profileTimeInterval T) t := by
    intro t ht s hs z
    have hder := hφ.deriv s z t
    have hval : CoulombCutoff.vlasovField (pr_G α T f) t (φ t s z) =
        vlasovField α f t (φ t s z) := by
      simp [CoulombCutoff.vlasovField, pr_G, vlasovField, flowClamp_eq_of_mem ht, velocity, position]
    rw [← hval]
    exact hder.hasDerivWithinAt
  refine
    { identity := fun s hs z => hφ.self s z
      composition := fun t ht s hs r hr z =>
        (CoulombCutoff.timedepFlow_comp hFc hLip hφ t s r z).symm
      contDiffOn := hcont_forward
      contDiffOn_backward := hcont_backward
      deriv := hderiv }

/-- Liouville: the characteristic flow of the Vlasov field preserves Lebesgue measure. -/
theorem pr_flow_measurePreserving {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : FlatProfile α T f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (pr_G α T f)) φ) (t s : ℝ) :
    MeasurePreserving (φ t s) (volume : Measure Phase) volume := by
  obtain ⟨K, hK⟩ := pr_G_lipschitz hα B
  exact CoulombCutoff.vlasovFlow_measurePreserving (pr_G_continuous hα B) hK hφ t s

/-- The density identity along the characteristics: `f_0(z) = f_t(Φ_{t,0} z)` for `t ∈ [0,T+1]`. -/
theorem pr_density_identity {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (B : FlatProfile α T f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (pr_G α T f)) φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    f 0 z = f t (φ t 0 z) := by
  have hT1 : (0 : ℝ) < T + 1 := by linarith [B.hT]
  have hcurve : ∀ r, HasDerivAt (fun r' => φ r' 0 z)
      (CoulombCutoff.vlasovField (pr_G α T f) r (φ r 0 z)) r := fun r => hφ.deriv 0 z r
  have hcurveC : Continuous (fun r => φ r 0 z) :=
    continuous_iff_continuousAt.2 fun r => (hcurve r).continuousAt
  have hmaps : ∀ r ∈ profileTimeInterval T,
      (r, φ r 0 z) ∈ profileTimeInterval T ×ˢ (univ : Set Phase) :=
    fun r hr => ⟨hr, mem_univ _⟩
  have hgC : ContinuousOn (fun r => f r (φ r 0 z)) (profileTimeInterval T) := by
    have hc : Continuous (fun r : ℝ => (r, φ r 0 z)) := continuous_id.prodMk hcurveC
    exact (B.classical.contDiffOn.continuousOn).comp hc.continuousOn hmaps
  have hdiff : ∀ r ∈ profileTimeInterval T,
      HasDerivWithinAt (fun r' => f r' (φ r' 0 z)) 0 (profileTimeInterval T) r := by
    intro r hr
    have hcur : HasDerivWithinAt (fun r' : ℝ => (r', φ r' 0 z))
        ((1 : ℝ), CoulombCutoff.vlasovField (pr_G α T f) r (φ r 0 z))
        (profileTimeInterval T) r :=
      ((hasDerivAt_id r).prodMk (hcurve r)).hasDerivWithinAt
    have hFD := ((B.classical.contDiffOn.differentiableOn (by norm_num))
      (r, φ r 0 z) (hmaps r hr)).hasFDerivWithinAt
    have hcomp := hFD.comp_hasDerivWithinAt r hcur (fun r' hr' => hmaps r' hr')
    have hvec : ((1 : ℝ), CoulombCutoff.vlasovField (pr_G α T f) r (φ r 0 z)) =
        ((1 : ℝ), (velocity (φ r 0 z), rieszField α f r (position (φ r 0 z)))) := by
      simp [CoulombCutoff.vlasovField, pr_G, flowClamp_eq_of_mem hr, velocity, position]
    rw [hvec, B.classical.equation r hr (φ r 0 z)] at hcomp
    exact hcomp
  have hder : ∀ x ∈ Ico (0 : ℝ) (T + 1),
      HasDerivWithinAt (fun r' => f r' (φ r' 0 z)) 0 (Ici x) x := by
    intro x hx
    have hxI : x ∈ profileTimeInterval T := ⟨hx.1, hx.2.le⟩
    refine (hdiff x hxI).mono_of_mem_nhdsWithin ?_
    refine Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) ?_
    intro y hy
    exact ⟨le_trans hx.1 hy.1, hy.2⟩
  have hconst := constant_of_has_deriv_right_zero hgC hder t ht
  have h0 := hφ.self 0 z
  simp only [h0] at hconst
  exact hconst.symm

/-- Push-forward of a density under a measure-preserving map. -/
theorem pr_mp_withDensity {g : Phase → Phase} (hg : MeasurePreserving g volume volume)
    {p q : Phase → ℝ} (hp : Measurable (fun w => ENNReal.ofReal (p w)))
    (hpq : ∀ z, q z = p (g z)) :
    MeasurePreserving g (volume.withDensity (fun z => ENNReal.ofReal (q z)))
      (volume.withDensity (fun w => ENNReal.ofReal (p w))) := by
  refine ⟨hg.measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply hg.measurable hS, withDensity_apply _ (hg.measurable hS),
    withDensity_apply _ hS]
  calc ∫⁻ z in g ⁻¹' S, ENNReal.ofReal (q z)
      = ∫⁻ z, (g ⁻¹' S).indicator (fun z => ENNReal.ofReal (q z)) z :=
        (lintegral_indicator (hg.measurable hS) _).symm
    _ = ∫⁻ z, S.indicator (fun w => ENNReal.ofReal (p w)) (g z) :=
        lintegral_congr fun z => by
          by_cases hz : g z ∈ S <;> simp [Set.indicator, hz, hpq]
    _ = ∫⁻ w, S.indicator (fun w => ENNReal.ofReal (p w)) w :=
        hg.lintegral_comp (hp.indicator hS)
    _ = ∫⁻ w in S, ENNReal.ofReal (p w) := lintegral_indicator hS _

theorem pr_zero_mem_interval {α T : ℝ} {f : ℝ → Phase → ℝ} (B : FlatProfile α T f) :
    (0 : ℝ) ∈ profileTimeInterval T :=
  ⟨le_refl 0, by linarith [B.hT]⟩

/-- **Vlasov frame (frozen statement proved).** -/
theorem exists_vlasovFrame_proof {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α) :
    ∃ Φ : ℝ → ℝ → Phase → Phase, IsVlasovFrame α T f Φ := by
  obtain ⟨φ, hchar, hφ⟩ := pr_vlasov_characteristics hα h
  refine ⟨φ, { characteristics := hchar, pushes_measure := ?_, pushes_measure_backward := ?_ }⟩
  · intro t ht
    exact pr_mp_withDensity (pr_flow_measurePreserving hα h hφ t 0)
      (flat_density_measurable h ht) (fun z => pr_density_identity hα h hφ ht z)
  · intro t ht
    refine pr_mp_withDensity (pr_flow_measurePreserving hα h hφ 0 t)
      (flat_density_measurable h (pr_zero_mem_interval h)) (fun w => ?_)
    have h1 := pr_density_identity hα h hφ ht (φ 0 t w)
    have h2 : φ t 0 (φ 0 t w) = w :=
      (hchar.composition t ht 0 (pr_zero_mem_interval h) t ht w).trans (hchar.identity t ht w)
    rw [h2] at h1
    exact h1.symm


/-- Rich flat Vlasov frame: the frame fields together with pointwise density
identities along the flow and a uniform `C¹` bound on the forward and
backward characteristic maps. -/
structure FlatVlasovFrameData (α T : ℝ) (f : ℝ → Phase → ℝ) where
  Φ : ℝ → ℝ → Phase → Phase
  frame : IsVlasovFrame α T f Φ
  density_forward : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
    f t (Φ t 0 z) = f 0 z
  density_backward : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
    f 0 (Φ 0 t z) = f t z
  deriv_bound : ∃ L : ℝ, 0 ≤ L ∧
    (∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (fun y : Phase => Φ 0 t y) z‖ ≤ L) ∧
    (∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (fun y : Phase => Φ t 0 y) z‖ ≤ L)

theorem exists_vlasovFrame_rich {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α) :
    Nonempty (FlatVlasovFrameData α T f) := by
  obtain ⟨φ, hchar, hφ⟩ := pr_vlasov_characteristics hα h
  have hframe : IsVlasovFrame α T f φ := by
    refine { characteristics := hchar, pushes_measure := ?_, pushes_measure_backward := ?_ }
    · intro t ht
      exact pr_mp_withDensity (pr_flow_measurePreserving hα h hφ t 0)
        (flat_density_measurable h ht) (fun z => pr_density_identity hα h hφ ht z)
    · intro t ht
      refine pr_mp_withDensity (pr_flow_measurePreserving hα h hφ 0 t)
        (flat_density_measurable h (pr_zero_mem_interval h)) (fun w => ?_)
      have h1 := pr_density_identity hα h hφ ht (φ 0 t w)
      have h2 : φ t 0 (φ 0 t w) = w :=
        (hchar.composition t ht 0 (pr_zero_mem_interval h) t ht w).trans (hchar.identity t ht w)
      rw [h2] at h1
      exact h1.symm
  have hdensf : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      f t (φ t 0 z) = f 0 z := fun t ht z => (pr_density_identity hα h hφ ht z).symm
  have hdensb : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      f 0 (φ 0 t z) = f t z := by
    intro t ht w
    have h0 : φ t 0 (φ 0 t w) = w :=
      (hchar.composition t ht 0 (pr_zero_mem_interval h) t ht w).trans (hchar.identity t ht w)
    have := hdensf t ht (φ 0 t w)
    rw [h0] at this
    exact this.symm
  obtain ⟨hFc, hFd, hDF, K, hKb⟩ := pr_F_facts hα h
  let L : ℝ := Real.exp ((K : ℝ) * (T + 1))
  have hL0 : 0 ≤ L := Real.exp_nonneg _
  have hbound : ∀ r s : ℝ, r ∈ profileTimeInterval T → s ∈ profileTimeInterval T →
      ∀ z : Phase, ‖fderiv ℝ (φ r s) z‖ ≤ L := by
    intro r s hr hs z
    have h := (CoulombCutoff.flow_fderiv_continuous_bound hFc hFd hDF hKb hφ r s).2.2 z
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
    have hd : |r - s| ≤ T + 1 := by
      have hr0 : 0 ≤ r := hr.1
      have hr1 : r ≤ T + 1 := hr.2
      have hs0 : 0 ≤ s := hs.1
      have hs1 : s ≤ T + 1 := hs.2
      rw [abs_le]
      constructor <;> linarith
    have hmul : (K : ℝ) * |r - s| ≤ (K : ℝ) * (T + 1) :=
      mul_le_mul_of_nonneg_left hd hK0
    exact h.trans (Real.exp_le_exp.mpr hmul)
  have hdb : ∃ L : ℝ, 0 ≤ L ∧
      (∀ t ∈ profileTimeInterval T, ∀ z : Phase,
        ‖fderiv ℝ (fun y : Phase => φ 0 t y) z‖ ≤ L) ∧
      (∀ t ∈ profileTimeInterval T, ∀ z : Phase,
        ‖fderiv ℝ (fun y : Phase => φ t 0 y) z‖ ≤ L) :=
    ⟨L, hL0, fun t ht z => hbound 0 t (pr_zero_mem_interval h) ht z,
      fun t ht z => hbound t 0 ht (pr_zero_mem_interval h) z⟩
  refine ⟨?_⟩
  exact { Φ := φ, frame := hframe, density_forward := hdensf, density_backward := hdensb, deriv_bound := hdb }

end RieszChaos.FlatM4

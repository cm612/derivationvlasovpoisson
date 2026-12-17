module

public import CoulombCutoff.Short.S4Average.AssemblyDefs
public import CoulombCutoff.Short.S2Log.Mesh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# Assembly, clause 2: auxiliary lemmas for `P` along the particle flow

Auxiliary results for `Pfixed_flow_identity` (node A.S4.23b, second clause of Proposition 3 of
rev4, §4 last paragraph, L739-746: "The derivatives are understood almost everywhere. The core is
Lipschitz, and translation of the integrals along characteristics gives local Lipschitz continuity
also in time. ... The flow preserves volume, so these identities hold along almost every trajectory
for almost every time").

Route.
* `AvgCtx.hasDNDerivAt_Pfixed`: at every `(t, Z)` where the primitives `(z, z') ↦ P^l_t(z, z')`
  are differentiable at the pairs `(z_i, z_j)` and the weights `(t, Z) ↦ w_i` are (jointly)
  differentiable, the derivative of `P` along the flow exists and equals `Q` (whose weight term is
  `𝔇_N w_i · w_j + w_i · 𝔇_N w_j`, the product rule)
  (`eq:translation` through `AvgCtx.hasDNDerivAt_primP_of_differentiableAt`, the chain rule for
  `DNop` through `hasDNDerivAt_of_differentiableAt`).
* These points have full measure: the weights are Lipschitz in `(t, Z)` on `[0,T] × ball`
  (`AvgCtx.weight_lipschitzOnWith`) so Rademacher applies (`AvgCtx.ae_weight_differentiableAt`);
  the primitives are differentiable a.e. at each fixed time (`AvgCtx.primP_ae_hasFDerivAt`), and
  the good set is measurable since
  `P^l` is jointly continuous in `(t, z, z')` (`AvgCtx.primP_eq_model`, transport to the fixed time
  `0`).  The flow preserves volume, so the skew product `(t, Z₀) ↦ (t, Φ_t Z₀)` preserves
  `dt ⊗ dZ` and Fubini gives the statement for a.e. `Z₀` and a.e. `t`
  (`ae_ae_flow_of_ae_prod`).
* Along each trajectory `t ↦ P(t, Φ_t Z₀)` is absolutely continuous on `[0, T]`: the weights and
  the primitives are Lipschitz in `(t, Z)` on `[0, T] × ball`
  (`AvgCtx.primP_pair_lipschitzOnWith`: translation of the time integral along the
  characteristics, `primP_eq_model`), the trajectory is Lipschitz.  The fundamental theorem of
  calculus for absolutely continuous functions (`ftc_of_absolutelyContinuous_ae`) concludes.

Differs from the paper: none in substance; the a.e. statements are made explicit, and the joint
continuity / measurability needed for Fubini is proved.

Main declarations: `AvgCtx.ae_traj_hasDerivAt_Pfixed`, `AvgCtx.Pfixed_traj_absolutelyContinuous`,
`ftc_of_absolutelyContinuous_ae`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-! ### Measure-theoretic preliminaries -/

/-- `σ`-finiteness of Lebesgue measure on `Config N` (an explicit term; instance search does not
find it). -/
theorem config_sigmaFinite (N : ℕ) : SigmaFinite (volume : Measure (Config N)) :=
  @Measure.pi.sigmaFinite (Fin N) (fun _ => Phase) _ _ (fun _ => volume) (fun _ => inferInstance)

/-- Lebesgue measure on `ℝ × Config N` is an additive Haar measure. -/
theorem timeConfig_isAddHaar (N : ℕ) : (volume : Measure (ℝ × Config N)).IsAddHaarMeasure := by
  have := phase_isAddHaar
  have := config_sigmaFinite N
  have h2 : (volume : Measure (Config N)).IsAddHaarMeasure := by
    rw [volume_pi]; exact Measure.pi.isAddHaarMeasure _
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

/-- Fundamental theorem of calculus for an absolutely continuous function with an a.e. derivative
`q`: `q` is interval integrable and `F b - F a = ∫_a^b q`. -/
theorem ftc_of_absolutelyContinuous_ae {F q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hd : ∀ᵐ r, r ∈ Ioo a b → HasDerivAt F (q r) r) :
    IntervalIntegrable q volume a b ∧ F b - F a = ∫ r in a..b, q r := by
  have hb : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ ({b} : Set ℝ) :=
    (Set.countable_singleton b).ae_notMem volume
  have heq : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Set.uIoc a b → deriv F r = q r := by
    filter_upwards [hd, hb] with r hr hrb hmem
    rw [Set.uIoc_of_le hab] at hmem
    have hrb' : r ≠ b := by simpa using hrb
    exact (hr ⟨hmem.1, lt_of_le_of_ne hmem.2 hrb'⟩).deriv
  refine ⟨hF.intervalIntegrable_deriv.congr_ae ?_, ?_⟩
  · rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact heq
  · rw [← hF.integral_deriv_eq_sub]
    exact intervalIntegral.integral_congr_ae heq

/-- Finite sums of absolutely continuous functions are absolutely continuous. -/
theorem absolutelyContinuousOnInterval_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun r => ∑ i ∈ s, f i r) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self _ _)).fun_add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### The particle flow -/

/-- Facts on the particle flow of `K_ε`, `ε = N^{-51/100}`: group law, joint continuity, volume
preservation (A.I1.2, A.I1.4, A.I2.4), continuity of the field. -/
theorem IsParticleFlow.short_facts {ω : ℝ} {N : ℕ} (hN : 1 ≤ N) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ) :
    (∀ s t Z, Φ (s + t) Z = Φ s (Φ t Z)) ∧ Continuous (Function.uncurry Φ) ∧
      (∀ t, MeasurePreserving (Φ t) volume volume) ∧
      Continuous (particleField (maxCutoffKernel ω (shortCutoff N)) : Config N → Config N) := by
  have hε : 0 < shortCutoff N := shortCutoff_pos hN
  obtain ⟨C₀, hC₀, hK⟩ := isCutoffKernel_maxCutoffKernel_of_pos (ω := ω) hε
  have hL : LipschitzWith (Real.toNNReal (1 + 2 * C₀ * (shortCutoff N ^ 3)⁻¹))
      (particleField (maxCutoffKernel ω (shortCutoff N)) : Config N → Config N) :=
    LipschitzWith.of_dist_le_mul fun Z Z' => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact particleField_sub_le hε hC₀ hK Z Z'
  have hF := (isParticleFlow_iff_isFlow _ Φ).1 hΦ
  exact ⟨flow_add hL hF, continuous_flow hL hF,
    particleFlow_measurePreserving hε hC₀ hK hΦ, hL.continuous⟩

/-- Volume preservation turns "a.e. `(t, Z)`" into "a.e. `Z₀`, a.e. `t`" along the flow: the skew
product `(t, Z₀) ↦ (t, Φ_t Z₀)` preserves `dt ⊗ dZ` (Fubini, measurable `G`). -/
theorem ae_ae_flow_of_ae_prod {N : ℕ} {Φ : ℝ → Config N → Config N}
    (hc : Continuous (Function.uncurry Φ)) (hmp : ∀ t, MeasurePreserving (Φ t) volume volume)
    {I : Set ℝ} {G : Set (ℝ × Config N)} (hG : MeasurableSet G)
    (h : ∀ᵐ p ∂((volume.restrict I).prod volume), p ∈ G) :
    ∀ᵐ Z₀ ∂(volume : Measure (Config N)), ∀ᵐ t ∂(volume.restrict I), (t, Φ t Z₀) ∈ G := by
  have := config_sigmaFinite N
  have hsk : MeasurePreserving (fun p : ℝ × Config N => (id p.1, Φ p.1 p.2))
      ((volume.restrict I).prod volume) ((volume.restrict I).prod volume) :=
    MeasurePreserving.skew_product (MeasurePreserving.id _) hc.measurable
      (ae_of_all _ fun t => (hmp t).map_eq)
  have h2 : ∀ᵐ p ∂((volume.restrict I).prod volume), (p.1, Φ p.1 p.2) ∈ G :=
    hsk.quasiMeasurePreserving.ae h
  have hmeas : MeasurableSet {p : ℝ × Config N | (p.1, Φ p.1 p.2) ∈ G} :=
    (measurable_fst.prodMk hc.measurable) hG
  rw [Measure.ae_prod_iff_ae_ae hmeas] at h2
  exact (Measure.ae_ae_comm (p := fun t Z₀ => (t, Φ t Z₀) ∈ G) hmeas).1 h2

/-- A trajectory of a flow with continuous field is bounded and Lipschitz on `[0, T]`, as a curve
`t ↦ (t, Φ_t Z₀)` in `ℝ × Config N`. -/
theorem flow_traj_lipschitz {N : ℕ} {Kε : Pos → Pos}
    (hK : Continuous (particleField Kε : Config N → Config N)) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (hc : Continuous (Function.uncurry Φ)) (T : ℝ) (Z₀ : Config N) :
    ∃ R : ℝ, 0 ≤ R ∧ ∃ K : NNReal, (∀ t ∈ Icc (0 : ℝ) T, ‖Φ t Z₀‖ ≤ R) ∧
      LipschitzOnWith K (fun t => ((t, Φ t Z₀) : ℝ × Config N)) (Icc 0 T) := by
  have hγ : Continuous fun t => Φ t Z₀ := hc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hγ.continuousOn
  obtain ⟨V, hV⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    (hK.comp hγ).continuousOn
  refine ⟨max R 0, le_max_right _ _, Real.toNNReal (max V 1), fun t ht => (hR t ht).trans
    (le_max_left _ _), LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [Real.coe_toNNReal _ (le_trans zero_le_one (le_max_right _ _)), Prod.dist_eq]
  have hd : dist (Φ x Z₀) (Φ y Z₀) ≤ V * dist x y := by
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      (f := fun t => Φ t Z₀) (f' := fun t => particleField Kε (Φ t Z₀)) (s := Icc 0 T)
      (fun t _ => (hΦ.deriv Z₀ t).hasDerivWithinAt) (fun t ht => hV t ht) (convex_Icc 0 T) hy hx
    rwa [dist_eq_norm, Real.dist_eq, ← Real.norm_eq_abs]
  have h0 : 0 ≤ dist x y := dist_nonneg
  refine max_le ?_ (hd.trans ?_)
  · exact le_mul_of_one_le_left h0 (le_max_right _ _)
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) h0

/-! ### Derivatives along the flow -/

/-- If `(t, Z) ↦ P(t, Z)` is differentiable at `(t, Z)`, its derivative along the flow is
`DNop` (chain rule with the flow ODE at `s = 0`). -/
theorem hasDNDerivAt_of_differentiableAt {N : ℕ} {Kε : Pos → Pos} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) {P : ℝ → Config N → ℝ} {t : ℝ} {Z : Config N}
    (hd : DifferentiableAt ℝ (fun q : ℝ × Config N => P q.1 q.2) (t, Z)) :
    HasDNDerivAt Φ P t Z (fderiv ℝ (fun q : ℝ × Config N => P q.1 q.2) (t, Z)
      (1, particleField Kε Z)) := by
  have hγ : HasDerivAt (fun s : ℝ => ((t + s, Φ s Z) : ℝ × Config N))
      ((1 : ℝ), particleField Kε (Φ 0 Z)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add t).prodMk (hΦ.deriv Z 0)
  rw [hΦ.zero] at hγ
  have := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp [hΦ.zero])
  exact this

/-- `eq:translation` at a point where `(z, z') ↦ P^l_t(z, z')` is differentiable at `(z_i, z_j)`
(the pointwise part of `DN_primitive_eq`). -/
theorem AvgCtx.hasDNDerivAt_primP_of_differentiableAt {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    {ω T c' C Ψ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ)
    {N : ℕ} (hN : 2 ≤ N) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ) {l : ℝ} (hl : 0 < l)
    (hl1 : l ≤ 1 / 2) {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) (T + 1 / 2)) {Z : Config N}
    {i j : Fin N}
    (hd : DifferentiableAt ℝ (fun q : Phase × Phase => c.primP N l t q.1 q.2) (Z i, Z j)) :
    HasDNDerivAt Φ (fun s Z => c.primP N l s (Z i) (Z j)) t Z (c.Dpair N l t Z i j) := by
  have hsol := hc.2.2.sol
  have hchar := hc.2.2.char
  set L := fderiv ℝ (fun q : Phase × Phase => c.primP N l t q.1 q.2) (Z i, Z j) with hLdef
  have hL : HasFDerivAt (fun q : Phase × Phase => c.primP N l t q.1 q.2) L (Z i, Z j) :=
    hd.hasFDerivAt
  have hLv := c.gP_of_hasFDerivAt N l t (Z i) (Z j) hL
  set ζi := fun s : ℝ => c.φ t (t + s) (Φ s Z i) with hζi
  set ζj := fun s : ℝ => c.φ t (t + s) (Φ s Z j) with hζj
  have h00 : ζi 0 = Z i ∧ ζj 0 = Z j := by
    simp [hζi, hζj, hchar.self, hΦ.zero]
  have hdi := c.zeta_hasDerivAt hc Φ hΦ t Z i
  have hdj := c.zeta_hasDerivAt hc Φ hΦ t Z j
  have hpair : HasDerivAt (fun s => (ζi s, ζj s)) (((0 : Pos), forceDefect c.ω c.f t Z i),
      ((0 : Pos), forceDefect c.ω c.f t Z j)) 0 := hdi.prodMk hdj
  have hchain : HasDerivAt (fun s => c.primP N l t (ζi s) (ζj s))
      (inner ℝ (c.gP N l t (Z i) (Z j)) (forceDefect c.ω c.f t Z i)
        + inner ℝ (c.gP N l t (Z j) (Z i)) (forceDefect c.ω c.f t Z j)) 0 := by
    have hL' : HasFDerivAt (fun q : Phase × Phase => c.primP N l t q.1 q.2) L
        (ζi 0, ζj 0) := by
      rw [h00.1, h00.2]; exact hL
    have := hL'.comp_hasDerivAt (0 : ℝ) hpair
    rw [hLv] at this
    exact this
  have hsub := c.Rtr_sub_isLittleO hχ hω hc hN hl hl1 ht ζi ζj (Z i) (Z j)
    (by
      have := hdi.continuousAt.tendsto
      rwa [show c.φ t (t + 0) (Φ 0 Z i) = Z i from h00.1] at this)
    (by
      have := hdj.continuousAt.tendsto
      rwa [show c.φ t (t + 0) (Φ 0 Z j) = Z j from h00.2] at this)
  have hfun : ∀ s, c.primP N l (t + s) (Φ s Z i) (Φ s Z j) =
      (c.Rtr N l t s (ζi s) (ζj s) - c.Rtr N l t 0 (ζi s) (ζj s)) +
        c.primP N l t (ζi s) (ζj s) := by
    intro s
    have h1 := c.primP_eq_Rtr hsol hchar N l t s (Φ s Z i) (Φ s Z j)
    have h2 := c.primP_eq_Rtr hsol hchar N l t 0 (ζi s) (ζj s)
    simp only [add_zero, hchar.self] at h2
    rw [h1, h2]; ring
  have hA : HasDerivAt (fun s : ℝ => c.Rtr N l t s (ζi s) (ζj s) - c.Rtr N l t 0 (ζi s) (ζj s))
      (-(c.Ukernel (c.Ktau N) t (Z i) (Z j)) / N + c.primB N l t (Z i) (Z j)) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine hsub.congr_left (fun s => ?_)
    simp [hζi, hζj, smul_eq_mul]
  have htot := hA.add hchain
  have hfun' : (fun s : ℝ => c.primP N l (t + s) (Φ s Z i) (Φ s Z j)) = _ := funext hfun
  rw [HasDNDerivAt, hfun', AvgCtx.Dpair]
  convert htot using 1
  ring

/-- **Derivative of `P` along the flow** at a good point: `𝔇_N P = Q`. -/
theorem AvgCtx.hasDNDerivAt_Pfixed {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    {ω T c' C Ψ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ)
    {N : ℕ} (hN : 2 ≤ N) (hτ : tauScale N ≤ 1 / 2) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ) {t : ℝ}
    (ht : t ∈ Ioo (-1 / 2 : ℝ) (T + 1 / 2)) {Z : Config N}
    (hP : ∀ i j : Fin N, i < j →
      DifferentiableAt ℝ (fun q : Phase × Phase => c.primP N (tauScale N) t q.1 q.2) (Z i, Z j) ∧
      DifferentiableAt ℝ (fun q : Phase × Phase => c.primP N (mScale N) t q.1 q.2) (Z i, Z j))
    (hW : ∀ i : Fin N, DifferentiableAt ℝ
      (fun q : ℝ × Config N => c.weight N q.1 q.2 i) (t, Z)) :
    HasDNDerivAt Φ (c.Pfixed N) t Z (c.Qfixed N t Z) := by
  have hN1 : 1 ≤ N := by omega
  have hτ0 : 0 < tauScale N := tauScale_pos hN1
  have hm0 : 0 < mScale N := mScale_pos hN1
  have hm : mScale N ≤ 1 / 2 := (mScale_le_tauScale hN1).trans hτ
  have key : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ j ∈ Finset.Ioi i,
      HasDerivAt (fun s => c.weight N (t + s) (Φ s Z) i * c.weight N (t + s) (Φ s Z) j *
          c.primP N (tauScale N) (t + s) (Φ s Z i) (Φ s Z j) +
        (1 - c.weight N (t + s) (Φ s Z) i * c.weight N (t + s) (Φ s Z) j) *
          c.primP N (mScale N) (t + s) (Φ s Z i) (Φ s Z j))
        (c.weight N t Z i * c.weight N t Z j * c.Dpair N (tauScale N) t Z i j +
          (1 - c.weight N t Z i * c.weight N t Z j) * c.Dpair N (mScale N) t Z i j +
          (DNop c.ω (fun s Y => c.weight N s Y i) t Z * c.weight N t Z j +
            c.weight N t Z i * DNop c.ω (fun s Y => c.weight N s Y j) t Z) *
            (c.primP N (tauScale N) t (Z i) (Z j) - c.primP N (mScale N) t (Z i) (Z j))) 0 := by
    intro i _ j hj
    have hij : i < j := Finset.mem_Ioi.1 hj
    have hPτ := c.hasDNDerivAt_primP_of_differentiableAt hχ hω hc hN hΦ hτ0 hτ ht (hP i j hij).1
    have hPm := c.hasDNDerivAt_primP_of_differentiableAt hχ hω hc hN hΦ hm0 hm ht (hP i j hij).2
    have hgi := hasDNDerivAt_of_differentiableAt hΦ (P := fun s Y => c.weight N s Y i) (hW i)
    have hgj := hasDNDerivAt_of_differentiableAt hΦ (P := fun s Y => c.weight N s Y j) (hW j)
    unfold HasDNDerivAt at hPτ hPm hgi hgj
    have hg := hgi.mul hgj
    have := (hg.mul hPτ).add ((hg.const_sub 1).mul hPm)
    convert this using 1
    simp only [add_zero, hΦ.zero, DNop, hc.2.1, Pi.mul_apply]
    ring
  unfold HasDNDerivAt
  have := HasDerivAt.fun_sum (fun i hi => HasDerivAt.fun_sum (key i hi))
  convert this using 1
  · funext s
    rfl
  · rfl

/-! ### Lipschitz bounds in `(t, Z)` -/

/-- Each weight `(t, Z) ↦ w_i` is Lipschitz on `[0, T] × closedBall 0 R` (`Hvisit_lip`,
`profile_lipschitz`; claims A-C of `AvgCtx.weightProd_lipschitzOnWith`). -/
theorem AvgCtx.weight_lipschitzOnWith {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    {ω T c' C Ψ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ)
    {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hR : 0 ≤ R) (i : Fin N) :
    ∃ K : NNReal, LipschitzOnWith K (fun q : ℝ × Config N => c.weight N q.1 q.2 i)
      (Icc (0 : ℝ) T ×ˢ Metric.closedBall 0 R) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨L, hL0, hL⟩ := Hvisit_lip hω hc.2.1 hc.2.2 hN1 hR
  obtain ⟨M, hM0, hM⟩ := profile_lipschitz hχ
  have hχ' : IsCutoffProfile c.χ := hc.1 ▸ hχ
  set S := Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Config N) R with hS
  have hmem : ∀ p ∈ S, p.1 ∈ Icc (0 : ℝ) T ∧ ∀ k, ‖p.2 k‖ ≤ R := by
    intro p hp
    refine ⟨hp.1, fun k => (norm_le_pi_norm p.2 k).trans ?_⟩
    have := hp.2; rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hHb : ∀ t z z', 0 ≤ c.Hvisit N t z z' ∧ c.Hvisit N t z z' ≤ 2 := by
    intro t z z'
    have h1 := frac_mem (c.Iint_nonneg N t z z')
    have h2 := Hvisit_second_mem N z z'
    unfold AvgCtx.Hvisit
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- Claim A: each `H_{ik}` is Lipschitz on `S`
  have hA : ∀ p ∈ S, ∀ q ∈ S, ∀ k k' : Fin N,
      |c.Hvisit N p.1 (p.2 k) (p.2 k') - c.Hvisit N q.1 (q.2 k) (q.2 k')| ≤
        (3 * L + 2) * dist p q := by
    intro p hp q hq k k'
    obtain ⟨hpt, hpR⟩ := hmem p hp
    obtain ⟨hqt, hqR⟩ := hmem q hq
    have ht : |p.1 - q.1| ≤ dist p q := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
    have hz : ∀ m, dist (p.2 m) (q.2 m) ≤ dist p q := fun m =>
      (dist_le_pi_dist p.2 q.2 m).trans (by rw [Prod.dist_eq]; exact le_max_right _ _)
    have hd0 : 0 ≤ dist p q := dist_nonneg
    by_cases h1 : |p.1 - q.1| ≤ 1
    · have := hL q.1 hqt (p.1 - q.1) h1 (p.2 k) (p.2 k') (q.2 k) (q.2 k') (hpR k) (hpR k')
        (hqR k) (hqR k')
      rw [add_sub_cancel] at this
      refine this.trans ?_
      have := hz k; have := hz k'
      nlinarith
    · push Not at h1
      have hb1 := hHb p.1 (p.2 k) (p.2 k')
      have hb2 := hHb q.1 (q.2 k) (q.2 k')
      have : |c.Hvisit N p.1 (p.2 k) (p.2 k') - c.Hvisit N q.1 (q.2 k) (q.2 k')| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith
  -- Claim B: the row sums
  have hB : ∀ p ∈ S, ∀ q ∈ S, ∀ k : Fin N,
      |c.rowH N p.1 p.2 k - c.rowH N q.1 q.2 k| ≤ N * ((3 * L + 2) * dist p q) := by
    intro p hp q hq k
    unfold AvgCtx.rowH
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun m _ => hA p hp q hq k m).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.erase k).card : ℝ) ≤ N := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.sub_le N 1
    exact mul_le_mul_of_nonneg_right hcard (by have := dist_nonneg (x := p) (y := q); positivity)
  -- Claim C: the weights
  have hD0 : 0 < D0Scale N := Real.rpow_pos_of_pos (by exact_mod_cast hN1) _
  set Kw : ℝ := M * ((D0Scale N)⁻¹ * (N * (3 * L + 2))) with hKw
  have hKw0 : 0 ≤ Kw := by positivity
  have hC : ∀ p ∈ S, ∀ q ∈ S, ∀ k : Fin N,
      |c.weight N p.1 p.2 k - c.weight N q.1 q.2 k| ≤ Kw * dist p q := by
    intro p hp q hq k
    unfold AvgCtx.weight
    rw [hc.1]
    refine (hM _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hD0), hKw]
    have := hB p hp q hq k
    have : (D0Scale N)⁻¹ * |c.rowH N p.1 p.2 k - c.rowH N q.1 q.2 k| ≤
        (D0Scale N)⁻¹ * (N * ((3 * L + 2) * dist p q)) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    calc M * ((D0Scale N)⁻¹ * |c.rowH N p.1 p.2 k - c.rowH N q.1 q.2 k|)
        ≤ M * ((D0Scale N)⁻¹ * (N * ((3 * L + 2) * dist p q))) :=
          mul_le_mul_of_nonneg_left this hM0
      _ = _ := by ring
  refine ⟨Real.toNNReal Kw, LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_⟩
  rw [Real.coe_toNNReal _ hKw0, Real.dist_eq]
  exact hC p hp q hq i

/-- The product of weights `(t, Z) ↦ w_i w_j` is Lipschitz on `[0, T] × closedBall 0 R`
(`Hvisit_lip`, `profile_lipschitz`, `0 ≤ w ≤ 1`). -/
theorem AvgCtx.weightProd_lipschitzOnWith {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    {ω T c' C Ψ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ)
    {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hR : 0 ≤ R) (i j : Fin N) :
    ∃ K : NNReal, LipschitzOnWith K
      (fun q : ℝ × Config N => c.weight N q.1 q.2 i * c.weight N q.1 q.2 j)
      (Icc (0 : ℝ) T ×ˢ Metric.closedBall 0 R) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨L, hL0, hL⟩ := Hvisit_lip hω hc.2.1 hc.2.2 hN1 hR
  obtain ⟨M, hM0, hM⟩ := profile_lipschitz hχ
  have hχ' : IsCutoffProfile c.χ := hc.1 ▸ hχ
  set S := Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Config N) R with hS
  have hmem : ∀ p ∈ S, p.1 ∈ Icc (0 : ℝ) T ∧ ∀ k, ‖p.2 k‖ ≤ R := by
    intro p hp
    refine ⟨hp.1, fun k => (norm_le_pi_norm p.2 k).trans ?_⟩
    have := hp.2; rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hHb : ∀ t z z', 0 ≤ c.Hvisit N t z z' ∧ c.Hvisit N t z z' ≤ 2 := by
    intro t z z'
    have h1 := frac_mem (c.Iint_nonneg N t z z')
    have h2 := Hvisit_second_mem N z z'
    unfold AvgCtx.Hvisit
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- Claim A: each `H_{ik}` is Lipschitz on `S`
  have hA : ∀ p ∈ S, ∀ q ∈ S, ∀ k k' : Fin N,
      |c.Hvisit N p.1 (p.2 k) (p.2 k') - c.Hvisit N q.1 (q.2 k) (q.2 k')| ≤
        (3 * L + 2) * dist p q := by
    intro p hp q hq k k'
    obtain ⟨hpt, hpR⟩ := hmem p hp
    obtain ⟨hqt, hqR⟩ := hmem q hq
    have ht : |p.1 - q.1| ≤ dist p q := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
    have hz : ∀ m, dist (p.2 m) (q.2 m) ≤ dist p q := fun m =>
      (dist_le_pi_dist p.2 q.2 m).trans (by rw [Prod.dist_eq]; exact le_max_right _ _)
    have hd0 : 0 ≤ dist p q := dist_nonneg
    by_cases h1 : |p.1 - q.1| ≤ 1
    · have := hL q.1 hqt (p.1 - q.1) h1 (p.2 k) (p.2 k') (q.2 k) (q.2 k') (hpR k) (hpR k')
        (hqR k) (hqR k')
      rw [add_sub_cancel] at this
      refine this.trans ?_
      have := hz k; have := hz k'
      nlinarith
    · push Not at h1
      have hb1 := hHb p.1 (p.2 k) (p.2 k')
      have hb2 := hHb q.1 (q.2 k) (q.2 k')
      have : |c.Hvisit N p.1 (p.2 k) (p.2 k') - c.Hvisit N q.1 (q.2 k) (q.2 k')| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith
  -- Claim B: the row sums
  have hB : ∀ p ∈ S, ∀ q ∈ S, ∀ k : Fin N,
      |c.rowH N p.1 p.2 k - c.rowH N q.1 q.2 k| ≤ N * ((3 * L + 2) * dist p q) := by
    intro p hp q hq k
    unfold AvgCtx.rowH
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun m _ => hA p hp q hq k m).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.erase k).card : ℝ) ≤ N := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.sub_le N 1
    exact mul_le_mul_of_nonneg_right hcard (by have := dist_nonneg (x := p) (y := q); positivity)
  -- Claim C: the weights
  have hD0 : 0 < D0Scale N := Real.rpow_pos_of_pos (by exact_mod_cast hN1) _
  set Kw : ℝ := M * ((D0Scale N)⁻¹ * (N * (3 * L + 2))) with hKw
  have hKw0 : 0 ≤ Kw := by positivity
  have hC : ∀ p ∈ S, ∀ q ∈ S, ∀ k : Fin N,
      |c.weight N p.1 p.2 k - c.weight N q.1 q.2 k| ≤ Kw * dist p q := by
    intro p hp q hq k
    unfold AvgCtx.weight
    rw [hc.1]
    refine (hM _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hD0), hKw]
    have := hB p hp q hq k
    have : (D0Scale N)⁻¹ * |c.rowH N p.1 p.2 k - c.rowH N q.1 q.2 k| ≤
        (D0Scale N)⁻¹ * (N * ((3 * L + 2) * dist p q)) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    calc M * ((D0Scale N)⁻¹ * |c.rowH N p.1 p.2 k - c.rowH N q.1 q.2 k|)
        ≤ M * ((D0Scale N)⁻¹ * (N * ((3 * L + 2) * dist p q))) :=
          mul_le_mul_of_nonneg_left this hM0
      _ = _ := by ring
  refine ⟨Real.toNNReal (2 * Kw), LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  have wi := weight_mem_Icc hχ' N p.1 p.2 i
  have wj' := weight_mem_Icc hχ' N q.1 q.2 j
  have e : c.weight N p.1 p.2 i * c.weight N p.1 p.2 j - c.weight N q.1 q.2 i * c.weight N q.1 q.2 j
      = c.weight N p.1 p.2 i * (c.weight N p.1 p.2 j - c.weight N q.1 q.2 j) +
        c.weight N q.1 q.2 j * (c.weight N p.1 p.2 i - c.weight N q.1 q.2 i) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg wi.1, abs_of_nonneg wj'.1]
  have h1 := hC p hp q hq i
  have h2 := hC p hp q hq j
  have hd0 : 0 ≤ Kw * dist p q := by positivity
  have := mul_le_mul wi.2 h2 (abs_nonneg _) zero_le_one
  have := mul_le_mul wj'.2 h1 (abs_nonneg _) zero_le_one
  linarith

/-- The transported model of `P^l`: `N⁻¹ ∫_0^l (1 - v/l) W(s + v, ζ, ζ') dv` with the pulled-back
kernel `W = Wtil` at the fixed time `0`. -/
noncomputable def AvgCtx.primPmod (c : AvgCtx) (N : ℕ) (T l s : ℝ) (ζ ζ' : Phase) : ℝ :=
  (N : ℝ)⁻¹ * ∫ v in (0 : ℝ)..l, (1 - v / l) * c.Wtil (c.Ktau N) T 0 (s + v) ζ ζ'

/-- A doubly centred form of a bounded pair function is bounded: `|UQhat μ H| ≤ 4 M`. -/
theorem abs_UQhat_le (μ : Measure Phase) [IsProbabilityMeasure μ] {H : Phase → Phase → ℝ} {M : ℝ}
    (hH : ∀ a b, |H a b| ≤ M) (a b : Phase) : |UQhat μ H a b| ≤ 4 * M := by
  have i1 : ∀ g : Phase → ℝ, (∀ w, |g w| ≤ M) → |∫ w, g w ∂μ| ≤ M := by
    intro g hg
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := M) (Eventually.of_forall fun w => ?_)).trans
      (by simp)
    rw [Real.norm_eq_abs]; exact hg w
  have h1 := i1 (fun w => H w b) (fun w => hH w b)
  have h2 := i1 (fun w => H a w) (fun w => hH a w)
  have h3 := i1 (fun w => ∫ w', H w w' ∂μ) (fun w => i1 _ (fun w' => hH w w'))
  have h4 := hH a b
  unfold UQhat
  have := abs_add_le (H a b - ∫ w, H w b ∂μ - ∫ w, H a w ∂μ) (∫ w, ∫ w', H w w' ∂μ ∂μ)
  have := abs_sub (H a b - ∫ w, H w b ∂μ) (∫ w, H a w ∂μ)
  have := abs_sub (H a b) (∫ w, H w b ∂μ)
  linarith

/-- The pulled-back kernel `Wtil` at base time `0` is bounded by `8 Ψ ε⁻²`, at every time. -/
theorem AvgCtx.abs_Wtil_le {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    {ω T c' C Ψ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ)
    {N : ℕ} (hN : 1 ≤ N) (hT : 0 ≤ T) (u : ℝ) (a b : Phase) :
    |c.Wtil (c.Ktau N) T 0 u a b| ≤ 4 * ((Ψ + Ψ) * (1 / shortCutoff N ^ 2)) := by
  obtain ⟨-, hKb⟩ := Ktau_continuous_bdd hχ hω hc hN
  have adm := hc.2.2
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  have := vlasovMeasure_isProbability (adm.bounds 0 h0)
  unfold AvgCtx.Wtil
  refine abs_UQhat_le _ (fun a b => ?_) a b
  unfold AvgCtx.Hhat
  exact abs_hQ_le _ _ (fun z => adm.psi.bound _ (clampTr_mem (by linarith) _) z) hKb _ _

/-- Continuity of `Wtil` at base time `0` (from `continuous_Wtil`). -/
theorem AvgCtx.continuous_Wtil0 {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    {ω T c' C Ψ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ)
    {N : ℕ} (hN : 1 ≤ N) (hT : 0 ≤ T) :
    Continuous (fun p : ℝ × Phase × Phase => c.Wtil (c.Ktau N) T 0 p.1 p.2.1 p.2.2) := by
  obtain ⟨hKc, hKb⟩ := Ktau_continuous_bdd hχ hω hc hN
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  exact AvgCtx.continuous_Wtil (t := 0) hω hc.2.1 hc.2.2 h0 hKc hKb

/-- Lipschitz bound in time of the model `P_mod` (derivative of the sliding window). -/
theorem AvgCtx.primPmod_lip_time {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    {ω T c' C Ψ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ)
    {N : ℕ} (hN : 1 ≤ N) (hT : 0 ≤ T) {l : ℝ} (hl0 : 0 < l) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s₁ s₂ : ℝ, ∀ ζ ζ' : Phase,
      |c.primPmod N T l s₁ ζ ζ' - c.primPmod N T l s₂ ζ ζ'| ≤ L * |s₁ - s₂| := by
  set MW : ℝ := 4 * ((Ψ + Ψ) * (1 / shortCutoff N ^ 2)) with hMW
  have hbd := c.abs_Wtil_le hχ hω hc hN hT
  have hMW0 : 0 ≤ MW := (abs_nonneg _).trans (hbd 0 0 0)
  have hWc := c.continuous_Wtil0 hχ hω hc hN hT
  refine ⟨(N : ℝ)⁻¹ * (2 * MW), by positivity, fun s₁ s₂ ζ ζ' => ?_⟩
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ → ℝ, W = fun u => c.Wtil (c.Ktau N) T 0 u ζ ζ' := ⟨_, rfl⟩
  have hWcont : Continuous W := by
    rw [hWdef]
    exact hWc.comp (f := fun u : ℝ => ((u, ζ, ζ') : ℝ × Phase × Phase))
      (continuous_id.prodMk continuous_const)
  have hbdW : ∀ u, |W u| ≤ MW := fun u => by rw [hWdef]; exact hbd u ζ ζ'
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun s => ∫ u in s..s + l, (1 - (u - s) / l) * W u :=
    ⟨_, rfl⟩
  have hGeq : ∀ s, c.primPmod N T l s ζ ζ' = (N : ℝ)⁻¹ * G s := by
    intro s
    unfold AvgCtx.primPmod
    rw [hG]
    congr 1
    have := intervalIntegral.integral_comp_add_left (a := 0) (b := l)
      (fun u => (1 - (u - s) / l) * W u) s
    simp only [add_sub_cancel_left, add_zero] at this
    show _ = ∫ u in s..s + l, (1 - (u - s) / l) * W u
    rw [← this, hWdef]
  have hGd : ∀ σ, HasDerivAt G (-W σ + l⁻¹ * ∫ u in σ..σ + l, W u) σ := fun σ => by
    rw [hG]; exact hasDerivAt_weighted_window hWcont hl0.ne' σ
  have hGb : ∀ σ, ‖-W σ + l⁻¹ * ∫ u in σ..σ + l, W u‖ ≤ 2 * MW := by
    intro σ
    have h1 : ‖∫ u in σ..σ + l, W u‖ ≤ MW * |σ + l - σ| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => by
        rw [Real.norm_eq_abs]; exact hbdW u
    rw [add_sub_cancel_left, abs_of_pos hl0] at h1
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos (inv_pos.2 hl0)]
    have h2 : l⁻¹ * |∫ u in σ..σ + l, W u| ≤ l⁻¹ * (MW * l) :=
      mul_le_mul_of_nonneg_left (by rwa [← Real.norm_eq_abs]) (by positivity)
    rw [show l⁻¹ * (MW * l) = MW by field_simp] at h2
    linarith [hbdW σ]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := G)
    (s := univ) (fun x _ => (hGd x).hasDerivWithinAt) (fun x _ => hGb x) convex_univ
    (mem_univ s₂) (mem_univ s₁)
  rw [hGeq, hGeq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 (by exact_mod_cast hN)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa [Real.norm_eq_abs] using hmvt


/-- Lipschitz bound in the points of the model `P_mod`, for `s ∈ [0, T]`, `l ≤ 1` (the kernel
`U^{K^τ}_u` and the characteristics `φ_{u,0}` are Lipschitz for `u ∈ [-1, T+1]`). -/
theorem AvgCtx.primPmod_lip_space {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    {ω T c' C Ψ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ)
    {N : ℕ} (hN : 1 ≤ N) (hT : 0 ≤ T) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc (0 : ℝ) T, ∀ ζ₁ ζ₁' ζ₂ ζ₂' : Phase,
      |c.primPmod N T l s ζ₁ ζ₁' - c.primPmod N T l s ζ₂ ζ₂'| ≤
        L * (‖ζ₁ - ζ₂‖ + ‖ζ₁' - ζ₂'‖) := by
  have adm := hc.2.2
  have hcω : c.ω = ω := hc.2.1
  obtain ⟨hKc, hKb⟩ := Ktau_continuous_bdd hχ hω hc hN
  obtain ⟨LK, hLK0, hLK⟩ := Ktau_bound_lipschitz hχ
  obtain ⟨-, hKl⟩ := hLK c hc.1 ω hω hcω N hN
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (adm.psi.bound 0 h0 0)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 / shortCutoff N ^ 2 := ⟨_, rfl⟩
  obtain ⟨LQ, hLQ⟩ : ∃ LQ : ℝ, LQ = LK / shortCutoff N ^ 3 := ⟨_, rfl⟩
  have hLQ0 : 0 ≤ LQ := by
    rw [hLQ]
    exact div_nonneg hLK0 (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) 3)
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = Real.exp ((max 1 (Real.toNNReal C) : NNReal) * (T + 2)) :=
    ⟨_, rfl⟩
  have hK'0 : 0 ≤ K' := by rw [hK']; positivity
  obtain ⟨Lc, hLc⟩ : ∃ Lc : ℝ, Lc = 2 * (Ψ * B + 2 * Ψ * LQ) * K' := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hLc0 : 0 ≤ Lc := by rw [hLc]; positivity
  have hWc := c.continuous_Wtil0 hχ hω hc hN hT
  -- Lipschitz bound of the pulled-back kernel for `u ∈ [-1, T+1]`
  have hWlip : ∀ u ∈ Icc (-1 : ℝ) (T + 1), ∀ a b a' b' : Phase,
      |c.Wtil (c.Ktau N) T 0 u a b - c.Wtil (c.Ktau N) T 0 u a' b'| ≤
        Lc * (‖a - a'‖ + ‖b - b'‖) := by
    intro u hu a b a' b'
    have hu' : 0 + u ∈ Icc (-1 : ℝ) (T + 1) := by rwa [zero_add]
    rw [← AvgCtx.Ukernel_path_eq_Wtil hω hcω adm h0 hKc hu' a b,
      ← AvgCtx.Ukernel_path_eq_Wtil hω hcω adm h0 hKc hu' a' b', zero_add]
    have hprob := vlasovMeasure_isProbability (adm.bounds _ hu)
    have hψL : ∀ x y : Phase, ‖c.ψ u x - c.ψ u y‖ ≤ Ψ * ‖x - y‖ := by
      intro x y
      exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := c.ψ u) (s := Set.univ)
        (C := Ψ) (x := y) (y := x)
        (fun x _ => ((adm.psi.contDiff _ hu).differentiable (by norm_num)) x)
        (fun x _ => adm.psi.bound_fderiv _ hu x) convex_univ trivial trivial
    have hU := UQ_dist_le (Λ := Ψ) (Lψ := Ψ) (B := B) (LQ := LQ) (vlasovMeasure c.f u) hΨ0 hLQ0
      (adm.psi.contDiff _ hu).continuous hKc (fun z => adm.psi.bound _ hu z) hψL
      (fun x => by rw [hB]; exact hKb x) (fun x y => by rw [hLQ]; exact hKl x y)
      (c.φ u 0 a) (c.φ u 0 b) (c.φ u 0 a') (c.φ u 0 b')
    have hd1 := adm.char_lipschitz hu h0 a a'
    have hd2 := adm.char_lipschitz hu h0 b b'
    rw [← hK'] at hd1 hd2
    simp only [AvgCtx.Ukernel]
    refine hU.trans ?_
    have hM0 : 0 ≤ Ψ * B + 2 * Ψ * LQ := by positivity
    calc 2 * (Ψ * B + 2 * Ψ * LQ) * (‖c.φ u 0 a - c.φ u 0 a'‖ + ‖c.φ u 0 b - c.φ u 0 b'‖)
        ≤ 2 * (Ψ * B + 2 * Ψ * LQ) * (K' * ‖a - a'‖ + K' * ‖b - b'‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hd1 hd2) (by positivity)
      _ = Lc * (‖a - a'‖ + ‖b - b'‖) := by rw [hLc]; ring
  refine ⟨(N : ℝ)⁻¹ * (l * Lc), by positivity, fun s hs ζ₁ ζ₁' ζ₂ ζ₂' => ?_⟩
  have hint : ∀ a b : Phase, IntervalIntegrable
      (fun v => (1 - v / l) * c.Wtil (c.Ktau N) T 0 (s + v) a b) volume 0 l := by
    intro a b
    refine Continuous.intervalIntegrable ?_ _ _
    exact (continuous_const.sub (continuous_id.div_const l)).mul
      (hWc.comp (f := fun v : ℝ => ((s + v, a, b) : ℝ × Phase × Phase))
        ((continuous_const.add continuous_id).prodMk continuous_const))
  unfold AvgCtx.primPmod
  rw [← mul_sub, ← intervalIntegral.integral_sub (hint _ _) (hint _ _), abs_mul,
    abs_of_pos (inv_pos.2 (by exact_mod_cast hN)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := l)
    (C := Lc * (‖ζ₁ - ζ₂‖ + ‖ζ₁' - ζ₂'‖))
    (f := fun v => (1 - v / l) * c.Wtil (c.Ktau N) T 0 (s + v) ζ₁ ζ₁' -
      (1 - v / l) * c.Wtil (c.Ktau N) T 0 (s + v) ζ₂ ζ₂') (fun v hv => by
        rw [Set.uIoc_of_le hl0.le] at hv
        have hu : s + v ∈ Icc (-1 : ℝ) (T + 1) :=
          ⟨by linarith [hs.1, hv.1], by linarith [hs.2, hv.2]⟩
        rw [← mul_sub, Real.norm_eq_abs, abs_mul]
        have hw : |1 - v / l| ≤ 1 := by
          rw [abs_le]
          have : v / l ≤ 1 := (div_le_one hl0).2 hv.2
          have : 0 < v / l := div_pos hv.1 hl0
          constructor <;> linarith
        calc |1 - v / l| * |c.Wtil (c.Ktau N) T 0 (s + v) ζ₁ ζ₁' -
              c.Wtil (c.Ktau N) T 0 (s + v) ζ₂ ζ₂'|
            ≤ 1 * (Lc * (‖ζ₁ - ζ₂‖ + ‖ζ₁' - ζ₂'‖)) :=
              mul_le_mul hw (hWlip _ hu _ _ _ _) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _)
  rw [sub_zero, abs_of_pos hl0, Real.norm_eq_abs] at hb
  linarith


/-- `P^l_t(z, z') = P_mod(t, φ_{0,t} z, φ_{0,t} z')` for `t ∈ [0, T]`, `l ≤ 1` (translation of the
time integral to the fixed time `0`, `Ukernel_path_eq_Wtil`). -/
theorem AvgCtx.primP_eq_model {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    {ω T c' C Ψ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ)
    {N : ℕ} (hN : 1 ≤ N) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (a b : Phase) :
    c.primP N l t a b = c.primPmod N T l t (c.φ 0 t a) (c.φ 0 t b) := by
  obtain ⟨hKc, -⟩ := Ktau_continuous_bdd hχ hω hc hN
  have adm := hc.2.2
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith [ht.1, ht.2]⟩
  have hI : ∫ v in (0 : ℝ)..l, (1 - v / l) *
        c.Ukernel (c.Ktau N) (t + v) (c.pathAt t v a) (c.pathAt t v b) =
      ∫ v in (0 : ℝ)..l, (1 - v / l) * c.Wtil (c.Ktau N) T 0 (t + v) (c.φ 0 t a) (c.φ 0 t b) := by
    refine intervalIntegral.integral_congr (fun v hv => ?_)
    rw [Set.uIcc_of_le hl0] at hv
    have hu : 0 + (t + v) ∈ Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1, hv.1], by linarith [ht.2, hv.2]⟩
    have := AvgCtx.Ukernel_path_eq_Wtil hω hc.2.1 adm h0 hKc hu (c.φ 0 t a) (c.φ 0 t b)
    rw [zero_add, adm.char.comp_aux adm.sol, adm.char.comp_aux adm.sol] at this
    simp only [AvgCtx.pathAt]
    rw [this]
  unfold AvgCtx.primP AvgCtx.primPQ AvgCtx.primPmod
  rw [hI]

/-- Joint continuity of the model `P_mod` in `(s, ζ, ζ')`. -/
theorem AvgCtx.continuous_primPmod {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    {ω T c' C Ψ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ)
    {N : ℕ} (hN : 1 ≤ N) (hT : 0 ≤ T) (l : ℝ) :
    Continuous (fun p : ℝ × Phase × Phase => c.primPmod N T l p.1 p.2.1 p.2.2) := by
  have hWc := c.continuous_Wtil0 hχ hω hc hN hT
  unfold AvgCtx.primPmod
  refine continuous_const.mul ?_
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × Phase × Phase) (v : ℝ) =>
      (1 - v / l) * c.Wtil (c.Ktau N) T 0 (p.1 + v) p.2.1 p.2.2) ?_ 0 l
  exact (continuous_const.sub (continuous_snd.div_const l)).mul
    (hWc.comp (f := fun q : (ℝ × Phase × Phase) × ℝ => ((q.1.1 + q.2, q.1.2.1, q.1.2.2) :
      ℝ × Phase × Phase)) (by fun_prop))

/-- The primitive `(t, Z) ↦ P^l_t(z_i, z_j)` is Lipschitz on `[0, T] × closedBall 0 R` (translation
along the characteristics: `primP_eq_model`, `primPmod_lip_time`, `primPmod_lip_space`,
`char_joint_lip`). -/
theorem AvgCtx.primP_pair_lipschitzOnWith {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    {ω T c' C Ψ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ)
    {N : ℕ} (hN : 1 ≤ N) (hT : 0 ≤ T) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) {R : ℝ} (hR : 0 ≤ R)
    (i j : Fin N) :
    ∃ K : NNReal, LipschitzOnWith K (fun q : ℝ × Config N => c.primP N l q.1 (q.2 i) (q.2 j))
      (Icc (0 : ℝ) T ×ˢ Metric.closedBall 0 R) := by
  obtain ⟨Ls, hLs0, hLs⟩ := c.primPmod_lip_time hχ hω hc hN hT hl0
  obtain ⟨Lz, hLz0, hLz⟩ := c.primPmod_lip_space hχ hω hc hN hT hl0 hl1
  obtain ⟨M, hM0, hM⟩ := char_joint_lip hc.2.2.sol hc.2.2.char hT hR
  set S := Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Config N) R with hS
  have hmem : ∀ p ∈ S, p.1 ∈ Icc (-T) T ∧ p.1 ∈ Icc (0 : ℝ) T ∧ ∀ k, ‖p.2 k‖ ≤ R := by
    intro p hp
    refine ⟨⟨by linarith [hp.1.1], hp.1.2⟩, hp.1, fun k => (norm_le_pi_norm p.2 k).trans ?_⟩
    have := hp.2; rwa [Metric.mem_closedBall, dist_zero_right] at this
  have h0T : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT⟩
  refine ⟨Real.toNNReal (4 * Lz * M + Ls), LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq]
  obtain ⟨hpT, hp0, hpR⟩ := hmem p hp
  obtain ⟨hqT, hq0, hqR⟩ := hmem q hq
  have ht : |p.1 - q.1| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have hz : ∀ m, dist (p.2 m) (q.2 m) ≤ dist p q := fun m =>
    (dist_le_pi_dist p.2 q.2 m).trans (by rw [Prod.dist_eq]; exact le_max_right _ _)
  have hφ : ∀ m, ‖c.φ 0 p.1 (p.2 m) - c.φ 0 q.1 (q.2 m)‖ ≤ 2 * M * dist p q := by
    intro m
    have := hM 0 h0T 0 h0T p.1 hpT q.1 hqT (p.2 m) (q.2 m) (hpR m) (hqR m)
    rw [← dist_eq_norm]
    have := hz m
    simp only [sub_self, abs_zero, add_zero] at *
    nlinarith
  rw [c.primP_eq_model hχ hω hc hN hl0.le hl1 hp0, c.primP_eq_model hχ hω hc hN hl0.le hl1 hq0]
  have e1 := hLz p.1 hp0 (c.φ 0 p.1 (p.2 i)) (c.φ 0 p.1 (p.2 j)) (c.φ 0 q.1 (q.2 i))
    (c.φ 0 q.1 (q.2 j))
  have e2 := hLs p.1 q.1 (c.φ 0 q.1 (q.2 i)) (c.φ 0 q.1 (q.2 j))
  have e3 := abs_sub_le (c.primPmod N T l p.1 (c.φ 0 p.1 (p.2 i)) (c.φ 0 p.1 (p.2 j)))
    (c.primPmod N T l p.1 (c.φ 0 q.1 (q.2 i)) (c.φ 0 q.1 (q.2 j)))
    (c.primPmod N T l q.1 (c.φ 0 q.1 (q.2 i)) (c.φ 0 q.1 (q.2 j)))
  have f1 : Lz * (‖c.φ 0 p.1 (p.2 i) - c.φ 0 q.1 (q.2 i)‖ + ‖c.φ 0 p.1 (p.2 j) - c.φ 0 q.1 (q.2 j)‖)
      ≤ Lz * (2 * M * dist p q + 2 * M * dist p q) :=
    mul_le_mul_of_nonneg_left (add_le_add (hφ i) (hφ j)) hLz0
  have f2 : Ls * |p.1 - q.1| ≤ Ls * dist p q := mul_le_mul_of_nonneg_left ht hLs0
  nlinarith


/-! ### The good set has full measure -/

/-- Rademacher: for a.e. `(t, Z)` with `0 < t < T` all products of weights are differentiable. -/
theorem AvgCtx.ae_weightProd_differentiableAt {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    {ω T c' C Ψ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ)
    {N : ℕ} (hN : 2 ≤ N) :
    ∀ᵐ q ∂(volume : Measure (ℝ × Config N)), q.1 ∈ Ioo 0 T → ∀ i j : Fin N,
      DifferentiableAt ℝ
        (fun q : ℝ × Config N => c.weight N q.1 q.2 i * c.weight N q.1 q.2 j) q := by
  have := timeConfig_isAddHaar N
  have hR : ∀ (n : ℕ) (i j : Fin N), ∀ᵐ q ∂(volume : Measure (ℝ × Config N)),
      q ∈ Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Config N) n →
      DifferentiableWithinAt ℝ
        (fun q : ℝ × Config N => c.weight N q.1 q.2 i * c.weight N q.1 q.2 j)
        (Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Config N) n) q := by
    intro n i j
    obtain ⟨K, hK⟩ := c.weightProd_lipschitzOnWith hχ hω hc hN (Nat.cast_nonneg n) i j
    exact hK.ae_differentiableWithinAt_of_mem
  have hall : ∀ᵐ q ∂(volume : Measure (ℝ × Config N)), ∀ n : ℕ, ∀ i j : Fin N,
      q ∈ Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Config N) n →
      DifferentiableWithinAt ℝ
        (fun q : ℝ × Config N => c.weight N q.1 q.2 i * c.weight N q.1 q.2 j)
        (Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Config N) n) q := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    exact hR n i j
  filter_upwards [hall] with q hq hqt i j
  obtain ⟨n, hn⟩ := exists_nat_gt ‖q.2‖
  have hnhds : Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Config N) n ∈ 𝓝 q := by
    have h1 : Ioo (0 : ℝ) T ×ˢ Metric.ball (0 : Config N) n ∈ 𝓝 q :=
      prod_mem_nhds (Ioo_mem_nhds hqt.1 hqt.2)
        (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hn))
    exact Filter.mem_of_superset h1 (prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall)
  exact (hq n i j (mem_of_mem_nhds hnhds)).differentiableAt hnhds

/-- Rademacher: for a.e. `(t, Z)` with `0 < t < T` all weights are differentiable. -/
theorem AvgCtx.ae_weight_differentiableAt {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    {ω T c' C Ψ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ)
    {N : ℕ} (hN : 2 ≤ N) :
    ∀ᵐ q ∂(volume : Measure (ℝ × Config N)), q.1 ∈ Ioo 0 T → ∀ i : Fin N,
      DifferentiableAt ℝ (fun q : ℝ × Config N => c.weight N q.1 q.2 i) q := by
  have := timeConfig_isAddHaar N
  have hR : ∀ (n : ℕ) (i : Fin N), ∀ᵐ q ∂(volume : Measure (ℝ × Config N)),
      q ∈ Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Config N) n →
      DifferentiableWithinAt ℝ (fun q : ℝ × Config N => c.weight N q.1 q.2 i)
        (Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Config N) n) q := by
    intro n i
    obtain ⟨K, hK⟩ := c.weight_lipschitzOnWith hχ hω hc hN (Nat.cast_nonneg n) i
    exact hK.ae_differentiableWithinAt_of_mem
  have hall : ∀ᵐ q ∂(volume : Measure (ℝ × Config N)), ∀ n : ℕ, ∀ i : Fin N,
      q ∈ Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Config N) n →
      DifferentiableWithinAt ℝ (fun q : ℝ × Config N => c.weight N q.1 q.2 i)
        (Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Config N) n) q := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro i
    exact hR n i
  filter_upwards [hall] with q hq hqt i
  obtain ⟨n, hn⟩ := exists_nat_gt ‖q.2‖
  have hnhds : Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : Config N) n ∈ 𝓝 q := by
    have h1 : Ioo (0 : ℝ) T ×ˢ Metric.ball (0 : Config N) n ∈ 𝓝 q :=
      prod_mem_nhds (Ioo_mem_nhds hqt.1 hqt.2)
        (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hn))
    exact Filter.mem_of_superset h1 (prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall)
  exact (hq n i (mem_of_mem_nhds hnhds)).differentiableAt hnhds

/-- **Derivative along almost every trajectory**: for a.e. `Z₀`, for a.e. `t ∈ (0, T)`,
`d/dt P(t, Φ_t Z₀) = Q(t, Φ_t Z₀)`. -/
theorem AvgCtx.ae_traj_hasDerivAt_Pfixed {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    {ω T c' C Ψ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T) {c : AvgCtx}
    (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 2 ≤ N) (hτ : tauScale N ≤ 1 / 2)
    {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ) :
    ∀ᵐ Z₀ ∂(volume : Measure (Config N)), ∀ᵐ t, t ∈ Ioo 0 T →
      HasDerivAt (fun r => c.Pfixed N r (Φ r Z₀)) (c.Qfixed N t (Φ t Z₀)) t := by
  have hN1 : 1 ≤ N := by omega
  have := config_sigmaFinite N
  obtain ⟨hadd, hcont, hmp, -⟩ := IsParticleFlow.short_facts hN1 hΦ
  have hτ0 : 0 < tauScale N := tauScale_pos hN1
  have hm0 : 0 < mScale N := mScale_pos hN1
  have hm : mScale N ≤ 1 / 2 := (mScale_le_tauScale hN1).trans hτ
  have hω' : c.ω = 1 ∨ c.ω = -1 := by rw [hc.2.1]; simpa using hω
  have hφc := IsVlasovCharacteristic.continuous hω' hc.2.2.sol hc.2.2.char
  -- the continuous models of the primitives
  obtain ⟨Pc, hPc⟩ : ∃ Pc : ℝ → ℝ → Phase × Phase → ℝ, Pc = fun l t q =>
      c.primPmod N T l t (c.φ 0 t q.1) (c.φ 0 t q.2) := ⟨_, rfl⟩
  have hPcc : ∀ l, Continuous (Function.uncurry (Pc l)) := by
    intro l
    rw [hPc]
    show Continuous (fun x : ℝ × (Phase × Phase) =>
      c.primPmod N T l x.1 (c.φ 0 x.1 x.2.1) (c.φ 0 x.1 x.2.2))
    have h1 := c.continuous_primPmod hχ hω hc hN1 hT.le l
    have h2 : Continuous (fun x : ℝ × (Phase × Phase) =>
        ((x.1, c.φ 0 x.1 x.2.1, c.φ 0 x.1 x.2.2) : ℝ × Phase × Phase)) := by
      refine continuous_fst.prodMk (Continuous.prodMk ?_ ?_)
      · exact hφc.comp (f := fun x : ℝ × (Phase × Phase) => ((0 : ℝ), x.1, x.2.1))
          (by fun_prop)
      · exact hφc.comp (f := fun x : ℝ × (Phase × Phase) => ((0 : ℝ), x.1, x.2.2))
          (by fun_prop)
    exact h1.comp (f := fun x : ℝ × (Phase × Phase) =>
      ((x.1, c.φ 0 x.1 x.2.1, c.φ 0 x.1 x.2.2) : ℝ × Phase × Phase)) h2
  have hPeq : ∀ l, 0 < l → l ≤ 1 → ∀ t ∈ Icc (0 : ℝ) T,
      Pc l t = fun q : Phase × Phase => c.primP N l t q.1 q.2 := by
    intro l hl0 hl1 t ht
    funext q
    rw [hPc]
    exact (c.primP_eq_model hχ hω hc hN1 hl0.le hl1 ht q.1 q.2).symm
  -- the good set
  obtain ⟨g, hg⟩ : ∃ g : Fin N → ℝ × Config N → ℝ,
      g = fun i q => c.weight N q.1 q.2 i := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Set (ℝ × Config N), G = {p | p.1 ∈ Ioo 0 T →
      ((∀ i j : Fin N, i < j → DifferentiableAt ℝ (Pc (tauScale N) p.1) (p.2 i, p.2 j) ∧
        DifferentiableAt ℝ (Pc (mScale N) p.1) (p.2 i, p.2 j)) ∧
      ∀ i : Fin N, DifferentiableAt ℝ (g i) p)} := ⟨_, rfl⟩
  have hDm : ∀ l, ∀ i j : Fin N,
      MeasurableSet {p : ℝ × Config N | DifferentiableAt ℝ (Pc l p.1) (p.2 i, p.2 j)} := by
    intro l i j
    have h1 := measurableSet_of_differentiableAt_with_param ℝ (hPcc l)
    have h2 : Measurable (fun p : ℝ × Config N => ((p.1, (p.2 i, p.2 j)) : ℝ × (Phase × Phase))) :=
      measurable_fst.prodMk (((measurable_pi_apply i).comp measurable_snd).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
    exact h2 h1
  have hPm : ∀ l l' : ℝ, MeasurableSet {x : ℝ × Config N | ∀ i j : Fin N, i < j →
      DifferentiableAt ℝ (Pc l x.1) (x.2 i, x.2 j) ∧
        DifferentiableAt ℝ (Pc l' x.1) (x.2 i, x.2 j)} := by
    intro l l'
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => ?_
    rw [Set.ofPred_and]
    exact (hDm _ i j).inter (hDm _ i j)
  have hGm : MeasurableSet G := by
    rw [hG]
    refine MeasurableSet.imp (measurableSet_Ioo.preimage measurable_fst) ?_
    rw [Set.ofPred_and]
    refine MeasurableSet.inter (hPm _ _) ?_
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_of_differentiableAt ℝ (g i)
  -- the primitives part, slice by slice
  have hP1 : ∀ᵐ p ∂((volume.restrict (Ioo (0 : ℝ) T)).prod (volume : Measure (Config N))),
      p.1 ∈ Ioo 0 T → ∀ i j : Fin N, i < j →
        DifferentiableAt ℝ (Pc (tauScale N) p.1) (p.2 i, p.2 j) ∧
        DifferentiableAt ℝ (Pc (mScale N) p.1) (p.2 i, p.2 j) := by
    have hm1 : MeasurableSet {p : ℝ × Config N | p.1 ∈ Ioo 0 T → ∀ i j : Fin N, i < j →
        DifferentiableAt ℝ (Pc (tauScale N) p.1) (p.2 i, p.2 j) ∧
        DifferentiableAt ℝ (Pc (mScale N) p.1) (p.2 i, p.2 j)} := by
      exact MeasurableSet.imp (measurableSet_Ioo.preimage measurable_fst) (hPm _ _)
    rw [Measure.ae_prod_iff_ae_ae hm1, ae_restrict_iff' measurableSet_Ioo]
    refine Filter.Eventually.of_forall fun t ht => ?_
    have ht' : t ∈ Ioo (-1 / 2 : ℝ) (T + 1 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htI : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
    have hτ1 : tauScale N ≤ 1 := by linarith
    have hm1' : mScale N ≤ 1 := by linarith
    have hpair : ∀ i j : Fin N, ∀ᵐ Z ∂(volume : Measure (Config N)), i < j →
        DifferentiableAt ℝ (Pc (tauScale N) t) (Z i, Z j) ∧
        DifferentiableAt ℝ (Pc (mScale N) t) (Z i, Z j) := by
      intro i j
      by_cases hij : i < j
      · have a1 := ae_config_of_ae_pair hij.ne
          (c.primP_ae_hasFDerivAt hχ hω hc hN hτ0 hτ ht')
        have a2 := ae_config_of_ae_pair hij.ne
          (c.primP_ae_hasFDerivAt hχ hω hc hN hm0 hm ht')
        filter_upwards [a1, a2] with Z h1 h2 _
        obtain ⟨L1, hL1, -⟩ := h1
        obtain ⟨L2, hL2, -⟩ := h2
        rw [hPeq _ hτ0 hτ1 t htI, hPeq _ hm0 hm1' t htI]
        exact ⟨hL1.differentiableAt, hL2.differentiableAt⟩
      · exact Filter.Eventually.of_forall fun Z h => absurd h hij
    have hall : ∀ᵐ Z ∂(volume : Measure (Config N)), ∀ i j : Fin N, i < j →
        DifferentiableAt ℝ (Pc (tauScale N) t) (Z i, Z j) ∧
        DifferentiableAt ℝ (Pc (mScale N) t) (Z i, Z j) := by
      rw [ae_all_iff]; intro i
      rw [ae_all_iff]; intro j
      exact hpair i j
    filter_upwards [hall] with Z hZ _
    exact hZ
  -- the weights part, Rademacher
  have hP2 : ∀ᵐ p ∂((volume.restrict (Ioo (0 : ℝ) T)).prod (volume : Measure (Config N))),
      p.1 ∈ Ioo 0 T → ∀ i : Fin N, DifferentiableAt ℝ (g i) p := by
    have hac : (volume.restrict (Ioo (0 : ℝ) T)).prod (volume : Measure (Config N)) ≪
        (volume : Measure (ℝ × Config N)) := by
      rw [Measure.volume_eq_prod]
      exact Measure.AbsolutelyContinuous.prod Measure.restrict_le_self.absolutelyContinuous
        Measure.AbsolutelyContinuous.rfl
    rw [hg]
    exact hac.ae_le (c.ae_weight_differentiableAt hχ hω hc hN)
  have hGae : ∀ᵐ p ∂((volume.restrict (Ioo (0 : ℝ) T)).prod (volume : Measure (Config N))),
      p ∈ G := by
    filter_upwards [hP1, hP2] with p h1 h2
    rw [hG]
    exact fun hp => ⟨h1 hp, h2 hp⟩
  have hflow := ae_ae_flow_of_ae_prod hcont hmp hGm hGae
  filter_upwards [hflow] with Z₀ hZ₀
  rw [ae_restrict_iff' measurableSet_Ioo] at hZ₀
  filter_upwards [hZ₀] with t hGt ht
  rw [hG] at hGt
  obtain ⟨hPt, hWt⟩ := hGt ht ht
  have ht' : t ∈ Ioo (-1 / 2 : ℝ) (T + 1 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htI : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
  have hDN := c.hasDNDerivAt_Pfixed hχ hω hc hN hτ hΦ ht' (Z := Φ t Z₀)
    (fun i j hij => by
      have := hPt i j hij
      rwa [hPeq _ hτ0 (by linarith) t htI, hPeq _ hm0 (by linarith) t htI] at this)
    (fun i => by have := hWt i; rwa [hg] at this)
  unfold HasDNDerivAt at hDN
  have h2 := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact hDN)
  have e : (fun x => c.Pfixed N (t + (x - t)) (Φ (x - t) (Φ t Z₀))) =
      fun r => c.Pfixed N r (Φ r Z₀) := by
    funext x
    rw [← hadd, sub_add_cancel, add_sub_cancel]
  rw [← e]
  exact h2

/-- **Absolute continuity along trajectories**: `t ↦ P(t, Φ_t Z₀)` is absolutely continuous on
`[0, T]` for every `Z₀`. -/
theorem AvgCtx.Pfixed_traj_absolutelyContinuous {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    {ω T c' C Ψ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T) {c : AvgCtx}
    (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 2 ≤ N) (hτ : tauScale N ≤ 1 / 2)
    {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ)
    (Z₀ : Config N) :
    AbsolutelyContinuousOnInterval (fun r => c.Pfixed N r (Φ r Z₀)) 0 T := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨-, hcont, -, hK⟩ := IsParticleFlow.short_facts hN1 hΦ
  obtain ⟨R, hR, Kγ, hRb, hγ⟩ := flow_traj_lipschitz hK hΦ hcont T Z₀
  have hτ0 : 0 < tauScale N := tauScale_pos hN1
  have hm0 : 0 < mScale N := mScale_pos hN1
  have hm : mScale N ≤ 1 / 2 := (mScale_le_tauScale hN1).trans hτ
  have hmaps : MapsTo (fun t => ((t, Φ t Z₀) : ℝ × Config N)) (Icc 0 T)
      (Icc (0 : ℝ) T ×ˢ Metric.closedBall 0 R) := fun t ht =>
    ⟨ht, mem_closedBall_zero_iff.2 (hRb t ht)⟩
  have hIcc : uIcc (0 : ℝ) T = Icc 0 T := uIcc_of_le hT.le
  have hAC : ∀ G : ℝ × Config N → ℝ, ∀ K : NNReal,
      LipschitzOnWith K G (Icc (0 : ℝ) T ×ˢ Metric.closedBall 0 R) →
      AbsolutelyContinuousOnInterval (fun r => G (r, Φ r Z₀)) 0 T := by
    intro G K hG
    have := hG.comp hγ hmaps
    rw [← hIcc] at this
    exact this.absolutelyContinuousOnInterval
  have hone : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1 : ℝ)) 0 T :=
    (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  unfold AvgCtx.Pfixed
  refine absolutelyContinuousOnInterval_finset_sum _ fun i _ => ?_
  refine absolutelyContinuousOnInterval_finset_sum _ fun j _ => ?_
  obtain ⟨Kg, hKg⟩ := c.weightProd_lipschitzOnWith hχ hω hc hN hR i j
  obtain ⟨Kτ, hKτ⟩ := c.primP_pair_lipschitzOnWith hχ hω hc hN1 hT.le hτ0 (by linarith) hR i j
  obtain ⟨Km, hKm⟩ := c.primP_pair_lipschitzOnWith hχ hω hc hN1 hT.le hm0 (by linarith) hR i j
  have ag := hAC _ _ hKg
  have aτ := hAC _ _ hKτ
  have am := hAC _ _ hKm
  exact (ag.fun_mul aτ).fun_add ((hone.fun_sub ag).fun_mul am)

end CoulombCutoff

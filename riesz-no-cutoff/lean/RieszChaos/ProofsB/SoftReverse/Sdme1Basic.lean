module

public import RieszChaos.ProofsB.SoftReverse.SdeDefs
public import RieszChaos.ProofsB.SoftReverse.SdoDefs
public import RieszChaos.ProofsB.SoftReverse.SdgBeta
public import RieszChaos.ProofsB.SoftReverse.SdgRowO
public import RieszChaos.ProofsB.SoftReverse.Sdsa4One
public import RieszChaos.ProofsB.SoftPositivity
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Joint measurability of the ingredients of `sdeErr` in `(s, points)` (prefix `sdme_`)

All time arguments are clamped to `[0,T]` by `sdgClamp T`, so that every map is globally measurable. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

variable {C C₁ d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- Backward map `(s,y) ↦ Φ_{0,s} y` is jointly continuous after clamping. -/
lemma sdme_back_cont (hD : SdyData C d T χ g Φ) :
    Continuous (fun p : ℝ × Phase => Φ 0 (sdgClamp T p.1) p.2) :=
  hD.frame.contDiffOn_backward.continuousOn.comp_continuous
    (f := fun p : ℝ × Phase => (sdgClamp T p.1, p.2))
    (((sdgClamp_cont T).comp continuous_fst).prodMk continuous_snd)
    (fun p => ⟨sdgClamp_mem hD.T_pos p.1, mem_univ _⟩)

/-- Forward map `(s,z) ↦ Φ_{s,0} z` is jointly continuous after clamping. -/
lemma sdme_fwd_cont (hD : SdyData C d T χ g Φ) :
    Continuous (fun p : ℝ × Phase => Φ (sdgClamp T p.1) 0 p.2) :=
  hD.frame.contDiffOn.continuousOn.comp_continuous
    (f := fun p : ℝ × Phase => (sdgClamp T p.1, p.2))
    (((sdgClamp_cont T).comp continuous_fst).prodMk continuous_snd)
    (fun p => ⟨sdgClamp_mem hD.T_pos p.1, mem_univ _⟩)

/-- The profile `(s,z) ↦ g_s z` is jointly continuous after clamping. -/
lemma sdme_g_cont (hD : SdyData C d T χ g Φ) :
    Continuous (fun p : ℝ × Phase => g (sdgClamp T p.1) p.2) :=
  hD.regularity.joint_contDiff.continuousOn.comp_continuous
    (f := fun p : ℝ × Phase => (sdgClamp T p.1, p.2))
    (((sdgClamp_cont T).comp continuous_fst).prodMk continuous_snd)
    (fun p => ⟨sdgClamp_mem hD.T_pos p.1, mem_univ _⟩)

/-- The regularised field is jointly measurable. -/
lemma sdme_field (hD : SdyData C d T χ g Φ) :
    Measurable (fun p : ℝ × Pos => regularisedRieszField 2 χ d g (sdgClamp T p.1) p.2) := by
  have hg := sdme_g_cont hD
  have hρ : StronglyMeasurable (fun q : (ℝ × Pos) × Pos => spatialDensity g (sdgClamp T q.1.1) q.2) := by
    have h : StronglyMeasurable (fun r : ((ℝ × Pos) × Pos) × Pos =>
        g (sdgClamp T r.1.1.1) (r.1.2, r.2)) :=
      (hg.comp ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).stronglyMeasurable
    exact h.integral_prod_right' (ν := volume)
  have hK : Continuous (regularisedKernel 2 χ d) := continuous_regularisedKernel_two hD.cutoff hD.d_pos
  have hF : StronglyMeasurable (fun q : (ℝ × Pos) × Pos =>
      spatialDensity g (sdgClamp T q.1.1) q.2 • regularisedKernel 2 χ d (q.1.2 - q.2)) :=
    hρ.smul (hK.comp ((continuous_snd.comp continuous_fst).sub continuous_snd)).stronglyMeasurable
  exact (hF.integral_prod_right' (ν := volume)).measurable

/-- The two-point kernel `(s,t,a,b) ↦ P_{s,t}(a,b)` is jointly continuous after clamping. -/
lemma sdme_P_cont {μ : Measure Phase} {W : ℝ → Phase → Phase → ℝ} (hT : 0 < T)
    (O : SdyOps C₁ d T μ W) :
    Continuous (fun p : (ℝ × ℝ) × (Phase × Phase) =>
      O.P (sdgClamp T p.1.1) (sdgClamp T p.1.2) p.2.1 p.2.2) :=
  O.P_cont.comp_continuous
    (f := fun p : (ℝ × ℝ) × (Phase × Phase) => ((sdgClamp T p.1.1, sdgClamp T p.1.2), p.2))
    ((((sdgClamp_cont T).comp (continuous_fst.comp continuous_fst)).prodMk
      ((sdgClamp_cont T).comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd)
    (fun p => ⟨⟨sdgClamp_mem hT _, sdgClamp_mem hT _⟩, mem_univ _⟩)

/-- **(a)** The first-mark derivative `(s,t,a,b) ↦ D₁P_{s,t}(a,b)` is jointly measurable. -/
theorem sdme_D1 {μ : Measure Phase} {W : ℝ → Phase → Phase → ℝ} (hT : 0 < T)
    (O : SdyOps C₁ d T μ W) :
    Measurable (fun p : (ℝ × ℝ) × (Phase × Phase) =>
      sdeD1 (O.P (sdgClamp T p.1.1) (sdgClamp T p.1.2)) p.2.1 p.2.2) := by
  have hc : Continuous (Function.uncurry fun (q : (ℝ × ℝ) × Phase) (a : Phase) =>
      O.P (sdgClamp T q.1.1) (sdgClamp T q.1.2) a q.2) :=
    (sdme_P_cont hT O).comp (f := fun r : ((ℝ × ℝ) × Phase) × Phase => (r.1.1, (r.2, r.1.2)))
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  have h := measurable_fderiv_with_param ℝ hc
  exact h.comp (f := fun p : (ℝ × ℝ) × (Phase × Phase) => ((p.1, p.2.2), p.2.1))
    ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd))

/-- The derivative of the backward map, jointly measurable in `(s,y)`. -/
lemma sdme_Dback (hD : SdyData C d T χ g Φ) :
    Measurable (fun p : ℝ × Phase => fderiv ℝ (fun y => Φ 0 (sdgClamp T p.1) y) p.2) :=
  measurable_fderiv_with_param ℝ (f := fun (s : ℝ) (y : Phase) => Φ 0 (sdgClamp T s) y)
    (sdme_back_cont hD)

/-- Application of the derivative of the backward map at `Φ_{s,0}z` to a measurable vector. -/
lemma sdme_Dback_apply (hD : SdyData C d T χ g Φ) {α : Type*} [MeasurableSpace α]
    {s : α → ℝ} {z v : α → Phase} (hs : Measurable s) (hz : Measurable z) (hv : Measurable v) :
    Measurable (fun a => (fderiv ℝ (fun y => Φ 0 (sdgClamp T (s a)) y)
      (Φ (sdgClamp T (s a)) 0 (z a))) (v a)) := by
  have h1 : Measurable (fun a => Φ (sdgClamp T (s a)) 0 (z a)) :=
    (sdme_fwd_cont hD).measurable.comp (f := fun a => (s a, z a)) (hs.prodMk hz)
  have h2 : Measurable (fun a => fderiv ℝ (fun y => Φ 0 (sdgClamp T (s a)) y)
      (Φ (sdgClamp T (s a)) 0 (z a))) :=
    (sdme_Dback hD).comp (f := fun a => (s a, Φ (sdgClamp T (s a)) 0 (z a))) (hs.prodMk h1)
  have h3 : Measurable (fun q : (Phase →L[ℝ] Phase) × Phase => q.1 q.2) :=
    (isBoundedBilinearMap_apply.continuous).measurable
  exact h3.comp (h2.prodMk hv)

/-- **(b)** `(s,z,w) ↦ sdeK s z w` is jointly measurable. -/
theorem sdme_K (hD : SdyData C d T χ g Φ) :
    Measurable (fun p : ℝ × (Phase × Phase) => sdeK χ d g Φ (sdgClamp T p.1) p.2.1 p.2.2) := by
  have hz : Measurable (fun p : ℝ × (Phase × Phase) => p.2.1) := measurable_fst.comp measurable_snd
  have hw : Measurable (fun p : ℝ × (Phase × Phase) => p.2.2) := measurable_snd.comp measurable_snd
  have hXz : Measurable (fun p : ℝ × (Phase × Phase) => position (Φ (sdgClamp T p.1) 0 p.2.1)) :=
    measurable_fst.comp ((sdme_fwd_cont hD).measurable.comp
      (f := fun p : ℝ × (Phase × Phase) => (p.1, p.2.1)) (measurable_fst.prodMk hz))
  have hXw : Measurable (fun p : ℝ × (Phase × Phase) => position (Φ (sdgClamp T p.1) 0 p.2.2)) :=
    measurable_fst.comp ((sdme_fwd_cont hD).measurable.comp
      (f := fun p : ℝ × (Phase × Phase) => (p.1, p.2.2)) (measurable_fst.prodMk hw))
  have hKm : Measurable (fun p : ℝ × (Phase × Phase) =>
      regularisedKernel 2 χ d (sdyX Φ (sdgClamp T p.1) p.2.1 p.2.2)) :=
    (continuous_regularisedKernel_two hD.cutoff hD.d_pos).measurable.comp (hXz.sub hXw)
  have hE : Measurable (fun p : ℝ × (Phase × Phase) => regularisedRieszField 2 χ d g
      (sdgClamp T p.1) (position (Φ (sdgClamp T p.1) 0 p.2.1))) :=
    (sdme_field hD).comp (f := fun p : ℝ × (Phase × Phase) =>
      (p.1, position (Φ (sdgClamp T p.1) 0 p.2.1))) (measurable_fst.prodMk hXz)
  exact sdme_Dback_apply hD measurable_fst hz (measurable_const.prodMk (hKm.sub hE))

/-- **(b)** `(s,z) ↦ sdeE s z` is jointly measurable. -/
theorem sdme_E (hD : SdyData C d T χ g Φ) :
    Measurable (fun p : ℝ × Phase => sdeE χ d g Φ (sdgClamp T p.1) p.2) := by
  have hXz : Measurable (fun p : ℝ × Phase => position (Φ (sdgClamp T p.1) 0 p.2)) :=
    measurable_fst.comp (sdme_fwd_cont hD).measurable
  have hE : Measurable (fun p : ℝ × Phase => regularisedRieszField 2 χ d g
      (sdgClamp T p.1) (position (Φ (sdgClamp T p.1) 0 p.2))) :=
    (sdme_field hD).comp (f := fun p : ℝ × Phase =>
      (p.1, position (Φ (sdgClamp T p.1) 0 p.2))) (measurable_fst.prodMk hXz)
  exact sdme_Dback_apply hD measurable_fst measurable_snd (measurable_const.prodMk hE)

/-- **(b)** `(s,z,z') ↦ W_s(z,z')` is jointly continuous after clamping. -/
theorem sdme_W (hD : SdyData C d T χ g Φ) :
    Continuous (fun p : ℝ × (Phase × Phase) => sdyW χ d g Φ (sdgClamp T p.1) p.2.1 p.2.2) :=
  sdg_comp_W hD (sdgClamp T) (sdgClamp_cont T) (sdgClamp_mem hD.T_pos)

/-- **(b)** The regularised flow is jointly measurable in `(s,Z)`. -/
lemma sdme_S {N : ℕ} {χ : ℝ → ℝ} {d : ℝ} {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ d S) : Measurable (fun p : ℝ × Config N => S p.1 p.2) := by
  have h : StronglyMeasurable (Function.uncurry fun (s : ℝ) (Z : Config N) => S s Z) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun Z => continuous_iff_continuousAt.2 fun s => (hS.deriv s Z).continuousAt)
      (fun s => (hS.measurable s).stronglyMeasurable)
  exact h.measurable

/-- **(b)** The Vlasov coordinates `(s,Z) ↦ sdeξ Φ S s Z` are jointly measurable. -/
theorem sdme_xi (hD : SdyData C d T χ g Φ) {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRegularisedParticleFlow χ d S) :
    Measurable (fun p : ℝ × Config N => sdeξ Φ S (sdgClamp T p.1) p.2) := by
  have hSc : Measurable (fun p : ℝ × Config N => S (sdgClamp T p.1) p.2) :=
    (sdme_S hS).comp (f := fun p : ℝ × Config N => (sdgClamp T p.1, p.2))
      (((sdgClamp_cont T).measurable.comp measurable_fst).prodMk measurable_snd)
  exact measurable_pi_iff.mpr fun i => (sdme_back_cont hD).measurable.comp
    (f := fun p : ℝ × Config N => (p.1, S (sdgClamp T p.1) p.2 i))
    (measurable_fst.prodMk ((measurable_pi_apply i).comp hSc))

/-- **(b)** The velocity score is jointly measurable. -/
theorem sdme_score (hD : SdyData C d T χ g Φ) :
    Measurable (fun p : ℝ × Phase => velocityScore g (sdgClamp T p.1) p.2) := by
  have hpos : ∀ (s : ℝ) (z : Phase), 0 < g (sdgClamp T s) z :=
    fun s z => hD.pos _ (sdgClamp_mem hD.T_pos s) z
  have hc : Continuous (Function.uncurry fun (q : ℝ × Pos) (w : Pos) =>
      Real.log (g (sdgClamp T q.1) (q.2, w))) := by
    have h : Continuous (fun r : (ℝ × Pos) × Pos => g (sdgClamp T r.1.1) (r.1.2, r.2)) :=
      (sdme_g_cont hD).comp (f := fun r : (ℝ × Pos) × Pos => (r.1.1, (r.1.2, r.2)))
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    exact h.log (fun r => (hpos _ _).ne')
  have hfd := measurable_fderiv_with_param ℝ hc
  have hgr : Measurable (fun r : (ℝ × Pos) × Pos =>
      gradient (fun w : Pos => Real.log (g (sdgClamp T r.1.1) (r.1.2, w))) r.2) :=
    (InnerProductSpace.toDual ℝ Pos).symm.continuous.measurable.comp hfd
  have e : (fun p : ℝ × Phase => velocityScore g (sdgClamp T p.1) p.2)
      = fun p : ℝ × Phase => gradient (fun w : Pos => Real.log (g (sdgClamp T p.1) (p.2.1, w))) p.2.2 := by
    funext p
    exact if_neg (hpos _ _).ne'
  rw [e]
  exact hgr.comp (f := fun p : ℝ × Phase => ((p.1, p.2.1), p.2.2))
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))

end RieszChaos.ProofsB

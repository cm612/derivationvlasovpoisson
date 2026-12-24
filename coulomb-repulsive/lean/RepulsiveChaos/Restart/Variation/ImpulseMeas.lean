module

public import RepulsiveChaos.Restart.Defs
public import RepulsiveChaos.Infra.Flow
public import RepulsiveChaos.Infra.Flow.Reference

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open scoped Topology

/-- The clipped impulse has norm at most `ell + 2 bound` (both branches of `clipImpulse`). -/
lemma clip_norm_le_ell (ell bound : ℝ) (hell : 0 ≤ ell) (hb : 0 ≤ bound) (A : Phase) :
    ‖clipImpulse ell bound A‖ ≤ ell + 2 * bound := by
  unfold clipImpulse
  split_ifs with h
  · rw [Prod.norm_def]
    exact max_le h (by rw [norm_zero]; linarith)
  · rw [Prod.norm_def]
    exact max_le (by rw [norm_zero]; linarith) (by rw [Real.norm_of_nonneg hell]; linarith)

/-- Measurability of the norm of the clipped impulse. -/
lemma clip_norm_measurable (ell bound : ℝ) : Measurable (fun A : Phase => ‖clipImpulse ell bound A‖) := by
  unfold clipImpulse
  exact (Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (measurable_id.prodMk measurable_const) measurable_const).norm

/-- The clamped-time integrand of the impulse, as a function of the lag `u`, with the final time `c0`. -/
noncomputable def impGk (δ σ : ℝ) (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (a b c0 u : ℝ) (z z' : Phase) : Phase :=
  let k := max a (min b u)
  let v := charge N • coreForce (coreRadius δ N) σ ((φ k b z).1-(φ k b z').1) -
      ((N:ℝ)-1)⁻¹ • E f k (φ k b z).1
  (((c0-u)/spacingD N) • v, v)

/-- Joint continuity of the flow with the clamped time `max a (min b (u x))`, base time `b`. -/
lemma flow_timeclamp_cont {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {a b : ℝ}
    (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad) (hab : a ≤ b)
    {X : Type*} [TopologicalSpace X]
    (u : X → ℝ) (hu : Continuous u) (g : X → Phase) (hg : Continuous g) :
    Continuous (fun x => φ (max a (min b (u x))) b (g x)) := by
  have hG : Continuous (fun x : X => ((max a (min b (u x)), b, g x) : ℝ × ℝ × Phase)) :=
    ((continuous_const.max (continuous_const.min hu)).prodMk (continuous_const.prodMk hg))
  refine hφ.joint_continuous.comp_continuous hG ?_
  intro x
  have hc : max a (min b (u x)) ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  refine ⟨?_, hb, mem_univ _⟩
  exact ⟨lt_of_lt_of_le ha.1 hc.1, lt_of_le_of_lt hc.2 hb.2⟩

/-- Joint continuity of the clamped integrand in `(u, z, z')`. -/
lemma impGk_continuous {T pad Cdata cdata : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : RepulsiveData T pad Cdata cdata f) (hφ : ReferenceFlow T pad f φ)
    (δ σ : ℝ) (N : ℕ) (hε : 0 < coreRadius δ N) (hσ : 0 < σ) (hσ1 : σ < 1)
    {a b : ℝ} (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad) (hab : a ≤ b) (c0 : ℝ) :
    Continuous (fun q : ℝ × Phase × Phase => impGk δ σ N f φ a b c0 q.1 q.2.1 q.2.2) := by
  have hA := flow_timeclamp_cont hφ ha hb hab (fun q : ℝ × Phase × Phase => q.1) continuous_fst
    (fun q => q.2.1) continuous_snd.fst
  have hB := flow_timeclamp_cont hφ ha hb hab (fun q : ℝ × Phase × Phase => q.1) continuous_fst
    (fun q => q.2.2) continuous_snd.snd
  have hcF : Continuous (fun q : ℝ × Phase × Phase =>
      coreForce (coreRadius δ N) σ ((φ (max a (min b q.1)) b q.2.1).1 -
        (φ (max a (min b q.1)) b q.2.2).1)) :=
    (coreForce_bound hε hσ hσ1).1.comp (hA.fst.sub hB.fst)
  have hk : Continuous (fun u : ℝ => max a (min b u)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hki : ∀ u : ℝ, max a (min b u) ∈ paddedWindow T pad := by
    intro u
    have hc : max a (min b u) ∈ Icc a b :=
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    exact ⟨lt_of_lt_of_le ha.1 hc.1, lt_of_le_of_lt hc.2 hb.2⟩
  have hEc : Continuous (fun q : ℝ × Phase × Phase =>
      E f (max a (min b q.1)) (φ (max a (min b q.1)) b q.2.1).1) :=
    (reference_clamped_field hf (fun u => max a (min b u)) hk hki).comp
      (continuous_fst.prodMk hA.fst)
  have hv : Continuous (fun q : ℝ × Phase × Phase =>
      charge N • coreForce (coreRadius δ N) σ ((φ (max a (min b q.1)) b q.2.1).1 -
        (φ (max a (min b q.1)) b q.2.2).1) -
      ((N:ℝ)-1)⁻¹ • E f (max a (min b q.1)) (φ (max a (min b q.1)) b q.2.1).1) :=
    ((continuous_const : Continuous fun _ : ℝ × Phase × Phase => charge N).smul hcF).sub
      ((continuous_const : Continuous fun _ : ℝ × Phase × Phase => ((N:ℝ)-1)⁻¹).smul hEc)
  unfold impGk
  have hd : Continuous (fun q : ℝ × Phase × Phase => (c0 - q.1) / spacingD N) :=
    (continuous_const.sub continuous_fst).div_const _
  exact ((hd.smul hv).prodMk hv)

/-- The forward impulse is the lag integral of `impGk` with final time `b`. -/
lemma impulse_false_eq (δ σ : ℝ) (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    {a b : ℝ} (hab : a ≤ b) (z z' : Phase) :
    impulseAtEnd δ σ N false f φ a b z z' = ∫ u in a..b, impGk δ σ N f φ a b b u z z' := by
  unfold impulseAtEnd
  simp only [Bool.false_eq_true, if_false, ↓reduceIte]
  refine intervalIntegral.integral_congr (fun u hu => ?_)
  have hu' : u ∈ Icc a b := by rwa [uIcc_of_le hab] at hu
  have hk : max a (min b u) = u := by rw [min_eq_right hu'.2, max_eq_right hu'.1]
  simp only [impGk, hk]

/-- The backward impulse is minus the lag integral of `impGk` with final time `a`. -/
lemma impulse_true_eq (δ σ : ℝ) (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    {a b : ℝ} (hab : a ≤ b) (z z' : Phase) :
    impulseAtEnd δ σ N true f φ a b z z' = -∫ u in a..b, impGk δ σ N f φ a b a u z z' := by
  unfold impulseAtEnd
  simp only [if_true, ↓reduceIte]
  rw [intervalIntegral.integral_symm]
  congr 1
  refine intervalIntegral.integral_congr (fun u hu => ?_)
  have hu' : u ∈ Icc a b := by rwa [uIcc_of_le hab] at hu
  have hk : max a (min b u) = u := by rw [min_eq_right hu'.2, max_eq_right hu'.1]
  simp only [impGk, hk]

/-- Joint measurability of the lag integral of `impGk` in `(z, z')`. -/
lemma impGk_integral_measurable {T pad Cdata cdata : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase}
    (hf : RepulsiveData T pad Cdata cdata f) (hφ : ReferenceFlow T pad f φ)
    (δ σ : ℝ) (N : ℕ) (hε : 0 < coreRadius δ N) (hσ : 0 < σ) (hσ1 : σ < 1)
    {a b : ℝ} (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad) (hab : a ≤ b)
    (c0 : ℝ) :
    Measurable (Function.uncurry fun z z' : Phase => ∫ u in a..b, impGk δ σ N f φ a b c0 u z z') := by
  simp only [intervalIntegral.integral_of_le hab]
  have hsw : Measurable (fun p : (Phase × Phase) × ℝ => ((p.2, p.1.1, p.1.2) : ℝ × Phase × Phase)) :=
    measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_fst))
  have hm := (impGk_continuous hf hφ δ σ N hε hσ hσ1 ha hb hab c0).measurable
  have hF0 : Measurable (fun p : (Phase × Phase) × ℝ => impGk δ σ N f φ a b c0 p.2 p.1.1 p.1.2) := by
    have h := hm.comp hsw
    exact h
  have hF : StronglyMeasurable (fun p : (Phase × Phase) × ℝ => impGk δ σ N f φ a b c0 p.2 p.1.1 p.1.2) :=
    hF0.stronglyMeasurable
  have hI : StronglyMeasurable (fun x : Phase × Phase =>
      ∫ u, impGk δ σ N f φ a b c0 u x.1 x.2 ∂(volume.restrict (Ioc a b))) :=
    hF.integral_prod_right'
  exact hI.measurable

/-- Joint measurability of the impulse `impulseAtEnd` in `(z, z')`, for both orientations. -/
lemma impulse_uncurry_measurable {T pad Cdata cdata : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase}
    (hf : RepulsiveData T pad Cdata cdata f) (hφ : ReferenceFlow T pad f φ)
    (δ σ : ℝ) (N : ℕ) (hε : 0 < coreRadius δ N) (hσ : 0 < σ) (hσ1 : σ < 1)
    {a b : ℝ} (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad) (hab : a ≤ b)
    (back : Bool) :
    Measurable (Function.uncurry fun z z' : Phase => impulseAtEnd δ σ N back f φ a b z z') := by
  cases back
  · have hfun : (Function.uncurry fun z z' : Phase => impulseAtEnd δ σ N false f φ a b z z')
        = fun x : Phase × Phase => ∫ u in a..b, impGk δ σ N f φ a b b u x.1 x.2 := by
      funext x
      exact impulse_false_eq δ σ N f φ hab x.1 x.2
    rw [hfun]
    exact impGk_integral_measurable hf hφ δ σ N hε hσ hσ1 ha hb hab b
  · have hfun : (Function.uncurry fun z z' : Phase => impulseAtEnd δ σ N true f φ a b z z')
        = fun x : Phase × Phase => -∫ u in a..b, impGk δ σ N f φ a b a u x.1 x.2 := by
      funext x
      exact impulse_true_eq δ σ N f φ hab x.1 x.2
    rw [hfun]
    exact (impGk_integral_measurable hf hφ δ σ N hε hσ hσ1 ha hb hab a).neg

end RepulsiveChaos

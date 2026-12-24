module

public import RepulsiveChaos.Restart.Shell.Taylor.Cost
public import RepulsiveChaos.Restart.Shell.Taylor.Visit

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set
open scoped Topology ENNReal

/-- Continuity of `x ↦ φ (clamp (t + u x)) t (g x)` on any topological space, the clamp keeping the
time inside `[a, b] ⊂ paddedWindow`. -/
lemma clampFlow_comp {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {a b t : ℝ}
    (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad) (hab : a ≤ b)
    (ht : t ∈ paddedWindow T pad) {X : Type*} [TopologicalSpace X]
    (u : X → ℝ) (hu : Continuous u) (g : X → Phase) (hg : Continuous g) :
    Continuous (fun x => φ (max a (min b (t + u x))) t (g x)) := by
  have hG : Continuous (fun x : X => ((max a (min b (t + u x)), t, g x) : ℝ × ℝ × Phase)) :=
    ((continuous_const.max (continuous_const.min (continuous_const.add hu))).prodMk
      (continuous_const.prodMk hg))
  refine hφ.joint_continuous.comp_continuous hG ?_
  intro x
  have hc : max a (min b (t + u x)) ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  refine ⟨?_, ht, mem_univ _⟩
  exact ⟨lt_of_lt_of_le ha.1 hc.1, lt_of_le_of_lt hc.2 hb.2⟩

/-- Joint measurability of the clamped visit integrand in `(z, z', u)`. -/
lemma visit_integrand_measurable {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {a b t : ℝ} (ha : a ∈ paddedWindow T pad)
    (hb : b ∈ paddedWindow T pad) (hab : a ≤ b) (ht : t ∈ paddedWindow T pad)
    (ball r ell : ℝ) :
    Measurable (fun p : (Phase × Phase) × ℝ => visitG φ a b t ball r ell p.1.1 p.2 p.1.2) := by
  have hA := clampFlow_comp hφ ha hb hab ht (fun q : ℝ × Phase × Phase => q.1) continuous_fst
    (fun q => q.2.1) (continuous_snd.fst)
  have hB := clampFlow_comp hφ ha hb hab ht (fun q : ℝ × Phase × Phase => q.1) continuous_fst
    (fun q => q.2.2) (continuous_snd.snd)
  have hn : Measurable (fun q : ℝ × Phase × Phase =>
      ‖(φ (max a (min b (t + q.1))) t q.2.1).1 - (φ (max a (min b (t + q.1))) t q.2.2).1‖) :=
    ((hA.fst.sub hB.fst).norm).measurable
  have hset : MeasurableSet {q : ℝ × Phase × Phase |
      ‖(φ (max a (min b (t + q.1))) t q.2.1).1 - (φ (max a (min b (t + q.1))) t q.2.2).1‖
        ≤ ball * r} := measurableSet_le hn measurable_const
  have hn2 : Measurable (fun q : ℝ × Phase × Phase =>
      ‖(φ (max a (min b (t + q.1))) t q.2.1).2 - (φ (max a (min b (t + q.1))) t q.2.2).2‖) :=
    ((hA.snd.sub hB.snd).norm).measurable
  have hΦ : Continuous (fun x : ℝ => ell + min 1 (r + x)) := by fun_prop
  have hc1 : Measurable (fun q : ℝ × Phase × Phase => ell + min 1
      (r + ‖(φ (max a (min b (t + q.1))) t q.2.1).2 - (φ (max a (min b (t + q.1))) t q.2.2).2‖)) :=
    hΦ.measurable.comp hn2
  have hmeas : Measurable (fun q : ℝ × Phase × Phase => visitG φ a b t ball r ell q.2.1 q.1 q.2.2) := by
    unfold visitG
    exact Measurable.ite hset hc1 measurable_const
  have hsw : Measurable (fun p : (Phase × Phase) × ℝ => ((p.2, p.1.1, p.1.2) : ℝ × Phase × Phase)) :=
    measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_fst))
  have h := hmeas.comp hsw
  exact h

/-- Joint measurability of the lag integral of the clamped visit weight in `(z, z')`. -/
lemma visit_lag_integral_measurable {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {a b t : ℝ} (ha : a ∈ paddedWindow T pad)
    (hb : b ∈ paddedWindow T pad) (hab : a ≤ b) (ht : t ∈ paddedWindow T pad)
    (ball r ell lo hi : ℝ) :
    Measurable (Function.uncurry fun z z' : Phase =>
      ∫ u in Icc lo hi, visitG φ a b t ball r ell z u z') := by
  have hF : StronglyMeasurable
      (fun p : (Phase × Phase) × ℝ => visitG φ a b t ball r ell p.1.1 p.2 p.1.2) :=
    (visit_integrand_measurable hφ ha hb hab ht ball r ell).stronglyMeasurable
  have hI : StronglyMeasurable (fun x : Phase × Phase =>
      ∫ u, visitG φ a b t ball r ell x.1 u x.2 ∂(volume.restrict (Icc lo hi))) :=
    hF.integral_prod_right'
  exact hI.measurable

/-- Joint measurability of the shell visit weight in `(z, z')`, for an `N` with `lagEnd ≤ pad / 2`. -/
lemma shellVisit_uncurry_measurable {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) (δ : ℝ) (N : ℕ) (late : Bool)
    (r ball : ℝ) {t : ℝ} (hT : 0 < T) (hp : 0 < pad) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hS0 : 0 ≤ lagStart δ N late) (hLp : lagEnd δ N late ≤ pad / 2) :
    Measurable (Function.uncurry fun z z' : Phase => shellVisit δ N late r ball φ t z z') := by
  have ha : (0:ℝ) ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have hb : T + pad / 2 ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have hab : (0:ℝ) ≤ T + pad / 2 := by linarith
  have ht : t ∈ paddedWindow T pad := ⟨by linarith, by linarith⟩
  have hI := visit_lag_integral_measurable hφ ha hb hab ht ball r (shellEll δ N late r)
    (lagStart δ N late) (lagEnd δ N late)
  have hfun : (Function.uncurry fun z z' : Phase => shellVisit δ N late r ball φ t z z')
      = fun x : Phase × Phase => shellMass δ N late r / N + r⁻¹ *
          ∫ u in Icc (lagStart δ N late) (lagEnd δ N late),
            visitG φ 0 (T + pad / 2) t ball r (shellEll δ N late r) x.1 u x.2 := by
    funext x
    exact shellVisit_eq_lag δ N late r ball φ t x.1 x.2 ht0 htT hS0 hLp
  rw [hfun]
  exact measurable_const.add (measurable_const.mul hI)

end RepulsiveChaos

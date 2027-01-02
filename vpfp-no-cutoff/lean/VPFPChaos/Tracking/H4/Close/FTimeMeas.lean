module

public import VPFPChaos.Tracking.Interface.H4
public import VPFPChaos.Tracking.RefData
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# H4 closing: measurability of the velocity gradient in time

For a `trkP3_Backward` pair `(u, G)` on `[0,t]`, the gradient `G` is jointly continuous on the
open slab `(0,t) × Phase`, since `u` is `C²` there. Hence `U(s) = sup_z ‖G s z‖` is a countable
supremum over a dense set of phases on `(0,t)`, and `g_j` is an integral of a jointly measurable
function. The endpoints `0` and `t` are not used.

Main declarations: `trkH4f_G_contOn`, `trkH4f_U_eq_dense`, `trkH4f_U_measurable`,
`trkH4f_gj_measurable`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The inclusion `v ↦ (s, (x, v))` of the velocity direction, as a linear map. -/
def trkH4f_iota : Pos →L[ℝ] (ℝ × Phase) :=
  (0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))

/-- The derivative of a slice `v ↦ F(s,(x,v))` of a function differentiable at `(s,(x,v))`. -/
lemma trkH4f_slice_hasFDerivAt {F : ℝ × Phase → ℝ} {s : ℝ} {x v : Pos}
    (hF : DifferentiableAt ℝ F (s, (x, v))) :
    HasFDerivAt (fun w : Pos => F (s, (x, w)))
      ((fderiv ℝ F (s, (x, v))).comp trkH4f_iota) v := by
  have hφ : HasFDerivAt (fun w : Pos => ((s, (x, w)) : ℝ × Phase)) trkH4f_iota v := by
    have h1 : HasFDerivAt (fun _ : Pos => s) (0 : Pos →L[ℝ] ℝ) v := hasFDerivAt_const s v
    have h2 : HasFDerivAt (fun _ : Pos => x) (0 : Pos →L[ℝ] Pos) v := hasFDerivAt_const x v
    have h3 : HasFDerivAt (fun w : Pos => w) (ContinuousLinearMap.id ℝ Pos) v := hasFDerivAt_id v
    exact h1.prodMk (h2.prodMk h3)
  exact hF.hasFDerivAt.comp v hφ

/-- `F(s,z) = u s z` is differentiable on the open slab `(0,t) × Phase`. -/
lemma trkH4f_F_differentiableAt {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} (hB : trkP3_Backward ν t E u Gfun) {p : ℝ × Phase}
    (hp : p ∈ Ioo (0 : ℝ) t ×ˢ (univ : Set Phase)) :
    DifferentiableAt ℝ (fun q : ℝ × Phase => u q.1 q.2) p := by
  have hc : ContDiffOn ℝ 2 (fun q : ℝ × Phase => u q.1 q.2) (Ioo (0 : ℝ) t ×ˢ (univ : Set Phase)) :=
    hB.contDiffOn.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
  exact (hc.differentiableOn (by norm_num)).differentiableAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)

/-- **Formula for `G` on the slab.** `G s z = ∇_v u(s,z)` is the dual of the fiber derivative. -/
lemma trkH4f_G_formula {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} (hB : trkP3_Backward ν t E u Gfun) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) t) (z : Phase) :
    Gfun s z = (InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ (fun q : ℝ × Phase => u q.1 q.2) (s, z)).comp trkH4f_iota) := by
  have hdiff := trkH4f_F_differentiableAt hB (p := (s, z)) ⟨hs, mem_univ _⟩
  have hfd : fderiv ℝ (fun v : Pos => u s (z.1, v)) z.2 =
      (fderiv ℝ (fun q : ℝ × Phase => u q.1 q.2) (s, z)).comp trkH4f_iota :=
    (trkH4f_slice_hasFDerivAt hdiff).fderiv
  rw [hB.grad_eq s z]
  unfold gradient
  exact congrArg _ hfd

/-- **Joint continuity of `G`** on `(0,t) × Phase`. -/
lemma trkH4f_G_contOn {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} (hB : trkP3_Backward ν t E u Gfun) :
    ContinuousOn (fun p : ℝ × Phase => Gfun p.1 p.2) (Ioo (0 : ℝ) t ×ˢ (univ : Set Phase)) := by
  have hc : ContDiffOn ℝ 2 (fun q : ℝ × Phase => u q.1 q.2) (Ioo (0 : ℝ) t ×ˢ (univ : Set Phase)) :=
    hB.contDiffOn.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
  have hfd := hc.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ) (by norm_num)
  have h1 : ContinuousOn (fun p : ℝ × Phase =>
      (fderiv ℝ (fun q : ℝ × Phase => u q.1 q.2) p).comp trkH4f_iota)
      (Ioo (0 : ℝ) t ×ˢ (univ : Set Phase)) :=
    hfd.clm_comp continuousOn_const
  have h2 : ContinuousOn (fun p : ℝ × Phase => (InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ (fun q : ℝ × Phase => u q.1 q.2) p).comp trkH4f_iota))
      (Ioo (0 : ℝ) t ×ˢ (univ : Set Phase)) :=
    (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn h1
  refine h2.congr ?_
  intro p hp
  exact trkH4f_G_formula hB hp.1 p.2

/-- The indicator of a measurable set of a function continuous on it is measurable. -/
lemma trkH4f_indicator_meas {S : Set (ℝ × Phase)} (hS : MeasurableSet S)
    {φ : ℝ × Phase → ℝ} (hφ : ContinuousOn φ S) : Measurable (S.indicator φ) := by
  apply measurable_of_restrict_of_restrict_compl hS
  · have h : S.domRestrict (S.indicator φ) = fun x : S => φ x := by
      funext x
      exact Set.indicator_of_mem x.2 φ
    rw [h]
    exact (hφ.domRestrict).measurable
  · have h : Sᶜ.domRestrict (S.indicator φ) = fun _ => (0 : ℝ) := by
      funext x
      exact Set.indicator_of_notMem x.2 φ
    rw [h]
    exact measurable_const

/-- A continuous function on a compact-free dense set attains its supremum along a dense subset. -/
lemma trkH4f_sSup_eq_dense {f : Phase → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ z, f z ≤ M) {D : Set Phase} (hD : Dense D) :
    sSup (Set.range f) = ⨆ d : D, f d := by
  have : Nonempty D := hD.nonempty.to_subtype
  have hbdd : BddAbove (Set.range fun d : D => f d) :=
    ⟨M, by rintro _ ⟨d, rfl⟩; exact hM d⟩
  have hbddf : BddAbove (Set.range f) := ⟨M, by rintro _ ⟨z, rfl⟩; exact hM z⟩
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty f)
    rintro _ ⟨z, rfl⟩
    have hcl : IsClosed {z : Phase | f z ≤ ⨆ d : D, f d} := isClosed_le hf continuous_const
    have hsub : D ⊆ {z : Phase | f z ≤ ⨆ d : D, f d} := fun d hd => le_ciSup hbdd ⟨d, hd⟩
    have hz : z ∈ closure D := by rw [hD.closure_eq]; trivial
    exact closure_minimal hsub hcl hz
  · apply ciSup_le
    intro d
    exact le_csSup hbddf ⟨d, rfl⟩

/-- The indicator-extended gradient norm, jointly measurable on `ℝ × Phase`. -/
lemma trkH4f_norm_indicator_meas {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} (hB : trkP3_Backward ν t E u Gfun) :
    Measurable ((Ioo (0 : ℝ) t ×ˢ (univ : Set Phase)).indicator
      (fun p : ℝ × Phase => ‖Gfun p.1 p.2‖)) :=
  trkH4f_indicator_meas (isOpen_Ioo.prod isOpen_univ).measurableSet
    ((trkH4f_G_contOn hB).norm)

/-- **Measurability of `U` on the slab.** For a countable dense `D` of phases, `U` agrees on
`(0,t)` with the measurable function `s ↦ ⨆_{d∈D} ‖G s d‖`. -/
lemma trkH4f_U_measurable {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} (hB : trkP3_Backward ν t E u Gfun) {M : ℝ}
    (hM : ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase, ‖Gfun s z‖ ≤ M) :
    ∃ Ut : ℝ → ℝ, Measurable Ut ∧ ∀ s ∈ Ioo (0 : ℝ) t, trkH4_U Gfun s = Ut s := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Phase
  have : Countable D := hDc.to_subtype
  let S : Set (ℝ × Phase) := Ioo (0 : ℝ) t ×ˢ (univ : Set Phase)
  let F : ℝ × Phase → ℝ := S.indicator (fun p : ℝ × Phase => ‖Gfun p.1 p.2‖)
  refine ⟨fun s => ⨆ d : D, F (s, d), ?_, ?_⟩
  · apply Measurable.iSup
    intro d
    exact (trkH4f_norm_indicator_meas hB).comp (measurable_id.prodMk measurable_const)
  · intro s hs
    show trkH4_U Gfun s = ⨆ d : D, F (s, d)
    have hF' : ∀ d : D, F (s, d) = ‖Gfun s d‖ := fun d =>
      Set.indicator_of_mem (show (s, (d : Phase)) ∈ S from ⟨hs, mem_univ _⟩) _
    simp only [hF']
    have hGs : ContinuousOn (fun z : Phase => Gfun s z) univ := by
      have hmaps : MapsTo (fun z : Phase => (s, z)) univ S := fun z _ => ⟨hs, mem_univ z⟩
      have hcf : ContinuousOn (fun z : Phase => (s, z)) univ :=
        (continuous_const.prodMk continuous_id).continuousOn
      exact (trkH4f_G_contOn hB).comp hcf hmaps
    have hcont : Continuous fun z : Phase => ‖Gfun s z‖ :=
      (continuousOn_univ.mp hGs).norm
    exact trkH4f_sSup_eq_dense hcont (M := M) (fun z => hM s (Ioo_subset_Icc_self hs) z) hDd

/-- The weight `w(z) = ⟨x⟩^{-m} e^{-λ|v|²}` is continuous. -/
lemma trkH4f_w_continuous (m lam : ℝ) : Continuous (fun z : Phase => trkH4_w m lam z) := by
  unfold trkH4_w
  apply Continuous.mul
  · apply Continuous.rpow_const
    · fun_prop
    · intro _
      exact Or.inl (by positivity)
  · exact Real.continuous_exp.comp (by fun_prop)

/-- **Measurability of `g_j` on `(0,t)`.** `g_j` agrees there with a measurable function of `s`. -/
lemma trkH4f_gj_measurable {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} (hB : trkP3_Backward ν t E u Gfun) (m lam : ℝ) (q j : ℕ)
    (he : 0 ≤ (j : ℝ) * ((q : ℝ) / ((q : ℝ) - 1))) :
    ∃ gt : ℝ → ℝ, Measurable gt ∧ ∀ s ∈ Ioo (0 : ℝ) t,
      trkH4_gj m q j lam Gfun s = gt s := by
  let S : Set (ℝ × Phase) := Ioo (0 : ℝ) t ×ˢ (univ : Set Phase)
  let Fj : ℝ × Phase → ℝ := S.indicator
    (fun p : ℝ × Phase => ‖Gfun p.1 p.2‖ ^ ((j : ℝ) * ((q : ℝ) / ((q : ℝ) - 1))) *
      trkH4_w m lam p.2)
  have hcont : ContinuousOn (fun p : ℝ × Phase => ‖Gfun p.1 p.2‖ ^
      ((j : ℝ) * ((q : ℝ) / ((q : ℝ) - 1))) * trkH4_w m lam p.2) S :=
    ((trkH4f_G_contOn hB).norm.rpow_const (fun _ _ => Or.inr he)).mul
      ((trkH4f_w_continuous m lam).comp continuous_snd).continuousOn
  have hFj : Measurable Fj := trkH4f_indicator_meas (isOpen_Ioo.prod isOpen_univ).measurableSet hcont
  have hint : StronglyMeasurable (fun s : ℝ => ∫ z : Phase, Fj (s, z)) :=
    hFj.stronglyMeasurable.integral_prod_right'
  refine ⟨fun s => (∫ z : Phase, Fj (s, z)) ^ (1 / ((q : ℝ) / ((q : ℝ) - 1)) : ℝ),
    hint.measurable.pow_const _, ?_⟩
  intro s hs
  unfold trkH4_gj
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  have h : Fj (s, z) = ‖Gfun s z‖ ^ ((j : ℝ) * ((q : ℝ) / ((q : ℝ) - 1))) *
      trkH4_w m lam z := Set.indicator_of_mem (show (s, z) ∈ S from ⟨hs, mem_univ z⟩) _
  first | exact h | exact h.symm

end VPFPChaos.Tracking.H4.Close

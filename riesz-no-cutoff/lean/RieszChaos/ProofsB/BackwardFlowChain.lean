module

public import RieszChaos.Loss.PathLossBackwardDefs
public import RieszChaos.ProofsB.BackwardFlowBounds
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Empirical

/-!
# Backward flow chain rule and expansion of the empirical-field derivative

Deterministic deterministic-backward-test layer for the frozen path-loss field
estimates:

* `pl_flow_backward_time_deriv`: `∂_t Φ_{0,t} w = -D_w Φ_{0,t}(w) V_t(w)`;
* `fderiv_backwardFlow_apply_forwardFlow`,
  `fderiv_forwardFlow_apply_backwardFlow`: the inverse derivative identities;
* `backwardTest_pullback_hasDerivWithinAt`: the transport equation for the
  pulled-back backward test `r ↦ a_r(Φ_{0,r} w)`;
* `backwardTest_pullback_curve_hasDerivWithinAt`: its chain rule along a
  differentiable curve;
* `derivWithin_pulledBackEmpiricalField_eq_sum`: expansion of the
  space-time derivative of the pulled-back empirical field along the Newton
  flow into the adjoint-action term plus the force-fluctuation term.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB
open RieszChaos

private lemma hasDerivWithinAt_unique_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {a b : E} {S : Set ℝ} {t : ℝ}
    (hxs : UniqueDiffWithinAt ℝ S t)
    (ha : HasDerivWithinAt g a S t) (hb : HasDerivWithinAt g b S t) : a = b := by
  have h1 : HasFDerivWithinAt g (ContinuousLinearMap.toSpanSingleton ℝ a) S t := ha.hasFDerivWithinAt
  have h2 : HasFDerivWithinAt g (ContinuousLinearMap.toSpanSingleton ℝ b) S t := hb.hasFDerivWithinAt
  have h := hxs.eq h1 h2
  have := congrArg (fun L : ℝ →L[ℝ] E => L 1) h
  simpa using this

private lemma contDiffOn_slice_diff {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hchar : IsVlasovCharacteristicFamily 2 T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {w : Phase} :
    DifferentiableWithinAt ℝ (fun r : ℝ => Φ 0 r w) (profileTimeInterval T) t := by
  have hcd : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) := hchar.contDiffOn_backward
  have hdiff := hcd.differentiableOn (by norm_num) (t, w) ⟨ht, Set.mem_univ _⟩
  have hcurve : DifferentiableWithinAt ℝ (fun r : ℝ => (r, w)) (profileTimeInterval T) t := by
    exact (differentiableWithinAt_id (𝕜 := ℝ) (s := profileTimeInterval T) (x := t)).prodMk
      (differentiableWithinAt_const w)
  have hmap : MapsTo (fun r : ℝ => (r, w)) (profileTimeInterval T)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) := by
    intro r hr
    exact ⟨hr, Set.mem_univ _⟩
  exact DifferentiableWithinAt.comp (𝕜 := ℝ) t hdiff hcurve hmap

theorem pl_flow_backward_time_deriv {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (w : Phase) :
    HasDerivWithinAt (fun r : ℝ => Φ 0 r w)
      (-(fderiv ℝ (fun w' : Phase => Φ 0 t w') w) (vlasovField 2 f t w))
      (profileTimeInterval T) t := by
  set S : Set ℝ := profileTimeInterval T with hSdef
  have h0mem : (0 : ℝ) ∈ S := ⟨le_rfl, by linarith [hbase.hT]⟩
  have hlt : (0 : ℝ) < T + 1 := by linarith [hbase.hT]
  have hxs : UniqueDiffWithinAt ℝ S t := (uniqueDiffOn_Icc hlt) t ht
  have hchar := hframe.characteristics
  set zt : Phase := Φ 0 t w with hzt
  have hzt_eq : Φ t 0 zt = w := by
    rw [hzt, hchar.composition t ht 0 h0mem t ht w, hchar.identity t ht w]
  -- F and its derivative L
  set F : ℝ × Phase → Phase := fun p => Φ p.1 0 p.2 with hFdef
  have hFcd : ContDiffOn ℝ 1 F (S ×ˢ (Set.univ : Set Phase)) := hchar.contDiffOn
  have hFdiff : DifferentiableWithinAt ℝ F (S ×ˢ (Set.univ : Set Phase)) (t, zt) :=
    hFcd.differentiableOn (by norm_num) (t, zt) ⟨ht, Set.mem_univ _⟩
  let L : ℝ × Phase →L[ℝ] Phase :=
    fderivWithin ℝ F (S ×ˢ (Set.univ : Set Phase)) (t, zt)
  have hFder : HasFDerivWithinAt F L (S ×ˢ (Set.univ : Set Phase)) (t, zt) :=
    hFdiff.hasFDerivWithinAt
  -- derivative of r ↦ Φ 0 r w, call it d
  have hzdiff : DifferentiableWithinAt ℝ (fun r : ℝ => Φ 0 r w) S t :=
    contDiffOn_slice_diff hchar ht (w := w)
  let d : Phase := derivWithin (fun r : ℝ => Φ 0 r w) S t
  have hback : HasDerivWithinAt (fun r : ℝ => Φ 0 r w) d S t :=
    hzdiff.hasDerivWithinAt
  -- composition F(r, Φ 0 r w) = w on S
  have hgamma : HasDerivWithinAt (fun r : ℝ => (r, Φ 0 r w)) ((1 : ℝ), d) S t :=
    (hasDerivWithinAt_id (s := S) (x := t)).prodMk hback
  have hmapγ : MapsTo (fun r : ℝ => (r, Φ 0 r w)) S (S ×ˢ (Set.univ : Set Phase)) :=
    fun r hr => ⟨hr, Set.mem_univ _⟩
  have hcomp := hFder.comp_hasDerivWithinAt t hgamma hmapγ
  have hcomp' : HasDerivWithinAt (fun r : ℝ => F (r, Φ 0 r w)) (L ((1 : ℝ), d)) S t := hcomp
  have hconst_fun' : ∀ r ∈ S, F (r, Φ 0 r w) = w := by
    intro r hr
    dsimp [F]
    rw [hchar.composition r hr 0 h0mem r hr w, hchar.identity r hr w]
  have hcomp_const : HasDerivWithinAt (fun _ : ℝ => w) (L ((1 : ℝ), d)) S t :=
    hcomp'.congr (fun r hr => (hconst_fun' r hr).symm) (hconst_fun' t ht).symm
  have hLzero : L ((1 : ℝ), d) = (0 : Phase) :=
    hasDerivWithinAt_unique_val hxs hcomp_const (hasDerivWithinAt_const t S w)
  -- identify L (1, 0)
  have hcurve1 : HasDerivWithinAt (fun r : ℝ => (r, zt)) ((1 : ℝ), (0 : Phase)) S t :=
    (hasDerivWithinAt_id (s := S) (x := t)).prodMk (hasDerivWithinAt_const t S zt)
  have hmap1 : MapsTo (fun r : ℝ => (r, zt)) S (S ×ˢ (Set.univ : Set Phase)) :=
    fun r hr => ⟨hr, Set.mem_univ _⟩
  have hcomp1 := hFder.comp_hasDerivWithinAt t hcurve1 hmap1
  have hcomp1' : HasDerivWithinAt (fun r : ℝ => Φ r 0 zt) (L ((1 : ℝ), (0 : Phase))) S t := by
    simpa [F, Function.comp_def] using hcomp1
  have hder1 : HasDerivWithinAt (fun r : ℝ => Φ r 0 zt) (vlasovField 2 f t w) S t := by
    have h := hchar.deriv t ht 0 h0mem zt
    simpa [hzt_eq] using h
  have hL10 : L ((1 : ℝ), (0 : Phase)) = vlasovField 2 f t w :=
    hasDerivWithinAt_unique_val hxs hcomp1' hder1
  -- identify L (0, d)
  have hΦt0_diff : DifferentiableAt ℝ (fun z : Phase => Φ t 0 z) zt := by
    have hcd := bp_flow_contDiff (f := f) (Φ := Φ) hframe ht
    exact (hcd.differentiable (by norm_num)) zt
  have hcurve2 : HasDerivWithinAt (fun r : ℝ => (t, zt + (r - t) • d))
      ((0 : ℝ), d) S t := by
    have hlin : HasDerivWithinAt (fun r : ℝ => zt + (r - t) • d) d S t := by
      have h1 : HasDerivWithinAt (fun r : ℝ => r - t) (1 : ℝ) S t :=
        (hasDerivWithinAt_id (s := S) (x := t)).sub_const t
      simpa using h1.smul_const d |>.const_add zt
    exact (hasDerivWithinAt_const t S t).prodMk hlin
  have hmap2 : MapsTo (fun r : ℝ => (t, zt + (r - t) • d)) S (S ×ˢ (Set.univ : Set Phase)) :=
    fun r _ => ⟨ht, Set.mem_univ _⟩
  have hcomp2 := hFder.comp_hasDerivWithinAt_of_eq t hcurve2 hmap2 (by simp)
  have hcomp2' : HasDerivWithinAt (fun r : ℝ => Φ t 0 (zt + (r - t) • d))
      (L ((0 : ℝ), d)) S t := by
    simpa [F, Function.comp_def] using hcomp2
  have hder2 : HasDerivWithinAt (fun r : ℝ => Φ t 0 (zt + (r - t) • d))
      (fderiv ℝ (fun z : Phase => Φ t 0 z) zt d) S t := by
    have h1 : HasDerivWithinAt (fun r : ℝ => zt + (r - t) • d) d S t := by
      have h2 : HasDerivWithinAt (fun r : ℝ => r - t) (1 : ℝ) S t :=
        (hasDerivWithinAt_id (s := S) (x := t)).sub_const t
      simpa using h2.smul_const d |>.const_add zt
    exact HasFDerivAt.comp_hasDerivWithinAt_of_eq (𝕜 := ℝ) t hΦt0_diff.hasFDerivAt h1 (by simp)
  have hL0d : L ((0 : ℝ), d) = fderiv ℝ (fun z : Phase => Φ t 0 z) zt d :=
    hasDerivWithinAt_unique_val hxs hcomp2' hder2
  -- combine
  have hsplit : L ((1 : ℝ), d) = L ((1 : ℝ), (0 : Phase)) + L ((0 : ℝ), d) := by
    have hprod : ((1 : ℝ), d) = ((1 : ℝ), (0 : Phase)) + ((0 : ℝ), d) := by
      ext <;> simp
    rw [hprod, map_add]
  have hsumzero : vlasovField 2 f t w + fderiv ℝ (fun z : Phase => Φ t 0 z) zt d = 0 := by
    rw [hsplit, hL10, hL0d] at hLzero
    exact hLzero
  -- inverse derivative identity
  have hΦ0_diff : DifferentiableAt ℝ (fun z : Phase => Φ 0 t z) (Φ t 0 zt) := by
    have hcd := bp_flow_back_contDiff (f := f) (Φ := Φ) hframe ht
    exact (hcd.differentiable (by norm_num)) (Φ t 0 zt)
  have hid_fun : (fun z : Phase => Φ 0 t (Φ t 0 z)) = id := by
    funext z
    rw [hchar.composition 0 h0mem t ht 0 h0mem z, hchar.identity 0 h0mem z]
    rfl
  have hcomp_deriv :
      fderiv ℝ (fun z : Phase => Φ 0 t (Φ t 0 z)) zt =
        (fderiv ℝ (fun z : Phase => Φ 0 t z) (Φ t 0 zt)).comp
          (fderiv ℝ (fun z : Phase => Φ t 0 z) zt) := by
    have h := fderiv_comp (𝕜 := ℝ) (x := zt) (g := fun z : Phase => Φ 0 t z)
      (f := fun z : Phase => Φ t 0 z) hΦ0_diff hΦt0_diff
    simpa [Function.comp_def] using h
  have hid_deriv : fderiv ℝ (fun z : Phase => Φ 0 t (Φ t 0 z)) zt =
      ContinuousLinearMap.id ℝ Phase := by
    simp [hid_fun]
  have hchain_apply : ∀ v : Phase,
      fderiv ℝ (fun z : Phase => Φ 0 t z) (Φ t 0 zt)
        (fderiv ℝ (fun z : Phase => Φ t 0 z) zt v) = v := by
    intro v
    have h := congrArg (fun M : Phase →L[ℝ] Phase => M v) (hcomp_deriv.symm.trans hid_deriv)
    simpa using h
  have hchain_d : fderiv ℝ (fun z : Phase => Φ 0 t z) (Φ t 0 zt)
      (fderiv ℝ (fun z : Phase => Φ t 0 z) zt d) = d := hchain_apply d
  have happly := congrArg (fun x : Phase => fderiv ℝ (fun z : Phase => Φ 0 t z) (Φ t 0 zt) x) hsumzero
  simp only [map_add, map_zero] at happly
  rw [hchain_d] at happly
  rw [hzt_eq] at happly
  have hd_eq : d = -(fderiv ℝ (fun w' : Phase => Φ 0 t w') w) (vlasovField 2 f t w) := by
    exact eq_neg_of_add_eq_zero_right happly
  simpa [hd_eq] using hback

/-- Joint `C¹` regularity of `(t,y) ↦ a_t(Φ_{0,t} y)` for a backward test
and a Vlasov frame. -/
theorem backwardTest_pullback_contDiffOn {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame 2 T f Φ)
    (a : ℝ → Phase → ℝ) (ha : IsBackwardTest 2 T f Φ a) :
    ContDiffOn ℝ 1 (fun p : ℝ × Phase => a p.1 (Φ 0 p.1 p.2))
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
  have hAcd : ContDiffOn ℝ 1 (fun p : ℝ × Phase => a p.1 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := ha.contDiffOn
  have hΨcd : ContDiffOn ℝ 1 (fun p : ℝ × Phase => (p.1, Φ 0 p.1 p.2))
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
    contDiffOn_fst.prodMk (by
      simpa [Function.comp_def] using hframe.characteristics.contDiffOn_backward)
  have h := hAcd.comp hΨcd (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
  simpa [Function.comp_def] using h

theorem backwardTest_pullback_hasDerivWithinAt {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ)
    (a : ℝ → Phase → ℝ) (ha : IsBackwardTest 2 T f Φ a)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (w : Phase) :
    HasDerivWithinAt (fun r : ℝ => a r (Φ 0 r w))
      (((fun z : Phase => ∫ z' : Phase,
              transposedKernel (pulledBackKernel 2 f Φ t) z z' * a t z'
                ∂(vlasovMeasure f 0)) (Φ 0 t w))
        - fderiv ℝ (fun y : Phase => a t (Φ 0 t y)) w (vlasovField 2 f t w))
      (profileTimeInterval T) t := by
  set S : Set ℝ := profileTimeInterval T with hSdef
  have h0mem : (0 : ℝ) ∈ S := ⟨le_rfl, by linarith [hbase.hT]⟩
  have hlt : (0 : ℝ) < T + 1 := by linarith [hbase.hT]
  have hxs : UniqueDiffWithinAt ℝ S t := (uniqueDiffOn_Icc hlt) t ht
  have hchar := hframe.characteristics
  set zt : Phase := Φ 0 t w with hzt
  -- A and its derivative M
  set A : ℝ × Phase → ℝ := fun p => a p.1 p.2 with hAdef
  have hAcd : ContDiffOn ℝ 1 A (S ×ˢ (Set.univ : Set Phase)) := ha.contDiffOn
  have hAdiff : DifferentiableWithinAt ℝ A (S ×ˢ (Set.univ : Set Phase)) (t, zt) :=
    hAcd.differentiableOn (by norm_num) (t, zt) ⟨ht, Set.mem_univ _⟩
  let M : ℝ × Phase →L[ℝ] ℝ :=
    fderivWithin ℝ A (S ×ˢ (Set.univ : Set Phase)) (t, zt)
  have hAder : HasFDerivWithinAt A M (S ×ˢ (Set.univ : Set Phase)) (t, zt) :=
    hAdiff.hasFDerivWithinAt
  -- derivative of r ↦ Φ 0 r w
  have hzdiff : DifferentiableWithinAt ℝ (fun r : ℝ => Φ 0 r w) S t :=
    contDiffOn_slice_diff hchar ht (w := w)
  let d : Phase := derivWithin (fun r : ℝ => Φ 0 r w) S t
  have hback : HasDerivWithinAt (fun r : ℝ => Φ 0 r w) d S t :=
    hzdiff.hasDerivWithinAt
  have hdval : d = -(fderiv ℝ (fun w' : Phase => Φ 0 t w') w) (vlasovField 2 f t w) :=
    hasDerivWithinAt_unique_val hxs hback
      (pl_flow_backward_time_deriv hbase hframe ht w)
  -- composition with (r, Φ 0 r w)
  have hgamma : HasDerivWithinAt (fun r : ℝ => (r, Φ 0 r w)) ((1 : ℝ), d) S t :=
    (hasDerivWithinAt_id (s := S) (x := t)).prodMk hback
  have hmapγ : MapsTo (fun r : ℝ => (r, Φ 0 r w)) S (S ×ˢ (Set.univ : Set Phase)) :=
    fun r hr => ⟨hr, Set.mem_univ _⟩
  have hcomp := hAder.comp_hasDerivWithinAt t hgamma hmapγ
  have hcomp' : HasDerivWithinAt (fun r : ℝ => a r (Φ 0 r w)) (M ((1 : ℝ), d)) S t := by
    simpa [A, Function.comp_def] using hcomp
  -- identify M (1, 0)
  have hcurve1 : HasDerivWithinAt (fun r : ℝ => (r, zt)) ((1 : ℝ), (0 : Phase)) S t :=
    (hasDerivWithinAt_id (s := S) (x := t)).prodMk (hasDerivWithinAt_const t S zt)
  have hmap1 : MapsTo (fun r : ℝ => (r, zt)) S (S ×ˢ (Set.univ : Set Phase)) :=
    fun r hr => ⟨hr, Set.mem_univ _⟩
  have hcomp1 := hAder.comp_hasDerivWithinAt t hcurve1 hmap1
  have hcomp1' : HasDerivWithinAt (fun r : ℝ => a r zt) (M ((1 : ℝ), (0 : Phase))) S t := by
    simpa [A, Function.comp_def] using hcomp1
  have hder1 : HasDerivWithinAt (fun r : ℝ => a r zt)
      ((fun z : Phase => ∫ z' : Phase, transposedKernel (pulledBackKernel 2 f Φ t) z z' * a t z'
            ∂(vlasovMeasure f 0)) zt) S t := ha.equation t ht zt
  have hM10 : M ((1 : ℝ), (0 : Phase)) =
      (fun z : Phase => ∫ z' : Phase, transposedKernel (pulledBackKernel 2 f Φ t) z z' * a t z'
            ∂(vlasovMeasure f 0)) zt :=
    hasDerivWithinAt_unique_val hxs hcomp1' hder1
  -- identify M (0, d)
  have hslice_diff : DifferentiableAt ℝ (a t) zt := by
    have hb := ha.bounded
    obtain ⟨Aa, hAa⟩ := hb
    have hcd := (hAa t ht).2.1
    exact (hcd.differentiable (by norm_num)) zt
  have hlin : HasDerivWithinAt (fun r : ℝ => zt + (r - t) • d) d S t := by
    have h1 : HasDerivWithinAt (fun r : ℝ => r - t) (1 : ℝ) S t :=
      (hasDerivWithinAt_id (s := S) (x := t)).sub_const t
    simpa using (h1.smul_const d).const_add zt
  have hcurve2 : HasDerivWithinAt (fun r : ℝ => (t, zt + (r - t) • d))
      ((0 : ℝ), d) S t :=
    (hasDerivWithinAt_const t S t).prodMk hlin
  have hmap2 : MapsTo (fun r : ℝ => (t, zt + (r - t) • d)) S (S ×ˢ (Set.univ : Set Phase)) :=
    fun r _ => ⟨ht, Set.mem_univ _⟩
  have hcomp2 := hAder.comp_hasDerivWithinAt_of_eq t hcurve2 hmap2 (by simp)
  have hcomp2' : HasDerivWithinAt (fun r : ℝ => a t (zt + (r - t) • d)) (M ((0 : ℝ), d)) S t := by
    simpa [A, Function.comp_def] using hcomp2
  have hder2 : HasDerivWithinAt (fun r : ℝ => a t (zt + (r - t) • d))
      (fderiv ℝ (a t) zt d) S t := by
    exact HasFDerivAt.comp_hasDerivWithinAt_of_eq (𝕜 := ℝ) t hslice_diff.hasFDerivAt hlin (by simp)
  have hM0d : M ((0 : ℝ), d) = fderiv ℝ (a t) zt d :=
    hasDerivWithinAt_unique_val hxs hcomp2' hder2
  -- split M (1, d)
  have hsplit : M ((1 : ℝ), d) = M ((1 : ℝ), (0 : Phase)) + M ((0 : ℝ), d) := by
    have hprod : ((1 : ℝ), d) = ((1 : ℝ), (0 : Phase)) + ((0 : ℝ), d) := by
      ext <;> simp
    rw [hprod, map_add]
  -- identify fderiv of g at w using chain rule and hdval
  have hΦ0_diff : DifferentiableAt ℝ (fun z : Phase => Φ 0 t z) w := by
    have hcd := bp_flow_back_contDiff (f := f) (Φ := Φ) hframe ht
    exact (hcd.differentiable (by norm_num)) w
  have hslice_at : DifferentiableAt ℝ (a t) (Φ 0 t w) := by
    simpa [hzt] using hslice_diff
  have hcomp_deriv : fderiv ℝ (fun y : Phase => a t (Φ 0 t y)) w =
      (fderiv ℝ (a t) (Φ 0 t w)).comp (fderiv ℝ (fun z : Phase => Φ 0 t z) w) := by
    have h := fderiv_comp (𝕜 := ℝ) (x := w) (g := a t) (f := fun z : Phase => Φ 0 t z)
      hslice_at hΦ0_diff
    simpa [Function.comp_def] using h
  have hM0d_eq : M ((0 : ℝ), d) =
      - fderiv ℝ (fun y : Phase => a t (Φ 0 t y)) w (vlasovField 2 f t w) := by
    have hV : fderiv ℝ (a t) zt (fderiv ℝ (fun z : Phase => Φ 0 t z) w (vlasovField 2 f t w))
        = fderiv ℝ (fun y : Phase => a t (Φ 0 t y)) w (vlasovField 2 f t w) := by
      have h := congrArg (fun L : Phase →L[ℝ] ℝ => L (vlasovField 2 f t w)) hcomp_deriv
      simpa [ContinuousLinearMap.comp_apply, hzt] using h.symm
    rw [hM0d, hdval, map_neg, hV]
  rw [hsplit, hM10, hM0d_eq] at hcomp'
  simpa [hzt, sub_eq_add_neg] using hcomp'


theorem backwardTest_pullback_curve_hasDerivWithinAt {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ)
    (a : ℝ → Phase → ℝ) (ha : IsBackwardTest 2 T f Φ a)
    {w : ℝ → Phase} {w' : Phase} {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (hw : HasDerivWithinAt w w' (profileTimeInterval T) s) :
    HasDerivWithinAt (fun r : ℝ => a r (Φ 0 r (w r)))
      ((((fun z : Phase => ∫ z' : Phase,
              transposedKernel (pulledBackKernel 2 f Φ s) z z' * a s z'
                ∂(vlasovMeasure f 0)) (Φ 0 s (w s)))
          + fderiv ℝ (fun y : Phase => a s (Φ 0 s y)) (w s)
              (w' - vlasovField 2 f s (w s))))
      (profileTimeInterval T) s := by
  set S : Set ℝ := profileTimeInterval T with hSdef
  have hlt : (0 : ℝ) < T + 1 := by linarith [hbase.hT]
  have hxs : UniqueDiffWithinAt ℝ S s := (uniqueDiffOn_Icc hlt) s hs
  have hchar := hframe.characteristics
  set ws : Phase := w s with hws
  -- G(r, y) = a r (Φ 0 r y) is C^1 on S x univ
  set G : ℝ × Phase → ℝ := fun p => a p.1 (Φ 0 p.1 p.2) with hGdef
  have hAcd : ContDiffOn ℝ 1 (fun p : ℝ × Phase => a p.1 p.2) (S ×ˢ (Set.univ : Set Phase)) :=
    ha.contDiffOn
  have hΨcd : ContDiffOn ℝ 1 (fun p : ℝ × Phase => (p.1, Φ 0 p.1 p.2))
      (S ×ˢ (Set.univ : Set Phase)) := by
    exact contDiffOn_fst.prodMk (by
      simpa [Function.comp_def] using hchar.contDiffOn_backward)
  have hGcd : ContDiffOn ℝ 1 G (S ×ˢ (Set.univ : Set Phase)) := by
    have h := hAcd.comp hΨcd (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
    simpa [G, Function.comp_def] using h
  have hGdiff : DifferentiableWithinAt ℝ G (S ×ˢ (Set.univ : Set Phase)) (s, ws) :=
    hGcd.differentiableOn (by norm_num) (s, ws) ⟨hs, Set.mem_univ _⟩
  let L : ℝ × Phase →L[ℝ] ℝ :=
    fderivWithin ℝ G (S ×ˢ (Set.univ : Set Phase)) (s, ws)
  have hGder : HasFDerivWithinAt G L (S ×ˢ (Set.univ : Set Phase)) (s, ws) :=
    hGdiff.hasFDerivWithinAt
  -- curve γ(r) = (r, w r)
  have hγ : HasDerivWithinAt (fun r : ℝ => (r, w r)) ((1 : ℝ), w') S s :=
    (hasDerivWithinAt_id (s := S) (x := s)).prodMk hw
  have hmapγ : MapsTo (fun r : ℝ => (r, w r)) S (S ×ˢ (Set.univ : Set Phase)) :=
    fun r hr => ⟨hr, Set.mem_univ _⟩
  have hcomp := hGder.comp_hasDerivWithinAt s hγ hmapγ
  have hcomp' : HasDerivWithinAt (fun r : ℝ => a r (Φ 0 r (w r))) (L ((1 : ℝ), w')) S s := by
    simpa [G, Function.comp_def] using hcomp
  -- identify L (1, 0)
  have hcurve1 : HasDerivWithinAt (fun r : ℝ => (r, ws)) ((1 : ℝ), (0 : Phase)) S s :=
    (hasDerivWithinAt_id (s := S) (x := s)).prodMk (hasDerivWithinAt_const s S ws)
  have hmap1 : MapsTo (fun r : ℝ => (r, ws)) S (S ×ˢ (Set.univ : Set Phase)) :=
    fun r hr => ⟨hr, Set.mem_univ _⟩
  have hcomp1 := hGder.comp_hasDerivWithinAt s hcurve1 hmap1
  have hcomp1' : HasDerivWithinAt (fun r : ℝ => a r (Φ 0 r ws)) (L ((1 : ℝ), (0 : Phase))) S s := by
    simpa [G, Function.comp_def] using hcomp1
  have hder1 : HasDerivWithinAt (fun r : ℝ => a r (Φ 0 r ws))
      (((fun z : Phase => ∫ z' : Phase,
            transposedKernel (pulledBackKernel 2 f Φ s) z z' * a s z'
              ∂(vlasovMeasure f 0)) (Φ 0 s ws))
        - fderiv ℝ (fun y : Phase => a s (Φ 0 s y)) ws (vlasovField 2 f s ws)) S s :=
    backwardTest_pullback_hasDerivWithinAt hbase hframe a ha hs ws
  have hL10 : L ((1 : ℝ), (0 : Phase)) =
      ((fun z : Phase => ∫ z' : Phase,
            transposedKernel (pulledBackKernel 2 f Φ s) z z' * a s z'
              ∂(vlasovMeasure f 0)) (Φ 0 s ws))
        - fderiv ℝ (fun y : Phase => a s (Φ 0 s y)) ws (vlasovField 2 f s ws) :=
    hasDerivWithinAt_unique_val hxs hcomp1' hder1
  -- identify L (0, w')
  have hg_diff : DifferentiableAt ℝ (fun y : Phase => a s (Φ 0 s y)) ws := by
    obtain ⟨Aa, hAa⟩ := ha.bounded
    have hacd : ContDiff ℝ 1 (a s) := (hAa s hs).2.1
    have hΦcd : ContDiff ℝ 1 (fun y : Phase => Φ 0 s y) :=
      bp_flow_back_contDiff (f := f) (Φ := Φ) hframe hs
    exact ((hacd.comp hΦcd).differentiable (by norm_num)) ws
  have hlin : HasDerivWithinAt (fun r : ℝ => ws + (r - s) • w') w' S s := by
    have h1 : HasDerivWithinAt (fun r : ℝ => r - s) (1 : ℝ) S s :=
      (hasDerivWithinAt_id (s := S) (x := s)).sub_const s
    simpa using (h1.smul_const w').const_add ws
  have hcurve2 : HasDerivWithinAt (fun r : ℝ => (s, ws + (r - s) • w'))
      ((0 : ℝ), w') S s :=
    (hasDerivWithinAt_const s S s).prodMk hlin
  have hmap2 : MapsTo (fun r : ℝ => (s, ws + (r - s) • w')) S (S ×ˢ (Set.univ : Set Phase)) :=
    fun r _ => ⟨hs, Set.mem_univ _⟩
  have hcomp2 := hGder.comp_hasDerivWithinAt_of_eq s hcurve2 hmap2 (by simp)
  have hcomp2' : HasDerivWithinAt (fun r : ℝ => a s (Φ 0 s (ws + (r - s) • w')))
      (L ((0 : ℝ), w')) S s := by
    simpa [G, Function.comp_def] using hcomp2
  have hder2 : HasDerivWithinAt (fun r : ℝ => a s (Φ 0 s (ws + (r - s) • w')))
      (fderiv ℝ (fun y : Phase => a s (Φ 0 s y)) ws w') S s := by
    let g : Phase → ℝ := fun y : Phase => a s (Φ 0 s y)
    have hgd : DifferentiableAt ℝ g ws := hg_diff
    have hcompg : HasDerivWithinAt (g ∘ fun r : ℝ => ws + (r - s) • w')
        ((fderiv ℝ g ws) w') S s :=
      HasFDerivAt.comp_hasDerivWithinAt_of_eq (𝕜 := ℝ) s hgd.hasFDerivAt hlin (by simp)
    simpa [g, Function.comp_def] using hcompg
  have hL0w : L ((0 : ℝ), w') = fderiv ℝ (fun y : Phase => a s (Φ 0 s y)) ws w' :=
    hasDerivWithinAt_unique_val hxs hcomp2' hder2
  -- combine
  have hsplit : L ((1 : ℝ), w') = L ((1 : ℝ), (0 : Phase)) + L ((0 : ℝ), w') := by
    have hprod : ((1 : ℝ), w') = ((1 : ℝ), (0 : Phase)) + ((0 : ℝ), w') := by
      ext <;> simp
    rw [hprod, map_add]
  have hfinal : L ((1 : ℝ), w') =
      (((fun z : Phase => ∫ z' : Phase,
            transposedKernel (pulledBackKernel 2 f Φ s) z z' * a s z'
              ∂(vlasovMeasure f 0)) (Φ 0 s ws))
        - fderiv ℝ (fun y : Phase => a s (Φ 0 s y)) ws (vlasovField 2 f s ws))
      + fderiv ℝ (fun y : Phase => a s (Φ 0 s y)) ws w' := by
    rw [hsplit, hL10, hL0w]
  have hsub : fderiv ℝ (fun y : Phase => a s (Φ 0 s y)) ws (w' - vlasovField 2 f s ws)
      = fderiv ℝ (fun y : Phase => a s (Φ 0 s y)) ws w'
        - fderiv ℝ (fun y : Phase => a s (Φ 0 s y)) ws (vlasovField 2 f s ws) := by
    rw [map_sub]
  rw [hfinal] at hcomp'
  rw [hsub]
  have heq :
      ((((fun z : Phase => ∫ z' : Phase,
            transposedKernel (pulledBackKernel 2 f Φ s) z z' * a s z'
              ∂(vlasovMeasure f 0)) (Φ 0 s ws))
          - fderiv ℝ (fun y : Phase => a s (Φ 0 s y)) ws (vlasovField 2 f s ws))
        + fderiv ℝ (fun y : Phase => a s (Φ 0 s y)) ws w')
      = ((fun z : Phase => ∫ z' : Phase,
            transposedKernel (pulledBackKernel 2 f Φ s) z z' * a s z'
              ∂(vlasovMeasure f 0)) (Φ 0 s ws))
        + (fderiv ℝ (fun y : Phase => a s (Φ 0 s y)) ws w'
            - fderiv ℝ (fun y : Phase => a s (Φ 0 s y)) ws (vlasovField 2 f s ws)) := by
    ring
  rw [heq] at hcomp'
  exact hcomp'


lemma particleFlow_timeCurve_hasDerivAt {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {s : ℝ} {Z : Config N} (hZ : IsCollisionFree Z)
    (i : Fin N) :
    HasDerivAt (fun r : ℝ => (S (r - s) Z) i) ((RieszChaos.rieszParticleField 2 Z) i) s := by
  have hcurve : HasDerivAt (fun u : ℝ => S u Z) (RieszChaos.rieszParticleField 2 Z) 0 := by
    have h := hS.deriv 0 Z hZ
    simpa [hS.zero Z] using h
  have hsub : HasDerivAt (fun r : ℝ => r - s) (1 : ℝ) s :=
    (hasDerivAt_id s).sub_const s
  have hcomp : HasDerivAt (fun r : ℝ => S (r - s) Z) (RieszChaos.rieszParticleField 2 Z) s := by
    have h := hcurve.scomp_of_eq (x := s) (h := fun r : ℝ => r - s) hsub (by simp)
    simpa [Function.comp_def] using h
  have hpi := (hasDerivAt_pi.mp hcomp) i
  simpa using hpi

theorem derivWithin_pulledBackEmpiricalField_eq_sum {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ)
    (a : ℝ → Phase → ℝ) (ha : IsBackwardTest 2 T f Φ a)
    {N : ℕ} (S : ℝ → Config N → Config N) (hS : IsRieszParticleFlow 2 S)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (Z : Config N) (hZ : IsCollisionFree Z) :
    derivWithin (fun r : ℝ =>
        pulledBackEmpiricalField (backwardCharacteristic Φ) r (a r) (S (r - s) Z))
      (profileTimeInterval T) s =
      (N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i : Fin N,
        ((((fun z : Phase => ∫ z' : Phase,
              transposedKernel (pulledBackKernel 2 f Φ s) z z' * a s z'
                ∂(vlasovMeasure f 0)) (Φ 0 s (Z i)))
          + fderiv ℝ (fun y : Phase => a s (Φ 0 s y)) (Z i)
              ((0 : Pos), RieszChaos.rieszAcceleration 2 Z i -
                rieszField 2 f s (position (Z i))))) := by
  set Sset : Set ℝ := profileTimeInterval T with hSset
  have hsprof : s ∈ Sset := ⟨hs.1, by linarith [hs.2]⟩
  have hlt : (0 : ℝ) < T + 1 := by linarith [hbase.hT]
  have hxs : UniqueDiffWithinAt ℝ Sset s := (uniqueDiffOn_Icc hlt) s hsprof
  -- each summand has a derivative within Sset at s
  have hterm : ∀ i : Fin N,
      HasDerivWithinAt (fun r : ℝ => a r (Φ 0 r ((S (r - s) Z) i)))
        ((((fun z : Phase => ∫ z' : Phase,
              transposedKernel (pulledBackKernel 2 f Φ s) z z' * a s z'
                ∂(vlasovMeasure f 0)) (Φ 0 s (Z i)))
          + fderiv ℝ (fun y : Phase => a s (Φ 0 s y)) (Z i)
              ((0 : Pos), RieszChaos.rieszAcceleration 2 Z i -
                rieszField 2 f s (position (Z i)))))
        Sset s := by
    intro i
    have hwi : HasDerivAt (fun r : ℝ => (S (r - s) Z) i) ((RieszChaos.rieszParticleField 2 Z) i) s :=
      particleFlow_timeCurve_hasDerivAt hS hZ i
    have hwi' : HasDerivWithinAt (fun r : ℝ => (S (r - s) Z) i)
        ((RieszChaos.rieszParticleField 2 Z) i) Sset s := hwi.hasDerivWithinAt
    have hcurve := backwardTest_pullback_curve_hasDerivWithinAt hbase hframe a ha hsprof hwi'
    have hws : (S (s - s) Z) i = Z i := by
      simp [hS.zero Z]
    have hdiff : ((RieszChaos.rieszParticleField 2 Z) i) - vlasovField 2 f s (Z i)
        = ((0 : Pos), RieszChaos.rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i))) := by
      ext <;> simp [RieszChaos.rieszParticleField, vlasovField, configVelocity, configPosition, position, velocity]
    have hcurve' := hcurve
    simp only [sub_self, hS.zero Z] at hcurve'
    rw [hdiff] at hcurve'
    exact hcurve'
  -- finite sum
  have hsum : HasDerivWithinAt
      (fun r : ℝ => ∑ i : Fin N, a r (Φ 0 r ((S (r - s) Z) i)))
      (∑ i : Fin N,
        ((((fun z : Phase => ∫ z' : Phase,
              transposedKernel (pulledBackKernel 2 f Φ s) z z' * a s z'
                ∂(vlasovMeasure f 0)) (Φ 0 s (Z i)))
          + fderiv ℝ (fun y : Phase => a s (Φ 0 s y)) (Z i)
              ((0 : Pos), RieszChaos.rieszAcceleration 2 Z i -
                rieszField 2 f s (position (Z i)))))) Sset s :=
    HasDerivWithinAt.fun_sum (fun i _ => hterm i)
  have hscaled : HasDerivWithinAt
      (fun r : ℝ => (N : ℝ) ^ (-(1 / 2 : ℝ)) *
        ∑ i : Fin N, a r (Φ 0 r ((S (r - s) Z) i)))
      ((N : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i : Fin N,
        ((((fun z : Phase => ∫ z' : Phase,
              transposedKernel (pulledBackKernel 2 f Φ s) z z' * a s z'
                ∂(vlasovMeasure f 0)) (Φ 0 s (Z i)))
          + fderiv ℝ (fun y : Phase => a s (Φ 0 s y)) (Z i)
              ((0 : Pos), RieszChaos.rieszAcceleration 2 Z i -
                rieszField 2 f s (position (Z i)))))) Sset s :=
    hsum.const_mul ((N : ℝ) ^ (-(1 / 2 : ℝ)))
  have hfun : (fun r : ℝ =>
        pulledBackEmpiricalField (backwardCharacteristic Φ) r (a r) (S (r - s) Z)) =
      fun r : ℝ => (N : ℝ) ^ (-(1 / 2 : ℝ)) *
        ∑ i : Fin N, a r (Φ 0 r ((S (r - s) Z) i)) := by
    funext r
    unfold pulledBackEmpiricalField empiricalField vlasovPullback
    simp [backwardCharacteristic]
  rw [hfun]
  exact hscaled.derivWithin hxs


/-- The derivative of the backward flow at `w` is a left inverse of the
derivative of the forward flow at `Φ 0 t w`. -/
lemma fderiv_backwardFlow_apply_forwardFlow {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (w v : Phase) :
    fderiv ℝ (fun z : Phase => Φ 0 t z) w
      (fderiv ℝ (fun z : Phase => Φ t 0 z) (Φ 0 t w) v) = v := by
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hbase.hT]⟩
  have hchar := hframe.characteristics
  have hΦ0cd : ContDiffOn ℝ 1 (fun z : Phase => Φ 0 t z) Set.univ :=
    (hchar.contDiffOn_backward).comp
      (contDiffOn_const.prodMk contDiffOn_id)
      (fun p _ => ⟨ht, Set.mem_univ _⟩)
  have hΦtcd : ContDiffOn ℝ 1 (fun z : Phase => Φ t 0 z) Set.univ :=
    (hchar.contDiffOn).comp
      (contDiffOn_const.prodMk contDiffOn_id)
      (fun p _ => ⟨ht, Set.mem_univ _⟩)
  have hΦ0d : DifferentiableAt ℝ (fun z : Phase => Φ 0 t z) w :=
    (contDiffOn_univ.mp hΦ0cd).differentiable (by norm_num) w
  have hΦtd : DifferentiableAt ℝ (fun z : Phase => Φ t 0 z) (Φ 0 t w) :=
    (contDiffOn_univ.mp hΦtcd).differentiable (by norm_num) (Φ 0 t w)
  have hid_fun : (fun z : Phase => Φ 0 t (Φ t 0 z)) = id := by
    funext z
    rw [hchar.composition 0 h0mem t ht 0 h0mem z, hchar.identity 0 h0mem z]
    rfl
  have hΦt0_w : Φ t 0 (Φ 0 t w) = w := by
    rw [hchar.composition t ht 0 h0mem t ht w, hchar.identity t ht w]
  have hΦ0d' : DifferentiableAt ℝ (fun z : Phase => Φ 0 t z) (Φ t 0 (Φ 0 t w)) := by
    simpa [hΦt0_w] using hΦ0d
  have hcomp := fderiv_comp (𝕜 := ℝ) (x := Φ 0 t w)
    (g := fun z : Phase => Φ 0 t z) (f := fun z : Phase => Φ t 0 z)
    hΦ0d' hΦtd
  have hcomp' : fderiv ℝ (fun z : Phase => Φ 0 t (Φ t 0 z)) (Φ 0 t w) =
      (fderiv ℝ (fun z : Phase => Φ 0 t z) w).comp
        (fderiv ℝ (fun z : Phase => Φ t 0 z) (Φ 0 t w)) := by
    simpa [Function.comp_def, hΦt0_w] using hcomp
  have hid : fderiv ℝ (fun z : Phase => Φ 0 t (Φ t 0 z)) (Φ 0 t w) =
      ContinuousLinearMap.id ℝ Phase := by
    simp [hid_fun]
  have h := congrArg (fun M : Phase →L[ℝ] Phase => M v) (hcomp'.symm.trans hid)
  simpa using h

/-- The derivative of the forward flow at `z` is a left inverse of the
derivative of the backward flow at `Φ t 0 z`. -/
lemma fderiv_forwardFlow_apply_backwardFlow {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z v : Phase) :
    fderiv ℝ (fun y : Phase => Φ t 0 y) z
      (fderiv ℝ (fun y : Phase => Φ 0 t y) (Φ t 0 z) v) = v := by
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hbase.hT]⟩
  have hchar := hframe.characteristics
  have hΦ0cd : ContDiffOn ℝ 1 (fun y : Phase => Φ 0 t y) Set.univ :=
    (hchar.contDiffOn_backward).comp
      (contDiffOn_const.prodMk contDiffOn_id)
      (fun p _ => ⟨ht, Set.mem_univ _⟩)
  have hΦtcd : ContDiffOn ℝ 1 (fun y : Phase => Φ t 0 y) Set.univ :=
    (hchar.contDiffOn).comp
      (contDiffOn_const.prodMk contDiffOn_id)
      (fun p _ => ⟨ht, Set.mem_univ _⟩)
  have hΦ0d : DifferentiableAt ℝ (fun y : Phase => Φ 0 t y) (Φ t 0 z) :=
    (contDiffOn_univ.mp hΦ0cd).differentiable (by norm_num) (Φ t 0 z)
  have hΦtd : DifferentiableAt ℝ (fun y : Phase => Φ t 0 y) z :=
    (contDiffOn_univ.mp hΦtcd).differentiable (by norm_num) z
  have hid_fun : (fun y : Phase => Φ t 0 (Φ 0 t y)) = id := by
    funext y
    rw [hchar.composition t ht 0 h0mem t ht y, hchar.identity t ht y]
    rfl
  have hΦ0t_z : Φ 0 t (Φ t 0 z) = z := by
    rw [hchar.composition 0 h0mem t ht 0 h0mem z, hchar.identity 0 h0mem z]
  have hΦtd' : DifferentiableAt ℝ (fun y : Phase => Φ t 0 y) (Φ 0 t (Φ t 0 z)) := by
    simpa [hΦ0t_z] using hΦtd
  have hcomp := fderiv_comp (𝕜 := ℝ) (x := Φ t 0 z)
    (g := fun y : Phase => Φ t 0 y) (f := fun y : Phase => Φ 0 t y)
    hΦtd' hΦ0d
  have hcomp' : fderiv ℝ (fun y : Phase => Φ t 0 (Φ 0 t y)) (Φ t 0 z) =
      (fderiv ℝ (fun y : Phase => Φ t 0 y) z).comp
        (fderiv ℝ (fun y : Phase => Φ 0 t y) (Φ t 0 z)) := by
    simpa [Function.comp_def, hΦ0t_z] using hcomp
  have hid : fderiv ℝ (fun y : Phase => Φ t 0 (Φ 0 t y)) (Φ t 0 z) =
      ContinuousLinearMap.id ℝ Phase := by
    simp [hid_fun]
  have h := congrArg (fun M : Phase →L[ℝ] Phase => M v) (hcomp'.symm.trans hid)
  simpa using h

/-- Uniform `C_b^1` bound for the pullback `y ↦ a(Φ_{0,s} y)` of a
`C_b^1`-bounded test along the backward Vlasov flow. -/
theorem backwardTest_pullback_cbOne_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f)
    (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T,
      ∀ (a : Phase → ℝ) (A : ℝ), IsCbOneBound a A →
        IsCbOneBound (fun y : Phase => a (Φ 0 s y)) (A * (1 + M)) := by
  obtain ⟨M, hM0, hM⟩ := bp_flow_back_fderiv_bound hbase hframe
  refine ⟨M, hM0, fun s hs a A hA => ?_⟩
  have hA0 : 0 ≤ A := hA.1
  have hacd : ContDiff ℝ 1 a := hA.2.1
  have hΦcd : ContDiff ℝ 1 (fun y : Phase => Φ 0 s y) :=
    bp_flow_back_contDiff (f := f) (Φ := Φ) hframe hs
  have hcomp : ContDiff ℝ 1 (fun y : Phase => a (Φ 0 s y)) := hacd.comp hΦcd
  have hval : ∀ y : Phase, |a (Φ 0 s y)| ≤ A := by
    intro y
    have h := hA.2.2 (Φ 0 s y)
    have hnn : 0 ≤ ‖fderiv ℝ a (Φ 0 s y)‖ := norm_nonneg _
    linarith [abs_nonneg (a (Φ 0 s y))]
  have hder : ∀ y : Phase, ‖fderiv ℝ (fun y : Phase => a (Φ 0 s y)) y‖ ≤ A * M := by
    intro y
    have ha_diff : DifferentiableAt ℝ a (Φ 0 s y) :=
      (hacd.differentiable (by norm_num)) (Φ 0 s y)
    have hΦ_diff : DifferentiableAt ℝ (fun y : Phase => Φ 0 s y) y :=
      (hΦcd.differentiable (by norm_num)) y
    have hfd := ha_diff.hasFDerivAt.comp y hΦ_diff.hasFDerivAt
    have hfd' : fderiv ℝ (fun y : Phase => a (Φ 0 s y)) y =
        (fderiv ℝ a (Φ 0 s y)).comp (fderiv ℝ (fun y : Phase => Φ 0 s y) y) := by
      simpa [Function.comp_def] using hfd.fderiv
    rw [hfd']
    calc ‖(fderiv ℝ a (Φ 0 s y)).comp (fderiv ℝ (fun y : Phase => Φ 0 s y) y)‖
        ≤ ‖fderiv ℝ a (Φ 0 s y)‖ * ‖fderiv ℝ (fun y : Phase => Φ 0 s y) y‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ A * M := by
          refine mul_le_mul ?_ (hM s hs y) (norm_nonneg _) hA0
          have h := hA.2.2 (Φ 0 s y)
          have hnn : 0 ≤ |a (Φ 0 s y)| := abs_nonneg _
          linarith
  refine ⟨mul_nonneg hA0 (by linarith), hcomp, fun y => ?_⟩
  have h1 := hval y
  have h2 := hder y
  linarith


end RieszChaos.ProofsB

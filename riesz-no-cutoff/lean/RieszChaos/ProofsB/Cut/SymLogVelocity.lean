module
public import RieszChaos.ProofsB.Cut.SymbolFlow
public import RieszChaos.ProofsB.SoftVisitBounds

@[expose] public section
namespace RieszChaos.ProofsB
open Set

theorem cut_sym_log_velocity {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f) :
    ∃ C ≥ 0, ∀ s ∈ profileTimeInterval T, ∀ z w : Phase, position z = position w →
      |Real.log (f s z) - Real.log (f s w)| ≤ C*‖z-w‖ := by
  obtain ⟨M,hM,HS⟩ := hf.score_boundedLipschitz.bounded
  refine ⟨M,hM,?_⟩
  rintro s hs ⟨x,v⟩ ⟨x',v'⟩ hx
  change x=x' at hx
  subst x'
  let G := fun q : Pos => Real.log (f s (x,q))
  have hG : Differentiable ℝ G := ((hf.log_contDiff s hs).differentiable (by simp)).comp
    ((differentiable_const x).prodMk differentiable_id)
  have hGB (q : Pos) : ‖fderiv ℝ G q‖ ≤ M := by
    rw [← show ‖gradient G q‖ = ‖fderiv ℝ G q‖ from (InnerProductSpace.toDual ℝ Pos).symm.norm_map _]
    have H := HS s hs (x,q)
    simpa only [velocityScore,ite_eq_right (hf.positive s hs (x,q)).ne',G] using H
  have H := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f:=G) (fun q _=>hG q)
    (fun q _=>hGB q) (mem_univ v') (mem_univ v)
  rw [Real.norm_eq_abs] at H
  exact H.trans (mul_le_mul_of_nonneg_left (by rw [Prod.norm_def]; exact le_max_right _ _) hM)

theorem cut_sym_density_transport {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (z : Phase) :
    f t z = f 0 (Φ 0 t z) := by
  have h0 : (0:ℝ) ∈ profileTimeInterval T := ⟨le_rfl,by linarith [hf.hT]⟩
  let hΦ := hframe.characteristics
  let w := Φ 0 t z
  let P := fun s : ℝ => (s,Φ s 0 w)
  have hP : MapsTo P (profileTimeInterval T)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    fun s hs => ⟨hs,mem_univ _⟩
  have hc : ContinuousOn P (profileTimeInterval T) :=
    continuousOn_id.prodMk (hΦ.contDiffOn.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs,mem_univ _⟩))
  have hsub : Icc 0 t ⊆ profileTimeInterval T :=
    fun _ hs => ⟨hs.1,hs.2.trans ht.2⟩
  have hcont : ContinuousOn (fun s : ℝ => f s (Φ s 0 w)) (Icc 0 t) :=
    (hf.classical.contDiffOn.continuousOn.comp hc hP).mono hsub
  have hd : ∀ x ∈ Ico (0:ℝ) t, HasDerivWithinAt
      (fun s : ℝ => f s (Φ s 0 w)) 0 (Ici x) x := by
    intro x hx
    have hxI := hsub ⟨hx.1,hx.2.le⟩
    have hPc : HasDerivWithinAt P
        ((1:ℝ),vlasovField α f x (Φ x 0 w)) (profileTimeInterval T) x :=
      (hasDerivWithinAt_id x _).prodMk (hΦ.deriv x hxI 0 h0 w)
    have hfd := (hf.classical.contDiffOn.differentiableOn (by norm_num) (P x)
      (hP hxI)).hasFDerivWithinAt
    have hcomp := hfd.comp_hasDerivWithinAt x hPc hP
    have hV : fderivWithin ℝ (fun u : ℝ × Phase => f u.1 u.2)
        (profileTimeInterval T ×ˢ univ) (P x)
        ((1:ℝ),vlasovField α f x (Φ x 0 w)) = 0 :=
      hf.classical.equation x hxI (Φ x 0 w)
    rw [hV] at hcomp
    exact svb_hasDerivWithinAt_Ici_of_profile (T0 := T+1) hx.1 (hx.2.trans_le ht.2) hcomp
  have hh := constant_of_has_deriv_right_zero hcont hd t ⟨ht.1,le_rfl⟩
  have hforward : Φ t 0 w = z := (hΦ.composition t ht 0 h0 t ht z).trans (hΦ.identity t ht z)
  have hzero : Φ 0 0 w = w := hΦ.identity 0 h0 w
  rw [hforward,hzero] at hh
  exact hh

end RieszChaos.ProofsB

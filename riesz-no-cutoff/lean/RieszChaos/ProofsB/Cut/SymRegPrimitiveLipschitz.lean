module
public import RieszChaos.ProofsB.Cut.MovingParam
public import RieszChaos.ProofsB.Mid.MidIndependentFiveIdentity
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Interval

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 740000 in
theorem cut_sym_triangular_bound (β : ℝ → Phase → Phase → ℝ)
    (hQ : CutParam (fun t (q : Phase×Phase) => β t q.1 q.2))
    (Φ : ℝ → ℝ → Phase → Phase)
    (hΦ : ContDiff ℝ 1 (fun q : ℝ × ℝ × Phase => Φ q.1 q.2.1 q.2.2))
    (m : ℝ → ℝ) (hm : Continuous m) {l s B C F : ℝ} (hl : 0 < l)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hF : 0 ≤ F)
    (HB : ∀ (t : ℝ) (q : Phase×Phase),
      ‖β t q.1 q.2‖ ≤ B ∧ ‖fderiv ℝ (fun q : Phase×Phase => β t q.1 q.2) q‖ ≤ C)
    (HF : ∀ t z, ‖fderiv ℝ (Φ (m t) s) z‖ ≤ F) :
    let p (i j : Phase) := ∫ u in (0:ℝ)..l,(1-u/l)*β (s+u) (Φ (m (s+u)) s i) (Φ (m (s+u)) s j)
    ∀ i j, |p i j| ≤ max (B*l) (C*F*l) ∧ ‖midPrimitiveG p i j‖ ≤ max (B*l) (C*F*l) := by
  intro p
  let : ContinuousSMul ℝ Pos := inferInstance
  let : ContinuousSMul ℝ Phase := Prod.continuousSMul
  let : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul
  let T' (u : ℝ) := m (s+u)
  let V (u : ℝ) (i j : Phase) :=
    β (s+u) (Φ (T' u) s i) (Φ (T' u) s j)
  have hVal (u : ℝ) (i j : Phase) : ‖V u i j‖ ≤ B :=
    (HB (s+u) (Φ (T' u) s i,Φ (T' u) s j)).1
  have hT' : Continuous T' := hm.comp (continuous_const.add continuous_id)
  have hVc (i j : Phase) : Continuous (fun u => V u i j) := by
    have hp₁ : Continuous (fun u => Φ (T' u) s i) :=
      hΦ.continuous.comp (hT'.prodMk (continuous_const (y := (s,i))))
    have hp₂ : Continuous (fun u => Φ (T' u) s j) :=
      hΦ.continuous.comp (hT'.prodMk (continuous_const (y := (s,j))))
    exact hQ.cont.comp ((continuous_const.add continuous_id).prodMk (hp₁.prodMk hp₂))
  let J (u : ℝ) (i j : Phase) := (1-u/l)*V u i j
  have hJc (i j : Phase) : Continuous (fun u => J u i j) :=
    (continuous_const.sub (continuous_id.div_const _)).mul (hVc i j)
  have hJ (i j : Phase) : IntervalIntegrable (fun u=>J u i j) volume 0 l :=
    (hJc i j).intervalIntegrable _ _
  have hJb (u : ℝ) (hu : u ∈ uIcc 0 l) : |1-u/l| ≤ 1 := by
    rw [uIcc_of_le hl.le] at hu
    rw [abs_le]
    exact ⟨by have := (div_le_one hl).mpr hu.2; linarith,
      by have := div_nonneg hu.1 hl.le; linarith⟩
  have hQlip (t : ℝ) (z w : Phase×Phase) :
      ‖β t z.1 z.2 - β t w.1 w.2‖ ≤ C*‖z-w‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun q _ => hQ.diff t q)
      (fun q _ => (HB t q).2) (mem_univ w) (mem_univ z)
  have hΦlip (u : ℝ) (i j : Phase) :
      ‖Φ (T' u) s i-Φ (T' u) s j‖ ≤ F*‖i-j‖ := by
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun q _ => ((hΦ.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).differentiable one_ne_zero) q)
      (fun q _=>?_) (mem_univ j) (mem_univ i)
    exact HF (s+u) q
  intro i j
  have hpb : ‖p i j‖ ≤ B*l := by
    change ‖∫ u in (0:ℝ)..l,J u i j‖ ≤ B*l
    simpa [abs_of_nonneg hl.le] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := l) (f:=fun u => J u i j) (C:=B) (fun u hu => by
        unfold J
        rw [norm_mul,Real.norm_eq_abs (1-u/l)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hJb u (uIoc_subset_uIcc hu))).trans (hVal u i j))
  refine ⟨(by simpa only [Real.norm_eq_abs] using hpb.trans (le_max_left (B*l) (C*F*l))),?_⟩
  have hgB : ‖midPrimitiveG p i j‖ ≤ C*F*l := by
    apply norm_fderiv_le_of_lip' ℝ (by positivity)
    apply Eventually.of_forall
    intro v
    change ‖(∫ u in (0:ℝ)..l,J u (i.1,v) j) - ∫ u in (0:ℝ)..l,J u i j‖ ≤ _
    rw [← intervalIntegral.integral_sub (hJ (i.1,v) j) (hJ i j)]
    have hei : ‖(i.1,v)-i‖=‖v-i.2‖ := by simp [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
    have hbound (u : ℝ) (hu : u ∈ uIcc 0 l) :
        ‖J u (i.1,v) j-J u i j‖ ≤ C*F*‖v-i.2‖ := by
      have Hy := hQlip (s+u) (Φ (T' u) s (i.1,v),Φ (T' u) s j)
        (Φ (T' u) s i,Φ (T' u) s j)
      change ‖V u (i.1,v) j-V u i j‖ ≤ _ at Hy
      have hn (a b c : Phase) : ‖(a,c)-(b,c)‖=‖a-b‖ := by
        simp [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
      rw [hn] at Hy
      unfold J
      rw [← mul_sub,norm_mul,Real.norm_eq_abs (1-u/l)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hJb u hu)).trans
        (Hy.trans ((mul_le_mul_of_nonneg_left (hΦlip u (i.1,v) i) hC).trans_eq (by rw [hei] <;> ring_nf)))
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := l) (fun u hu => hbound u (uIoc_subset_uIcc hu))).trans_eq (by rw [sub_zero,abs_of_nonneg hl.le]; ring)
  exact hgB.trans (le_max_right _ _)

end RieszChaos.ProofsB

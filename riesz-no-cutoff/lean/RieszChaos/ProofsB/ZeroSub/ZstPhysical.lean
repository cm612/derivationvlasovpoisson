module

public import RieszChaos.ProofsB.ZeroSub.ZstDysonBounds
public import RieszChaos.ProofsB.ZeroSub.ZsbFrame
public import RieszChaos.ProofsB.VarSup.ProcessPhysicalSpace

@[expose] public section

open Filter MeasureTheory Set RieszChaos.I1
open scoped Topology

namespace RieszChaos.ProofsB

theorem zst_inverse_frame {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (hα : IsRieszExponent α) (D : LinearisedData α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ processTimeInterval T,
      ContDiff ℝ 1 (D.Φ 0 s) ∧ ∀ z, ‖fderiv ℝ (D.Φ 0 s) z‖ ≤ C := by
  obtain ⟨frame⟩ := FlatM4.exists_vlasovFrame_rich hf hα
  obtain ⟨C, hC, hσ, _⟩ := frame.deriv_bound
  refine ⟨C, hC, fun s hs => ⟨?_, ?_⟩⟩
  · have hsp := mem_profileTimeInterval_of_mem_processTimeInterval hs
    have hslice : ContDiffOn ℝ 1 (fun z : Phase => (s, z)) (univ : Set Phase) :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    exact contDiffOn_univ.mp
      (D.frame.characteristics.contDiffOn_backward.comp hslice
        (fun z _ => ⟨hsp, mem_univ z⟩))
  · have h0 := FlatM4.pr_zero_mem_interval hf
    have hsp := mem_profileTimeInterval_of_mem_processTimeInterval hs
    have he := funext (fun z => congrFun (zsb_frame_eq hα hf D.frame.characteristics hsp h0) z)
    rw [he, ← zsb_frame_eq hα hf frame.frame.characteristics hsp h0]
    exact hσ s hsp

/-- At every process time, the spatial test is continuously differentiable. -/
theorem zst_test_cd {α T : ℝ} {f : ℝ → Phase → ℝ} (_hf : FlatProfile α T f)
    (φ : ProcessTest f T) {u : ℝ} (hu : u ∈ processTimeInterval T) :
    ContDiff ℝ 1 (φ.toFun u) := by
  rw [← contDiffOn_univ]
  exact φ.contDiff.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun x _ => ⟨hu, mem_univ x⟩)

/-- Uniform control of the spatial derivative of the time derivative makes
the spatial derivatives of the tests Lipschitz in time. -/
theorem zst_test_lip {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    (φ : ProcessTest f T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ processTimeInterval T, ∀ v ∈ processTimeInterval T, ∀ x,
      ‖fderiv ℝ (φ.toFun u) x - fderiv ℝ (φ.toFun v) x‖ ≤ L * dist u v := by
  obtain ⟨L, hL, hbound⟩ := φ.bound_time_deriv_spatial
  let I := processTimeInterval T
  have htime (x : Phase) (w : ℝ) (hw : w ∈ I) :
      HasDerivWithinAt (fun t => φ.toFun t x) (timeDerivOn T φ.toFun w x) I w := by
    have hc := φ.contDiff.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun t ht => (⟨ht, mem_univ x⟩ : (t, x) ∈ I ×ˢ (univ : Set Phase)))
    exact (hc.differentiableOn one_ne_zero w hw).hasDerivWithinAt
  refine ⟨L, hL, fun u hu v hv x => ?_⟩
  rw [← fderiv_fun_sub ((zst_test_cd hf φ hu).differentiable one_ne_zero x)
    ((zst_test_cd hf φ hv).differentiable one_ne_zero x)]
  refine norm_fderiv_le_of_lip' ℝ (mul_nonneg hL dist_nonneg) (Eventually.of_forall fun y => ?_)
  let F (t : ℝ) := φ.toFun t y - φ.toFun t x
  have hF (w : ℝ) (hw : w ∈ I) :
      HasDerivWithinAt F (timeDerivOn T φ.toFun w y - timeDerivOn T φ.toFun w x) I w :=
    (htime y w hw).sub (htime x w hw)
  have hFd (w : ℝ) (hw : w ∈ I) :
      ‖timeDerivOn T φ.toFun w y - timeDerivOn T φ.toFun w x‖ ≤ L * ‖y - x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (φ.contDiff_time_deriv w hw).differentiable one_ne_zero z)
      (fun z _ => hbound w hw z) convex_univ (mem_univ x) (mem_univ y)
  have hdiff := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hF hFd hv hu
  change ‖(φ.toFun u y - φ.toFun v y) - (φ.toFun u x - φ.toFun v x)‖ ≤ _
  rw [dist_eq_norm, show (φ.toFun u y - φ.toFun v y) - (φ.toFun u x - φ.toFun v x) =
    F u - F v by unfold F; ring]
  exact hdiff.trans_eq (by ring)

/-- The backward Dyson solution has a bounded continuous phase derivative
which is uniformly Lipschitz in the terminal time. -/
theorem zst_dyson_space {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    (A : VarSupSourceBounds (zstDysonSource D φ) T) :
    let S := I1.dysonSol α f D.Φ φ
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ t ∈ processTimeInterval T, ∀ s ∈ processTimeInterval T, s ≤ t →
        ContDiff ℝ 1 (S t s) ∧ ∀ x, ‖fderiv ℝ (S t s) x‖ ≤ C) ∧
      (∀ u ∈ processTimeInterval T, ∀ v ∈ processTimeInterval T,
        ∀ s ∈ processTimeInterval T, s ≤ u → s ≤ v → ∀ x,
          ‖fderiv ℝ (S u s) x - fderiv ℝ (S v s) x‖ ≤ C * dist u v) := by
  intro S
  let H := zstDysonSource D φ
  let J (t s : ℝ) (x : Phase) := ∫ r in s..t, H t r x
  obtain ⟨B, hB, hb⟩ := φ.bound_spatial_deriv
  obtain ⟨L, hL, hl⟩ := zst_test_lip hf φ
  have hT := hf.hT.le
  let C := (B + A.B * T) + (L + (A.L * T + A.B))
  have hC₁ : B + A.B * T ≤ C := le_add_of_nonneg_right (add_nonneg hL (add_nonneg (mul_nonneg A.hL hT) A.hB))
  have hC₂ : L + (A.L * T + A.B) ≤ C := le_add_of_nonneg_left (add_nonneg hB (mul_nonneg A.hB hT))
  have hJ (t : ℝ) (ht : t ∈ processTimeInterval T)
      (s : ℝ) (hs : s ∈ processTimeInterval T) (hst : s ≤ t) :
      ContDiff ℝ 1 (J t s) ∧ ∀ x, ‖fderiv ℝ (J t s) x‖ ≤ A.B * (t-s) := by
    have hsub : Icc s t ⊆ processTimeInterval T := Icc_subset_Icc hs.1 ht.2
    exact varSup_param_deriv (H t) hst
      ((A.cont t ht).mono (fun _ hr => ⟨hsub hr.1, hr.2⟩))
      (fun r hr => A.cd t ht r (hsub hr)) A.hB
      (fun r hr x => (A.bound t ht r (hsub hr) x).2)
  have heq (t : ℝ) (ht : t ∈ processTimeInterval T)
      (s : ℝ) (hs : s ∈ processTimeInterval T) (hst : s ≤ t) :
      S t s = φ.toFun t - J t s :=
    funext (flat_dysonSol_integral_eq hf h1 hm D.frame φ ht hs hst)
  have hder (t : ℝ) (ht : t ∈ processTimeInterval T)
      (s : ℝ) (hs : s ∈ processTimeInterval T) (hst : s ≤ t) (x : Phase) :
      fderiv ℝ (S t s) x = fderiv ℝ (φ.toFun t) x - fderiv ℝ (J t s) x := by
    rw [heq t ht s hs hst, fderiv_sub ((zst_test_cd hf φ ht).differentiable one_ne_zero x)
      ((hJ t ht s hs hst).1.differentiable one_ne_zero x)]
  have hJlip := varSup_param_lip H A.hB A.hL A.cont A.cd
    (fun t ht r hr z => (A.bound t ht r hr z).2)
    (fun u hu v hv s hs hsu hsv z => (A.inc u hu v hv s hs hsu hsv z).2)
  refine ⟨C, (add_nonneg hB (mul_nonneg A.hB hT)).trans hC₁, ?_, ?_⟩
  · intro t ht s hs hst
    refine ⟨?_, fun x => ?_⟩
    · rw [heq t ht s hs hst]
      exact (zst_test_cd hf φ ht).sub (hJ t ht s hs hst).1
    · rw [hder t ht s hs hst]
      calc
        _ ≤ ‖fderiv ℝ (φ.toFun t) x‖ + ‖fderiv ℝ (J t s) x‖ := norm_sub_le _ _
        _ ≤ B + A.B * (t-s) := add_le_add (hb t ht x) ((hJ t ht s hs hst).2 x)
        _ ≤ B + A.B * T := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (by linarith [ht.2,hs.1]) A.hB)
        _ ≤ C := hC₁
  · intro u hu v hv s hs hsu hsv x
    rw [hder u hu s hs hsu, hder v hv s hs hsv]
    have e : (fderiv ℝ (φ.toFun u) x - fderiv ℝ (J u s) x) -
        (fderiv ℝ (φ.toFun v) x - fderiv ℝ (J v s) x) =
        (fderiv ℝ (φ.toFun u) x - fderiv ℝ (φ.toFun v) x) -
        (fderiv ℝ (J u s) x - fderiv ℝ (J v s) x) := by abel
    rw [e]
    calc
      _ ≤ ‖fderiv ℝ (φ.toFun u) x - fderiv ℝ (φ.toFun v) x‖ +
          ‖fderiv ℝ (J u s) x - fderiv ℝ (J v s) x‖ := norm_sub_le _ _
      _ ≤ L * dist u v + (A.L * T + A.B) * dist u v :=
        add_le_add (hl u hu v hv x) (hJlip u hu v hv s hs hsu hsv x)
      _ ≤ C * dist u v := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right hC₂ dist_nonneg

/-- Pullback by the backward characteristic preserves the uniform spatial derivative
bound and the Lipschitz bound in terminal time. -/
theorem zst_physical_space {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f)
    (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha) (D : LinearisedData α T f)
    (φ : ProcessTest f T) (A : VarSupSourceBounds (zstDysonSource D φ) T) :
    let a := fun (t s : ℝ) (x : Phase) => I1.dysonSol α f D.Φ φ t s (D.Φ 0 s x)
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ t ∈ processTimeInterval T, ∀ s ∈ processTimeInterval T, s ≤ t →
        ContDiff ℝ 1 (a t s) ∧ ∀ x, ‖fderiv ℝ (a t s) x‖ ≤ C) ∧
      (∀ u ∈ processTimeInterval T, ∀ v ∈ processTimeInterval T, ∀ s ∈ processTimeInterval T,
        s ≤ u → s ≤ v → ∀ x, ‖fderiv ℝ (a u s) x - fderiv ℝ (a v s) x‖ ≤ C * dist u v) := by
  let a := fun (t s : ℝ) (x : Phase) => I1.dysonSol α f D.Φ φ t s (D.Φ 0 s x)
  obtain ⟨B, hB, hspace, hterm⟩ := zst_dyson_space hf h1 hm D φ A
  obtain ⟨L, hL, hΦ⟩ := zst_inverse_frame hf (isRieszExponent_of_le_maxSubcriticalAlpha h1 hm) D
  have hder (t : ℝ) (ht : t ∈ processTimeInterval T)
      (s : ℝ) (hs : s ∈ processTimeInterval T) (hst : s ≤ t) (x : Phase) :
      fderiv ℝ (a t s) x =
        (fderiv ℝ (I1.dysonSol α f D.Φ φ t s) (D.Φ 0 s x)).comp (fderiv ℝ (D.Φ 0 s) x) :=
    fderiv_comp x ((hspace t ht s hs hst).1.differentiable (by norm_num) _)
      ((hΦ s hs).1.differentiable (by norm_num) _)
  refine ⟨B * L, mul_nonneg hB hL, ?_, ?_⟩
  · intro t ht s hs hst
    refine ⟨(hspace t ht s hs hst).1.comp (hΦ s hs).1, fun x => ?_⟩
    change ‖fderiv ℝ (a t s) x‖ ≤ B * L
    rw [hder t ht s hs hst x]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ((hspace t ht s hs hst).2 (D.Φ 0 s x)) ((hΦ s hs).2 x)
        (norm_nonneg _) hB)
  · intro u hu v hv s hs hsu hsv x
    change ‖fderiv ℝ (a u s) x - fderiv ℝ (a v s) x‖ ≤ B * L * dist u v
    rw [hder u hu s hs hsu x, hder v hv s hs hsv x, ← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc
      _ ≤ (B * dist u v) * L :=
        mul_le_mul (hterm u hu v hv s hs hsu hsv (D.Φ 0 s x)) ((hΦ s hs).2 x)
          (norm_nonneg _) (mul_nonneg hB dist_nonneg)
      _ = _ := by ring


#print axioms zst_test_cd
#print axioms zst_test_lip
#print axioms zst_inverse_frame
#print axioms zst_dyson_space
#print axioms zst_physical_space

end RieszChaos.ProofsB

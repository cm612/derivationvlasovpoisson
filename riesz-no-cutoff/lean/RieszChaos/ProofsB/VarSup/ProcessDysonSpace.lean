module

public import RieszChaos.ProofsB.VarSup.ProcessGenBounds
public import RieszChaos.ProofsB.VarSup.ProcessParamLip

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

/-- The backward Dyson solution has a bounded continuous phase derivative
which is uniformly Lipschitz in the terminal time. -/
theorem varSup_dyson_space {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    (A : VarSupSourceBounds (varSupDysonSource D φ) T) :
    let S := dysonSol α f D.Φ φ
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ t ∈ processTimeInterval T, ∀ s ∈ processTimeInterval T, s ≤ t →
        ContDiff ℝ 1 (S t s) ∧ ∀ x, ‖fderiv ℝ (S t s) x‖ ≤ C) ∧
      (∀ u ∈ processTimeInterval T, ∀ v ∈ processTimeInterval T,
        ∀ s ∈ processTimeInterval T, s ≤ u → s ≤ v → ∀ x,
          ‖fderiv ℝ (S u s) x - fderiv ℝ (S v s) x‖ ≤ C * dist u v) := by
  intro S
  let H := varSupDysonSource D φ
  let J (t s : ℝ) (x : Phase) := ∫ r in s..t, H t r x
  obtain ⟨B, hB, hb⟩ := φ.bound_spatial_deriv
  obtain ⟨L, hL, hl⟩ := varSup_test_lip hf φ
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
    funext (dysonSol_integral_eq hf h1 hm D.frame φ ht hs hst)
  have hder (t : ℝ) (ht : t ∈ processTimeInterval T)
      (s : ℝ) (hs : s ∈ processTimeInterval T) (hst : s ≤ t) (x : Phase) :
      fderiv ℝ (S t s) x = fderiv ℝ (φ.toFun t) x - fderiv ℝ (J t s) x := by
    rw [heq t ht s hs hst, fderiv_sub ((varSup_test_cd hf φ ht).differentiable one_ne_zero x)
      ((hJ t ht s hs hst).1.differentiable one_ne_zero x)]
  have hJlip := varSup_param_lip H A.hB A.hL A.cont A.cd
    (fun t ht r hr z => (A.bound t ht r hr z).2)
    (fun u hu v hv s hs hsu hsv z => (A.inc u hu v hv s hs hsu hsv z).2)
  refine ⟨C, (add_nonneg hB (mul_nonneg A.hB hT)).trans hC₁, ?_, ?_⟩
  · intro t ht s hs hst
    refine ⟨?_, fun x => ?_⟩
    · rw [heq t ht s hs hst]
      exact (varSup_test_cd hf φ ht).sub (hJ t ht s hs hst).1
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

end RieszChaos.ProofsB

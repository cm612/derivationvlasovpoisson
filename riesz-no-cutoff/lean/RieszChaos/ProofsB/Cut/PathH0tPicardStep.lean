module

public import RieszChaos.ProofsB.Cut.PathH0tUpdate

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A force with bounded first derivative propagates a unit-window
linear growth and jet bound through the finite particle sum and update. -/
theorem cut_path_picard_step {ι : Type} (S : Finset ι) (c : ℝ)
    (F : Phase → Pos) (hF : ContDiff ℝ 1 F)
    {K : ℝ} (hK : 0 ≤ K) (hF₁ : ∀ r, ‖F r‖ ≤ K ∧ ‖fderiv ℝ F r‖ ≤ K)
    (P : ℝ × E → Phase) (R : ι → ℝ × E → Phase)
    (hP : ContDiff ℝ 1 P) (hR : ∀ a, ContDiff ℝ 1 (R a))
    (z : E → Phase) (hz : ContDiff ℝ 1 z)
    (W : E → ℝ) (hW : ∀ x, 1 ≤ W x)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hz₀ : ∀ x, ‖z x‖ ≤ L*W x) (hz₁ : ∀ x, ‖fderiv ℝ z x‖ ≤ L*W x)
    (hP₁ : ∀ t ∈ Icc 0 1, ∀ x, ‖fderiv ℝ (fun y => P (t,y)) x‖ ≤ M*W x)
    (hR₁ : ∀ a, ∀ t ∈ Icc 0 1, ∀ x, ‖fderiv ℝ (fun y => R a (t,y)) x‖ ≤ M*W x) :
    let U (p : ℝ × E) := integralUpdate
      (fun t => c • ∑ a ∈ S, F (P (t,p.2) - R a (t,p.2))) (z p.2) p.1
    ∃ B ≥ 0, ∀ t ∈ Icc 0 1, ∀ x, ‖U (t,x)‖ ≤ B*W x ∧
      ‖fderiv ℝ U (t,x)‖ ≤ B*W x := by
  intro U
  let g (t : ℝ) (a : ι) (x : E) := F (P (t,x) - R a (t,x))
  let f (t : ℝ) (x : E) := c • ∑ a ∈ S, g t a x
  let A := |c| * (S.card:ℝ) * K
  let D := A * (2*M)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hcd : ContDiff ℝ 1 (Function.uncurry f) := by
    unfold f g Function.uncurry
    exact (contDiff_const (c := c)).smul (ContDiff.sum fun a _ => hF.comp (hP.sub (hR a)))
  have hg₁ (a : ι) (t) (ht : t ∈ Icc 0 1) (x : E) :
      ‖fderiv ℝ (g t a) x‖ ≤ K*(2*M*W x) := by
    let p (y : E) := P (t,y)
    let r (y : E) := R a (t,y)
    have hp := (hP.comp (contDiff_const (c := t) |>.prodMk contDiff_id)).differentiable (by norm_num) x
    have hr := ((hR a).comp (contDiff_const (c := t) |>.prodMk contDiff_id)).differentiable (by norm_num) x
    have hd := (((hF.differentiable (by norm_num)) (p x - r x)).hasFDerivAt.comp x
      (hp.hasFDerivAt.sub hr.hasFDerivAt)).fderiv
    change fderiv ℝ (g t a) x = _ at hd
    rw [hd]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul (hF₁ _).2 ?_ (norm_nonneg _) hK
    exact (norm_sub_le _ _).trans ((add_le_add (hP₁ t ht x) (hR₁ a t ht x)).trans_eq (by ring))
  have hf₀ (t) (x : E) : ‖f t x‖ ≤ A := by
    unfold f A
    rw [norm_smul,Real.norm_eq_abs,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
    exact (norm_sum_le _ _).trans (by simpa only [Finset.sum_const,sq, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := S) (fun a _ => (hF₁ (P (t,x) - R a (t,x))).1)))
  have hf₁ (t) (ht : t ∈ Icc 0 1) (x : E) : ‖fderiv ℝ (f t) x‖ ≤ D*W x := by
    have hg (a) : DifferentiableAt ℝ (g t a) x := by
      have h := (hF.comp (hP.sub (hR a))).comp (contDiff_const (c := t) |>.prodMk contDiff_id)
      exact h.differentiable (by norm_num) x
    have hsum := HasFDerivAt.sum (u := S) fun a _ => (hg a).hasFDerivAt
    have he : (f t) = c • ∑ a ∈ S, g t a := by
      funext y
      simp [f, Finset.sum_apply]
    rw [he]
    have hD' := hsum.const_smul c
    rw [hD'.fderiv, norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ |c| * ∑ a ∈ S, ‖fderiv ℝ (g t a) x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg c)
      _ ≤ |c| * ∑ _a ∈ S, K*(2*M*W x) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hg₁ a t ht x) (abs_nonneg c)
      _ = D*W x := by simp only [Finset.sum_const,nsmul_eq_mul]; unfold D A; ring
  refine ⟨3*L+A+D,by positivity,fun t ht x => ?_⟩
  have hw : 0 ≤ W x := zero_le_one.trans (hW x)
  obtain ⟨hv,hj⟩ := cut_path_update_jet f z hcd hz ht x
    (mul_nonneg hA hw) (mul_nonneg hD hw) (mul_nonneg hL hw) (mul_nonneg hL hw)
    (fun r _ => (hf₀ r x).trans (le_mul_of_one_le_right hA (hW x)))
    (fun r hr => hf₁ r ⟨hr.1,hr.2.trans ht.2⟩ x) (hz₀ x) (hz₁ x)
  exact ⟨hv.trans (by nlinarith only [mul_nonneg hL hw,mul_nonneg hD hw]),hj.trans_eq (by ring)⟩

end RieszChaos.ProofsB

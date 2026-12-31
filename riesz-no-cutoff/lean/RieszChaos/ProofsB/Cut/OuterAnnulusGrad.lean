module

public import RieszChaos.ProofsB.Cut.OuterAnnulusDerivative
public import RieszChaos.ProofsB.VarSup.ProcessGradFlow
public import RieszChaos.ProofsB.VarSup.ProcessGradNumeric
public import RieszChaos.ProofsB.VarSup.ProcessGradDeriv

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs

private theorem cut_outer_annulus_inner_bound {a b : Pos} {A B : ℝ}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖inner ℝ a b‖ ≤ A * B :=
  (norm_inner_le_norm _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

private theorem cut_outer_annulus_op_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : V →L[ℝ] Pos} {w : V} {A B : ℝ}
    (ha : ‖D‖ ≤ A) (hb : ‖w‖ ≤ B) : ‖D w‖ ≤ A * B :=
  (D.le_opNorm w).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

set_option maxHeartbeats 700000 in
theorem cut_outer_annulus_grad_point {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    (hα : IsRieszExponent α) (hα₂ : α ≤ 2) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ) :
    ∃ H > 0, ∃ C ≥ 0, ∀ a₀ r h s : ℝ, 0 < a₀ → a₀ ≤ r → r ≤ 2*a₀ →
      r ≤ h → h ≤ H → s ∈ Icc 0 T → ∀ x y : Phase, ∀ u ∈ Ioc 0 h, ∀ v : Pos,
      ‖mshDv T h (bKernel (cut_annulus_pair α χ a₀ r f)) Φ s (x,y) u ((0,v),0)‖ ≤
        varSupGradBound α C r Φ s x y u*‖v‖ := by
  have ha0 : 0 < α := zero_lt_one.trans hα.one_lt
  obtain ⟨H, hH, hflow⟩ := varSup_grad_flow hf hΦ
  obtain ⟨A, hA, hscore⟩ := pr_score_bound hf.toC2
  obtain ⟨B, hB, hLip⟩ := hf.score_boundedLipschitz.lipschitz
  obtain ⟨K,hK,HK⟩ := cut_outer_annulus_jet ha0.le hχ 1
  obtain ⟨ρ,hρ,Hρ⟩ := exists_spatialDensity_bound hf.toC2
  have hρ' : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
      Integrable (spatialDensity ((fun _ : ℕ => f) N) t) ∧
      ∀ x, ‖spatialDensity ((fun _ : ℕ => f) N) t x‖ ≤ ρ := by
    intro N _ t ht
    have hI := hf.classical.integrable t ht
    rw [Measure.volume_eq_prod] at hI
    exact ⟨hI.integral_prod_left,Hρ t ht⟩
  obtain ⟨E,hE,HE⟩ := cut_annulus_field_jets ha0.le hρ hρ' hχ
  let D : ℝ := 2*B
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let C := 2*D*K+4*A*K+2*D*E+2*A*E
  refine ⟨min H 1,lt_min hH zero_lt_one,C,by dsimp [C]; positivity,?_⟩
  intro a₀ r h s hapos har hra hrh hh hs x y u hu v
  have hr : 0 < r := hapos.trans_le har
  have huH := hu.2.trans (hh.trans (min_le_left H 1))
  have hu1 := hu.2.trans (hh.trans (min_le_right H 1))
  have hh0 := hr.trans_le hrh
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have ht : s + u ∈ profileTimeInterval T := ⟨by linarith [hs.1, hu.1], by linarith [hs.2]⟩
  let a := Φ (s + u) s x
  let b := Φ (s + u) s y
  let w := fderiv ℝ (Φ (s + u) s) x (0, v)
  let I := ({z : Phase | ‖position (Φ (s+u) s x) - position (Φ (s+u) s z)‖ ≤ 2*r} :
    Set Phase).indicator (fun _ => (1 : ℝ)) y
  have hI : 0 ≤ I := indicator_nonneg (fun _ _ => zero_le_one) _
  have hIi : (if ‖a.1 - b.1‖ ≤ 2 * r then (1 : ℝ) else 0) = I := by
    by_cases hmem : ‖a.1 - b.1‖ ≤ 2 * r
    · rw [ite_eq_left hmem]
      exact (indicator_of_mem (show y ∈ {z : Phase | ‖position (Φ (s+u) s x) -
        position (Φ (s+u) s z)‖ ≤ 2*r} from hmem) (fun _ => (1 : ℝ))).symm
    · rw [ite_eq_right hmem]
      exact (indicator_of_notMem (show y ∉ {z : Phase | ‖position (Φ (s+u) s x) -
        position (Φ (s+u) s z)‖ ≤ 2*r} from hmem) (fun _ => (1 : ℝ))).symm
  obtain ⟨hw, hwp⟩ := hflow s hs u hu.1 huH x v
  change ‖w‖ ≤ _ at hw
  change ‖w.1‖ ≤ _ at hwp
  let S := velocityScore f (s+u)
  let k := cut_annulus α χ a₀ r
  let e := cut_annulus_field α χ a₀ r f (s+u)
  have hdS : ‖fderiv ℝ S a‖ ≤ D :=
    rk_velocityScore_fderiv_bound (hLip (s+u) ht) hB a
  have hSab : ‖S a - S b‖ ≤ A + A :=
    (norm_sub_le _ _).trans (add_le_add (hscore _ ht _) (hscore _ ht _))
  have hkdiff : Differentiable ℝ k :=
    (cut_annulus_smooth hχ hapos har).differentiable (by simp)
  obtain ⟨hed,hF⟩ := HE 1 le_rfl a₀ r hapos har hra (s+u) ht
  have hediff : Differentiable ℝ e := hed.differentiable (by norm_num)
  have hks : ‖k (a.1-b.1)‖ ≤ K * r ^ (-α) * I := by
    have hk := HK a₀ r hapos har hra 0 (by omega) (a.1-b.1)
    simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero,hIi] using hk
  have hdk : ‖fderiv ℝ k (a.1-b.1)‖ ≤ K * r ^ (-1-α) * I := by
    have hk := HK a₀ r hapos har hra 1 le_rfl (a.1-b.1)
    simpa only [norm_iteratedFDeriv_one,Nat.cast_one,show -α-1 = -1-α by ring,hIi] using hk
  have hfield (x : Pos) : ‖e x‖ ≤ E*r^(3-α) := by
    have he := hF 0 (by omega) x
    simp only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hapos.le har (by linarith)) hE)
  have hebound (x : Pos) : ‖fderiv ℝ e x‖ ≤ E*r^(2-α) := by
    have he := hF 1 (by omega) x
    simp only [norm_iteratedFDeriv_one,Nat.cast_one,show 3-α-1=2-α by ring] at he
    exact he.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hapos.le har (by linarith)) hE)
  have hcoef : ‖1 - u / h‖ ≤ 1 := by
    have hlo := div_nonneg hu.1.le hh0.le
    have hhi := (div_le_one hh0).mpr hu.2
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hhi)]
    linarith
  simp only [mshDv, micClamp_of_mem hs', micClamp_of_mem ht, map_zero]
  change ‖(1-u/h) * fderiv ℝ (Function.uncurry (bKernel (cut_annulus_pair α χ a₀ r f) (s+u)))
    (a,b) (w,0)‖ ≤ _
  rw [cut_outer_annulus_derivative hf hapos har ht hkdiff hediff a b w, norm_mul]
  let p := inner ℝ (fderiv ℝ S a w) (k (a.1-b.1))
  let q := inner ℝ (S a - S b) (fderiv ℝ k (a.1-b.1) w.1)
  let l := inner ℝ (fderiv ℝ S a w) (e a.1)
  let m := inner ℝ (S a) (fderiv ℝ e a.1 w.1)
  change ‖1-u/h‖ * ‖(p + q) - (l + m)‖ ≤ _
  calc
    _ ≤ ‖(p + q) - (l + m)‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef (norm_nonneg ((p+q)-(l+m)))
    _ ≤ (‖p‖ + ‖q‖) + (‖l‖ + ‖m‖) :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ ((D * (2 * ‖v‖)) * (K * r ^ (-α) * I) +
        (A + A) * (K * r ^ (-1-α) * I * (2 * u * ‖v‖))) +
        ((D * (2 * ‖v‖)) * (E * r ^ (3-α)) + A * (E * r ^ (2-α) * (2 * u * ‖v‖))) :=
      add_le_add
        (add_le_add (cut_outer_annulus_inner_bound (cut_outer_annulus_op_bound hdS hw) hks)
          (cut_outer_annulus_inner_bound hSab (cut_outer_annulus_op_bound hdk hwp)))
        (add_le_add (cut_outer_annulus_inner_bound (cut_outer_annulus_op_bound hdS hw) (hfield _))
          (cut_outer_annulus_inner_bound (hscore _ ht _) (cut_outer_annulus_op_bound (hebound _) hwp)))
    _ ≤ _ := varSup_grad_numeric hr hu.1.le hA hD hK hE hE hK hI (norm_nonneg v)

end RieszChaos.ProofsB

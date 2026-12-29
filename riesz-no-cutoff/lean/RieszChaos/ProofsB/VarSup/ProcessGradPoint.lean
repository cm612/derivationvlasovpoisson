module

public import RieszChaos.ProofsB.VarSup.ProcessGradKernel
public import RieszChaos.ProofsB.VarSup.ProcessGradFlow
public import RieszChaos.ProofsB.VarSup.ProcessGradField
public import RieszChaos.ProofsB.VarSup.ProcessGradDeriv
public import RieszChaos.ProofsB.VarSup.ProcessGradNumeric
public import RieszChaos.ProofsB.VarSup.ProcessGradFormula
public import RieszChaos.ProofsB.ShlCentre

/-! # Pointwise derivative bound for the shell (TeX 860–878) -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set RieszChaos.Proofs

private theorem varSup_grad_inner_bound {a b : Pos} {A B : ℝ}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖inner ℝ a b‖ ≤ A * B :=
  (norm_inner_le_norm _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

private theorem varSup_grad_op_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : V →L[ℝ] Pos} {w : V} {A B : ℝ}
    (ha : ‖D‖ ≤ A) (hb : ‖w‖ ≤ B) : ‖D w‖ ≤ A * B :=
  (D.le_opNorm w).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem varSup_grad_point {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ) :
    VarSupGradPoint α T χ f Φ := by
  have ha0 : 0 < α := zero_lt_one.trans hα.one_lt
  obtain ⟨H, hH, hflow⟩ := varSup_grad_flow hf hΦ
  obtain ⟨A, hA, hscore⟩ := pr_score_bound hf.toC2
  obtain ⟨B, hB, hLip⟩ := hf.score_boundedLipschitz.lipschitz
  obtain ⟨K, hK, hkernel⟩ := varSup_grad_kernel hα hχ
  obtain ⟨E, hE, hfield⟩ := shl_centre_field_le ha0 hf hχ
  obtain ⟨F, hF, hfieldDeriv⟩ := varSup_grad_field hf hα hχ ⟨K, hK, hkernel⟩
  let D : ℝ := 2 * B
  let L : ℝ := (2 : ℝ) ^ α
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let C := 2 * D * L + 4 * A * K + 2 * D * E + 2 * A * F
  refine ⟨min H 1, lt_min hH zero_lt_one, C, by dsimp [C]; positivity, ?_⟩
  intro r h s hr hrh hh hs x y u hu v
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
  obtain ⟨hkdiff, hkbound⟩ := hkernel r hr
  obtain ⟨hediff, hebound⟩ := hfieldDeriv r hr (s+u) ht
  let S := velocityScore f (s+u)
  let k := shellRieszKernel α χ r
  let e := shellRieszField α χ r f (s+u)
  have hdS : ‖fderiv ℝ S a‖ ≤ D :=
    rk_velocityScore_fderiv_bound (hLip (s+u) ht) hB a
  have hSab : ‖S a - S b‖ ≤ A + A :=
    (norm_sub_le _ _).trans (add_le_add (hscore _ ht _) (hscore _ ht _))
  have hks : ‖k (a.1-b.1)‖ ≤ L * r ^ (-α) * I := by
    have h := shl_shell_kernel_le ha0 hχ hr (a.1-b.1)
    by_cases hmem : ‖a.1-b.1‖ ≤ 2*r
    · simpa only [L, ← hIi, ite_eq_left hmem, mul_one] using h
    · simpa only [← hIi, ite_eq_right hmem, mul_zero] using h
  have hdk : ‖fderiv ℝ k (a.1-b.1)‖ ≤ K * r ^ (-1-α) * I := by
    simpa only [hIi] using hkbound (a.1-b.1)
  have hcoef : ‖1 - u / h‖ ≤ 1 := by
    have hlo := div_nonneg hu.1.le hh0.le
    have hhi := (div_le_one hh0).mpr hu.2
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hhi)]
    linarith
  simp only [mshDv, micClamp_of_mem hs', micClamp_of_mem ht, map_zero]
  change ‖(1-u/h) * fderiv ℝ (Function.uncurry (shellSymmetrisedKernel α χ r f (s+u)))
    (a,b) (w,0)‖ ≤ _
  rw [varSup_grad_formula hf ht hkdiff hediff a b w, norm_mul]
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
    _ ≤ ((D * (2 * ‖v‖)) * (L * r ^ (-α) * I) +
        (A + A) * (K * r ^ (-1-α) * I * (2 * u * ‖v‖))) +
        ((D * (2 * ‖v‖)) * (E * r ^ (3-α)) + A * (F * r ^ (2-α) * (2 * u * ‖v‖))) :=
      add_le_add
        (add_le_add (varSup_grad_inner_bound (varSup_grad_op_bound hdS hw) hks)
          (varSup_grad_inner_bound hSab (varSup_grad_op_bound hdk hwp)))
        (add_le_add (varSup_grad_inner_bound (varSup_grad_op_bound hdS hw) (hfield r hr _ ht _))
          (varSup_grad_inner_bound (hscore _ ht _) (varSup_grad_op_bound (hebound _) hwp)))
    _ ≤ _ := varSup_grad_numeric hr hu.1.le hA hD hK hE hF hL hI (norm_nonneg v)

end RieszChaos.ProofsB

module

public import RieszChaos.ProofsB.Cut.AnnulusField
public import RieszChaos.ProofsB.ShlPointB

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs
open scoped InnerProductSpace

/-- The annulus, measured at its outer radius, has a uniform supported
jet bound over all ratios in `[1,2]`. -/
theorem cut_outer_annulus_jet {α : ℝ} (hα : 0 ≤ α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (n : ℕ) :
    ∃ C ≥ 0, ∀ a r : ℝ, 0 < a → a ≤ r → r ≤ 2*a → ∀ j ≤ n, ∀ x : Pos,
      ‖iteratedFDeriv ℝ j (cut_annulus α χ a r) x‖ ≤
        C * r^(-α-(j:ℝ)) * (if ‖x‖ ≤ 2*r then 1 else 0) := by
  obtain ⟨C,hC,H⟩ := cut_annulus_jets hα hχ n
  refine ⟨C*(2:ℝ)^(α+n),by positivity,?_⟩
  intro a r ha har hra j hj x
  have hr : 0 < r := ha.trans_le har
  have hJ : (j:ℝ) ≤ n := by exact_mod_cast hj
  have he : -α-(j:ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hpow : a^(-α-(j:ℝ)) ≤ (2:ℝ)^(α+n)*r^(-α-(j:ℝ)) := by
    calc
      _ ≤ (r/2)^(-α-(j:ℝ)) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith only [hra]) he
      _ = (2:ℝ)^(α+(j:ℝ))*r^(-α-(j:ℝ)) := by
        rw [Real.div_rpow hr.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
          show -(-α-(j:ℝ))=α+j by ring,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hJ])) (by positivity)
  refine (H a r ha har hra j hj x).trans ?_
  by_cases hx : a ≤ ‖x‖ ∧ ‖x‖ ≤ 2*r
  · rw [ite_eq_left hx,ite_eq_left hx.2,mul_one,mul_one,mul_assoc]
    exact mul_le_mul_of_nonneg_left hpow hC
  · rw [ite_eq_right hx,mul_zero]
    split <;> positivity

theorem cut_outer_annulus_antisymm {α a r : ℝ} {χ : ℝ → ℝ}
    (ha : 0 < a) (har : a ≤ r) (x : Pos) :
    cut_annulus α χ a r (-x) = -cut_annulus α χ a r x := by
  simp only [cut_annulus_profile ha har,norm_neg,rieszKernel_neg,smul_neg]

theorem cut_outer_annulus_expand {α a r : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (ha : 0 < a) (har : a ≤ r) (t : ℝ) (z w : Phase) :
    bKernel (cut_annulus_pair α χ a r f) t z w =
      ⟪velocityScore f t z-velocityScore f t w,
        cut_annulus α χ a r (position z-position w)⟫_ℝ -
      ⟪velocityScore f t z,cut_annulus_field α χ a r f t (position z)⟫_ℝ -
      ⟪velocityScore f t w,cut_annulus_field α χ a r f t (position w)⟫_ℝ := by
  unfold bKernel symmetrisedKernel transposedKernel cut_annulus_pair
  rw [← neg_sub (position z) (position w),cut_outer_annulus_antisymm ha har]
  simp only [inner_sub_right,inner_sub_left,inner_neg_right]
  ring

/-- Both ordinary pointwise estimates follow from common supported
annulus jets and the centred field. -/
theorem cut_outer_annulus_point {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hα₂ : α ≤ 2) (hf : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C ≥ 0, ∀ a r : ℝ, 0 < a → a ≤ r → r ≤ 2*a → ∀ t ∈ profileTimeInterval T,
      ∀ z w : Phase,
      let I := if ‖position z-position w‖ ≤ 2*r then (1:ℝ) else 0
      let Q := bKernel (cut_annulus_pair α χ a r f) t z w
      ‖Q‖ ≤ C*r^(-α)*I+C*r^(3-α) ∧
      ‖Q‖ ≤ C*(‖position z-position w‖+‖velocity z-velocity w‖)*r^(-α)*I+C*r^(3-α) := by
  obtain ⟨B,hB,L,hL,hS,hS'⟩ := shl_score_facts hf
  obtain ⟨ρ,hρ,Hρ⟩ := exists_spatialDensity_bound hf.toC2
  have hρ' : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
      Integrable (spatialDensity ((fun _ : ℕ => f) N) t) ∧
      ∀ x, ‖spatialDensity ((fun _ : ℕ => f) N) t x‖ ≤ ρ := by
    intro N _ t ht
    have hI := hf.classical.integrable t ht
    rw [Measure.volume_eq_prod] at hI
    exact ⟨hI.integral_prod_left,Hρ t ht⟩
  have hp : 0 ≤ α := zero_le_one.trans hα.one_lt.le
  obtain ⟨E,hE,HE⟩ := cut_annulus_field_jets hp hρ hρ' hχ
  obtain ⟨K,hK,HK⟩ := cut_outer_annulus_jet hp hχ 0
  let C := 2*B*K+L*K+2*B*E
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro a r ha har hra t ht z w I Q
  have hr : 0 < r := ha.trans_le har
  have hI : 0 ≤ I := by dsimp [I]; split_ifs <;> norm_num
  have hd : 0 ≤ ‖position z-position w‖+‖velocity z-velocity w‖ := by positivity
  let S := velocityScore f t
  let F := cut_annulus_field α χ a r f t
  let k := cut_annulus α χ a r
  have hker : ‖k (position z-position w)‖ ≤ K*r^(-α)*I := by
    have hk := HK a r ha har hra 0 le_rfl (position z-position w)
    simpa only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero] using hk
  have hfield (x : Pos) : ‖F x‖ ≤ E*r^(3-α) := by
    have he := (HE 1 le_rfl a r ha har hra t ht).2 0 (by omega) x
    simp only [norm_iteratedFDeriv_zero,Nat.cast_zero,sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le har (by linarith)) hE)
  have hscore (x : Phase) : ‖S x‖ ≤ B := hS t ht x
  have hdiff₀ : ‖S z-S w‖ ≤ 2*B :=
    (norm_sub_le _ _).trans ((add_le_add (hscore z) (hscore w)).trans_eq (by ring))
  have hdiff₁ : ‖S z-S w‖ ≤ L*(‖position z-position w‖+‖velocity z-velocity w‖) :=
    (hS' t ht z w).trans (mul_le_mul_of_nonneg_left (shl_phaseDist_le z w) hL)
  have hb (A : ℝ) (hA : 0 ≤ A) (hdiff : ‖S z-S w‖ ≤ A) :
      ‖Q‖ ≤ A*(K*r^(-α)*I)+2*B*(E*r^(3-α)) := by
    have hmain := (norm_inner_le_norm (𝕜 := ℝ) (S z-S w) (k (position z-position w))).trans
      (mul_le_mul hdiff hker (norm_nonneg _) hA)
    have hside (x : Phase) := (norm_inner_le_norm (𝕜 := ℝ) (S x) (F (position x))).trans
      (mul_le_mul (hscore x) (hfield (position x)) (norm_nonneg _) hB)
    unfold Q
    rw [cut_outer_annulus_expand ha har]
    change ‖⟪S z-S w,k (position z-position w)⟫_ℝ -
      ⟪S z,F (position z)⟫_ℝ - ⟪S w,F (position w)⟫_ℝ‖ ≤ _
    exact ((norm_sub_le _ _).trans (add_le_add
      (norm_sub_le (⟪S z-S w,k (position z-position w)⟫_ℝ) (⟪S z,F (position z)⟫_ℝ)) le_rfl)).trans
      ((add_le_add (add_le_add hmain (hside z)) (hside w)).trans_eq (by ring))
  have hC₀ : 2*B*K ≤ C := by
    dsimp [C]
    linarith only [mul_nonneg hL hK,mul_nonneg (mul_nonneg two_pos.le hB) hE]
  have hC₁ : L*K ≤ C := by
    dsimp [C]
    linarith only [mul_nonneg (mul_nonneg two_pos.le hB) hK,mul_nonneg (mul_nonneg two_pos.le hB) hE]
  have hC₂ : 2*B*E ≤ C := by
    dsimp [C]
    linarith only [mul_nonneg (mul_nonneg two_pos.le hB) hK,mul_nonneg hL hK]
  refine ⟨(hb _ (by positivity) hdiff₀).trans ?_,(hb _ (mul_nonneg hL hd) hdiff₁).trans ?_⟩
  · have hlocal := mul_le_mul_of_nonneg_right hC₀ (mul_nonneg (Real.rpow_nonneg hr.le (-α)) hI)
    have hmean := mul_le_mul_of_nonneg_right hC₂ (Real.rpow_nonneg hr.le (3-α))
    nlinarith only [hlocal,hmean]
  · have hlocal := mul_le_mul_of_nonneg_right hC₁
      (mul_nonneg (mul_nonneg hd (Real.rpow_nonneg hr.le (-α))) hI)
    have hmean := mul_le_mul_of_nonneg_right hC₂ (Real.rpow_nonneg hr.le (3-α))
    nlinarith only [hlocal,hmean]

end RieszChaos.ProofsB

module

public import RieszChaos.ProofsB.InfoGram.EncounterModel
public import RieszChaos.Proofs.TbVol

/-! # A measurable transverse direction close to the coordinate axis -/

@[expose] public section
namespace RieszChaos
open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

noncomputable def infoGram_transverse (e₁ w : Pos) : Pos :=
  let u := e₁-(⟪e₁,w⟫_ℝ / ‖w‖^2) • w
  ‖u‖⁻¹ • u

/-- A relative velocity nearly orthogonal to the oscillation direction
admits the required measurable unit normal, within 1/4 of the axis. -/
theorem infoGram_transverse_properties (e₁ w : Pos) (he₁ : ‖e₁‖ = 1)
    (hw : 0 < ‖w‖) (hsmall : |⟪e₁,w⟫_ℝ| ≤ ‖w‖/8) :
    ‖infoGram_transverse e₁ w‖ = 1 ∧ ⟪infoGram_transverse e₁ w,w⟫_ℝ = 0 ∧
      3/4 ≤ ⟪e₁,infoGram_transverse e₁ w⟫_ℝ := by
  let a := ⟪e₁,w⟫_ℝ / ‖w‖^2
  let u := e₁-a • w
  have hclose : ‖u-e₁‖ ≤ 1/8 := by
    rw [show u-e₁ = -(a • w) by dsimp [u]; abel,norm_neg,norm_smul,Real.norm_eq_abs]
    dsimp [a]
    rw [abs_div,abs_of_pos (sq_pos_of_pos hw)]
    calc
      _ ≤ (‖w‖/8)/‖w‖^2*‖w‖ := by
        apply mul_le_mul_of_nonneg_right _ hw.le
        exact div_le_div_of_nonneg_right hsmall (sq_nonneg _)
      _ = _ := by field_simp
  have huu : |‖u‖-1| ≤ 1/8 := by
    simpa only [he₁] using (abs_norm_sub_norm_le u e₁).trans hclose
  have hu : 0 < ‖u‖ := by linarith [(abs_le.mp huu).1]
  let e := ‖u‖⁻¹ • u
  change ‖e‖ = 1 ∧ ⟪e,w⟫_ℝ = 0 ∧ 3/4 ≤ ⟪e₁,e⟫_ℝ
  have hunit : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu),inv_mul_cancel₀ hu.ne']
  have hort : ⟪u,w⟫_ℝ = 0 := by
    dsimp only [u,a]
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hed : ‖e-u‖ ≤ 1/8 := by
    rw [show e-u = (‖u‖⁻¹-1) • u by rw [sub_smul,one_smul]]
    rw [norm_smul,Real.norm_eq_abs,
      show |‖u‖⁻¹-1| * ‖u‖ = |(‖u‖⁻¹-1)*‖u‖| by rw [abs_mul,abs_of_pos hu]]
    rw [sub_mul,inv_mul_cancel₀ hu.ne',one_mul,abs_sub_comm]
    exact huu
  have hel : ‖e-e₁‖ ≤ 1/4 := by
    rw [show e-e₁ = (e-u)+(u-e₁) by abel]
    exact (norm_add_le _ _).trans (by linarith)
  refine ⟨hunit, by rw [show e = ‖u‖⁻¹ • u from rfl,real_inner_smul_left,hort,mul_zero],?_⟩
  have hh := norm_inner_le_norm (𝕜:=ℝ) e₁ (e-e₁)
  rw [he₁,one_mul,inner_sub_right, real_inner_self_eq_norm_sq,he₁,one_pow,Real.norm_eq_abs] at hh
  linarith [(abs_le.mp (hh.trans hel)).1]

theorem infoGram_transverse_measurable (e₁ : Pos) :
    Measurable (infoGram_transverse e₁) := by
  have hi : Continuous (fun w : Pos => ⟪e₁,w⟫_ℝ) := continuous_const.inner continuous_id
  have hp : Continuous (fun w : Pos => ‖w‖^2) := continuous_norm.pow _
  have hq : Measurable (fun w : Pos => ⟪e₁,w⟫_ℝ / ‖w‖^2) := hi.measurable.div hp.measurable
  have hu : Measurable (fun w : Pos => e₁-(⟪e₁,w⟫_ℝ / ‖w‖^2) • w) :=
    measurable_const.sub (hq.smul measurable_id)
  exact hu.norm.inv.smul hu

end RieszChaos

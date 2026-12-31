module

public import RieszChaos.ProofsB.Cut.DefectDensity
public import RieszChaos.ProofsB.Cut.DefectWeighted

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- The velocity derivatives of the shift, divided by (N), enter
the defect only through a two-mark first moment. -/
noncomputable def cut_defect_shift_weight (N : ℕ) (A : Phase → Phase → Pos)
    (z u : Phase) : ℝ :=
  (N:ℝ)⁻¹ * (‖fderiv ℝ (fun v : Pos => A (z.1,v) u) z.2‖ +
    ‖fderiv ℝ (fun v : Pos => A z (u.1,v)) u.2‖)

private theorem cut_defect_add {N : ℕ} {f : ℝ → Phase → ℝ} {s : ℝ}
    {P Q : Config N → ℝ} {A B : ℝ}
    (hP : Integrable P (productLaw f s N) ∧ configL1Norm f s P ≤ A)
    (hQ : Integrable Q (productLaw f s N) ∧ configL1Norm f s Q ≤ B) :
    Integrable (fun Z => P Z + Q Z) (productLaw f s N) ∧
      configL1Norm f s (fun Z => P Z + Q Z) ≤ A+B := by
  refine ⟨hP.1.add hQ.1,?_⟩
  unfold configL1Norm
  refine (integral_mono (hP.1.add hQ.1).abs (hP.1.abs.add hQ.1.abs)
    (fun Z => abs_add_le _ _)).trans ?_
  change (∫ Z, |P Z| + |Q Z| ∂productLaw f s N) ≤ _
  rw [integral_add hP.1.abs hQ.1.abs]
  exact add_le_add hP.2 hQ.2

set_option maxHeartbeats 690000 in
/-- Exact change of field in the shifted midpoint residual. Both mark
gradients keep their uniform first rows under the shifted evaluation. -/
theorem cut_defect_residual_bound {N : ℕ} (hN : 1 ≤ N) (α : ℝ) (f g : ℝ → Phase → ℝ)
    (s : ℝ) [IsProbabilityMeasure (vlasovMeasure f s)]
    (p : Phase → Phase → ℝ) (A : Phase → Phase → Pos) (F : Phase → Phase → ℝ)
    (U R : Phase → Phase → Pos) {E B C M : ℝ} (hE : 0 ≤ E) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hM : 0 ≤ M) :
    let G (z w : Phase) := fderiv ℝ (fun v : Pos => p (z.1,v) w) z.2
    let H (z w : Phase) := fderiv ℝ (fun v : Pos => p z (w.1,v)) w.2
    let A₁ (z u : Phase) := fderiv ℝ (fun v : Pos => A (z.1,v) u) z.2
    let A₂ (z u : Phase) := fderiv ℝ (fun v : Pos => A z (u.1,v)) u.2
    let δ (z : Phase) := rieszField α f s (position z) - rieszField α g s (position z)
    Measurable (Function.uncurry G) → Measurable (Function.uncurry H) →
    Measurable (Function.uncurry A) → Measurable (Function.uncurry A₁) →
    Measurable (Function.uncurry A₂) → Measurable δ →
    (∀ z, ‖δ z‖ ≤ E*(N:ℝ)^(-2:ℝ)) →
    (∀ z, (∫⁻ w, ENNReal.ofReal ‖G z w‖ ∂vlasovMeasure f s) ≤ ENNReal.ofReal B) →
    (∀ z, (∫⁻ w, ENNReal.ofReal ‖H z w‖ ∂vlasovMeasure f s) ≤ ENNReal.ofReal C) →
    ((∫⁻ z, ∫⁻ u, ENNReal.ofReal (cut_defect_shift_weight N A z u)
      ∂vlasovMeasure f s ∂vlasovMeasure f s) ≤ ENNReal.ofReal M) →
    let P := fun Z : Config N => (N:ℝ)⁻¹ * midTripleSum (fun i j k =>
      midShiftedResidualDensity α g s p A F U R Z i j k -
        midShiftedResidualDensity α f s p A F U R Z i j k)
    Integrable P (productLaw f s N) ∧ configL1Norm f s P ≤ E*(B*M + 2*B + 2*C) := by
  intro G H A₁ A₂ δ hG hH hA hA₁ hA₂ hδ hδ₀ hG₁ hH₁ hW P
  let a := (N:ℝ)⁻¹
  let S (z u : Phase) : Phase := (z.1,z.2 + a • A z u)
  let I (z _w _u : Phase) := δ z
  let J (_z w _u : Phase) := δ w
  let V (z _w u : Phase) := a • (A₁ z u (δ z) + A₂ z u (δ u))
  let W := cut_defect_shift_weight N A
  have hA' : Measurable (fun q : Phase × Phase => a • A q.1 q.2) :=
    (measurable_const (a := a)).smul hA
  have hS : Measurable (Function.uncurry S) := measurable_fst.fst.prodMk
    (measurable_fst.snd.add hA')
  have hI : Measurable (fun q : Phase × Phase × Phase => I q.1 q.2.1 q.2.2) :=
    hδ.comp measurable_fst
  have hJ : Measurable (fun q : Phase × Phase × Phase => J q.1 q.2.1 q.2.2) :=
    hδ.comp measurable_snd.fst
  have hπ : Measurable (fun q : Phase × Phase × Phase => (q.1,q.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have happly : Continuous (fun q : (Pos →L[ℝ] Pos) × Pos => q.1 q.2) :=
    isBoundedBilinearMap_apply.continuous
  have hV : Measurable (fun q : Phase × Phase × Phase => V q.1 q.2.1 q.2.2) :=
    (measurable_const (a := a)).smul
      ((happly.measurable.comp ((hA₁.comp hπ).prodMk (hδ.comp measurable_fst))).add
        (happly.measurable.comp ((hA₂.comp hπ).prodMk (hδ.comp measurable_snd.snd))))
  have hWm : Measurable (Function.uncurry W) :=
    measurable_const.mul (hA₁.norm.add hA₂.norm)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hW₀ (z u) : 0 ≤ W z u := by unfold W cut_defect_shift_weight; positivity
  have hV₀ (z w u) : ‖V z w u‖ ≤ (E*(N:ℝ)^(-2:ℝ))*W z u := by
    have h₁ := ((A₁ z u).le_opNorm (δ z)).trans
      (mul_le_mul_of_nonneg_left (hδ₀ z) (norm_nonneg _))
    have h₂ := ((A₂ z u).le_opNorm (δ u)).trans
      (mul_le_mul_of_nonneg_left (hδ₀ u) (norm_nonneg _))
    unfold V
    rw [norm_smul,Real.norm_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ h₂)) ha).trans_eq
      (by unfold W cut_defect_shift_weight a; ring)
  have h₁ := cut_defect_triple_weighted hN G S V W hB hE hM hG hS hV hWm hW₀ hG₁ hW hV₀
  have h₂ := cut_defect_triple_field hN G S I hB hE hG hS hI hG₁ (fun z _ _ => hδ₀ z)
  have h₃ := cut_defect_triple_field hN (fun z w => -G z w) (fun z (_ : Phase) => z) I
    hB hE hG.neg measurable_fst hI (fun z => by simpa only [norm_neg] using hG₁ z)
    (fun z _ _ => hδ₀ z)
  have h₄ := cut_defect_triple_field hN H S J hC hE hH hS hJ hH₁ (fun _ w _ => hδ₀ w)
  have h₅ := cut_defect_triple_field hN (fun z w => -H z w) (fun z (_ : Phase) => z) J
    hC hE hH.neg measurable_fst hJ (fun z => by simpa only [norm_neg] using hH₁ z)
    (fun _ w _ => hδ₀ w)
  have htotal := cut_defect_add (cut_defect_add (cut_defect_add (cut_defect_add h₁ h₂) h₃) h₄) h₅
  have he : P = fun Z =>
      (N:ℝ)⁻¹ * midTripleSum (fun i j k => G (S (Z i) (Z k)) (Z j) (V (Z i) (Z j) (Z k))) +
      (N:ℝ)⁻¹ * midTripleSum (fun i j k => G (S (Z i) (Z k)) (Z j) (I (Z i) (Z j) (Z k))) +
      (N:ℝ)⁻¹ * midTripleSum (fun i j k => (-G (Z i) (Z j)) (I (Z i) (Z j) (Z k))) +
      (N:ℝ)⁻¹ * midTripleSum (fun i j k => H (S (Z i) (Z k)) (Z j) (J (Z i) (Z j) (Z k))) +
      (N:ℝ)⁻¹ * midTripleSum (fun i j k => (-H (Z i) (Z j)) (J (Z i) (Z j) (Z k))) := by
    funext Z
    dsimp only [P]
    simp only [← mul_add]
    refine congrArg (fun b : ℝ => (N:ℝ)⁻¹ * b) ?_
    simp only [midTripleSum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
      Finset.sum_congr rfl (fun k _ => ?_)))
    by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · simp only [ite_eq_left h,cut_defect_shifted_density,sub_apply,
        neg_apply]
      dsimp only [G,H,A₁,A₂,δ,a,S,I,J,V]
      ring
    · simp [h]
  rw [he]
  refine ⟨htotal.1,htotal.2.trans_eq ?_⟩
  ring

end RieszChaos.ProofsB

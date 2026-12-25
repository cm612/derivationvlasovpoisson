module

public import ChaosF.Section7.Proofs.SignedIncrSignedSegment

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-- Replace the offset density, the marker and the score together,
paying only their relative errors against the absolute fine moment.
The selection multiplier is common to both integrals. -/
theorem signed_incr_signed_replacement (p b c m m₀ : Pos → ℝ) (D W : Pos → Pos) (W₀ : Pos)
    (hp : Measurable p) (hb : Measurable b) (hc : Measurable c)
    (hm : Measurable m) (hm₀ : Measurable m₀) (hD : Measurable D) (hW : Measurable W)
    (hpb : ∀ x, 0 ≤ p x ∧ 0 ≤ b x)
    (hc₀ : ∀ x, c x∈Icc (0:ℝ) 1)
    (hmm : ∀ x, m x∈Icc (0:ℝ) 1 ∧ m₀ x∈Icc (0:ℝ) 1)
    (δp δm δW H H₀ A E : ℝ) (hδp : 0 ≤ δp) (hδm : 0 ≤ δm) (hδW : 0 ≤ δW)
    (hH : 0 ≤ H) (hH₀ : 0 ≤ H₀)
    (hp' : ∀ x, |p x-b x| ≤ δp*b x)
    (hm' : ∀ x, c x≠0 → |m x-m₀ x| ≤ δm)
    (hW' : ∀ x, c x≠0 → D x≠0 → ‖W x‖ ≤ H ∧ ‖W x-W₀‖ ≤ δW)
    (hW₀ : ‖W₀‖ ≤ H₀)
    (hInt : Integrable (fun x => b x*‖D x‖) volume)
    (hA : (∫ x, b x*‖D x‖) ≤ A)
    (hE : |∫ x, (b x*c x*m₀ x)*inner ℝ (D x) W₀| ≤ E) :
    |∫ x, (c x*m x)*inner ℝ (D x) (W x) ∂((volume : Measure Pos).withDensity
      (fun x => ENNReal.ofReal (p x)))| ≤ E+(δp*H+δm*H+δW)*A := by
  let f := fun x => (p x*c x*m x)*inner ℝ (D x) (W x)
  let g := fun x => (b x*c x*m₀ x)*inner ℝ (D x) W₀
  let B := δp*H+δm*H+δW
  have hB : 0 ≤ B := by unfold B; positivity
  have hfm : Measurable f := (((hp.mul hc).mul hm).mul (hD.inner hW))
  have hgm : Measurable g := (((hb.mul hc).mul hm₀).mul (hD.inner measurable_const))
  have hpt (x : Pos) : |f x-g x| ≤ B*(b x*‖D x‖) := by
    by_cases hx : c x=0
    · have hh : 0 ≤ B*(b x*‖D x‖) := mul_nonneg hB (mul_nonneg (hpb x).2 (norm_nonneg _))
      simpa [f,g,hx] using hh
    by_cases hd : D x=0
    · simp [f,g,hd]
    let v := inner ℝ (D x) (W x)
    let v₀ := inner ℝ (D x) W₀
    have hv : |v| ≤ ‖D x‖*H :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hW' x hx hd).1 (norm_nonneg _))
    have hv₀ : |v-v₀| ≤ ‖D x‖*δW := by
      rw [show v-v₀=inner ℝ (D x) (W x-W₀) by unfold v v₀; rw [inner_sub_right]]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hW' x hx hd).2 (norm_nonneg _))
    have hc' : |c x| ≤ 1 := by rw [abs_of_nonneg (hc₀ x).1]; exact (hc₀ x).2
    have hm₁ : |m x| ≤ 1 := by rw [abs_of_nonneg (hmm x).1.1]; exact (hmm x).1.2
    have hm₀₁ : |m₀ x| ≤ 1 := by rw [abs_of_nonneg (hmm x).2.1]; exact (hmm x).2.2
    let F := (p x-b x)*m x*v
    let G := b x*(m x-m₀ x)*v
    let H' := b x*m₀ x*(v-v₀)
    have hform : f x-g x=c x*(F+G+H') := by unfold f g F G H' v v₀; ring
    rw [hform,abs_mul]
    calc
      _ ≤ |F+G+H'| := mul_le_of_le_one_left (abs_nonneg _) hc'
      _ ≤ |F|+|G|+|H'| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ ((δp*b x)*1)*(‖D x‖*H) + ((b x)*δm)*(‖D x‖*H) + ((b x)*1)*(‖D x‖*δW) := by
        simp only [F,G,H',abs_mul,abs_of_nonneg (hpb x).2]
        have hb₀ := (hpb x).2
        have hh₁ := mul_le_mul (mul_le_mul (hp' x) hm₁ (abs_nonneg _) (mul_nonneg hδp hb₀))
          hv (abs_nonneg _) (by positivity : 0 ≤ δp*b x*1)
        have hh₂ := mul_le_mul (mul_le_mul_of_nonneg_left (hm' x hx) hb₀)
          hv (abs_nonneg _) (mul_nonneg hb₀ hδm)
        have hh₃ := mul_le_mul (mul_le_mul_of_nonneg_left hm₀₁ hb₀)
          hv₀ (abs_nonneg _) (by positivity : 0 ≤ b x*1)
        exact add_le_add (add_le_add hh₁ hh₂) hh₃
      _ = _ := by unfold B; ring
  have hg (x : Pos) : ‖g x‖ ≤ H₀*(b x*‖D x‖) := by
    have hv := (abs_real_inner_le_norm (D x) W₀).trans
      (mul_le_mul_of_nonneg_left hW₀ (norm_nonneg _))
    have h₁ := mul_le_one₀ (hc₀ x).2 (hmm x).2.1 (hmm x).2.2
    simp only [g,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hpb x).2,
      abs_of_nonneg (hc₀ x).1,abs_of_nonneg (hmm x).2.1]
    rw [mul_assoc (b x)]
    exact ((mul_le_mul (mul_le_of_le_one_right (hpb x).2 h₁) hv (abs_nonneg _) (hpb x).2)).trans_eq (by ring)
  have hgi := (hInt.const_mul H₀).mono' hgm.aestronglyMeasurable (ae_of_all _ hg)
  have hdi : Integrable (fun x => f x-g x) volume :=
    (hInt.const_mul B).mono' (hfm.sub hgm).aestronglyMeasurable (ae_of_all _ hpt)
  have hfi : Integrable f volume := by
    have he : ((fun x => f x-g x)+g) = f := funext (fun _ => sub_add_cancel _ _)
    rw [←he]
    exact hdi.add hgi
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have heq :
      (∫ x, ((ENNReal.ofReal (p x)).toReal) • ((c x*m x)*inner ℝ (D x) (W x))) =
      ∫ x, f x := by
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      change (ENNReal.ofReal (p x)).toReal • ((c x*m x)*inner ℝ (D x) (W x)) = f x
      rw [ENNReal.toReal_ofReal (hpb x).1,smul_eq_mul]
      unfold f
      ring)
  rw [heq]
  have hdiff : |∫ x, f x-g x| ≤ B*A := by
    calc
      _ ≤ ∫ x, |f x-g x| := abs_integral_le_integral_abs
      _ ≤ ∫ x, B*(b x*‖D x‖) := integral_mono_ae hdi.abs (hInt.const_mul B) (ae_of_all _ hpt)
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hA hB
  rw [integral_sub hfi hgi] at hdiff
  calc
    _ ≤ |∫ x, g x|+|((∫ x,f x)-(∫ x,g x))| := by
      have hh := abs_add_le (∫ x,g x) ((∫ x,f x)-(∫ x,g x))
      rw [show (∫ x,g x)+((∫ x,f x)-(∫ x,g x)) = ∫ x,f x by ring] at hh
      exact hh
    _ ≤ _ := add_le_add hE hdiff

end ChaosF.S7

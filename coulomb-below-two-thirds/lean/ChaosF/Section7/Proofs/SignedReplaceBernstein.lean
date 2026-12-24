module

public import ChaosF.Section7.Proofs.SignedReplaceMoment

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ProbabilityTheory CoulombCutoff

/-- The source-replacement Bernstein bound at the level of moment
generating functions. Eliminate the last mark, apply the scalar bound
at fixed earlier marks, and repeat on the averaged function. -/
theorem signed_replace_mgf {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (D : α → ℝ) (hD : Measurable D)
    (b : ℝ) (hb : 0 ≤ b) (hbox : ∀ z, 0 ≤ D z ∧ D z ≤ b)
    (l : ℝ) (hl : 0 ≤ l) (hlb : l*(2*b) < 3)
    {n : ℕ} (f : (Fin n → α) → ℝ) (hf : Measurable f)
    (A : ℝ) (hA : ∀ Z, |f Z| ≤ A)
    (hrep : ∀ (i : Fin n) Z Z', (∀ j, j ≠ i → Z j = Z' j) →
      |f Z-f Z'| ≤ D (Z i) + D (Z' i)) :
    let ν := Measure.pi fun _ : Fin n => μ
    let V := 4 * ∫ z, (D z)^2 ∂μ
    let K := l^2/(2*(1-l*(2*b)/3))
    (∫ Z, Real.exp (l*(f Z-∫ Z', f Z' ∂ν)) ∂ν) ≤ Real.exp (K*((n:ℝ)*V)) := by
  let V := 4 * ∫ z, (D z)^2 ∂μ
  let K := l^2/(2*(1-l*(2*b)/3))
  have hK : 0 ≤ K := by unfold K; apply div_nonneg (sq_nonneg _); linarith
  induction n with
  | zero =>
    let Z₀ : Fin 0 → α := fun i => Fin.elim0 i
    let ν := Measure.pi fun _ : Fin 0 => μ
    have hZ (Z : Fin 0 → α) : f Z = f Z₀ :=
      congrArg f (funext fun i => Fin.elim0 i)
    have hi : ∫ Z, f Z ∂ν = f Z₀ := by
      calc
        _ = ∫ _Z, f Z₀ ∂ν := integral_congr_ae (ae_of_all _ hZ)
        _ = _ := by simp
    change (∫ Z, Real.exp (l*(f Z-∫ Z', f Z' ∂ν)) ∂ν) ≤ Real.exp (K*(((0:ℕ):ℝ)*V))
    rw [hi]
    have he : (∫ Z, Real.exp (l*(f Z-f Z₀)) ∂ν) = 1 := by
      calc
        _ = ∫ _Z, (1:ℝ) ∂ν := integral_congr_ae (ae_of_all _ fun Z => by simp [hZ Z])
        _ = _ := by simp
    rw [he]
    simp
  | succ n ih =>
    let ν := Measure.pi fun _ : Fin n => μ
    let ν' := Measure.pi fun _ : Fin (n+1) => μ
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => α) (Fin.last n)).symm
    let g := fun (Z : Fin n → α) => ∫ z, f (e (z,Z)) ∂μ
    have hmp : MeasurePreserving e (μ.prod ν) ν' :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) _).symm _
    have hcast (i : Fin n) (z : α) (Z : Fin n → α) : e (z,Z) i.castSucc = Z i := by
      change Fin.insertNth (α:=fun _ : Fin (n+1)=>α) (Fin.last n) z Z i.castSucc = Z i
      rw [←Fin.succAbove_last_apply,Fin.insertNth_apply_succAbove]
    have hlast (z : α) (Z : Fin n → α) : e (z,Z) (Fin.last n) = z := by
      change Fin.insertNth (α:=fun _ : Fin (n+1)=>α) (Fin.last n) z Z (Fin.last n) = z
      exact Fin.insertNth_apply_same _ _ _
    have hF := hf.comp e.measurable
    have hm (Z : Fin n → α) : Measurable (fun z => f (e (z,Z))) :=
      hF.comp (measurable_id.prodMk measurable_const)
    have hg : Measurable g := hF.stronglyMeasurable.integral_prod_left'.measurable
    have hi (Z : Fin n → α) : Integrable (fun z => f (e (z,Z))) μ :=
      Integrable.of_bound (hm Z).aestronglyMeasurable A
        (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hA (e (z,Z)))
    have hgA (Z) : |g Z| ≤ A :=
      abs_integral_le_integral_abs.trans (by
        simpa using integral_mono (hi Z).abs (integrable_const A) (fun z => hA (e (z,Z))))
    have hcmp (i : Fin n) (Z Z') (hZ : ∀ j, j ≠ i → Z j=Z' j) (z : α) :
        |f (e (z,Z))-f (e (z,Z'))| ≤ D (Z i)+D (Z' i) := by
      have hh := hrep i.castSucc (e (z,Z)) (e (z,Z'))
        (fun j hj => by
          refine Fin.lastCases ?_ (fun k => ?_) j hj
          · intro _; rw [hlast,hlast]
          · intro hne
            rw [hcast,hcast]
            apply hZ
            exact fun he => hne (congrArg Fin.castSucc he))
      simpa only [hcast] using hh
    have hgrep (i : Fin n) (Z Z') (hZ : ∀ j, j ≠ i → Z j=Z' j) :
        |g Z-g Z'| ≤ D (Z i)+D (Z' i) := by
      unfold g
      rw [←integral_sub (hi Z) (hi Z')]
      exact abs_integral_le_integral_abs.trans (by
        simpa using (integral_mono ((hi Z).sub (hi Z')).abs (integrable_const _) (hcmp i Z Z' hZ)))
    let c := ∫ Z, f Z ∂ν'
    have hfe : Integrable (f ∘ e) (μ.prod ν) :=
      Integrable.of_bound hF.aestronglyMeasurable A (ae_of_all _ fun z => by
        simpa only [Function.comp_apply,Real.norm_eq_abs] using hA (e z))
    have hc : c = ∫ Z, g Z ∂ν := by
      unfold c
      rw [←hmp.integral_comp e.measurableEmbedding]
      change ∫ z, (f ∘ e) z ∂μ.prod ν = _
      rw [integral_prod_symm _ hfe]
      rfl
    have hpoint (Z : Fin n → α) :
        ∫ z, Real.exp (l*(f (e (z,Z))-g Z)) ∂μ ≤ Real.exp (K*V) := by
      obtain ⟨hcent,hcap,hvar⟩ := signed_replace_moment μ (fun z => f (e (z,Z))) D (hi Z) hD b hb hbox
        (fun x y => by
          have hh := hrep (Fin.last n) (e (x,Z)) (e (y,Z)) (fun j hj => by
            refine Fin.lastCases ?_ (fun k => ?_) j hj
            · exact fun hne => (hne rfl).elim
            · intro _; rw [hcast,hcast])
          simpa only [hlast] using hh)
      have hh := bernstein_mgf_le_of_centred μ (fun z => f (e (z,Z))-g Z) (2*b)
        (by positivity) ((hm Z).sub measurable_const) hcent (ae_of_all _ hcap) l hl hlb
      exact hh.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvar hK))
    let F := fun Z => Real.exp (l*(f Z-c))
    have hFm : Measurable F := Real.continuous_exp.measurable.comp (measurable_const.mul (hf.sub measurable_const))
    have hFi : Integrable (F ∘ e) (μ.prod ν) :=
      Integrable.of_bound (hFm.comp e.measurable).aestronglyMeasurable (Real.exp (l*(A-c)))
        (ae_of_all _ fun z => by
          change ‖Real.exp (l*(f (e z)-c))‖ ≤ _
          rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
          exact mul_le_mul_of_nonneg_left (sub_le_sub_right ((le_abs_self _).trans (hA _)) _) hl)
    change (∫ Z, F Z ∂ν') ≤ Real.exp (K*(((n+1:ℕ):ℝ)*V))
    have hfact (Z : Fin n → α) (z : α) :
        F (e (z,Z)) = Real.exp (l*(g Z-c)) * Real.exp (l*(f (e (z,Z))-g Z)) := by
      rw [←Real.exp_add]
      unfold F
      congr 1
      ring
    rw [←hmp.integral_comp e.measurableEmbedding]
    change (∫ z, (F ∘ e) z ∂μ.prod ν) ≤ _
    rw [integral_prod_symm _ hFi]
    have hinner (Z : Fin n → α) :
        (∫ z, (F ∘ e) (z,Z) ∂μ) ≤ Real.exp (l*(g Z-c))*Real.exp (K*V) := by
      simp_rw [Function.comp_apply,hfact,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hpoint Z) (Real.exp_pos _).le
    have hab : Integrable (fun Z => Real.exp (l*(g Z-c))*Real.exp (K*V)) ν := by
      apply Integrable.of_bound ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (hg.sub measurable_const))).mul measurable_const).aestronglyMeasurable
        (Real.exp (l*(A-c))*Real.exp (K*V))
      apply ae_of_all
      intro Z
      change ‖Real.exp (l*(g Z-c))*Real.exp (K*V)‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (sub_le_sub_right ((le_abs_self _).trans (hgA Z)) _) hl)) (Real.exp_pos _).le
    calc
      _ ≤ ∫ Z, Real.exp (l*(g Z-c))*Real.exp (K*V) ∂ν :=
        integral_mono hFi.integral_prod_right hab hinner
      _ = (∫ Z, Real.exp (l*(g Z-c)) ∂ν) * Real.exp (K*V) := integral_mul_const _ _
      _ ≤ Real.exp (K*((n:ℝ)*V))*Real.exp (K*V) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        rw [hc]
        exact ih g hg hgA hgrep
      _ = _ := by rw [←Real.exp_add,Nat.cast_succ]; congr 1; ring

end ChaosF.S7
